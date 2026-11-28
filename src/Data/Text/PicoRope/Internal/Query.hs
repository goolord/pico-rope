{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedTuples #-}
{-# OPTIONS_HADDOCK hide #-}

-- |
-- Module      : Data.Text.PicoRope.Internal.Query
-- Copyright   : (c) 2026 goolord
-- License     : MIT
--
-- Tree queries, line and position lookups, streaming UTF-8 output,
-- monotone predicate search, and the stateful read 'Cursor'.
module Data.Text.PicoRope.Internal.Query
  ( -- * Node queries and extraction
    metricsAtNode, indexByteNode, sliceToText, sliceTextBytes, sliceTextNode
  , chunkAtNode, foldrNode, foldlNode', compareNodes, linesNode
  , hPutUtf8Node, metricsWhereNode
    -- * Line and position lookups
  , Span (..), lineSpanNode, columnOf, columnSpan, joinLine3
  , lineTextNode, lineByteNode, positionAtNode, positionOfMetrics, linePositionNode
    -- * Read cursor
  , Cursor, CursorSpan#, CursorText (..)
  , cursorNode, cursorGetLine', cursorLinePosition, cursorSliceTextNode
  ) where

import Control.Monad (when)
import Data.Bits (unsafeShiftL, unsafeShiftR, (.&.), (.|.))
import qualified Data.List as L
import Data.Text (Text)
import qualified Data.Text as T
import qualified Data.Text.Array as A
import qualified Data.Text.Internal as TI
import Data.Text.PicoRope.Internal.Bytes
import Data.Text.PicoRope.Internal.Tree
import Foreign.Marshal.Alloc (allocaBytes)
import Foreign.Ptr (Ptr, plusPtr)
import GHC.Exts (Int (..), Int#)
import GHC.ST (ST)
import GHC.Word (Word64, Word8)
import System.IO (Handle, hPutBuf)

------------------------------------------------------------------------------
-- Node queries and extraction

metricsAtNode :: Unit -> Int -> Node -> Metrics
metricsAtNode !u !k root
  | k <= 0 = mempty
  | beyondEnd u k total = total
  | otherwise = go 0 0 0 0 k root
  where
    !total = nodeMetrics root
    go !ab !ac !au !al !j node = case node of
      Leaf pm arr ->
        let !b = leafOffset u j pm arr
            !(Metrics lb lc lu ll) = if u == Lines then leafPrefixWithLines pm arr b j else leafPrefixMetrics pm arr b
         in Metrics (ab + lb) (ac + lc) (au + lu) (al + ll)
      Inner m h cs -> case seekChild u h j m cs of
        (# i#, bb#, bc#, bu#, bl# #) ->
          let !bb = I# bb#; !bc = I# bc#; !bu = I# bu#; !bl = I# bl#
           in go (ab + bb) (ac + bc) (au + bu) (al + bl) (j - count u (Metrics bb bc bu bl)) (indexChildren cs (I# i#))

indexByteNode :: Int -> Node -> Word8
indexByteNode !i node = case node of
  Leaf _ arr -> byteAt arr i
  Inner total h cs -> case seekByte h i (bytes total) cs of
    (# c#, bef# #) -> indexByteNode (i - I# bef#) (indexChildren cs (I# c#))

sliceToText :: Int -> Int -> Node -> Text
sliceToText !i !j node
  | i >= j = T.empty
  | otherwise = case node of
      Leaf _ arr -> viewSlice arr i (j - i)
      Inner total h cs -> case seekByte h i (bytes total) cs of
        (# c#, bef# #) ->
          let !child = indexChildren cs (I# c#); !bef = I# bef#
           in if j - bef <= nodeBytes child then sliceToText (i - bef) (j - bef) child else copySlice i j node

copySlice :: Int -> Int -> Node -> Text
copySlice !i !j node =
  let !(ByteArray ba) = runByteArray $ newByteArray (j - i) >>= \out -> out <$ copyRange out 0 i j node
   in TI.Text (A.ByteArray ba) 0 (j - i)
{-# NOINLINE copySlice #-}

copyRange :: MutableByteArray s -> Int -> Int -> Int -> Node -> ST s ()
copyRange !out !d !i !j node = case node of
  Leaf _ arr -> copyByteArray out d arr i (j - i)
  Inner total h cs -> case seekByte h i (bytes total) cs of
    (# c0#, start0# #) ->
      let !n = sizeofChildren cs
          go !c !start = when (c < n && start < j) $ do
            let !child = indexChildren cs c; !end = start + nodeBytes child
            if i <= start && end <= j
              then () <$ copyNode out (d + start - i) child
              else let !lo = max i start; !hi = min j end in when (lo < hi) $ copyRange out (d + lo - i) (lo - start) (hi - start) child
            go (c + 1) end
       in go (I# c0#) (I# start0#)

copyNode :: MutableByteArray s -> Int -> Node -> ST s Int
copyNode !out !d node = case node of
  Leaf pm arr -> let !size = packedBytes pm in d + size <$ copyByteArray out d arr 0 size
  Inner _ _ cs -> go 0 d
    where
      !n = sizeofChildren cs
      go !c !d' = if c >= n then pure d' else copyNode out d' (indexChildren cs c) >>= go (c + 1)

sliceTextBytes :: Int -> Int -> Node -> Text
sliceTextBytes !i !j node = case node of
  Leaf pm arr
    | isAsciiPacked pm -> viewSlice arr i (j - i)
    | otherwise -> let !bi = roundDown arr i in viewSlice arr bi (roundDown arr j - bi)
  Inner total h cs -> case seekByte h i (bytes total) cs of
    (# c#, bef# #) ->
      let !child = indexChildren cs (I# c#); !bef = I# bef#
       in if j - bef <= nodeBytes child
            then sliceTextBytes (i - bef) (j - bef) child
            else if isAscii total then sliceToText i j node else sliceToText (byteOffsetAtNode Bytes i node) (byteOffsetAtNode Bytes j node) node
{-# NOINLINE sliceTextBytes #-}

sliceTextNode :: Unit -> Int -> Int -> Node -> Text
sliceTextNode Bytes i j root = sliceTextBytes i j root
sliceTextNode u i j root = case sliceDescend u i j root of
  (# Leaf pm arr, i'#, j'# #) ->
    let !i' = I# i'#; !bi = leafOffset u i' pm arr
     in viewSlice arr bi (leafOffsetFrom u i' (I# j'#) bi pm arr - bi)
  (# node@(Inner total h cs), i'#, j'# #)
    | u /= Lines && isAscii total -> sliceToText (I# i'#) (I# j'#) node
    | h == 1 ->
        let !i' = I# i'#; !j' = I# j'#; !tot = count u total
         in case seekUnit u 1 (if u == Lines then i' else i' + 1) tot cs of
              (# ci#, befi# #) -> case seekUnit u 1 j' tot cs of
                (# cj#, befj# #) ->
                  let !ci = I# ci#; !cj = I# cj#
                   in if cj == ci + 1
                        then case (# indexChildren cs ci, indexChildren cs cj #) of
                          (# Leaf pmL arrL, Leaf pmR arrR #) ->
                            let !bi = leafOffset u (i' - I# befi#) pmL arrL
                                !bj = leafOffset u (j' - I# befj#) pmR arrR
                                !lenL = packedBytes pmL - bi
                             in if lenL <= 0 then viewSlice arrR 0 bj else if bj <= 0 then viewSlice arrL bi lenL else chunkText (concatSlices arrL bi lenL arrR 0 bj)
                          _ -> unreachable "sliceTextNode"
                        else sliceToText (byteOffsetAtNode u i' node) (byteOffsetAtNode u j' node) node
    | otherwise -> sliceToText (byteOffsetAtNode u (I# i'#) node) (byteOffsetAtNode u (I# j'#) node) node

chunkAtNode :: Unit -> Int -> Node -> Text
chunkAtNode u k root
  | b >= nodeBytes root = T.empty
  | otherwise = go b root
  where
    !b = byteOffsetAtNode u k root
    go !i node = case node of
      Leaf pm arr -> viewSlice arr i (packedBytes pm - i)
      Inner total h cs -> case seekByte h i (bytes total) cs of (# c#, bef# #) -> go (i - I# bef#) (indexChildren cs (I# c#))

foldrNode :: (ByteArray -> b -> b) -> b -> Node -> b
foldrNode f = go
  where
    go z (Leaf pm arr) = if packedBytes pm == 0 then z else f arr z
    go z (Inner _ _ cs) = children 0
      where
        !n = sizeofChildren cs
        children !i = if i >= n then z else go (children (i + 1)) (indexChildren cs i)
{-# INLINE foldrNode #-}

foldlNode' :: (b -> ByteArray -> b) -> b -> Node -> b
foldlNode' f = go
  where
    go !acc (Leaf pm arr) = if packedBytes pm == 0 then acc else f acc arr
    go !acc (Inner _ _ cs) = children acc 0
      where
        !n = sizeofChildren cs
        children !acc' !i = if i >= n then acc' else children (go acc' (indexChildren cs i)) (i + 1)
{-# INLINE foldlNode' #-}

compareNodes :: Node -> Node -> Ordering
compareNodes a b = go (foldrNode (:) [] a) 0 (foldrNode (:) [] b) 0
  where
    go [] _ [] _ = EQ
    go [] _ _ _ = LT
    go _ _ [] _ = GT
    go xs@(x : xs') !i ys@(y : ys') !j =
      let !rx = sizeofByteArray x - i; !ry = sizeofByteArray y - j; !n = min rx ry
       in case compareByteArrays x i y j n of
            EQ | rx == ry -> go xs' 0 ys' 0
               | rx < ry -> go xs' 0 ys (j + n)
               | otherwise -> go xs (i + n) ys' 0
            o -> o

linesNode :: Node -> [Text]
linesNode (Leaf pm arr)
  | packedBytes pm == 0 = []
  | otherwise = goLeaf 0
  where
    !size = packedBytes pm
    goLeaf !i
      | i >= size = []
      | lf >= size = [viewSlice arr i (size - i)]
      | otherwise = viewSlice arr i (contentEnd arr i lf - i) : goLeaf (lf + 1)
      where !lf = findNewline arr i
linesNode root = go [] (foldrNode (:) [] root)
  where
    go carry [] = [T.concat (reverse carry) | not (L.null carry)]
    go carry (arr : arrs) = from carry arr 0 arrs
    from carry arr !i arrs
      | i >= size = go carry arrs
      | lf >= size = go (viewSlice arr i (size - i) : carry) arrs
      | L.null carry = viewSlice arr i (contentEnd arr i lf - i) : from [] arr (lf + 1) arrs
      | otherwise = stripCR (T.concat (reverse (viewSlice arr i (lf - i) : carry))) : from [] arr (lf + 1) arrs
      where !size = sizeofByteArray arr; !lf = findNewline arr i
    stripCR t = if not (T.null t) && T.last t == '\r' then T.init t else t

hPutUtf8Node :: Handle -> Node -> IO ()
hPutUtf8Node h root = allocaBytes outputBuffer $ \ptr -> pourNode h ptr 0 root >>= \(I# used) -> flushBuffer h ptr used

pourNode :: Handle -> Ptr Word8 -> Int -> Node -> IO Int
pourNode h !ptr used@(I# used#) node = case node of
  Leaf pm arr
    | used + size <= outputBuffer -> used + size <$ copyByteArrayToPtr (ptr `plusPtr` used) arr 0 size
    | otherwise -> flushBuffer h ptr used# >> (size <$ copyByteArrayToPtr ptr arr 0 size)
    where !size = packedBytes pm
  Inner _ _ cs -> go 0 used
    where
      !n = sizeofChildren cs
      go !c !used' = if c >= n then pure used' else pourNode h ptr used' (indexChildren cs c) >>= go (c + 1)

flushBuffer :: Handle -> Ptr Word8 -> Int# -> IO ()
flushBuffer h ptr used# = when (used > 0) $ hPutBuf h ptr used
  where !used = I# used#
{-# NOINLINE flushBuffer #-}

metricsWhereNode :: (Metrics -> Bool) -> Node -> Metrics
metricsWhereNode p root
  | p mempty = mempty
  | not (p (nodeMetrics root)) = nodeMetrics root
  | otherwise = go mempty root
  where
    go !m node = case node of
      Leaf pm arr ->
        let search !lo !hi
              | mid <= lo || mid >= hi = lo
              | p (m <> leafPrefixMetrics pm arr mid) = search lo mid
              | otherwise = search mid hi
              where
                !half = (lo + hi) `quot` 2
                !down = roundDown arr half
                !mid = if down > lo then down else roundUp arr (half + 1)
         in m <> leafPrefixMetrics pm arr (search 0 (packedBytes pm))
      Inner _ _ cs ->
        let !n = sizeofChildren cs
            loop !i !m'
              | i >= n - 1 || p m'' = go m' ch
              | otherwise = loop (i + 1) m''
              where !ch = indexChildren cs i; !m'' = m' <> nodeMetrics ch
         in loop 0 m

------------------------------------------------------------------------------
-- Line and position lookups

data Span = Span {-# UNPACK #-} !Metrics {-# UNPACK #-} !Metrics

lineSpanNode :: Int -> Node -> Span
lineSpanNode !l root
  | newlines next == newlines start = Span start next
  | bytes lf > bytes start && indexByteNode (bytes lf - 1) root == 0x0D = Span start (lf `subMetrics` Metrics 1 1 1 0)
  | otherwise = Span start lf
  where
    !start = metricsAtNode Lines l root
    !next = metricsAtNode Lines (max 0 l + 1) root
    !lf = next `subMetrics` Metrics 1 1 1 1
{-# NOINLINE lineSpanNode #-}

columnOf :: Unit -> Int -> PackedMetrics -> ByteArray -> Int -> Int -> Int
columnOf !u !c !pm !arr !from !to
  | c <= 0 = from
  | u == Lines || (u == Bytes || isAsciiPacked pm) && c >= to - from = to
  | isAsciiPacked pm = from + c
  | u == Bytes = roundDownFrom arr (from + c)
  | otherwise = scanUnits (u == Utf16) c arr from to
{-# INLINE columnOf #-}

-- | Single-pass column advance within @[from, to)@, returning @(# endByte#, dChars#, dUtf16# #)@.
columnSpan :: Unit -> Int -> PackedMetrics -> ByteArray -> Int -> Int -> (# Int#, Int#, Int# #)
columnSpan !u !c !pm !arr !from !to
  | c <= 0 || to <= from = let !(I# f#) = from in (# f#, 0#, 0# #)
  | isAsciiPacked pm =
      let !d = if u == Lines || c >= to - from then to - from else c
          !(I# b#) = from + d; !(I# d#) = d
       in (# b#, d#, d# #)
  | u == Chars = scanColumn False c arr from to
  | u == Utf16 = scanColumn True c arr from to
  | u == Lines = case lineSliceCounts arr from (to - from) of (# dc#, du# #) -> let !(I# to#) = to in (# to#, dc#, du# #)
  | otherwise =
      let !b = if c >= to - from then to else roundDownFrom arr (from + c)
       in case lineSliceCounts arr from (b - from) of (# dc#, du# #) -> let !(I# b#) = b in (# b#, dc#, du# #)
{-# INLINE columnSpan #-}

columnSpanUtf8 :: Unit -> Int -> ByteArray -> Int -> Int -> (# Int#, Int#, Int# #)
columnSpanUtf8 !u !c !arr !from !to
  | c <= 0 || to <= from = let !(I# f#) = from in (# f#, 0#, 0# #)
  | u == Chars = scanColumn False c arr from to
  | u == Utf16 = scanColumn True c arr from to
  | u == Lines = case lineSliceCounts arr from (to - from) of (# dc#, du# #) -> let !(I# to#) = to in (# to#, dc#, du# #)
  | otherwise =
      let !b = if c >= to - from then to else roundDownFrom arr (from + c)
       in case lineSliceCounts arr from (b - from) of (# dc#, du# #) -> let !(I# b#) = b in (# b#, dc#, du# #)
{-# NOINLINE columnSpanUtf8 #-}

colSliceUnits :: Unit -> PackedMetrics -> ByteArray -> Int -> Int -> Int
colSliceUnits !to !pm !arr !start !end
  | to == Lines || end <= start = 0
  | to == Bytes || isAsciiPacked pm = end - start
  | otherwise = case lineSliceCounts arr start (end - start) of (# c#, u# #) -> if to == Utf16 then I# u# else I# c#
{-# INLINE colSliceUnits #-}

spanInSlice :: Bool -> Unit -> Int -> Metrics -> Int -> PackedMetrics -> ByteArray -> Int -> Int -> Span
spanInSlice !wanted !u !c !acc !j !pm !arr !from !end
  | isAsciiPacked pm =
      let !d = if c <= 0 || end <= from then 0 else if u == Lines || c >= end - from then end - from else c
          !b = from + d; !at = acc <> Metrics b b b j
       in Span (if wanted then acc <> Metrics from from from j else at) at
  | otherwise = case columnSpanUtf8 u c arr from end of
      (# b#, dc#, du# #) ->
        let !b = I# b#
            !at = if from == 0 then acc <> Metrics b (I# dc#) (I# du#) 0 else acc <> leafPrefixWithLines pm arr b j
            !lineStart = if from == 0 then acc else at `subMetrics` Metrics (b - from) (I# dc#) (I# du#) 0
         in Span (if wanted then lineStart else at) at
{-# INLINE spanInSlice #-}

twoLeafSpan ::
  Unit -> Int -> Metrics -> Metrics -> PackedMetrics -> ByteArray -> Int -> Int -> Metrics -> PackedMetrics -> ByteArray -> Int -> Span
twoLeafSpan !u !c !startM !part0M !pm0 !arr0 !from0 !end0 before1 !pm1 !arr1 !end1
  | c <= 0 = Span startM startM
  | u == Lines = Span startM (startM <> part0M <> sliceOfLine pm1 arr1 0 end1)
  | c <= u0 = case columnSpan u c pm0 arr0 from0 end0 of
      (# b#, dc#, du# #) ->
        let !d = I# b# - from0
         in Span startM (if d <= 0 then startM else startM <> Metrics d (I# dc#) (I# du#) 0)
  | end1 <= 0 = Span startM (startM <> part0M)
  | otherwise = case columnSpan u (c - u0) pm1 arr1 0 end1 of
      (# b#, dc#, du# #) -> Span startM (before1 <> Metrics (I# b#) (I# dc#) (I# du#) 0)
  where !u0 = count u part0M
{-# INLINE twoLeafSpan #-}

joinLine3 :: ByteArray -> Int -> Int -> ByteArray -> Int -> Int -> ByteArray -> Int -> Int -> Text
joinLine3 !a !fromA !toA !r !fromR !toR !b !fromB !lfB
  | la <= 0 && lb <= 0 = viewSlice r fromR lr
  | lr <= 0 && lb <= 0 = viewSlice a fromA la
  | la <= 0 && lr <= 0 = viewSlice b fromB lb
  | otherwise = chunkText $ runByteArray $ do
      out <- newByteArray (la + lr + lb)
      when (la > 0) $ copyByteArray out 0 a fromA la
      when (lr > 0) $ copyByteArray out la r fromR lr
      when (lb > 0) $ copyByteArray out (la + lr) b fromB lb
      pure out
  where
    !endB = if lfB > fromB then contentEnd b fromB lfB else fromB
    !endR = if lfB == fromB && toR > fromR then contentEnd r fromR toR else toR
    !endA = if lfB == fromB && toR <= fromR then contentEnd a fromA toA else toA
    !la = endA - fromA; !lr = endR - fromR; !lb = endB - fromB
{-# NOINLINE joinLine3 #-}

lineTextNode :: Int -> Node -> Text
lineTextNode !l root
  | l > newlines (nodeMetrics root) = T.empty
  | otherwise = go l root
  where
    go !j node = case node of
      Leaf pm arr -> case chunkLineOf (packedLines pm) j arr of
        ChunkLine from lf ->
          viewSlice arr from ((if lf < packedBytes pm then contentEnd arr from lf else packedBytes pm) - from)
      Inner total h cs
        | h == 1 -> case seekUnit Lines 1 j (newlines total) cs of
            (# i#, bef# #) ->
              let !i = I# i#; !j' = j - I# bef#
               in case indexChildren cs i of
                    Leaf pm arr -> case chunkLineOf (packedLines pm) j' arr of
                      ChunkLine from lf
                        | lf < size -> viewSlice arr from (contentEnd arr from lf - from)
                        | i + 1 < sizeofChildren cs -> case indexChildren cs (i + 1) of
                            Leaf pm2 arr2 | packedLines pm2 > 0 -> joinLine3 arr from size arr 0 0 arr2 0 (findNewline arr2 0)
                            _ -> across
                        | otherwise -> across
                        where !size = packedBytes pm
                    Inner{} -> unreachable "lineTextNode"
        | j <= 0 -> go 0 (indexChildren cs 0)
        | otherwise -> case seekUnit Lines h j (newlines total) cs of (# i#, bef# #) -> go (j - I# bef#) (indexChildren cs (I# i#))
    across = case lineSpanNode l root of Span start end -> sliceToText (bytes start) (bytes end) root

-- | Byte offset at clamped position @(l0, c)@, skipping unused leaf metric scans.
lineByteNode :: Unit -> Int -> Int -> Node -> Int
lineByteNode !u !l0 !c root
  | l > newlines (nodeMetrics root) = totalBytes
  | otherwise = go 0 l root
  where
    !l = max 0 l0
    !totalBytes = nodeBytes root
    go !ab !j node = case node of
      Leaf pm arr -> case chunkLineOf (packedLines pm) j arr of
        ChunkLine from lf
          | lf < size || ab + size == totalBytes ->
              ab + columnOf u c pm arr from (if lf < size then contentEnd arr from lf else size)
          | c <= 0 -> ab + from
          | otherwise -> case linePositionNode False u l0 c root of Span _ at -> bytes at
        where !size = packedBytes pm
      Inner total h cs
        | j <= 0 -> go ab 0 (indexChildren cs 0)
        | otherwise -> case seekChild Lines h j total cs of
            (# i#, bb#, _, _, bl# #) -> go (ab + I# bb#) (j - I# bl#) (indexChildren cs (I# i#))
{-# NOINLINE lineByteNode #-}

positionOfMetrics :: Unit -> Metrics -> Node -> Position
positionOfMetrics u m root = Position (newlines m) (count u m - count u (metricsAtNode Lines (newlines m) root))
{-# INLINE positionOfMetrics #-}

positionAtGeneral :: Unit -> Unit -> Int -> Node -> Position
positionAtGeneral !from !to !k root = positionOfMetrics to (metricsAtNode from k root) root
{-# NOINLINE positionAtGeneral #-}

positionAtNode :: Unit -> Unit -> Int -> Node -> Position
positionAtNode !from !to !k root
  | k <= 0 = Position 0 0
  | beyondEnd from k (nodeMetrics root) = positionAtGeneral from to k root
  | otherwise = case root of
      Leaf pm arr ->
        let !b = leafOffset from k pm arr
            !lf = if packedLines pm == 0 then -1 else findNewlineBack arr b
         in Position (if lf < 0 then 0 else leafNewlinesBeforeLf pm arr lf b) (colSliceUnits to pm arr (lf + 1) b)
      Inner{} -> go 0 0 k root
  where
    go !ls !bs !j node = case node of
      Inner total h cs
        | h == 1 -> case seekChild from 1 j total cs of
            (# i#, bb#, bc#, bu#, bl# #) ->
              let !i = I# i#; !bb = I# bb#; !bl = I# bl#; !ls' = ls + bl; !bs' = bs + bb
                  !j' = j - count from (Metrics bb (I# bc#) (I# bu#) bl)
               in case indexChildren cs i of
                    Leaf pm arr ->
                      let !b = leafOffset from j' pm arr
                          !lf = if packedLines pm == 0 then -1 else findNewlineBack arr b
                       in if lf >= 0
                            then Position (ls' + leafNewlinesBeforeLf pm arr lf b) (colSliceUnits to pm arr (lf + 1) b)
                            else
                              if bs' == 0
                                then Position ls' (colSliceUnits to pm arr 0 b)
                                else
                                  if i > 0
                                    then case indexChildren cs (i - 1) of
                                      Leaf pm0 arr0 | packedLines pm0 > 0 ->
                                        let !s0 = packedBytes pm0; !lf0 = findNewlineBack arr0 s0
                                         in Position ls' (colSliceUnits to pm0 arr0 (lf0 + 1) s0 + colSliceUnits to pm arr 0 b)
                                      _ -> positionAtGeneral from to k root
                                    else positionAtGeneral from to k root
                    Inner{} -> unreachable "positionAtNode"
        | otherwise -> case seekChild from h j total cs of
            (# i#, bb#, bc#, bu#, bl# #) ->
              let !bb = I# bb#; !bl = I# bl#
               in go (ls + bl) (bs + bb) (j - count from (Metrics bb (I# bc#) (I# bu#) bl)) (indexChildren cs (I# i#))
      Leaf{} -> unreachable "positionAtNode"

linePositionGeneral :: Unit -> Int -> Int -> Node -> Span
linePositionGeneral !u !l0 !c root = case lineSpanNode l0 root of
  Span start end
    | c <= 0 -> Span start start
    | u == Lines || bytes there > bytes end -> Span start end
    | otherwise -> Span start there
    where there = metricsAtNode u (count u start + min c (count u (nodeMetrics root))) root
{-# NOINLINE linePositionGeneral #-}

linePositionNode :: Bool -> Unit -> Int -> Int -> Node -> Span
linePositionNode !wanted !u !l0 !c root
  | l > newlines (nodeMetrics root) = linePositionGeneral u l0 c root
  | otherwise = case root of
      Leaf pm arr -> case chunkLineOf (packedLines pm) l arr of
        ChunkLine from lf ->
          spanInSlice wanted u c mempty l pm arr from (if lf < packedBytes pm then contentEnd arr from lf else packedBytes pm)
      Inner{} -> go 0 0 0 0 l root
  where
    !l = max 0 l0
    !totalBytes = nodeBytes root
    go !ab !ac !au !al !j node = case node of
      Inner total h cs
        | h == 1 -> case seekChild Lines 1 j total cs of
            (# i#, bb#, bc#, bu#, bl# #) ->
              let !i = I# i#; !ab' = ab + I# bb#; !j' = j - I# bl#
                  !acc' = Metrics ab' (ac + I# bc#) (au + I# bu#) (al + I# bl#)
               in case indexChildren cs i of
                    Leaf pm arr -> case chunkLineOf (packedLines pm) j' arr of
                      ChunkLine from lf
                        | lf < size -> spanInSlice wanted u c acc' j' pm arr from (contentEnd arr from lf)
                        | c <= 0 -> let !s = acc' <> leafPrefixWithLines pm arr from j' in Span s s
                        | ab' + size == totalBytes -> spanInSlice wanted u c acc' j' pm arr from size
                        | i + 1 < sizeofChildren cs -> case indexChildren cs (i + 1) of
                            Leaf pm2 arr2 | packedLines pm2 > 0 ->
                              let !lf2 = findNewline arr2 0
                                  !end0 = if lf2 == 0 then contentEnd arr from size else size
                                  !end1 = if lf2 == 0 then 0 else contentEnd arr2 0 lf2
                                  !startM = acc' <> leafPrefixWithLines pm arr from j'
                                  !part0M = sliceOfLine pm arr from end0
                               in twoLeafSpan u c startM part0M pm arr from end0 (acc' <> unpackMetrics pm) pm2 arr2 end1
                            _ -> tryPartial
                        | otherwise -> tryPartial
                        where
                          !size = packedBytes pm
                          tryPartial
                            | u /= Lines =
                                let !safeTo = if size > from && byteAt arr (size - 1) == 0x0D then size - 1 else size
                                    !bSafe = columnOf u c pm arr from safeTo
                                 in if bSafe < safeTo
                                      then spanInSlice wanted u c acc' j' pm arr from safeTo
                                      else linePositionGeneral u l0 c root
                            | otherwise = linePositionGeneral u l0 c root
                    Inner{} -> unreachable "linePositionNode"
        | j <= 0 -> go ab ac au al 0 (indexChildren cs 0)
        | otherwise -> case seekChild Lines h j total cs of
            (# i#, bb#, bc#, bu#, bl# #) ->
              go (ab + I# bb#) (ac + I# bc#) (au + I# bu#) (al + I# bl#) (j - I# bl#) (indexChildren cs (I# i#))
      Leaf{} -> unreachable "linePositionNode"
{-# NOINLINE linePositionNode #-}

------------------------------------------------------------------------------
-- Read cursor

data CursorPath
  = CTop
  | CStep {-# UNPACK #-} !Children {-# UNPACK #-} !Int !CursorPath

data CursorLeaf = CursorLeaf
  { clRoot :: Node
  , clPath :: !CursorPath
  , clBefore :: {-# UNPACK #-} !Metrics
  , clMetrics :: {-# UNPACK #-} !PackedMetrics
  , clArr :: {-# UNPACK #-} !ByteArray
  , clStartsLine :: !Bool
  }

-- | Read cursor over a fixed rope snapshot.
--
-- Sequential position, line, and byte-slice lookups reuse the active leaf and
-- cached line in /O(1)/ amortized time; distant or backward jumps fall back
-- to /O(log n)/ tree lookups.
data Cursor
  = Cursor1 !CursorLeaf {-# UNPACK #-} !Int {-# UNPACK #-} !Word64
  | Cursor2 !CursorLeaf !CursorLeaf {-# UNPACK #-} !Int {-# UNPACK #-} !Word64 {-# UNPACK #-} !Metrics {-# UNPACK #-} !Metrics

type CursorSpan# = (# Int#, Int#, Int#, Int#, Int#, Int#, Int#, Cursor #)

cursorSpan# :: Metrics -> Metrics -> Cursor -> CursorSpan#
cursorSpan# (Metrics (I# b1) (I# c1) (I# u1) (I# l1)) (Metrics (I# b2) (I# c2) (I# u2) _) cur =
  (# b1, c1, u1, l1, b2, c2, u2, cur #)
{-# INLINE cursorSpan# #-}

-- | Pack five 12-bit leaf offsets/counts into one @Word64@:
-- @from | end<<12 | lf<<24 | fc<<36 | fu<<48@ (for 'Cursor2': @from | end0<<12 | end1<<24@).
packLineMeta :: Int -> Int -> Int -> Int -> Int -> Word64
packLineMeta from end lf fc fu =
  fromIntegral from
    .|. (fromIntegral end `unsafeShiftL` 12)
    .|. (fromIntegral lf `unsafeShiftL` 24)
    .|. (fromIntegral fc `unsafeShiftL` 36)
    .|. (fromIntegral fu `unsafeShiftL` 48)
{-# INLINE packLineMeta #-}

metaFrom, metaEnd, metaLf, metaFc, metaFu :: Word64 -> Int
metaFrom w = fromIntegral (w .&. 0xFFF)
metaEnd w = fromIntegral ((w `unsafeShiftR` 12) .&. 0xFFF)
metaLf w = fromIntegral ((w `unsafeShiftR` 24) .&. 0xFFF)
metaFc w = fromIntegral ((w `unsafeShiftR` 36) .&. 0xFFF)
metaFu w = fromIntegral ((w `unsafeShiftR` 48) .&. 0xFFF)
{-# INLINE metaFrom #-}
{-# INLINE metaEnd #-}
{-# INLINE metaLf #-}
{-# INLINE metaFc #-}
{-# INLINE metaFu #-}

cursorAtLeaf :: CursorLeaf -> Cursor
cursorAtLeaf leaf = Cursor1 leaf (-1) 0
{-# INLINE cursorAtLeaf #-}

cursorRoot :: Cursor -> Node
cursorRoot (Cursor1 leaf _ _) = clRoot leaf
cursorRoot (Cursor2 _ leaf1 _ _ _ _) = clRoot leaf1
{-# INLINE cursorRoot #-}

leafHasLine :: Int -> CursorLeaf -> Bool
leafHasLine !l leaf = (j > 0 && j <= packedLines (clMetrics leaf)) || (j == 0 && clStartsLine leaf)
  where !j = l - newlines (clBefore leaf)
{-# INLINE leafHasLine #-}

stepNextLeaf :: CursorLeaf -> Maybe CursorLeaf
stepNextLeaf leaf = goUp (clPath leaf)
  where
    !root = clRoot leaf; !pm = clMetrics leaf; !arr = clArr leaf; !size = packedBytes pm
    !nextBefore = clBefore leaf <> unpackMetrics pm
    !nextStarts = size > 0 && byteAt arr (size - 1) == 0x0A
    goUp CTop = Nothing
    goUp (CStep cs i up)
      | i + 1 < sizeofChildren cs = Just (goDown (CStep cs (i + 1) up) (indexChildren cs (i + 1)))
      | otherwise = goUp up
    goDown path node = case node of
      Leaf npm narr -> CursorLeaf root path nextBefore npm narr nextStarts
      Inner _ _ cs -> goDown (CStep cs 0 path) (indexChildren cs 0)

cacheTwoLeafLine :: Int -> Int -> Int -> CursorLeaf -> Cursor
cacheTwoLeafLine !l !j0 !from leaf0 = case stepNextLeaf leaf0 of
  Just leaf1 | lf1 < size1 || bytes (clBefore leaf1) + size1 == nodeBytes (clRoot leaf1) ->
    let !pm0 = clMetrics leaf0; !arr0 = clArr leaf0; !size0 = packedBytes pm0
        !end0 = if lf1 == 0 && lf1 < size1 then contentEnd arr0 from size0 else size0
        !end1 = if lf1 < size1 then contentEnd arr1 0 lf1 else size1
        !startM = clBefore leaf0 <> leafPrefixWithLines pm0 arr0 from j0
     in Cursor2 leaf0 leaf1 l (packLineMeta from end0 end1 0 0) startM (sliceOfLine pm0 arr0 from end0)
    where !arr1 = clArr leaf1; !size1 = packedBytes (clMetrics leaf1); !lf1 = findNewline arr1 0
  _ -> cursorAtLeaf leaf0
{-# NOINLINE cacheTwoLeafLine #-}

cacheLeaf :: Int -> CursorLeaf -> Cursor
cacheLeaf !l leaf
  | j < 0 || j > nLeaf || (j == 0 && not (clStartsLine leaf)) = cursorAtLeaf leaf
  | j == nLeaf && size > 0 && byteAt arr (size - 1) == 0x0A && not isLastLeaf =
      maybe (cursorAtLeaf leaf) (cacheLeaf l) (stepNextLeaf leaf)
  | otherwise = case chunkLineOf nLeaf j arr of
      ChunkLine from lf
        | lf < size || isLastLeaf ->
            let !end = if lf < size then contentEnd arr from lf else size
                !meta
                  | isAsciiPacked pm = packLineMeta from end lf 0 0
                  | otherwise = let !m = leafPrefixWithLines pm arr from j in packLineMeta from end lf (chars m) (utf16Units m)
             in Cursor1 leaf l meta
        | otherwise -> cacheTwoLeafLine l j from leaf
  where
    !before = clBefore leaf; !pm = clMetrics leaf; !arr = clArr leaf
    !size = packedBytes pm; !nLeaf = packedLines pm; !j = l - newlines before
    !isLastLeaf = bytes before + size == nodeBytes (clRoot leaf)
{-# INLINE cacheLeaf #-}

seekLeafFromRoot :: Int -> Node -> Cursor
seekLeafFromRoot !l root = go CTop mempty l root
  where
    go path !before !j node = case node of
      Leaf pm arr -> cacheLeaf l (CursorLeaf root path before pm arr (bytes before == 0))
      Inner total h cs
        | j <= 0 -> go (CStep cs 0 path) before 0 (indexChildren cs 0)
        | otherwise -> case seekChild Lines h j total cs of
            (# i#, bb#, bc#, bu#, bl# #) ->
              go (CStep cs (I# i#) path) (before <> Metrics (I# bb#) (I# bc#) (I# bu#) (I# bl#)) (j - I# bl#) (indexChildren cs (I# i#))
{-# NOINLINE seekLeafFromRoot #-}

advanceLines :: Int -> CursorLeaf -> Int -> Word64 -> Cursor
advanceLines !l leaf !prev0 !meta0 = go prev0 (metaFrom meta0) (metaLf meta0) (metaFc meta0) (metaFu meta0)
  where
    !pm = clMetrics leaf; !arr = clArr leaf; !size = packedBytes pm; !ascii = isAsciiPacked pm
    !isLastLeaf = bytes (clBefore leaf) + size == nodeBytes (clRoot leaf)
    go !curL !prevFrom !prevLf !fc !fu
      | prevLf >= size = cursorSeekLineSlow l leaf
      | nextFrom == size && not isLastLeaf = case stepNextLeaf leaf of
          Just leaf1 | curL + 1 == l -> cacheLeaf l leaf1
                     | otherwise -> cursorSeekLineSlow l leaf1
          Nothing -> cursorAtLeaf leaf
      | otherwise =
          let !nextLf = if nextFrom >= size then size else findNewline arr nextFrom
              !(# fc', fu' #)
                | ascii = (# 0#, 0# #)
                | otherwise = case lineSliceCounts arr prevFrom (prevLf - prevFrom) of
                    (# dc#, du# #) -> let !(I# c#) = fc + I# dc# + 1; !(I# u#) = fu + I# du# + 1 in (# c#, u# #)
           in if curL + 1 == l
                then
                  if nextLf < size || isLastLeaf
                    then Cursor1 leaf l (packLineMeta nextFrom (if nextLf < size then contentEnd arr nextFrom nextLf else size) nextLf (I# fc') (I# fu'))
                    else cacheTwoLeafLine l (l - newlines (clBefore leaf)) nextFrom leaf
                else go (curL + 1) nextFrom nextLf (I# fc') (I# fu')
      where
        !nextFrom = prevLf + 1
{-# NOINLINE advanceLines #-}

cursorSeekLineSlow :: Int -> CursorLeaf -> Cursor
cursorSeekLineSlow !l leaf
  | leafHasLine l leaf = cacheLeaf l leaf
  | l > newlines (clBefore leaf) + packedLines (clMetrics leaf) = stepForward (2 :: Int) leaf
  | otherwise = seekLeafFromRoot l (clRoot leaf)
  where
    stepForward !tries lf
      | tries <= 0 = seekLeafFromRoot l (clRoot lf)
      | otherwise = case stepNextLeaf lf of
          Just lf1 | leafHasLine l lf1 -> cacheLeaf l lf1
                   | l > newlines (clBefore lf1) + packedLines (clMetrics lf1) -> stepForward (tries - 1) lf1
          _ -> seekLeafFromRoot l (clRoot lf)
{-# NOINLINE cursorSeekLineSlow #-}

cursorSeekLine :: Int -> Cursor -> Cursor
cursorSeekLine !l cur = case cur of
  Cursor1 leaf prev meta
    | l == prev -> cur
    | prev >= 0 && l > prev && l <= newlines (clBefore leaf) + packedLines (clMetrics leaf) && metaLf meta < packedBytes (clMetrics leaf) ->
        advanceLines l leaf prev meta
    | otherwise -> cursorSeekLineSlow l leaf
  Cursor2 leaf0 leaf1 prev _ _ _
    | l == prev -> cur
    | l > prev -> cursorSeekLineSlow l leaf1
    | otherwise -> cursorSeekLineSlow l leaf0
{-# INLINE cursorSeekLine #-}

onCachedLine1 :: Unit -> Int -> Cursor -> CursorLeaf -> Int -> Word64 -> CursorSpan#
onCachedLine1 !u !c cur leaf !l !meta =
  let !pm = clMetrics leaf; !before = clBefore leaf; !from = metaFrom meta; !j = l - newlines before
      !startM = if isAsciiPacked pm then before <> Metrics from from from j else before <> Metrics from (metaFc meta) (metaFu meta) j
   in case columnSpan u c pm (clArr leaf) from (metaEnd meta) of
        (# b#, dc#, du# #) ->
          let !d = I# b# - from
           in cursorSpan# startM (if d <= 0 then startM else startM <> Metrics d (I# dc#) (I# du#) 0) cur
{-# INLINE onCachedLine1 #-}

onCachedLine2 :: Unit -> Int -> Cursor -> CursorLeaf -> CursorLeaf -> Word64 -> Metrics -> Metrics -> CursorSpan#
onCachedLine2 !u !c cur leaf0 leaf1 !meta !startM !part0M =
  case twoLeafSpan u c startM part0M (clMetrics leaf0) (clArr leaf0) (metaFrom meta) (metaEnd meta) (clBefore leaf1) (clMetrics leaf1) (clArr leaf1) (metaLf meta) of
    Span s a -> cursorSpan# s a cur
{-# INLINE onCachedLine2 #-}

cursorLinePosition :: Unit -> Int -> Int -> Cursor -> CursorSpan#
cursorLinePosition !u !l0 !c cur = case cur of
  Cursor1 leaf prev meta | l0 >= 0 && l0 == prev -> onCachedLine1 u c cur leaf prev meta
  Cursor2 leaf0 leaf1 prev meta startM part0M | l0 >= 0 && l0 == prev -> onCachedLine2 u c cur leaf0 leaf1 meta startM part0M
  _ ->
    let !root = cursorRoot cur; !l = max 0 l0
     in if l > newlines (nodeMetrics root)
          then case linePositionGeneral u l0 c root of Span s a -> cursorSpan# s a cur
          else case cursorSeekLine l cur of
            cur'@(Cursor1 leaf prev meta) | prev == l -> onCachedLine1 u c cur' leaf prev meta
            cur'@(Cursor2 leaf0 leaf1 prev meta startM part0M) | prev == l -> onCachedLine2 u c cur' leaf0 leaf1 meta startM part0M
            cur' -> case linePositionGeneral u l0 c root of Span s a -> cursorSpan# s a cur'
{-# NOINLINE cursorLinePosition #-}

data CursorText = CursorText {-# UNPACK #-} !Text !Cursor

line2Text :: CursorLeaf -> CursorLeaf -> Word64 -> Text
line2Text leaf0 leaf1 !meta
  | end1 <= 0 = viewSlice (clArr leaf0) from (end0 - from)
  | end0 <= from = viewSlice (clArr leaf1) 0 end1
  | otherwise = chunkText (concatSlices (clArr leaf0) from (end0 - from) (clArr leaf1) 0 end1)
  where !from = metaFrom meta; !end0 = metaEnd meta; !end1 = metaLf meta
{-# INLINE line2Text #-}

cursorGetLine' :: Int -> Cursor -> CursorText
cursorGetLine' !l cur = case cur of
  Cursor1 leaf prev meta | l >= 0 && l == prev -> CursorText (viewSlice (clArr leaf) (metaFrom meta) (metaEnd meta - metaFrom meta)) cur
  Cursor2 leaf0 leaf1 prev meta _ _ | l >= 0 && l == prev -> CursorText (line2Text leaf0 leaf1 meta) cur
  _ ->
    let !root = cursorRoot cur
     in if l < 0 || l > newlines (nodeMetrics root)
          then CursorText T.empty cur
          else case cursorSeekLine l cur of
            cur'@(Cursor1 leaf prev meta) | prev == l -> CursorText (viewSlice (clArr leaf) (metaFrom meta) (metaEnd meta - metaFrom meta)) cur'
            cur'@(Cursor2 leaf0 leaf1 prev meta _ _) | prev == l -> CursorText (line2Text leaf0 leaf1 meta) cur'
            cur' -> CursorText (lineTextNode l root) cur'
{-# NOINLINE cursorGetLine' #-}

cursorNode :: Node -> Cursor
cursorNode = seekLeafFromRoot 0

cursorSliceTextNode :: Unit -> Int -> Int -> Cursor -> Text
cursorSliceTextNode Bytes !i !j cur
  | j <= i || j <= 0 = T.empty
  | otherwise = case cur of
      Cursor1 leaf _ _ -> if i' >= bL && j <= bL + packedBytes pmL then leafSlice leaf bL pmL else fallback (clRoot leaf)
        where !bL = bytes (clBefore leaf); !pmL = clMetrics leaf
      Cursor2 leaf0 leaf1 _ _ _ _
        | i' >= b1 && j <= b1 + s1 -> leafSlice leaf1 b1 pm1
        | i' >= b0 && j <= b0 + s0 -> leafSlice leaf0 b0 pm0
        | i' >= b0 && j <= b1 + s1 ->
            let !arr0 = clArr leaf0; !arr1 = clArr leaf1
                !bi0 = if isAsciiPacked pm0 then i' - b0 else roundDown arr0 (i' - b0)
                !bj1 = if isAsciiPacked pm1 then j - b1 else roundDown arr1 (j - b1)
             in if bj1 <= 0 then viewSlice arr0 bi0 (s0 - bi0) else chunkText (concatSlices arr0 bi0 (s0 - bi0) arr1 0 bj1)
        | otherwise -> fallback (clRoot leaf1)
        where
          !b0 = bytes (clBefore leaf0); !pm0 = clMetrics leaf0; !s0 = packedBytes pm0
          !b1 = bytes (clBefore leaf1); !pm1 = clMetrics leaf1; !s1 = packedBytes pm1
  where
    !i' = max 0 i
    leafSlice lf lb pm =
      let !arr = clArr lf; !bi = i' - lb; !bj = j - lb
       in if isAsciiPacked pm
            then viewSlice arr bi (bj - bi)
            else let !ri = roundDown arr bi in viewSlice arr ri (roundDown arr bj - ri)
    fallback root
      | j >= nodeBytes root = sliceToText (byteOffsetAtNode Bytes i' root) (nodeBytes root) root
      | otherwise = sliceTextBytes i' j root
cursorSliceTextNode u i j cur
  | j <= i || j <= 0 = T.empty
  | beyondEnd u j (nodeMetrics root) = sliceToText (byteOffsetAtNode u i root) (nodeBytes root) root
  | otherwise = sliceTextNode u (max 0 i) j root
  where root = cursorRoot cur
{-# INLINE cursorSliceTextNode #-}
