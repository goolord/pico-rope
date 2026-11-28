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
    metricsAtNode
  , indexByteNode
  , sliceToText
  , sliceTextBytes
  , sliceTextNode
  , chunkAtNode
  , foldrNode
  , foldlNode'
  , compareNodes
  , linesNode
  , hPutUtf8Node
  , metricsWhereNode

    -- * Line and position lookups
  , Span (..)
  , lineSpanNode
  , columnOf
  , joinLine3
  , lineTextNode
  , positionAtNode
  , positionOfMetrics
  , linePositionNode

    -- * Read cursor
  , Cursor
  , CursorSpan#
  , cursorNode
  , cursorGetLine'
  , CursorText (..)
  , cursorLinePosition
  , cursorSliceTextNode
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
            !(Metrics lb lc lu ll) =
              if u == Lines
                then leafPrefixWithLines pm arr b j
                else leafPrefixMetrics pm arr b
         in Metrics (ab + lb) (ac + lc) (au + lu) (al + ll)
      Inner m h cs -> case seekChild u h j m cs of
        (# i#, bb#, bc#, bu#, bl# #) ->
          let !bb = I# bb#
              !bc = I# bc#
              !bu = I# bu#
              !bl = I# bl#
              !bu' = case u of
                Bytes -> bb
                Chars -> bc
                Utf16 -> bu
                Lines -> bl
           in go (ab + bb) (ac + bc) (au + bu) (al + bl) (j - bu') (indexChildren cs (I# i#))

indexByteNode :: Int -> Node -> Word8
indexByteNode !i node = case node of
  Leaf _ arr -> byteAt arr i
  Inner total _ cs -> case seekByte i (bytes total) cs of
    (# c#, bef# #) -> indexByteNode (i - I# bef#) (indexChildren cs (I# c#))

sliceToText :: Int -> Int -> Node -> Text
sliceToText !i !j node
  | i >= j = T.empty
  | otherwise = case node of
      Leaf _ arr -> viewSlice arr i (j - i)
      Inner total _ cs -> case seekByte i (bytes total) cs of
        (# c#, bef# #) ->
          let !child = indexChildren cs (I# c#)
              !bef = I# bef#
           in if j - bef <= nodeBytes child
                then sliceToText (i - bef) (j - bef) child
                else copySlice i j node

copySlice :: Int -> Int -> Node -> Text
copySlice !i !j node =
  let !(ByteArray ba) = runByteArray $ do
        out <- newByteArray (j - i)
        copyRange out 0 i j node
        pure out
   in TI.Text (A.ByteArray ba) 0 (j - i)
{-# NOINLINE copySlice #-}

copyRange :: MutableByteArray s -> Int -> Int -> Int -> Node -> ST s ()
copyRange !out !d !i !j node = case node of
  Leaf _ arr -> copyByteArray out d arr i (j - i)
  Inner total _ cs -> case seekByte i (bytes total) cs of
    (# c0#, start0# #) ->
      let !n = sizeofChildren cs
          go !c !start = when (c < n && start < j) $ do
            let !child = indexChildren cs c
                !end = start + nodeBytes child
            if i <= start && end <= j
              then () <$ copyNode out (d + start - i) child
              else do
                let !lo = max i start
                    !hi = min j end
                when (lo < hi) $ copyRange out (d + lo - i) (lo - start) (hi - start) child
            go (c + 1) end
       in go (I# c0#) (I# start0#)

copyNode :: MutableByteArray s -> Int -> Node -> ST s Int
copyNode !out !d node = case node of
  Leaf pm arr -> do
    let !size = packedBytes pm
    copyByteArray out d arr 0 size
    pure (d + size)
  Inner _ _ cs -> go 0 d
    where
      !n = sizeofChildren cs
      go !c !d'
        | c >= n = pure d'
        | otherwise = copyNode out d' (indexChildren cs c) >>= go (c + 1)

sliceTextBytes :: Int -> Int -> Node -> Text
sliceTextBytes !i !j node = case node of
  Leaf pm arr
    | isAsciiPacked pm -> viewSlice arr i (j - i)
    | otherwise ->
        let !bi = roundDown arr i
            !bj = roundDown arr j
         in viewSlice arr bi (bj - bi)
  Inner total _ cs -> case seekByte i (bytes total) cs of
    (# c#, bef# #) ->
      let !child = indexChildren cs (I# c#)
          !bef = I# bef#
       in if j - bef <= nodeBytes child
            then sliceTextBytes (i - bef) (j - bef) child
            else
              if isAscii total
                then sliceToText i j node
                else sliceToText (byteOffsetAtNode Bytes i node) (byteOffsetAtNode Bytes j node) node
{-# NOINLINE sliceTextBytes #-}

sliceTextNode :: Unit -> Int -> Int -> Node -> Text
sliceTextNode Bytes i j root = sliceTextBytes i j root
sliceTextNode u i j root = case sliceDescend u i j root of
  Sliced (Leaf pm arr) i' j' ->
    let !bi = leafOffset u i' pm arr
        !bj = leafOffset u j' pm arr
     in viewSlice arr bi (bj - bi)
  Sliced node i' j'
    | u /= Lines && isAscii (nodeMetrics node) -> sliceToText i' j' node
    | otherwise -> sliceToText (byteOffsetAtNode u i' node) (byteOffsetAtNode u j' node) node

chunkAtNode :: Unit -> Int -> Node -> Text
chunkAtNode u k root
  | b >= nodeBytes root = T.empty
  | otherwise = go b root
  where
    !b = byteOffsetAtNode u k root
    go !i node = case node of
      Leaf pm arr -> viewSlice arr i (packedBytes pm - i)
      Inner total _ cs -> case seekByte i (bytes total) cs of
        (# c#, bef# #) -> go (i - I# bef#) (indexChildren cs (I# c#))

foldrNode :: (ByteArray -> b -> b) -> b -> Node -> b
foldrNode f = go
  where
    go z (Leaf pm arr)
      | packedBytes pm == 0 = z
      | otherwise = f arr z
    go z (Inner _ _ cs) = children 0
      where
        !n = sizeofChildren cs
        children !i
          | i >= n = z
          | otherwise = go (children (i + 1)) (indexChildren cs i)
{-# INLINE foldrNode #-}

foldlNode' :: (b -> ByteArray -> b) -> b -> Node -> b
foldlNode' f = go
  where
    go !acc (Leaf pm arr)
      | packedBytes pm == 0 = acc
      | otherwise = f acc arr
    go !acc (Inner _ _ cs) = children acc 0
      where
        !n = sizeofChildren cs
        children !acc' !i
          | i >= n = acc'
          | otherwise = children (go acc' (indexChildren cs i)) (i + 1)
{-# INLINE foldlNode' #-}

compareNodes :: Node -> Node -> Ordering
compareNodes a b = go (foldrNode (:) [] a) 0 (foldrNode (:) [] b) 0
  where
    go [] _ [] _ = EQ
    go [] _ _ _ = LT
    go _ _ [] _ = GT
    go xs@(x : xs') !i ys@(y : ys') !j =
      let !rx = sizeofByteArray x - i
          !ry = sizeofByteArray y - j
          !n = min rx ry
       in case compareByteArrays x i y j n of
            EQ
              | rx == ry -> go xs' 0 ys' 0
              | rx < ry -> go xs' 0 ys (j + n)
              | otherwise -> go xs (i + n) ys' 0
            o -> o

linesNode :: Node -> [Text]
linesNode root = go [] (foldrNode (:) [] root)
  where
    go carry [] = [T.concat (reverse carry) | not (L.null carry)]
    go carry (arr : arrs) = from carry arr 0 arrs
    from carry arr !i arrs
      | i >= size = go carry arrs
      | lf >= size = go (viewSlice arr i (size - i) : carry) arrs
      | L.null carry = viewSlice arr i (contentEnd arr i lf - i) : from [] arr (lf + 1) arrs
      | otherwise = stripCR (T.concat (reverse (viewSlice arr i (lf - i) : carry))) : from [] arr (lf + 1) arrs
      where
        !size = sizeofByteArray arr
        !lf = findNewline arr i
    stripCR t
      | not (T.null t) && T.last t == '\r' = T.init t
      | otherwise = t

hPutUtf8Node :: Handle -> Node -> IO ()
hPutUtf8Node h root = allocaBytes outputBuffer $ \ptr -> do
  I# used <- pourNode h ptr 0 root
  flushBuffer h ptr used

pourNode :: Handle -> Ptr Word8 -> Int -> Node -> IO Int
pourNode h !ptr used@(I# used#) node = case node of
  Leaf pm arr
    | used + size <= outputBuffer -> used + size <$ copyByteArrayToPtr (ptr `plusPtr` used) arr 0 size
    | otherwise -> do
        flushBuffer h ptr used#
        size <$ copyByteArrayToPtr ptr arr 0 size
    where
      !size = packedBytes pm
  Inner _ _ cs -> go 0 used
    where
      !n = sizeofChildren cs
      go !c !used'
        | c >= n = pure used'
        | otherwise = pourNode h ptr used' (indexChildren cs c) >>= go (c + 1)

flushBuffer :: Handle -> Ptr Word8 -> Int# -> IO ()
flushBuffer h ptr used# = when (used > 0) $ hPutBuf h ptr used
  where
    !used = I# used#
{-# NOINLINE flushBuffer #-}

metricsWhereNode :: (Metrics -> Bool) -> Node -> Metrics
metricsWhereNode p root
  | p mempty = mempty
  | not (p (nodeMetrics root)) = nodeMetrics root
  | otherwise = go mempty root
  where
    go !m node = case node of
      Leaf pm arr ->
        let at b = p (m <> leafPrefixMetrics pm arr b)
            search !lo !hi
              | mid <= lo || mid >= hi = lo
              | at mid = search lo mid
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
              where
                !ch = indexChildren cs i
                !m'' = m' <> nodeMetrics ch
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

colSliceUnits :: Unit -> PackedMetrics -> ByteArray -> Int -> Int -> Int
colSliceUnits !to !pm !arr !start !end
  | to == Lines = 0
  | to == Bytes || isAsciiPacked pm = end - start
  | otherwise = count to (sliceMetrics arr start (end - start))
{-# INLINE colSliceUnits #-}

spanAtByte :: Bool -> Metrics -> Int -> PackedMetrics -> ByteArray -> Int -> Int -> Span
spanAtByte !wanted !acc !j !pm !arr !from !b
  | isAsciiPacked pm =
      let !at = acc <> Metrics b b b j
       in Span (if wanted then acc <> Metrics from from from j else at) at
  | otherwise =
      let !at = acc <> leafPrefixWithLines pm arr b j
       in Span (if wanted then at `subMetrics` sliceOfLine pm arr from b else at) at
{-# INLINE spanAtByte #-}

spanInLeaf :: Bool -> Unit -> Int -> Metrics -> Int -> PackedMetrics -> ByteArray -> Int -> Int -> Span
spanInLeaf !wanted !u !c !acc !j !pm !arr !from !lf =
  spanAtByte wanted acc j pm arr from (columnOf u c pm arr from (contentEnd arr from lf))
{-# INLINE spanInLeaf #-}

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
    !la = endA - fromA
    !lr = endR - fromR
    !lb = endB - fromB
{-# NOINLINE joinLine3 #-}

lineTextNode :: Int -> Node -> Text
lineTextNode !l root
  | l > newlines (nodeMetrics root) = T.empty
  | otherwise = go l root
  where
    go !j node = case node of
      Leaf pm arr -> case chunkLineOf (packedLines pm) j arr of
        ChunkLine from lf
          | lf < packedBytes pm -> viewSlice arr from (contentEnd arr from lf - from)
          | otherwise -> viewSlice arr from (packedBytes pm - from)
      Inner total h cs
        | h == 1 -> case seekUnit Lines j (newlines total) cs of
            (# i#, bef# #) ->
              let !i = I# i#
                  !j' = j - I# bef#
               in case indexChildren cs i of
                    Leaf pm arr -> case chunkLineOf (packedLines pm) j' arr of
                      ChunkLine from lf
                        | lf < size -> viewSlice arr from (contentEnd arr from lf - from)
                        | i + 1 < sizeofChildren cs -> case indexChildren cs (i + 1) of
                            Leaf pm2 arr2
                              | packedLines pm2 > 0 ->
                                  let !lf2 = findNewline arr2 0
                                   in joinLine3 arr from size arr 0 0 arr2 0 lf2
                              | otherwise -> across
                            Inner{} -> unreachable "lineTextNode"
                        | otherwise -> across
                        where
                          !size = packedBytes pm
                    Inner{} -> unreachable "lineTextNode"
        | j <= 0 -> go 0 (indexChildren cs 0)
        | otherwise -> case seekUnit Lines j (newlines total) cs of
            (# i#, bef# #) -> go (j - I# bef#) (indexChildren cs (I# i#))
    across = case lineSpanNode l root of
      Span start end -> sliceToText (bytes start) (bytes end) root

positionOfMetrics :: Unit -> Metrics -> Node -> Position
positionOfMetrics u m root =
  Position (newlines m) (count u m - count u (metricsAtNode Lines (newlines m) root))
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
         in Position (leafNewlinesBefore pm arr b) (colSliceUnits to pm arr (lf + 1) b)
      Inner{} -> go 0 0 k root
  where
    go !ls !bs !j node = case node of
      Inner total h cs
        | h == 1 -> case seekChild from 1 j total cs of
            (# i#, bb#, bc#, bu#, bl# #) ->
              let !i = I# i#
                  !bb = I# bb#
                  !bl = I# bl#
                  !ls' = ls + bl
                  !bs' = bs + bb
                  !bu = case from of
                    Bytes -> bb
                    Chars -> I# bc#
                    Utf16 -> I# bu#
                    Lines -> bl
                  !j' = j - bu
               in case indexChildren cs i of
                    Leaf pm arr ->
                      let !b = leafOffset from j' pm arr
                          !lf = if packedLines pm == 0 then -1 else findNewlineBack arr b
                       in if lf >= 0 || bs' == 0
                            then Position (ls' + leafNewlinesBefore pm arr b) (colSliceUnits to pm arr (lf + 1) b)
                            else
                              if i > 0
                                then case indexChildren cs (i - 1) of
                                  Leaf pm0 arr0
                                    | packedLines pm0 > 0 ->
                                        let !s0 = packedBytes pm0
                                            !lf0 = findNewlineBack arr0 s0
                                         in Position ls' (colSliceUnits to pm0 arr0 (lf0 + 1) s0 + colSliceUnits to pm arr 0 b)
                                    | otherwise -> positionAtGeneral from to k root
                                  Inner{} -> unreachable "positionAtNode"
                                else positionAtGeneral from to k root
                    Inner{} -> unreachable "positionAtNode"
        | otherwise -> case seekChild from h j total cs of
            (# i#, bb#, bc#, bu#, bl# #) ->
              let !bb = I# bb#
                  !bl = I# bl#
                  !bu = case from of
                    Bytes -> bb
                    Chars -> I# bc#
                    Utf16 -> I# bu#
                    Lines -> bl
               in go (ls + bl) (bs + bb) (j - bu) (indexChildren cs (I# i#))
      Leaf{} -> unreachable "positionAtNode"

linePositionGeneral :: Unit -> Int -> Int -> Node -> Span
linePositionGeneral !u !l0 !c root = case lineSpanNode l0 root of
  Span start end
    | c <= 0 -> Span start start
    | u == Lines || bytes there > bytes end -> Span start end
    | otherwise -> Span start there
    where
      there = metricsAtNode u (count u start + min c (count u (nodeMetrics root))) root
{-# NOINLINE linePositionGeneral #-}

linePositionNode :: Bool -> Unit -> Int -> Int -> Node -> Span
linePositionNode !wanted !u !l0 !c root
  | l > newlines (nodeMetrics root) = linePositionGeneral u l0 c root
  | otherwise = case root of
      Leaf pm arr -> case chunkLineOf (packedLines pm) l arr of
        ChunkLine from lf
          | lf < packedBytes pm -> spanInLeaf wanted u c mempty l pm arr from lf
          | otherwise -> spanAtByte wanted mempty l pm arr from (columnOf u c pm arr from (packedBytes pm))
      Inner{} -> go 0 0 0 0 l root
  where
    !l = max 0 l0
    !totalBytes = nodeBytes root
    go !ab !ac !au !al !j node = case node of
      Inner total h cs
        | h == 1 -> case seekChild Lines 1 j total cs of
            (# i#, bb#, bc#, bu#, bl# #) ->
              let !i = I# i#
                  !ab' = ab + I# bb#
                  !ac' = ac + I# bc#
                  !au' = au + I# bu#
                  !al' = al + I# bl#
                  !j' = j - I# bl#
                  !acc' = Metrics ab' ac' au' al'
               in case indexChildren cs i of
                    Leaf pm arr -> case chunkLineOf (packedLines pm) j' arr of
                      ChunkLine from lf
                        | lf < size -> spanInLeaf wanted u c acc' j' pm arr from lf
                        | c <= 0 ->
                            let !s = acc' <> leafPrefixWithLines pm arr from j'
                             in Span s s
                        | ab' + size == totalBytes ->
                            spanAtByte wanted acc' j' pm arr from (columnOf u c pm arr from size)
                        | i + 1 < sizeofChildren cs -> case indexChildren cs (i + 1) of
                            Leaf pm2 arr2
                              | packedLines pm2 > 0 ->
                                  let !lf2 = findNewline arr2 0
                                      !end0 = if lf2 == 0 then contentEnd arr from size else size
                                      !end1 = if lf2 == 0 then 0 else contentEnd arr2 0 lf2
                                      !startM = acc' <> leafPrefixWithLines pm arr from j'
                                      !part0M = sliceOfLine pm arr from end0
                                      !u0 = count u part0M
                                   in if u == Lines
                                        then Span startM (startM <> part0M <> sliceOfLine pm2 arr2 0 end1)
                                        else
                                          if c <= u0
                                            then
                                              let !b0 = columnOf u c pm arr from end0
                                                  !atM = if b0 <= from then startM else startM <> sliceOfLine pm arr from b0
                                               in Span startM atM
                                            else
                                              let !b1 = columnOf u (c - u0) pm2 arr2 0 end1
                                                  !acc1 = acc' <> unpackMetrics pm
                                                  !atM = if end1 <= 0 then startM <> part0M else acc1 <> sliceOfLine pm2 arr2 0 b1
                                               in Span startM atM
                              | otherwise -> tryPartial
                            Inner{} -> unreachable "linePositionNode"
                        | otherwise -> tryPartial
                        where
                          !size = packedBytes pm
                          tryPartial
                            | u /= Lines =
                                let !safeTo = if size > from && byteAt arr (size - 1) == 0x0D then size - 1 else size
                                    !bSafe = columnOf u c pm arr from safeTo
                                 in if bSafe < safeTo
                                      then spanAtByte wanted acc' j' pm arr from bSafe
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
  = Cursor1
      !CursorLeaf
      {-# UNPACK #-} !Int
      {-# UNPACK #-} !Word64
      {-# UNPACK #-} !Word64
  | Cursor2
      !CursorLeaf
      !CursorLeaf
      {-# UNPACK #-} !Int
      {-# UNPACK #-} !Int
      {-# UNPACK #-} !Int
      {-# UNPACK #-} !Int
      {-# UNPACK #-} !Metrics
      {-# UNPACK #-} !Metrics

type CursorSpan# = (# Int#, Int#, Int#, Int#, Int#, Int#, Int#, Cursor #)

cursorSpan# :: Metrics -> Metrics -> Cursor -> CursorSpan#
cursorSpan# (Metrics (I# b1) (I# c1) (I# u1) (I# l1)) (Metrics (I# b2) (I# c2) (I# u2) _) cur =
  (# b1, c1, u1, l1, b2, c2, u2, cur #)
{-# INLINE cursorSpan# #-}

packLineSpan :: Int -> Int -> Int -> Word64
packLineSpan from end lf =
  fromIntegral from
    .|. (fromIntegral end `unsafeShiftL` 16)
    .|. (fromIntegral lf `unsafeShiftL` 32)
{-# INLINE packLineSpan #-}

spanFrom, spanEnd, spanLf :: Word64 -> Int
spanFrom w = fromIntegral (w .&. 0xFFFF)
spanEnd w = fromIntegral ((w `unsafeShiftR` 16) .&. 0xFFFF)
spanLf w = fromIntegral ((w `unsafeShiftR` 32) .&. 0xFFFF)
{-# INLINE spanFrom #-}
{-# INLINE spanEnd #-}
{-# INLINE spanLf #-}

packLinePrefix :: Int -> Int -> Word64
packLinePrefix fc fu = fromIntegral fc .|. (fromIntegral fu `unsafeShiftL` 16)
{-# INLINE packLinePrefix #-}

cursorAtLeaf :: CursorLeaf -> Cursor
cursorAtLeaf leaf = Cursor1 leaf (-1) 0 0
{-# INLINE cursorAtLeaf #-}

cursorActiveLeaf :: Cursor -> CursorLeaf
cursorActiveLeaf (Cursor1 leaf _ _ _) = leaf
cursorActiveLeaf (Cursor2 _ leaf1 _ _ _ _ _ _) = leaf1
{-# INLINE cursorActiveLeaf #-}

lineStartMetrics :: CursorLeaf -> Int -> Word64 -> Word64 -> Metrics
lineStartMetrics leaf !l !lspan !lpref =
  let !before = clBefore leaf
      !pm = clMetrics leaf
      !from = spanFrom lspan
      !j = l - newlines before
   in if isAsciiPacked pm
        then before <> Metrics from from from j
        else
          let !fc = fromIntegral (lpref .&. 0xFFFF)
              !fu = fromIntegral ((lpref `unsafeShiftR` 16) .&. 0xFFFF)
           in before <> Metrics from fc fu j
{-# INLINE lineStartMetrics #-}

stepNextLeaf :: CursorLeaf -> Maybe CursorLeaf
stepNextLeaf leaf = goUp (clPath leaf)
  where
    !root = clRoot leaf
    !pm = clMetrics leaf
    !arr = clArr leaf
    !size = packedBytes pm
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
  Nothing -> cursorAtLeaf leaf0
  Just leaf1 ->
    let !pm1 = clMetrics leaf1
        !arr1 = clArr leaf1
        !size1 = packedBytes pm1
        !lf1 = findNewline arr1 0
        !isLast1 = bytes (clBefore leaf1) + size1 == nodeBytes (clRoot leaf1)
     in if lf1 < size1 || isLast1
          then
            let !pm0 = clMetrics leaf0
                !arr0 = clArr leaf0
                !size0 = packedBytes pm0
                !end0 = if lf1 == 0 && lf1 < size1 then contentEnd arr0 from size0 else size0
                !end1 = if lf1 < size1 then contentEnd arr1 0 lf1 else size1
                !startM = clBefore leaf0 <> leafPrefixWithLines pm0 arr0 from j0
                !part0M = sliceOfLine pm0 arr0 from end0
             in Cursor2 leaf0 leaf1 l from end0 end1 startM part0M
          else cursorAtLeaf leaf0
{-# NOINLINE cacheTwoLeafLine #-}

cursorCacheLine :: Int -> CursorLeaf -> Cursor
cursorCacheLine !l leaf
  | j < 0 || j > nLeaf = cursorAtLeaf leaf
  | j == 0 && not (clStartsLine leaf) = cursorAtLeaf leaf
  | otherwise = case chunkLineOf nLeaf j arr of
      ChunkLine from lf
        | lf < size || isLastLeaf ->
            let !end = if lf < size then contentEnd arr from lf else size
                !pref
                  | isAsciiPacked pm = 0
                  | otherwise =
                      let !pmFrom = leafPrefixWithLines pm arr from j
                       in packLinePrefix (chars pmFrom) (utf16Units pmFrom)
             in Cursor1 leaf l (packLineSpan from end lf) pref
        | otherwise -> cacheTwoLeafLine l j from leaf
  where
    !before = clBefore leaf
    !pm = clMetrics leaf
    !arr = clArr leaf
    !size = packedBytes pm
    !nLeaf = packedLines pm
    !j = l - newlines before
    !isLastLeaf = bytes before + size == nodeBytes (clRoot leaf)
{-# INLINE cursorCacheLine #-}

seekLeafFromRoot :: Int -> Node -> Cursor
seekLeafFromRoot !l root = go CTop mempty l root
  where
    go path !before !j node = case node of
      Leaf pm arr ->
        let !leaf0 = CursorLeaf root path before pm arr (bytes before == 0)
            !size = packedBytes pm
            !nLeaf = packedLines pm
         in if j == nLeaf && size > 0 && byteAt arr (size - 1) == 0x0A
              then case stepNextLeaf leaf0 of
                Just leaf1 -> cursorCacheLine l leaf1
                Nothing -> cursorCacheLine l leaf0
              else cursorCacheLine l leaf0
      Inner total h cs
        | j <= 0 -> go (CStep cs 0 path) before 0 (indexChildren cs 0)
        | otherwise -> case seekChild Lines h j total cs of
            (# i#, bb#, bc#, bu#, bl# #) ->
              let !i = I# i#
                  !bef = Metrics (I# bb#) (I# bc#) (I# bu#) (I# bl#)
               in go (CStep cs i path) (before <> bef) (j - I# bl#) (indexChildren cs i)
{-# NOINLINE seekLeafFromRoot #-}

advanceLines :: Int -> CursorLeaf -> Int -> Word64 -> Word64 -> Cursor
advanceLines !l leaf !prev0 !lspan0 !pref0 = go prev0 (spanFrom lspan0) (spanLf lspan0) pref0
  where
    !pm = clMetrics leaf
    !arr = clArr leaf
    !size = packedBytes pm
    !ascii = isAsciiPacked pm
    !isLastLeaf = bytes (clBefore leaf) + size == nodeBytes (clRoot leaf)
    go !curL !prevFrom !prevLf !pref
      | prevLf >= size = cursorSeekLineSlow l leaf
      | otherwise =
          let !nextFrom = prevLf + 1
              !pref'
                | ascii = 0
                | otherwise =
                    let !seg = sliceOfLine pm arr prevFrom prevLf
                        !fc = fromIntegral (pref .&. 0xFFFF) + chars seg + 1
                        !fu = fromIntegral ((pref `unsafeShiftR` 16) .&. 0xFFFF) + utf16Units seg + 1
                     in packLinePrefix fc fu
           in if nextFrom == size && not isLastLeaf
                then case stepNextLeaf leaf of
                  Just leaf1
                    | curL + 1 == l -> cursorCacheLine l leaf1
                    | otherwise -> cursorSeekLineSlow l leaf1
                  Nothing -> cursorAtLeaf leaf
                else
                  let !nextLf = if nextFrom >= size then size else findNewline arr nextFrom
                   in if curL + 1 == l
                        then
                          if nextLf < size || isLastLeaf
                            then
                              let !end = if nextLf < size then contentEnd arr nextFrom nextLf else size
                               in Cursor1 leaf l (packLineSpan nextFrom end nextLf) pref'
                            else cacheTwoLeafLine l (l - newlines (clBefore leaf)) nextFrom leaf
                        else go (curL + 1) nextFrom nextLf pref'
{-# NOINLINE advanceLines #-}

cursorSeekLineSlow :: Int -> CursorLeaf -> Cursor
cursorSeekLineSlow !l leaf
  | inCurrentLeaf = cacheOn leaf
  | l > l0 + nLeaf = stepForward (2 :: Int) leaf
  | otherwise = seekLeafFromRoot l (clRoot leaf)
  where
    !before = clBefore leaf
    !pm = clMetrics leaf
    !l0 = newlines before
    !nLeaf = packedLines pm
    !j = l - l0
    !inCurrentLeaf = (j > 0 && j <= nLeaf) || (j == 0 && clStartsLine leaf)
    cacheOn lf =
      let !b = clBefore lf
          !p = clMetrics lf
          !a = clArr lf
          !s = packedBytes p
          !nl = packedLines p
          !jl = l - newlines b
          !lastL = bytes b + s == nodeBytes (clRoot lf)
       in if jl == nl && s > 0 && byteAt a (s - 1) == 0x0A && not lastL
            then case stepNextLeaf lf of
              Just lf1 -> cursorCacheLine l lf1
              Nothing -> cursorCacheLine l lf
            else cursorCacheLine l lf
    stepForward !tries lf
      | tries <= 0 = seekLeafFromRoot l (clRoot lf)
      | otherwise = case stepNextLeaf lf of
          Nothing -> seekLeafFromRoot l (clRoot lf)
          Just lf1 ->
            let !b1 = clBefore lf1
                !pm1 = clMetrics lf1
                !l1 = newlines b1
                !n1 = packedLines pm1
                !j1 = l - l1
             in if (j1 > 0 && j1 <= n1) || (j1 == 0 && clStartsLine lf1)
                  then cacheOn lf1
                  else
                    if l > l1 + n1
                      then stepForward (tries - 1) lf1
                      else seekLeafFromRoot l (clRoot lf1)
{-# NOINLINE cursorSeekLineSlow #-}

cursorSeekLine :: Int -> Cursor -> Cursor
cursorSeekLine !l cur = case cur of
  Cursor1 leaf prev lspan lpref
    | l == prev -> cur
    | prev >= 0 && l > prev && l <= newlines (clBefore leaf) + packedLines pm && spanLf lspan < packedBytes pm ->
        advanceLines l leaf prev lspan lpref
    | otherwise -> cursorSeekLineSlow l leaf
    where
      !pm = clMetrics leaf
  Cursor2 leaf0 leaf1 prev _ _ _ _ _
    | l == prev -> cur
    | l > prev -> cursorSeekLineSlow l leaf1
    | otherwise -> cursorSeekLineSlow l leaf0
{-# INLINE cursorSeekLine #-}

onCachedLine1 :: Unit -> Int -> Cursor -> CursorLeaf -> Int -> Word64 -> Word64 -> CursorSpan#
onCachedLine1 !u !c cur leaf !l !lspan !lpref =
  let !pm = clMetrics leaf
      !from = spanFrom lspan
      !end = spanEnd lspan
      !startM = lineStartMetrics leaf l lspan lpref
   in if isAsciiPacked pm
        then
          let !d
                | c <= 0 = 0
                | u == Lines || c >= end - from = end - from
                | otherwise = c
              !atM = if d == 0 then startM else startM <> Metrics d d d 0
           in cursorSpan# startM atM cur
        else
          let !arr = clArr leaf
              !b = columnOf u c pm arr from end
              !atM = if b <= from then startM else startM <> sliceOfLine pm arr from b
           in cursorSpan# startM atM cur
{-# INLINE onCachedLine1 #-}

onCachedLine2 :: Unit -> Int -> Cursor -> CursorLeaf -> CursorLeaf -> Int -> Int -> Int -> Metrics -> Metrics -> CursorSpan#
onCachedLine2 !u !c cur leaf0 leaf1 !from !end0 !end1 !startM !part0M
  | c <= 0 = cursorSpan# startM startM cur
  | u == Lines =
      let !part1M = sliceOfLine (clMetrics leaf1) (clArr leaf1) 0 end1
       in cursorSpan# startM (startM <> part0M <> part1M) cur
  | c <= u0 =
      let !pm0 = clMetrics leaf0
          !arr0 = clArr leaf0
          !b0 = columnOf u c pm0 arr0 from end0
          !atM = if b0 <= from then startM else startM <> sliceOfLine pm0 arr0 from b0
       in cursorSpan# startM atM cur
  | end1 <= 0 = cursorSpan# startM (startM <> part0M) cur
  | otherwise =
      let !pm1 = clMetrics leaf1
          !arr1 = clArr leaf1
          !b1 = columnOf u (c - u0) pm1 arr1 0 end1
          !atM = clBefore leaf1 <> sliceOfLine pm1 arr1 0 b1
       in cursorSpan# startM atM cur
  where
    !u0 = count u part0M
{-# INLINE onCachedLine2 #-}

cursorLinePosition :: Unit -> Int -> Int -> Cursor -> CursorSpan#
cursorLinePosition !u !l0 !c cur = case cur of
  Cursor1 leaf prev lspan lpref
    | l0 >= 0 && l0 == prev -> onCachedLine1 u c cur leaf prev lspan lpref
    | otherwise -> miss (clRoot leaf)
  Cursor2 leaf0 leaf1 prev from end0 end1 startM part0M
    | l0 >= 0 && l0 == prev -> onCachedLine2 u c cur leaf0 leaf1 from end0 end1 startM part0M
    | otherwise -> miss (clRoot leaf1)
  where
    miss root
      | l > newlines (nodeMetrics root) = case linePositionGeneral u l0 c root of
          Span s a -> cursorSpan# s a cur
      | otherwise = case cursorSeekLine l cur of
          cur'@(Cursor1 leaf prev lspan lpref)
            | prev == l -> onCachedLine1 u c cur' leaf prev lspan lpref
          cur'@(Cursor2 leaf0 leaf1 prev from end0 end1 startM part0M)
            | prev == l -> onCachedLine2 u c cur' leaf0 leaf1 from end0 end1 startM part0M
          cur' -> case linePositionGeneral u l0 c root of
            Span s a -> cursorSpan# s a cur'
      where
        !l = max 0 l0
{-# NOINLINE cursorLinePosition #-}

data CursorText = CursorText {-# UNPACK #-} !Text !Cursor

cursorGetLine' :: Int -> Cursor -> CursorText
cursorGetLine' !l cur = case cur of
  Cursor1 leaf prev lspan _
    | l >= 0 && l == prev ->
        let !from = spanFrom lspan
         in CursorText (viewSlice (clArr leaf) from (spanEnd lspan - from)) cur
    | otherwise -> miss (clRoot leaf)
  Cursor2 leaf0 leaf1 prev from end0 end1 _ _
    | l >= 0 && l == prev -> CursorText (line2Text leaf0 leaf1 from end0 end1) cur
    | otherwise -> miss (clRoot leaf1)
  where
    line2Text leaf0 leaf1 from end0 end1
      | end1 <= 0 = viewSlice (clArr leaf0) from (end0 - from)
      | end0 <= from = viewSlice (clArr leaf1) 0 end1
      | otherwise = chunkText (concatSlices (clArr leaf0) from (end0 - from) (clArr leaf1) 0 end1)
    miss root
      | l < 0 || l > newlines (nodeMetrics root) = CursorText T.empty cur
      | otherwise = case cursorSeekLine l cur of
          cur'@(Cursor1 leaf prev lspan _)
            | prev == l ->
                let !from = spanFrom lspan
                 in CursorText (viewSlice (clArr leaf) from (spanEnd lspan - from)) cur'
          cur'@(Cursor2 leaf0 leaf1 prev from end0 end1 _ _)
            | prev == l -> CursorText (line2Text leaf0 leaf1 from end0 end1) cur'
          cur' -> CursorText (lineTextNode l root) cur'
{-# NOINLINE cursorGetLine' #-}

cursorNode :: Node -> Cursor
cursorNode = seekLeafFromRoot 0

cursorSliceTextNode :: Unit -> Int -> Int -> Cursor -> Text
cursorSliceTextNode Bytes !i !j cur
  | j <= i || j <= 0 = T.empty
  | otherwise = case cur of
      Cursor1 leaf _ _ _ -> sliceOn leaf
      Cursor2 leaf0 leaf1 _ _ _ _ _ _
        | i' >= b1 && j <= b1 + s1 -> leafSlice leaf1 b1 pm1
        | i' >= b0 && j <= b0 + s0 -> leafSlice leaf0 b0 pm0
        | i' >= b0 && j <= b1 + s1 ->
            let !arr0 = clArr leaf0
                !arr1 = clArr leaf1
                !bi0 = if isAsciiPacked pm0 then i' - b0 else roundDown arr0 (i' - b0)
                !bj1 = if isAsciiPacked pm1 then j - b1 else roundDown arr1 (j - b1)
             in if bj1 <= 0
                  then viewSlice arr0 bi0 (s0 - bi0)
                  else chunkText (concatSlices arr0 bi0 (s0 - bi0) arr1 0 bj1)
        | otherwise -> fallback (clRoot leaf1)
        where
          !b0 = bytes (clBefore leaf0)
          !pm0 = clMetrics leaf0
          !s0 = packedBytes pm0
          !b1 = bytes (clBefore leaf1)
          !pm1 = clMetrics leaf1
          !s1 = packedBytes pm1
  where
    !i' = max 0 i
    leafSlice lf lb pm =
      let !arr = clArr lf
          !bi = i' - lb
          !bj = j - lb
       in if isAsciiPacked pm
            then viewSlice arr bi (bj - bi)
            else
              let !ri = roundDown arr bi
                  !rj = roundDown arr bj
               in viewSlice arr ri (rj - ri)
    sliceOn lf
      | i' >= lb && j <= lb + packedBytes pm = leafSlice lf lb pm
      | otherwise = fallback (clRoot lf)
      where
        !lb = bytes (clBefore lf)
        !pm = clMetrics lf
    fallback root
      | j >= nodeBytes root = sliceToText (byteOffsetAtNode Bytes i' root) (nodeBytes root) root
      | otherwise = sliceTextBytes i' j root
cursorSliceTextNode u i j cur
  | j <= i || j <= 0 = T.empty
  | beyondEnd u j (nodeMetrics root) = sliceToText (byteOffsetAtNode u i root) (nodeBytes root) root
  | otherwise = sliceTextNode u (max 0 i) j root
  where
    root = clRoot (cursorActiveLeaf cur)
{-# INLINE cursorSliceTextNode #-}
