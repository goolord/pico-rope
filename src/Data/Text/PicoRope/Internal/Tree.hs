{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE CPP #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE UnboxedSums #-}
{-# LANGUAGE UnboxedTuples #-}
{-# LANGUAGE UnliftedDatatypes #-}
{-# OPTIONS_HADDOCK hide #-}

-- |
-- Module      : Data.Text.PicoRope.Internal.Tree
-- Copyright   : (c) 2026 goolord
-- License     : MIT
--
-- Unlifted 2-constructor B-tree ('Leaf' / 'Inner'), bidirectional child
-- search, single-pass construction, structural edits, and invariant checks.
module Data.Text.PicoRope.Internal.Tree
  ( -- * Constants
    maxChunk, minChunk, maxChildren, minChildren, maxPending, outputBuffer
    -- * Metrics, units, and positions
  , Metrics (..), Unit (..), Position (..), count, subMetrics
  , PackedMetrics, packMetrics, unpackMetrics
  , packedBytes, packedChars, packedUtf16, packedLines, packedUnit
  , isAsciiPacked, isAscii, sliceMetrics, slicePacked
    -- * Tree nodes
  , Node (..), Children (..), LazyNode (..)
  , Result, pattern None, pattern One, pattern Two
  , emptyNode, nodeMetrics, nodeBytes, nodeUnit, nodeHeight, nodeIsEmpty
  , sizeofChildren, indexChildren, unreachable
    -- * Child search
  , seekChild, seekUnit, seekByte
    -- * Leaf measurements
  , leafOffset, leafOffsetFrom, leafPrefixMetrics, leafPrefixWithLines
  , leafSliceMetrics, leafNewlinesBeforeLf
  , sliceOfLine, chunkLineOf, beyondEnd
    -- * Construction and tree edits
  , fromTextNode, appendNode, takeRoot, dropRoot, splitRoot
  , sliceNode, sliceDescend, editRoot, edited, byteOffsetAtNode
    -- * Invariants
  , naiveMetrics, invariantsNode
  ) where

import Control.DeepSeq (NFData (..))
import Data.Bits (unsafeShiftL, unsafeShiftR, (.&.), (.|.))
import qualified Data.List as L
import Data.Text (Text)
import qualified Data.Text.Array as A
import qualified Data.Text.Internal as TI
import Data.Text.PicoRope.Internal.Bytes
import GHC.Exts
  ( ByteArray#, Int (..), Int#, RealWorld, SmallArray#, SmallMutableArray#
  , State#, TYPE, UnliftedType, Word64#, andI#, cloneSmallArray#, copyByteArray#, copySmallArray#
  , copySmallMutableArray#, indexSmallArray#, indexWord64Array#, indexWord8Array#, isTrue#
  , newByteArray#, newSmallArray#, readSmallArray#, runRW#, sizeofSmallArray#, thawSmallArray#
  , uncheckedIShiftL#, uncheckedIShiftRA#, unsafeFreezeByteArray#, unsafeFreezeSmallArray#
  , writeSmallArray#, writeWord64Array#, (+#), (-#), (<#), (<=#), (==#), (>=#)
  )
import GHC.ST (ST (..))
import GHC.Word (Word64 (..), Word8 (..))

------------------------------------------------------------------------------
-- Constants

maxChunk, maxChildren, minChunk, minChildren, maxPending, outputBuffer, chunkTarget, chunkTargetWords :: Int
#ifdef PICO_ROPE_SMALL
maxChunk = 16
maxChildren = 6
chunkTarget = 16
outputBuffer = 4 * maxChunk
#else
maxChunk = 512
maxChildren = 16
chunkTarget = 496
outputBuffer = 64 * maxChunk
#endif
chunkTargetWords = chunkTarget `quot` 8
minChunk = maxChunk `quot` 4
minChildren = maxChildren `quot` 2
maxPending = maxChunk `quot` 4

------------------------------------------------------------------------------
-- Metrics, units, and positions

-- | Built-in counts cached at every tree node.
data Metrics = Metrics
  { bytes :: {-# UNPACK #-} !Int      -- ^ UTF-8 bytes.
  , chars :: {-# UNPACK #-} !Int      -- ^ Unicode code points.
  , utf16Units :: {-# UNPACK #-} !Int -- ^ UTF-16 code units.
  , newlines :: {-# UNPACK #-} !Int   -- ^ Line feeds (@\\n@).
  }
  deriving (Eq, Show)

instance Semigroup Metrics where
  Metrics b1 c1 u1 l1 <> Metrics b2 c2 u2 l2 = Metrics (b1 + b2) (c1 + c2) (u1 + u2) (l1 + l2)
  {-# INLINE (<>) #-}

instance Monoid Metrics where
  mempty = Metrics 0 0 0 0
  {-# INLINE mempty #-}

instance NFData Metrics where rnf !_ = ()

subMetrics :: Metrics -> Metrics -> Metrics
subMetrics (Metrics b1 c1 u1 l1) (Metrics b2 c2 u2 l2) = Metrics (b1 - b2) (c1 - c2) (u1 - u2) (l1 - l2)
{-# INLINE subMetrics #-}

-- | Coordinate unit for offsets and lengths.
data Unit
  = Bytes -- ^ UTF-8 bytes.
  | Chars -- ^ Unicode code points.
  | Utf16 -- ^ UTF-16 code units.
  | Lines -- ^ Zero-based @\\n@-delimited line starts.
  deriving (Eq, Ord, Show, Enum, Bounded)

-- | Read the count for one unit from t'Metrics'.
count :: Unit -> Metrics -> Int
count Bytes = bytes
count Chars = chars
count Utf16 = utf16Units
count Lines = newlines
{-# INLINE count #-}

-- | Zero-based line and column.
data Position = Position
  { posLine :: {-# UNPACK #-} !Int   -- ^ Zero-based line index.
  , posColumn :: {-# UNPACK #-} !Int -- ^ Offset from the line start in the supplied unit.
  }
  deriving (Eq, Ord, Show)

instance NFData Position where rnf !_ = ()

-- | Four 16-bit counts in one 64-bit word: bytes | chars<<16 | utf16<<32 | lines<<48.
type PackedMetrics = Word64

packMetrics :: Metrics -> PackedMetrics
packMetrics (Metrics b c u l) =
  fromIntegral b
    .|. (fromIntegral c `unsafeShiftL` 16)
    .|. (fromIntegral u `unsafeShiftL` 32)
    .|. (fromIntegral l `unsafeShiftL` 48)
{-# INLINE packMetrics #-}

unpackMetrics :: PackedMetrics -> Metrics
unpackMetrics w = Metrics (packedBytes w) (packedChars w) (packedUtf16 w) (packedLines w)
{-# INLINE unpackMetrics #-}

packedBytes, packedChars, packedUtf16, packedLines :: PackedMetrics -> Int
packedBytes w = fromIntegral (w .&. 0xFFFF)
packedChars w = fromIntegral ((w `unsafeShiftR` 16) .&. 0xFFFF)
packedUtf16 w = fromIntegral ((w `unsafeShiftR` 32) .&. 0xFFFF)
packedLines w = fromIntegral (w `unsafeShiftR` 48)
{-# INLINE packedBytes #-}
{-# INLINE packedChars #-}
{-# INLINE packedUtf16 #-}
{-# INLINE packedLines #-}

packedUnit :: Unit -> PackedMetrics -> Int
packedUnit Bytes = packedBytes
packedUnit Chars = packedChars
packedUnit Utf16 = packedUtf16
packedUnit Lines = packedLines
{-# INLINE packedUnit #-}

unitShift :: Unit -> Int
unitShift Bytes = 0
unitShift Chars = 16
unitShift Utf16 = 32
unitShift Lines = 48
{-# INLINE unitShift #-}

packedLane :: Int -> PackedMetrics -> Int
packedLane sh w = fromIntegral ((w `unsafeShiftR` sh) .&. 0xFFFF)
{-# INLINE packedLane #-}

isAsciiPacked :: PackedMetrics -> Bool
isAsciiPacked w = packedBytes w == packedChars w
{-# INLINE isAsciiPacked #-}

isAscii :: Metrics -> Bool
isAscii m = bytes m == chars m
{-# INLINE isAscii #-}

sliceMetrics :: ByteArray -> Int -> Int -> Metrics
sliceMetrics !arr !off !len = case sliceCounts arr off len of
  (# c#, u#, l# #) -> Metrics len (I# c#) (I# u#) (I# l#)
{-# INLINE sliceMetrics #-}

slicePacked :: ByteArray -> Int -> Int -> PackedMetrics
slicePacked !arr !off !len = packMetrics (sliceMetrics arr off len)
{-# INLINE slicePacked #-}

------------------------------------------------------------------------------
-- Unlifted B-tree nodes

-- | Unlifted B-tree node ('Leaf': 3 words; 'Inner': 7 words).
type Node :: UnliftedType
data Node
  = Leaf {-# UNPACK #-} !PackedMetrics {-# UNPACK #-} !ByteArray
  | Inner {-# UNPACK #-} !Metrics {-# UNPACK #-} !Int {-# UNPACK #-} !Children

-- | Lifted wrapper for deferring an unlifted 'Node'.
data LazyNode = LazyNode Node

data Children = Children (SmallArray# Node)
data MutableChildren s = MutableChildren (SmallMutableArray# s Node)

emptyLeaf :: LazyNode
emptyLeaf = LazyNode (Leaf 0 emptyByteArray)
{-# NOINLINE emptyLeaf #-}

emptyNode :: (# #) -> Node
emptyNode (# #) = case emptyLeaf of LazyNode n -> n
{-# INLINE emptyNode #-}

nodeMetrics :: Node -> Metrics
nodeMetrics (Leaf pm _) = unpackMetrics pm
nodeMetrics (Inner m _ _) = m
{-# INLINE nodeMetrics #-}

nodeBytes :: Node -> Int
nodeBytes (Leaf pm _) = packedBytes pm
nodeBytes (Inner m _ _) = bytes m
{-# INLINE nodeBytes #-}

nodeUnit :: Unit -> Node -> Int
nodeUnit u (Leaf pm _) = packedUnit u pm
nodeUnit u (Inner m _ _) = count u m
{-# INLINE nodeUnit #-}

nodeHeight :: Node -> Int
nodeHeight Leaf{} = 0
nodeHeight (Inner _ h _) = h
{-# INLINE nodeHeight #-}

nodeIsEmpty :: Node -> Bool
nodeIsEmpty n = nodeBytes n == 0
{-# INLINE nodeIsEmpty #-}

unreachable :: forall r (a :: TYPE r). String -> a
unreachable fun = error ("Data.Text.PicoRope: " ++ fun)
{-# NOINLINE unreachable #-}

------------------------------------------------------------------------------
-- Child array helpers

sizeofChildren :: Children -> Int
sizeofChildren (Children cs) = I# (sizeofSmallArray# cs)
{-# INLINE sizeofChildren #-}

indexChildren :: Children -> Int -> Node
indexChildren (Children cs) (I# i) = case indexSmallArray# cs i of (# node #) -> node
{-# INLINE indexChildren #-}

newChildren :: Int -> Node -> ST s (MutableChildren s)
newChildren (I# n) node = ST $ \s -> case newSmallArray# n node s of (# s', m #) -> (# s', MutableChildren m #)
{-# INLINE newChildren #-}

writeChildren :: MutableChildren s -> Int -> Node -> ST s ()
writeChildren (MutableChildren m) (I# i) node = ST $ \s -> (# writeSmallArray# m i node s, () #)
{-# INLINE writeChildren #-}

copyChildren :: MutableChildren s -> Int -> Children -> Int -> Int -> ST s ()
copyChildren (MutableChildren dst) (I# d) (Children src) (I# off) (I# cnt) =
  ST $ \s -> (# copySmallArray# src off dst d cnt s, () #)
{-# INLINE copyChildren #-}

thawChildren :: Children -> Int -> Int -> ST s (MutableChildren s)
thawChildren (Children cs) (I# off) (I# cnt) = ST $ \s -> case thawSmallArray# cs off cnt s of (# s', m #) -> (# s', MutableChildren m #)
{-# INLINE thawChildren #-}

cloneChildren :: Children -> Int -> Int -> Children
cloneChildren (Children cs) (I# off) (I# cnt) = Children (cloneSmallArray# cs off cnt)
{-# INLINE cloneChildren #-}

runChildren :: (forall s. ST s (MutableChildren s)) -> Children
runChildren (ST build) =
  case runRW# (\s -> case build s of (# s', MutableChildren m #) -> unsafeFreezeSmallArray# m s') of
    (# _, cs #) -> Children cs
{-# INLINE runChildren #-}

replaceAt :: Children -> Int -> Node -> Children
replaceAt cs = replaceIn cs 0 (sizeofChildren cs)
{-# INLINE replaceAt #-}

replaceIn :: Children -> Int -> Int -> Int -> Node -> Children
replaceIn cs off cnt i x = runChildren $ do
  m <- thawChildren cs off cnt
  writeChildren m i x
  pure m

snoc2 :: Children -> Int -> Node -> Node -> Children
snoc2 cs cnt x y = runChildren $ do
  m <-
    if cnt + 2 <= sizeofChildren cs
      then thawChildren cs 0 (cnt + 2)
      else newChildren (cnt + 2) y >>= \out -> out <$ copyChildren out 0 cs 0 cnt
  writeChildren m cnt x
  writeChildren m (cnt + 1) y
  pure m

cons2 :: Node -> Node -> Children -> Int -> Children
cons2 x y cs off = runChildren $ do
  let cnt = sizeofChildren cs - off
  m <-
    if off >= 2
      then thawChildren cs (off - 2) (cnt + 2)
      else newChildren (cnt + 2) x >>= \out -> out <$ copyChildren out 2 cs off cnt
  writeChildren m 0 x
  writeChildren m 1 y
  pure m

insert2 :: Children -> Int -> Node -> Node -> Children
insert2 cs c x y = runChildren $ do
  let n = sizeofChildren cs
  m <- newChildren (n + 1) x
  copyChildren m 0 cs 0 c
  writeChildren m (c + 1) y
  copyChildren m (c + 2) cs (c + 1) (n - c - 1)
  pure m

append2 :: Children -> Int -> Int -> Children -> Int -> Int -> Children
append2 a offa cnta b offb cntb = runChildren $ do
  m <- newChildren (cnta + cntb) (indexChildren a offa)
  copyChildren m 0 a offa cnta
  copyChildren m cnta b offb cntb
  pure m

sumMetrics :: Int -> Children -> Int -> Int -> Metrics
sumMetrics !h cs off cnt
  | h == 1 = goLeaf off 0
  | otherwise = goInner off 0 0 0 0
  where
    !end = off + cnt
    goLeaf !i !acc
      | i >= end = unpackMetrics acc
      | otherwise = case indexChildren cs i of Leaf pm _ -> goLeaf (i + 1) (acc + pm); _ -> unreachable "sumMetrics"
    goInner !i !b !c !u !l
      | i >= end = Metrics b c u l
      | otherwise = case indexChildren cs i of
          Inner (Metrics b' c' u' l') _ _ -> goInner (i + 1) (b + b') (c + c') (u + u') (l + l')
          _ -> unreachable "sumMetrics"

mkInner2 :: Node -> Node -> Node
mkInner2 x y =
  let !cs = runChildren $ newChildren 2 x >>= \m -> m <$ writeChildren m 1 y
   in Inner (nodeMetrics x <> nodeMetrics y) (nodeHeight x + 1) cs

------------------------------------------------------------------------------
-- Bidirectional child search

-- | Find child containing offset @k@ in unit @u@, returning
-- @(# childIdx#, beforeBytes#, beforeChars#, beforeUtf16#, beforeLines# #)@.
seekChild :: Unit -> Int -> Int -> Metrics -> Children -> (# Int#, Int#, Int#, Int#, Int# #)
seekChild !u !h !k !total !cs
  | k <= 0 = (# 0#, 0#, 0#, 0#, 0# #)
  | h == 1 = if 2 * k <= count u total then goLeafL 0 0 else goLeafR (n - 1) (packMetrics total)
  | 2 * k <= count u total = goL 0 0 0 0 0
  | otherwise = goR (n - 1) (bytes total) (chars total) (utf16Units total) (newlines total)
  where
    !n = sizeofChildren cs
    !sh = unitShift u
    goLeafL !i !acc
      | i >= n - 1 = packP i acc
      | k <= packedLane sh acc' = packP i acc
      | otherwise = goLeafL (i + 1) acc'
      where !acc' = acc + case indexChildren cs i of Leaf pm _ -> pm; _ -> unreachable "seekChild"
    goLeafR !i !acc
      | i <= 0 = (# 0#, 0#, 0#, 0#, 0# #)
      | k > packedLane sh acc' = packP i acc'
      | otherwise = goLeafR (i - 1) acc'
      where !acc' = acc - case indexChildren cs i of Leaf pm _ -> pm; _ -> unreachable "seekChild"
    goL !i !ab !ac !au !al
      | i >= n - 1 = pack i ab ac au al
      | k <= count u (Metrics ab' ac' au' al') = pack i ab ac au al
      | otherwise = goL (i + 1) ab' ac' au' al'
      where
        !(Metrics cb cc cu cl) = case indexChildren cs i of Inner m _ _ -> m; _ -> unreachable "seekChild"
        !ab' = ab + cb; !ac' = ac + cc; !au' = au + cu; !al' = al + cl
    goR !i !ab !ac !au !al
      | i <= 0 = (# 0#, 0#, 0#, 0#, 0# #)
      | k > count u (Metrics ab' ac' au' al') = pack i ab' ac' au' al'
      | otherwise = goR (i - 1) ab' ac' au' al'
      where
        !(Metrics cb cc cu cl) = case indexChildren cs i of Inner m _ _ -> m; _ -> unreachable "seekChild"
        !ab' = ab - cb; !ac' = ac - cc; !au' = au - cu; !al' = al - cl
    packP (I# i#) !pm =
      let !(I# b#) = packedBytes pm; !(I# c#) = packedChars pm
          !(I# u'#) = packedUtf16 pm; !(I# l#) = packedLines pm
       in (# i#, b#, c#, u'#, l# #)
    pack (I# i#) (I# b#) (I# c#) (I# u'#) (I# l#) = (# i#, b#, c#, u'#, l# #)
{-# INLINE seekChild #-}

-- | Height-aware bidirectional single-unit search returning @(# childIdx#, beforeUnit# #)@.
seekUnit :: Unit -> Int -> Int -> Int -> Children -> (# Int#, Int# #)
seekUnit !u !h !k !tot !cs
  | k <= 0 = (# 0#, 0# #)
  | h == 1 = if 2 * k <= tot then goLeafL 0 0 else goLeafR (n - 1) tot
  | 2 * k <= tot = goInnerL 0 0
  | otherwise = goInnerR (n - 1) tot
  where
    !n = sizeofChildren cs
    !sh = unitShift u
    goLeafL !i !acc
      | i >= n - 1 = pair i acc
      | k <= acc' = pair i acc
      | otherwise = goLeafL (i + 1) acc'
      where !acc' = acc + case indexChildren cs i of Leaf pm _ -> packedLane sh pm; _ -> unreachable "seekUnit"
    goLeafR !i !acc
      | i <= 0 = (# 0#, 0# #)
      | k > acc' = pair i acc'
      | otherwise = goLeafR (i - 1) acc'
      where !acc' = acc - case indexChildren cs i of Leaf pm _ -> packedLane sh pm; _ -> unreachable "seekUnit"
    goInnerL !i !acc
      | i >= n - 1 = pair i acc
      | k <= acc' = pair i acc
      | otherwise = goInnerL (i + 1) acc'
      where !acc' = acc + case indexChildren cs i of Inner m _ _ -> count u m; _ -> unreachable "seekUnit"
    goInnerR !i !acc
      | i <= 0 = (# 0#, 0# #)
      | k > acc' = pair i acc'
      | otherwise = goInnerR (i - 1) acc'
      where !acc' = acc - case indexChildren cs i of Inner m _ _ -> count u m; _ -> unreachable "seekUnit"
    pair (I# i#) (I# a#) = (# i#, a# #)
{-# INLINE seekUnit #-}

-- | First child with cumulative bytes @> k@, returning @(# childIdx#, beforeBytes# #)@.
seekByte :: Int -> Int -> Int -> Children -> (# Int#, Int# #)
seekByte !h !k !tot !cs = seekUnit Bytes h (k + 1) tot cs
{-# INLINE seekByte #-}

------------------------------------------------------------------------------
-- Leaf measurements

leafOffset :: Unit -> Int -> PackedMetrics -> ByteArray -> Int
leafOffset !u !k !pm !arr
  | k <= 0 = 0
  | u == Lines = scanLines k arr
  | isAsciiPacked pm = min k (packedBytes pm)
  | u == Bytes = roundDown arr k
  | otherwise = scanUnits (u == Utf16) k arr 0 (packedBytes pm)
{-# INLINE leafOffset #-}

leafOffsetFrom :: Unit -> Int -> Int -> Int -> PackedMetrics -> ByteArray -> Int
leafOffsetFrom !u !i !j !bi !pm !arr
  | u == Lines = scanLinesFrom (j - i) bi arr
  | isAsciiPacked pm = min j (packedBytes pm)
  | u == Bytes = roundDown arr j
  | u == Chars = scanUnits False (j - i) arr bi (packedBytes pm)
  | otherwise = scanUnits True j arr 0 (packedBytes pm)
{-# INLINE leafOffsetFrom #-}

leafPrefixMetrics :: PackedMetrics -> ByteArray -> Int -> Metrics
leafPrefixMetrics !pm !arr !b
  | b <= 0 = mempty
  | b >= packedBytes pm = unpackMetrics pm
  | otherwise = leafCutMetrics pm arr b
{-# INLINE leafPrefixMetrics #-}

leafPrefixWithLines :: PackedMetrics -> ByteArray -> Int -> Int -> Metrics
leafPrefixWithLines !pm !arr !b !nls
  | isAsciiPacked pm && 0 < b && b < packedBytes pm = Metrics b b b nls
  | otherwise = leafPrefixMetrics pm arr b
{-# INLINE leafPrefixWithLines #-}

leafCutMetrics :: PackedMetrics -> ByteArray -> Int -> Metrics
leafCutMetrics !pm !arr !b
  | 2 * b > size = unpackMetrics pm `subMetrics` leafSliceMetrics pm arr b (size - b)
  | otherwise = leafSliceMetrics pm arr 0 b
  where !size = packedBytes pm
{-# NOINLINE leafCutMetrics #-}

leafSliceMetrics :: PackedMetrics -> ByteArray -> Int -> Int -> Metrics
leafSliceMetrics !pm !arr !off !len
  | isAsciiPacked pm = Metrics len len len (if packedLines pm == 0 then 0 else countNewlines arr off len)
  | otherwise = sliceMetrics arr off len

-- | Newlines before @b@ given @lf = findNewlineBack arr b >= 0@.
leafNewlinesBeforeLf :: PackedMetrics -> ByteArray -> Int -> Int -> Int
leafNewlinesBeforeLf !pm !arr !lf !b
  | lf <= size - b = 1 + countNewlines arr 0 lf
  | otherwise = packedLines pm - countNewlines arr b (size - b)
  where !size = packedBytes pm
{-# INLINE leafNewlinesBeforeLf #-}

sliceOfLine :: PackedMetrics -> ByteArray -> Int -> Int -> Metrics
sliceOfLine !pm !arr !from !to
  | to <= from = mempty
  | isAsciiPacked pm = let !d = to - from in Metrics d d d 0
  | otherwise = case lineSliceCounts arr from (to - from) of (# c#, u# #) -> Metrics (to - from) (I# c#) (I# u#) 0
{-# INLINE sliceOfLine #-}

chunkLineOf :: Int -> Int -> ByteArray -> ChunkLine
chunkLineOf !totalNls !k !arr
  | k <= 0 = ChunkLine 0 (if totalNls == 0 then size else findNewline arr 0)
  | k > totalNls = ChunkLine size size
  | k == totalNls = ChunkLine (findNewlineBack arr size + 1) size
  | 2 * k > totalNls = lineSpanBack (totalNls - k) arr
  | otherwise = lineSpan k arr
  where !size = sizeofByteArray arr
{-# INLINE chunkLineOf #-}

beyondEnd :: Unit -> Int -> Metrics -> Bool
beyondEnd u k total = k > n || (k == n && u /= Lines)
  where n = count u total
{-# INLINE beyondEnd #-}

------------------------------------------------------------------------------
-- Construction from Text

-- | Single-pass fused copy+scan for an 8-byte-aligned @chunkTarget@-byte leaf.
-- Runs in a register-lean pure-ASCII loop with hoisted SWAR masks. On the first
-- non-ASCII pair, bulk-copies the remaining tail and finishes in the zero-spill
-- 'scanExactUtf8' loop over the 0-based chunk.
cloneScanExact ::
  ByteArray# -> Int# -> Word64 -> Word64 -> Word64 -> State# RealWorld ->
  (# State# RealWorld, Word64#, ByteArray# #)
cloneScanExact src soffW !hi !s7 !nl s0 =
  case newByteArray# tgt# s0 of
    (# s1, dst #) ->
      let goAscii sj dj !nnAcc s
            | isTrue# (dj >=# tgtW#) =
                case unsafeFreezeByteArray# dst s of
                  (# s', ba #) ->
                    let !nls = chunkTarget - byteSum16 nnAcc
                        !(W64# pm#) = packMetrics (Metrics chunkTarget chunkTarget chunkTarget nls)
                     in (# s', pm#, ba #)
            | otherwise =
                let !w0# = indexWord64Array# src sj
                    !s1' = writeWord64Array# dst dj w0# s
                    !w1# = indexWord64Array# src (sj +# 1#)
                    !s2' = writeWord64Array# dst (dj +# 1#) w1# s1'
                    !w0 = W64# w0#; !w1 = W64# w1#
                 in if (w0 .|. w1) .&. hi == 0
                      then goAscii (sj +# 2#) (dj +# 2#) (asciiStep hi s7 nl (asciiStep hi s7 nl nnAcc w0) w1) s2'
                      else
                        let !djNext = dj +# 2#
                            !s3' =
                              if isTrue# (djNext <# tgtW#)
                                then
                                  let !doneBytes = djNext `uncheckedIShiftL#` 3#
                                   in copyByteArray# src ((sj +# 2#) `uncheckedIShiftL#` 3#) dst doneBytes (tgt# -# doneBytes) s2'
                                else s2'
                         in case unsafeFreezeByteArray# dst s3' of
                              (# s4', ba #) -> (# s4', scanExactUtf8 ba dj nnAcc hi s7 nl, ba #)
       in goAscii soffW 0# 0 s1
  where
    !(I# tgt#) = chunkTarget
    !(I# tgtW#) = chunkTargetWords
{-# NOINLINE cloneScanExact #-}

scanExactUtf8 :: ByteArray# -> Int# -> Word64 -> Word64 -> Word64 -> Word64 -> Word64#
scanExactUtf8 ba j0 !nnAcc0 !hi !s7 !nl = go j0 0 0 nnAcc0
  where
    !(I# tgtW#) = chunkTargetWords
    go j !cAcc !fAcc !nnAcc
      | isTrue# (j >=# tgtW#) =
          let !conts = byteSum16 cAcc
              !fours = byteSum16 fAcc
              !nls = chunkTarget - byteSum16 nnAcc
              !c = chunkTarget - conts
              !(W64# pm#) = packMetrics (Metrics chunkTarget c (c + fours) nls)
           in pm#
      | otherwise =
          let !w0 = W64# (indexWord64Array# ba j)
              !w1 = W64# (indexWord64Array# ba (j +# 1#))
           in if (w0 .|. w1) .&. hi == 0
                then go (j +# 2#) cAcc fAcc (asciiStep hi s7 nl (asciiStep hi s7 nl nnAcc w0) w1)
                else case utf8Step hi s7 nl cAcc fAcc nnAcc w0 of
                  (# c1, f1, n1 #) -> case utf8Step hi s7 nl c1 f1 n1 w1 of
                    (# c2, f2, n2 #) -> go (j +# 2#) c2 f2 n2
{-# NOINLINE scanExactUtf8 #-}

cloneScanAny ::
  ByteArray# -> Int# -> Int# -> Word64 -> Word64 -> Word64 -> State# RealWorld ->
  (# State# RealWorld, Word64#, ByteArray# #)
cloneScanAny src off len !hi !s7 !nl s0 =
  case newByteArray# len s0 of
    (# s1, dst #) ->
      case copyByteArray# src off dst 0# len s1 of
        s2 -> case unsafeFreezeByteArray# dst s2 of
          (# s3, ba #) -> case scanZeroBased hi s7 nl ba len of
            (# c#, u#, l# #) ->
              let !(W64# pm#) = packMetrics (Metrics (I# len) (I# c#) (I# u#) (I# l#))
               in (# s3, pm#, ba #)
{-# INLINE cloneScanAny #-}

-- | Single-pass bottom-up B-tree construction with self-realigning greedy
-- chunking, fused scan+copy leaves, and packed Word64 summation at height 1.
treeFromSlice :: ByteArray -> Int -> Int -> Node
treeFromSlice arr@(ByteArray ba) (I# off0) (I# len0) =
  case swarConsts () of
    SwarConsts !hi !s7 !nl ->
      case runRW# (buildAll hi s7 nl) of
        (# _, root #) -> root
  where
    !end# = off0 +# len0
    !(I# tgt#) = chunkTarget
    !(I# maxC#) = maxChunk
    !(I# stopRem#) = maxChunk + minChunk
    !(I# maxK#) = maxChildren

    buildAll !hi !s7 !nl s0 =
      let !minStep = chunkTarget - 10
          !maxLeaves = (I# len0 `quot` minStep) + 2
          !(I# cap#) = (maxLeaves + maxChildren - 1) `quot` maxChildren
       in case buildH1 off0 s0 of
            (# s1, h1_0, pos1# #) ->
              if isTrue# (pos1# >=# end#)
                then (# s1, h1_0 #)
                else case newSmallArray# cap# h1_0 s1 of
                  (# s2, arrH1 #) -> fillH1 arrH1 1# pos1# s2
      where
        nextLeaf pos# s
          | isTrue# (rem# >=# stopRem#) =
              let !mis# = andI# pos# 7#
                  !cut0# = (pos# +# tgt#) -# mis#
                  !b0 = W8# (indexWord8Array# ba cut0#)
               in if isTrue# (mis# ==# 0#) && not (isContByte b0)
                    then case cloneScanExact ba (uncheckedIShiftRA# pos# 3#) hi s7 nl s of
                      (# s1, pm#, chunk #) -> (# s1, pm#, Leaf (W64# pm#) (ByteArray chunk), cut0# #)
                    else
                      let !cut# = if isContByte b0 then case roundDownFrom arr (I# cut0#) of I# c -> c else cut0#
                       in case cloneScanAny ba pos# (cut# -# pos#) hi s7 nl s of
                            (# s1, pm#, chunk #) -> (# s1, pm#, Leaf (W64# pm#) (ByteArray chunk), cut# #)
          | isTrue# (rem# <=# maxC#) =
              case cloneScanAny ba pos# rem# hi s7 nl s of
                (# s1, pm#, chunk #) -> (# s1, pm#, Leaf (W64# pm#) (ByteArray chunk), end# #)
          | otherwise =
              let !half# = pos# +# uncheckedIShiftRA# rem# 1#
                  !(I# cut#) = roundDownFrom arr (I# half#)
               in case cloneScanAny ba pos# (cut# -# pos#) hi s7 nl s of
                    (# s1, pm#, chunk #) -> (# s1, pm#, Leaf (W64# pm#) (ByteArray chunk), cut# #)
          where
            !rem# = end# -# pos#
        {-# INLINE nextLeaf #-}

        buildH1 pos0# s =
          case nextLeaf pos0# s of
            (# s1, pm0#, k0, pos1# #) ->
              case newSmallArray# maxK# k0 s1 of
                (# s2, mKids #) -> loop 1# (W64# pm0#) pos1# s2
                  where
                    loop idx# !accPm pos# st
                      | isTrue# (idx# >=# maxK#) || isTrue# (pos# >=# end#) =
                          if isTrue# (idx# ==# maxK#)
                            then case unsafeFreezeSmallArray# mKids st of
                              (# s', cs #) -> (# s', Inner (unpackMetrics accPm) 1 (Children cs), pos# #)
                            else case newSmallArray# idx# k0 st of
                              (# s', mTrim #) ->
                                case unsafeFreezeSmallArray# mTrim (copySmallMutableArray# mKids 0# mTrim 0# idx# s') of
                                  (# s'', cs #) -> (# s'', Inner (unpackMetrics accPm) 1 (Children cs), pos# #)
                      | otherwise =
                          case nextLeaf pos# st of
                            (# s', pm#, k, pos'# #) ->
                              loop (idx# +# 1#) (accPm + W64# pm#) pos'# (writeSmallArray# mKids idx# k s')

        fillH1 arrH1 cnt# pos# s
          | isTrue# (pos# >=# end#) = finishLevel 1 arrH1 cnt# s
          | otherwise =
              case buildH1 pos# s of
                (# s1, node, pos'# #) ->
                  fillH1 arrH1 (cnt# +# 1#) pos'# (writeSmallArray# arrH1 cnt# node s1)

    finishLevel !h lvlArr cnt# s0 =
      case readSmallArray# lvlArr (cnt# -# 1#) s0 of
        (# s1, lastN #) -> case lastN of
          Inner mR _ csR | sizeofChildren csR < minChildren ->
            case readSmallArray# lvlArr (cnt# -# 2#) s1 of
              (# s2, prevN #) -> case prevN of
                Inner mL _ csL ->
                  let !nl = sizeofChildren csL; !nr = sizeofChildren csR
                      !half = (nl + nr + 1) `quot` 2
                      !t = nl - half
                      !m1 = sumMetrics h csL 0 half
                      !nL' = Inner m1 h (cloneChildren csL 0 half)
                      !nR' = Inner ((mL <> mR) `subMetrics` m1) h (append2 csL half t csR 0 nr)
                      !s3 = writeSmallArray# lvlArr (cnt# -# 2#) nL' s2
                      !s4 = writeSmallArray# lvlArr (cnt# -# 1#) nR' s3
                   in groupUp h lvlArr cnt# s4
                _ -> unreachable "treeFromSlice"
          _ -> groupUp h lvlArr cnt# s1

    groupUp !h lvlArr cnt# s0
      | isTrue# (cnt# <=# maxK#) =
          case readSmallArray# lvlArr 0# s0 of
            (# s1, k0 #) ->
              case newSmallArray# cnt# k0 s1 of
                (# s2, mRoot #) ->
                  let !s3 = copySmallMutableArray# lvlArr 0# mRoot 0# cnt# s2
                   in case unsafeFreezeSmallArray# mRoot s3 of
                        (# s4, cs #) ->
                          let !kids = Children cs
                           in (# s4, Inner (sumMetrics (h + 1) kids 0 (I# cnt#)) (h + 1) kids #)
      | otherwise =
          let !(I# pCap#) = (I# cnt# + maxChildren - 1) `quot` maxChildren
           in case buildGroup lvlArr 0# maxK# s0 of
                (# s1, p0 #) ->
                  case newSmallArray# pCap# p0 s1 of
                    (# s2, pArr #) -> loopP pArr 1# maxK# s2
      where
        loopP pArr pIdx# cOff# s
          | isTrue# (cOff# >=# cnt#) = finishLevel (h + 1) pArr pIdx# s
          | otherwise =
              let !rem# = cnt# -# cOff#
                  !sz# = if isTrue# (rem# <# maxK#) then rem# else maxK#
               in case buildGroup lvlArr cOff# sz# s of
                    (# s1, p #) ->
                      loopP pArr (pIdx# +# 1#) (cOff# +# sz#) (writeSmallArray# pArr pIdx# p s1)
        buildGroup srcA cOff# sz# s =
          case readSmallArray# srcA cOff# s of
            (# s1, k0 #) ->
              case newSmallArray# sz# k0 s1 of
                (# s2, mKids #) ->
                  let !s3 = copySmallMutableArray# srcA cOff# mKids 0# sz# s2
                   in case unsafeFreezeSmallArray# mKids s3 of
                        (# s4, cs #) ->
                          let !kids = Children cs
                           in (# s4, Inner (sumMetrics (h + 1) kids 0 (I# sz#)) (h + 1) kids #)

fromTextNode :: Text -> Node
fromTextNode (TI.Text (A.ByteArray ba) off len)
  | len <= 0 = emptyNode (# #)
  | len <= maxChunk =
      let !arr' = if off == 0 && len == sizeofByteArray arr then arr else cloneByteArray arr off len
       in Leaf (slicePacked arr' 0 len) arr'
  | otherwise = treeFromSlice arr off len
  where arr = ByteArray ba

------------------------------------------------------------------------------
-- Merging, splitting, and slicing

type Result = (# (# #) | Node | (# Node, Node #) #)

pattern None :: Result
pattern None = (# (# #) | | #)

pattern One :: Node -> Result
pattern One n = (# | n | #)

pattern Two :: Node -> Node -> Result
pattern Two x y = (# | | (# x, y #) #)

{-# COMPLETE None, One, Two #-}

fromChildren :: Int -> Metrics -> Children -> Result
fromChildren !h !m !cs
  | n <= maxChildren = One (Inner m h cs)
  | otherwise =
      let !half = (n + 1) `quot` 2
          !mr = sumMetrics h cs half (n - half)
       in Two (Inner (m `subMetrics` mr) h (cloneChildren cs 0 half)) (Inner mr h (cloneChildren cs half (n - half)))
  where !n = sizeofChildren cs

appendNode :: Node -> Node -> Node
appendNode l r
  | nodeIsEmpty l = r
  | nodeIsEmpty r = l
  | otherwise = case merge l r of
      One n -> n
      Two x y -> mkInner2 x y
      None -> unreachable "appendNode"

merge :: Node -> Node -> Result
merge l r = case compare (nodeHeight l) (nodeHeight r) of
  EQ -> mergeEq l r
  GT -> case l of
    Inner m h cs ->
      let !k = sizeofChildren cs - 1
          !m' = m <> nodeMetrics r
       in case merge (indexChildren cs k) r of
            One x -> One (Inner m' h (replaceAt cs k x))
            Two x y -> fromChildren h m' (snoc2 cs k x y)
            None -> None
    Leaf{} -> unreachable "merge"
  LT -> case r of
    Inner m h cs ->
      let !m' = nodeMetrics l <> m
       in case merge l (indexChildren cs 0) of
            One x -> One (Inner m' h (replaceAt cs 0 x))
            Two x y -> fromChildren h m' (cons2 x y cs 1)
            None -> None
    Leaf{} -> unreachable "merge"

mergeEq :: Node -> Node -> Result
mergeEq l@(Leaf pml bl) r@(Leaf pmr br)
  | sl >= minChunk && sr >= minChunk = Two l r
  | total <= maxChunk = One (Leaf (pml + pmr) (concatSlices bl 0 sl br 0 sr))
  | half < sl =
      let !cut = roundDownFrom bl half
          !mx = packMetrics (leafPrefixMetrics pml bl cut)
       in Two (Leaf mx (cloneByteArray bl 0 cut)) (Leaf ((pml + pmr) - mx) (concatSlices bl cut (sl - cut) br 0 sr))
  | otherwise =
      let !cut = roundDownFrom br (half - sl)
          !mx = packMetrics (leafPrefixMetrics pmr br cut)
       in Two (Leaf (pml + mx) (concatSlices bl 0 sl br 0 cut)) (Leaf (pmr - mx) (cloneByteArray br cut (sr - cut)))
  where !sl = packedBytes pml; !sr = packedBytes pmr; !total = sl + sr; !half = total `quot` 2
mergeEq l@(Inner ml h csl) r@(Inner mr _ csr)
  | nl >= minChildren && nr >= minChildren = Two l r
  | nl + nr <= maxChildren = One (Inner (ml <> mr) h (append2 csl 0 nl csr 0 nr))
  | half <= nl =
      let !t = nl - half
          !m1 = if t < half then ml `subMetrics` sumMetrics h csl half t else sumMetrics h csl 0 half
       in Two (Inner m1 h (cloneChildren csl 0 half)) (Inner ((ml <> mr) `subMetrics` m1) h (append2 csl half t csr 0 nr))
  | otherwise =
      let !cnt = half - nl; !rest = nr - cnt
          !m2 = if cnt < rest then mr `subMetrics` sumMetrics h csr 0 cnt else sumMetrics h csr cnt rest
       in Two (Inner ((ml <> mr) `subMetrics` m2) h (append2 csl 0 nl csr 0 cnt)) (Inner m2 h (cloneChildren csr cnt rest))
  where !nl = sizeofChildren csl; !nr = sizeofChildren csr; !half = (nl + nr + 1) `quot` 2
mergeEq _ _ = unreachable "mergeEq"

joinLeft :: Int -> Children -> Int -> Metrics -> Node -> Node
joinLeft !h !cs !i !before !l
  | i == 0 = l
  | nodeIsEmpty l = if i == 1 then indexChildren cs 0 else Inner before h (cloneChildren cs 0 i)
  | otherwise = case merge (indexChildren cs (i - 1)) l of
      One x | i == 1 -> x
            | otherwise -> Inner m h (replaceIn cs 0 i (i - 1) x)
      Two x y -> Inner m h (snoc2 cs (i - 1) x y)
      None -> unreachable "joinLeft"
  where !m = before <> nodeMetrics l

joinRight :: Int -> Children -> Int -> Metrics -> Node -> Node
joinRight !h !cs !i !after !r
  | rest == 0 = r
  | nodeIsEmpty r = if rest == 1 then indexChildren cs (i + 1) else Inner after h (cloneChildren cs (i + 1) rest)
  | otherwise = case merge r (indexChildren cs (i + 1)) of
      One x | rest == 1 -> x
            | otherwise -> Inner m h (replaceIn cs (i + 1) rest 0 x)
      Two x y -> Inner m h (cons2 x y cs (i + 2))
      None -> unreachable "joinRight"
  where !rest = sizeofChildren cs - i - 1; !m = nodeMetrics r <> after

takeRoot :: Unit -> Int -> Node -> Node
takeRoot u k root
  | k <= 0 = emptyNode (# #)
  | beyondEnd u k (nodeMetrics root) = root
  | otherwise = takeNode u k root

dropRoot :: Unit -> Int -> Node -> Node
dropRoot u k root
  | k <= 0 = root
  | beyondEnd u k (nodeMetrics root) = emptyNode (# #)
  | otherwise = dropNode u k root

splitRoot :: Unit -> Int -> Node -> (# Node, Node #)
splitRoot u k root
  | k <= 0 = (# emptyNode (# #), root #)
  | beyondEnd u k (nodeMetrics root) = (# root, emptyNode (# #) #)
  | otherwise = splitNode u k root

takeNode :: Unit -> Int -> Node -> Node
takeNode !u !k node = case node of
  Leaf pm arr
    | b <= 0 -> emptyNode (# #)
    | b >= packedBytes pm -> node
    | otherwise -> Leaf (packMetrics (leafPrefixMetrics pm arr b)) (cloneByteArray arr 0 b)
    where !b = leafOffset u k pm arr
  Inner total h cs -> case seekChild u h k total cs of
    (# i#, bb#, bc#, bu#, bl# #) ->
      let !before = Metrics (I# bb#) (I# bc#) (I# bu#) (I# bl#)
       in joinLeft h cs (I# i#) before (takeNode u (k - count u before) (indexChildren cs (I# i#)))

dropNode :: Unit -> Int -> Node -> Node
dropNode !u !k node = case node of
  Leaf pm arr
    | b <= 0 -> node
    | b >= size -> emptyNode (# #)
    | otherwise -> Leaf (pm - packMetrics (leafPrefixMetrics pm arr b)) (cloneByteArray arr b (size - b))
    where !size = packedBytes pm; !b = leafOffset u k pm arr
  Inner total h cs -> case seekChild u h k total cs of
    (# i#, bb#, bc#, bu#, bl# #) ->
      let !before = Metrics (I# bb#) (I# bc#) (I# bu#) (I# bl#)
          !child = indexChildren cs (I# i#)
       in joinRight h cs (I# i#) (total `subMetrics` before `subMetrics` nodeMetrics child) (dropNode u (k - count u before) child)

splitNode :: Unit -> Int -> Node -> (# Node, Node #)
splitNode !u !k node = case node of
  Leaf pm arr
    | b <= 0 -> (# emptyNode (# #), node #)
    | b >= size -> (# node, emptyNode (# #) #)
    | otherwise ->
        let !pmL = packMetrics (leafPrefixMetrics pm arr b)
         in (# Leaf pmL (cloneByteArray arr 0 b), Leaf (pm - pmL) (cloneByteArray arr b (size - b)) #)
    where !size = packedBytes pm; !b = leafOffset u k pm arr
  Inner total h cs -> case seekChild u h k total cs of
    (# i#, bb#, bc#, bu#, bl# #) ->
      let !i = I# i#
          !before = Metrics (I# bb#) (I# bc#) (I# bu#) (I# bl#)
          !child = indexChildren cs i
          !after = total `subMetrics` before `subMetrics` nodeMetrics child
       in case splitNode u (k - count u before) child of
            (# l, r #) -> (# joinLeft h cs i before l, joinRight h cs i after r #)

-- | Descend while both ends of @[i, j)@ fall in one child (@0 <= i < j@).
sliceDescend :: Unit -> Int -> Int -> Node -> (# Node, Int#, Int# #)
sliceDescend !u !i !j node = case node of
  Leaf{} -> let !(I# i#) = i; !(I# j#) = j in (# node, i#, j# #)
  Inner total h cs -> case seekUnit u h (if u == Lines then i else i + 1) (count u total) cs of
    (# c#, bef# #) ->
      let !c = I# c#; !beforeU = I# bef#; !child = indexChildren cs c
       in if j <= beforeU + nodeUnit u child || c == sizeofChildren cs - 1
            then sliceDescend u (i - beforeU) (j - beforeU) child
            else let !(I# i#) = i; !(I# j#) = j in (# node, i#, j# #)

sliceNode :: Unit -> Int -> Int -> Node -> Node
sliceNode !u !i !j root = case sliceDescend u i j root of
  (# node@(Leaf pm arr), i'#, j'# #)
    | bi <= 0 && bj >= packedBytes pm -> node
    | bj <= bi -> emptyNode (# #)
    | otherwise -> Leaf (packMetrics (leafSliceMetrics pm arr bi (bj - bi))) (cloneByteArray arr bi (bj - bi))
    where !i' = I# i'#; !bi = leafOffset u i' pm arr; !bj = leafOffsetFrom u i' (I# j'#) bi pm arr
  (# Inner total h cs, i'#, j'# #) ->
    let !i' = I# i'#; !j' = I# j'#; !tot = count u total
     in case seekUnit u h (if u == Lines then i' else i' + 1) tot cs of
          (# ci#, befi# #) -> case seekUnit u h j' tot cs of
            (# cj#, befj# #) ->
              let !ci = I# ci#; !cj = I# cj#; !midCnt = cj - ci - 1
                  !il = i' - I# befi#; !jr = j' - I# befj#
                  !cL = indexChildren cs ci; !cR = indexChildren cs cj
               in case (# h == 1 && midCnt == 0, cL, cR #) of
                    (# True, Leaf pmL arrL, Leaf pmR arrR #)
                      | !bi <- leafOffset u il pmL arrL
                      , !bj <- leafOffset u jr pmR arrR
                      , !lenL <- packedBytes pmL - bi
                      , lenL > 0 && bj > 0 && lenL + bj <= maxChunk ->
                          let !mL = pmL - packMetrics (leafPrefixMetrics pmL arrL bi)
                              !mR = packMetrics (leafPrefixMetrics pmR arrR bj)
                           in Leaf (mL + mR) (concatSlices arrL bi lenL arrR 0 bj)
                    _ ->
                      let !l = dropRoot u il cL; !r = takeRoot u jr cR
                       in if midCnt <= 0
                            then appendNode l r
                            else
                              let !mid =
                                    if midCnt == 1
                                      then indexChildren cs (ci + 1)
                                      else let !cs' = cloneChildren cs (ci + 1) midCnt in Inner (sumMetrics h cs' 0 midCnt) h cs'
                               in appendNode (appendNode l mid) r

------------------------------------------------------------------------------
-- Fast single-leaf editing

byteOffsetAtNode :: Unit -> Int -> Node -> Int
byteOffsetAtNode !u !k root
  | k <= 0 = 0
  | beyondEnd u k (nodeMetrics root) = nodeBytes root
  | otherwise = go 0 k root
  where
    go !acc !j node = case node of
      Leaf pm arr -> acc + leafOffset u j pm arr
      Inner total h cs
        | u == Bytes -> case seekUnit Bytes h j (bytes total) cs of
            (# i#, bb# #) -> go (acc + I# bb#) (j - I# bb#) (indexChildren cs (I# i#))
        | otherwise -> case seekChild u h j total cs of
            (# i#, bb#, bc#, bu#, bl# #) ->
              let !bb = I# bb#
               in go (acc + bb) (j - count u (Metrics bb (I# bc#) (I# bu#) (I# bl#))) (indexChildren cs (I# i#))

roomy :: Result -> Int -> (# Result, Int# #)
roomy r (I# room) = (# r, room #)
{-# INLINE roomy #-}

editNode :: Int -> Unit -> Int -> Int -> ByteArray -> Int -> Int -> Node -> (# Result, Int# #)
editNode !least !u !k !d !src !soff !slen node = case node of
  Leaf pm arr
    | d > 0 && kj > packedUnit u pm -> (# None, 0# #)
    | slen <= 0 && bj <= bi -> (# None, 0# #)
    | size' < least || size' > 2 * maxChunk - 8 -> (# None, 0# #)
    | size' <= maxChunk -> roomy (One (Leaf pm' (spliceArray arr bi bj src soff slen))) (maxChunk - size')
    | otherwise ->
        let !cut = boundary (size' `quot` 2)
            boundary !at
              | isContByte (splicedByte arr bi bj src soff slen at) = boundary (at - 1)
              | otherwise = at
            !left = splicedSlice arr bi bj src soff slen 0 cut
            !pmL = packMetrics (leafSliceMetrics pm' left 0 cut)
         in roomy
              (Two (Leaf pmL left) (Leaf (pm' - pmL) (splicedSlice arr bi bj src soff slen cut size')))
              (maxChunk - max cut (size' - cut))
    where
      !size = packedBytes pm
      !kj = max 0 k + d
      !bi = leafOffset u k pm arr
      !bj = if d <= 0 then bi else leafOffsetFrom u (max 0 k) kj bi pm arr
      !size' = size - (bj - bi) + slen
      !kept = if bj > bi then pm - packMetrics (leafSliceMetrics pm arr bi (bj - bi)) else pm
      !pm' = kept + slicePacked src soff slen
  Inner m h cs -> case seekUnit u h k (count u m) cs of
    (# c#, bu# #) ->
      let !c = I# c#
          !old = indexChildren cs c
       in case editNode least u (k - I# bu#) d src soff slen old of
            (# None, _ #) -> (# None, 0# #)
            (# One new, room #) ->
              (# One (Inner (m <> (nodeMetrics new `subMetrics` nodeMetrics old)) h (replaceAt cs c new)), room #)
            (# Two x y, room #) ->
              (# fromChildren h (m <> ((nodeMetrics x <> nodeMetrics y) `subMetrics` nodeMetrics old)) (insert2 cs c x y), room #)

editRoot :: Unit -> Int -> Int -> Text -> Node -> (# Node, Int# #)
editRoot !u !i !j t@(TI.Text (A.ByteArray ba) off len) root =
  case editNode (if nodeHeight root == 0 then 0 else minChunk) u from (max 0 (j - from)) (ByteArray ba) off len root of
    (# One node, room #) -> (# node, room #)
    (# Two x y, room #) -> (# mkInner2 x y, room #)
    (# None, _ #)
      | bi < bj -> (# takeRoot Bytes bi root `appendNode` fromTextNode t `appendNode` dropRoot Bytes bj root, 0# #)
      | len <= 0 -> (# root, 0# #)
      | otherwise -> case splitRoot Bytes bi root of (# l, r #) -> (# l `appendNode` fromTextNode t `appendNode` r, 0# #)
      where
        !bi = byteOffsetAtNode u i root
        !bj = if j <= i then bi else byteOffsetAtNode u j root
  where
    !from = max 0 i

edited :: Unit -> Int -> Int -> Text -> Node -> Node
edited u i j t root = case editRoot u i j t root of (# root', _ #) -> root'
{-# INLINE edited #-}

------------------------------------------------------------------------------
-- Invariants

naiveMetrics :: ByteArray -> Metrics
naiveMetrics arr =
  let bs = [byteAt arr i | i <- [0 .. sizeofByteArray arr - 1]]
      cs = L.length (filter (not . isContByte) bs)
   in Metrics (L.length bs) cs (cs + L.length (filter (>= 0xF0) bs)) (L.length (filter (== 0x0A) bs))

invariantsNode :: Bool -> Node -> [String]
invariantsNode isRoot node = case node of
  Leaf pm arr ->
    let size = sizeofByteArray arr; m = unpackMetrics pm
     in [ "leaf too large: " ++ show size | size > maxChunk ]
          ++ [ "leaf too small: " ++ show size | not isRoot, size < minChunk ]
          ++ [ "leaf starts on continuation byte" | size > 0, isContByte (byteAt arr 0) ]
          ++ [ "leaf metrics mismatch: " ++ show m ++ " vs " ++ show (naiveMetrics arr) | m /= naiveMetrics arr ]
  Inner total h cs ->
    let n = sizeofChildren cs
        kids = [LazyNode (indexChildren cs i) | i <- [0 .. n - 1]]
     in [ "inner height < 1: " ++ show h | h < 1 ]
          ++ [ "inner child count out of bounds: " ++ show n | n > maxChildren || n < (if isRoot then 2 else minChildren) ]
          ++ [ "inner child height mismatch" | LazyNode k <- kids, nodeHeight k /= h - 1 ]
          ++ [ "inner total mismatch" | total /= mconcat [nodeMetrics k | LazyNode k <- kids] ]
          ++ concat [invariantsNode False k | LazyNode k <- kids]
