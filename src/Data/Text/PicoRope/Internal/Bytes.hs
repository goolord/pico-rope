{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedTuples #-}
{-# OPTIONS_HADDOCK hide #-}

-- |
-- Module      : Data.Text.PicoRope.Internal.Bytes
-- Copyright   : (c) 2026 goolord
-- License     : MIT
--
-- Byte array helpers and SWAR UTF-8 / UTF-16 / newline chunk scans.
module Data.Text.PicoRope.Internal.Bytes
  ( -- * Byte arrays
    ByteArray (..), MutableByteArray (..)
  , emptyByteArray, sizeofByteArray, byteAt, indexWord64
  , newByteArray, copyByteArray, copyByteArrayToPtr, cloneByteArray
  , compareByteArrays, runByteArray, viewSlice, chunkText
  , concatSlices, spliceArray, splicedByte, splicedSlice
    -- * UTF-8 and line scans
  , ChunkLine (..), isContByte, roundDownFrom, roundDown, roundUp
  , sliceCounts, lineSliceCounts, countNewlines
  , SwarConsts (..), swarConsts, byteSum16, asciiStep, utf8Step, scanZeroBased
  , findNewline, findNewlineBack
  , scanLines, scanLinesFrom, lineSpan, lineSpanBack
  , scanColumn, scanUnits, contentEnd
  ) where

import Control.Monad (when)
import Data.Array.Byte (ByteArray (..), MutableByteArray (..))
import Data.Bits (complement, countLeadingZeros, countTrailingZeros, unsafeShiftL, unsafeShiftR, xor, (.&.), (.|.))
import Data.Text (Text)
import qualified Data.Text as T
import qualified Data.Text.Array as A
import qualified Data.Text.Internal as TI
import GHC.ByteOrder (ByteOrder (..), targetByteOrder)
import GHC.Exts
  ( ByteArray#, Int (..), Int#, Ptr (..), compareByteArrays#, copyByteArray#, copyByteArrayToAddr#
  , indexWord64Array#, indexWord8Array#, indexWord8ArrayAsWord64#, isTrue#, newByteArray#, runRW#
  , sizeofByteArray#, uncheckedIShiftL#, uncheckedIShiftRA#, unsafeFreezeByteArray#
  , (+#), (-#), (<#), (<=#), (>=#)
  )
import GHC.IO (IO (..))
import GHC.ST (ST (..))
import GHC.Word (Word64 (..), Word8 (..))

------------------------------------------------------------------------------
-- Byte arrays

emptyByteArray :: ByteArray
emptyByteArray = runByteArray (newByteArray 0)
{-# NOINLINE emptyByteArray #-}

sizeofByteArray :: ByteArray -> Int
sizeofByteArray (ByteArray ba) = I# (sizeofByteArray# ba)
{-# INLINE sizeofByteArray #-}

byteAt :: ByteArray -> Int -> Word8
byteAt (ByteArray ba) (I# i) = W8# (indexWord8Array# ba i)
{-# INLINE byteAt #-}

-- | Unaligned 8-byte read at byte offset @i@ in host byte order.
indexWord64 :: ByteArray -> Int -> Word64
indexWord64 (ByteArray ba) (I# i) = W64# (indexWord8ArrayAsWord64# ba i)
{-# INLINE indexWord64 #-}

newByteArray :: Int -> ST s (MutableByteArray s)
newByteArray (I# n) = ST $ \s -> case newByteArray# n s of (# s', m #) -> (# s', MutableByteArray m #)
{-# INLINE newByteArray #-}

copyByteArray :: MutableByteArray s -> Int -> ByteArray -> Int -> Int -> ST s ()
copyByteArray (MutableByteArray dst) (I# d) (ByteArray src) (I# off) (I# len) =
  ST $ \s -> (# copyByteArray# src off dst d len s, () #)
{-# INLINE copyByteArray #-}

copyByteArrayToPtr :: Ptr Word8 -> ByteArray -> Int -> Int -> IO ()
copyByteArrayToPtr (Ptr addr) (ByteArray src) (I# off) (I# len) =
  IO $ \s -> (# copyByteArrayToAddr# src off addr len s, () #)
{-# INLINE copyByteArrayToPtr #-}

runByteArray :: (forall s. ST s (MutableByteArray s)) -> ByteArray
runByteArray (ST build) =
  case runRW# (\s -> case build s of (# s', MutableByteArray m #) -> unsafeFreezeByteArray# m s') of
    (# _, ba #) -> ByteArray ba
{-# INLINE runByteArray #-}

cloneByteArray :: ByteArray -> Int -> Int -> ByteArray
cloneByteArray !src !off !len
  | len <= 0 = emptyByteArray
  | otherwise = runByteArray $ do
      out <- newByteArray len
      copyByteArray out 0 src off len
      pure out
{-# INLINE cloneByteArray #-}

compareByteArrays :: ByteArray -> Int -> ByteArray -> Int -> Int -> Ordering
compareByteArrays (ByteArray a) (I# ia) (ByteArray b) (I# ib) (I# len) =
  compare (I# (compareByteArrays# a ia b ib len)) 0
{-# INLINE compareByteArrays #-}

viewSlice :: ByteArray -> Int -> Int -> Text
viewSlice (ByteArray ba) off len
  | len <= 0 = T.empty
  | otherwise = TI.Text (A.ByteArray ba) off len
{-# INLINE viewSlice #-}

chunkText :: ByteArray -> Text
chunkText arr = viewSlice arr 0 (sizeofByteArray arr)
{-# INLINE chunkText #-}

concatSlices :: ByteArray -> Int -> Int -> ByteArray -> Int -> Int -> ByteArray
concatSlices !a !offa !la !b !offb !lb = runByteArray $ do
  out <- newByteArray (la + lb)
  when (la > 0) $ copyByteArray out 0 a offa la
  when (lb > 0) $ copyByteArray out la b offb lb
  pure out
{-# NOINLINE concatSlices #-}

spliceArray :: ByteArray -> Int -> Int -> ByteArray -> Int -> Int -> ByteArray
spliceArray !arr !i !j !src !soff !slen = runByteArray $ do
  let !len = sizeofByteArray arr
  out <- newByteArray (len - (j - i) + slen)
  when (i > 0) $ copyByteArray out 0 arr 0 i
  when (slen > 0) $ copyByteArray out i src soff slen
  when (j < len) $ copyByteArray out (i + slen) arr j (len - j)
  pure out
{-# NOINLINE spliceArray #-}

splicedByte :: ByteArray -> Int -> Int -> ByteArray -> Int -> Int -> Int -> Word8
splicedByte !arr !i !j !src !soff !slen !at
  | at < i = byteAt arr at
  | at < i + slen = byteAt src (soff + at - i)
  | otherwise = byteAt arr (j + at - i - slen)
{-# INLINE splicedByte #-}

splicedSlice :: ByteArray -> Int -> Int -> ByteArray -> Int -> Int -> Int -> Int -> ByteArray
splicedSlice !arr !i !j !src !soff !slen !from !to = runByteArray $ do
  out <- newByteArray (to - from)
  let piece !start !end s !sOff =
        let !lo = max from start; !hi = min to end
         in when (lo < hi) $ copyByteArray out (lo - from) s (sOff + lo - start) (hi - lo)
  piece 0 i arr 0
  piece i (i + slen) src soff
  piece (i + slen) (sizeofByteArray arr - (j - i) + slen) arr j
  pure out
{-# NOINLINE splicedSlice #-}

------------------------------------------------------------------------------
-- SWAR UTF-8 and line scans

isContByte :: Word8 -> Bool
isContByte b = b .&. 0xC0 == 0x80
{-# INLINE isContByte #-}

lows, twos, highs, sevens, nls64 :: Word64
lows = 0x0101010101010101
twos = 0x0202020202020202
highs = 0x8080808080808080
sevens = 0x7F7F7F7F7F7F7F7F
nls64 = 0x0A0A0A0A0A0A0A0A

byteSum :: Word64 -> Int
byteSum m = fromIntegral ((m * lows) `unsafeShiftR` 56)
{-# INLINE byteSum #-}

-- | Sum eight 8-bit lanes (each <= 255) without 8-bit wraparound (0 .. 2040).
byteSum16 :: Word64 -> Int
byteSum16 m =
  let !s = (m .&. 0x00FF00FF00FF00FF) + ((m `unsafeShiftR` 8) .&. 0x00FF00FF00FF00FF)
   in fromIntegral ((s * 0x0001000100010001) `unsafeShiftR` 48)
{-# INLINE byteSum16 #-}

contBits :: Word64 -> Word64
contBits w = (w `unsafeShiftR` 7) .&. (complement w `unsafeShiftR` 6) .&. lows
{-# INLINE contBits #-}

fourBits :: Word64 -> Word64
fourBits w = let !t = w .&. (w `unsafeShiftL` 1) in ((t .&. (t `unsafeShiftL` 2)) .&. highs) `unsafeShiftR` 7
{-# INLINE fourBits #-}

-- | Non-zero iff @w@ contains @\\n@; lowest set bit is at @8*k + 7@ for the first @\\n@.
nlMaskFirst :: Word64 -> Word64
nlMaskFirst w = let !x = w `xor` nls64 in (x - lows) .&. complement x .&. highs
{-# INLINE nlMaskFirst #-}

-- | Borrow-free mask: bit @8*k + 7@ is set iff byte @k@ is @\\n@.
nlMask :: Word64 -> Word64
nlMask w = let !x = w `xor` nls64 in complement (((x .&. sevens) + sevens) .|. x) .&. highs
{-# INLINE nlMask #-}

nlBits :: Word64 -> Word64
nlBits w = nlMask w `unsafeShiftR` 7
{-# INLINE nlBits #-}

nonNlBits :: Word64 -> Word64
nonNlBits w = let !x = w `xor` nls64 in ((((x .&. sevens) + sevens) .|. x) .&. highs) `unsafeShiftR` 7
{-# INLINE nonNlBits #-}

asciiNonNlBits :: Word64 -> Word64
asciiNonNlBits w = (((w `xor` nls64) + sevens) .&. highs) `unsafeShiftR` 7
{-# INLINE asciiNonNlBits #-}

nlCount16 :: ByteArray -> Int -> Int
nlCount16 arr i = byteSum (nlBits (indexWord64 arr i) + nlBits (indexWord64 arr (i + 8)))
{-# INLINE nlCount16 #-}

-- | Return @(# chars, utf16Units, newlines #)@ for @len@ valid UTF-8 bytes at @off@.
sliceCounts :: ByteArray -> Int -> Int -> (# Int#, Int#, Int# #)
sliceCounts !arr !off !len
  | len <= 0 = (# 0#, 0#, 0# #)
  | len == 1 =
      let !b = byteAt arr off
       in if b < 0x80
            then let !(I# nl#) = fromEnum (b == 0x0A) in (# 1#, 1#, nl# #)
            else
              let !(I# c#) = 1 - fromEnum (isContByte b)
                  !(I# u#) = I# c# + fromEnum (b >= 0xF0)
               in (# c#, u#, 0# #)
  | otherwise = sliceCountsLoop arr off len
{-# INLINE sliceCounts #-}

-- | Opaque SWAR masks kept in registers across tight scanning loops.
data SwarConsts = SwarConsts {-# UNPACK #-} !Word64 {-# UNPACK #-} !Word64 {-# UNPACK #-} !Word64

swarConsts :: () -> SwarConsts
swarConsts () = SwarConsts highs sevens nls64
{-# NOINLINE swarConsts #-}

-- | Accumulate per-byte non-newline indicators for one pure-ASCII 'Word64'.
asciiStep :: Word64 -> Word64 -> Word64 -> Word64 -> Word64 -> Word64
asciiStep !hi !s7 !nl !nnAcc !w = nnAcc + ((((w `xor` nl) + s7) .&. hi) `unsafeShiftR` 7)
{-# INLINE asciiStep #-}

-- | Accumulate continuation, 4-byte lead, and non-newline indicators for one UTF-8 'Word64'.
utf8Step :: Word64 -> Word64 -> Word64 -> Word64 -> Word64 -> Word64 -> Word64 -> (# Word64, Word64, Word64 #)
utf8Step !hi !s7 !nl !cAcc !fAcc !nnAcc !w =
  let !t = w .&. (w `unsafeShiftL` 1)
      !c' = cAcc + (((w `xor` t) .&. hi) `unsafeShiftR` 7)
      !f' = fAcc + (((t .&. (t `unsafeShiftL` 2)) .&. hi) `unsafeShiftR` 7)
      !x = w `xor` nl
      !nn' = nnAcc + (((((x .&. s7) + s7) .|. x) .&. hi) `unsafeShiftR` 7)
   in (# c', f', nn' #)
{-# INLINE utf8Step #-}

-- | Batched 16-byte two-phase SWAR scan. Runs in a register-lean pure-ASCII loop
-- until the first non-ASCII word, then continues in the UTF-8 loop. Accumulates
-- per-lane counters up to 1920 bytes (<= 240 per byte lane) before reducing.
sliceCountsLoop :: ByteArray -> Int -> Int -> (# Int#, Int#, Int# #)
sliceCountsLoop !arr !off !len = case swarConsts () of
  SwarConsts !hi !s7 !nl
    | len > 1920 -> long hi s7 nl off 0 0 0
    | otherwise -> sliceCountsSmall hi s7 nl arr off len
  where
    !end = off + len
    long !hi !s7 !nl !i !c !u !l
      | i >= end = let !(I# c#) = c; !(I# u#) = u; !(I# l#) = l in (# c#, u#, l# #)
      | otherwise =
          let !n = min 1920 (end - i)
           in case sliceCountsSmall hi s7 nl arr i n of (# dc#, du#, dl# #) -> long hi s7 nl (i + n) (c + I# dc#) (u + I# du#) (l + I# dl#)
{-# NOINLINE sliceCountsLoop #-}

sliceCountsSmall :: Word64 -> Word64 -> Word64 -> ByteArray -> Int -> Int -> (# Int#, Int#, Int# #)
sliceCountsSmall !hi !s7 !nl !arr !off !len = goAscii off 0
  where
    !end = off + len
    goAscii !i !nnAcc
      | i + 16 <= end =
          let !w0 = indexWord64 arr i; !w1 = indexWord64 arr (i + 8)
           in if (w0 .|. w1) .&. hi == 0
                then goAscii (i + 16) (asciiStep hi s7 nl (asciiStep hi s7 nl nnAcc w0) w1)
                else sliceCountsUtf8 hi s7 nl arr off end len i nnAcc
      | otherwise = tailAscii8 i nnAcc
    tailAscii8 !i !nnAcc
      | i + 8 <= end =
          let !w = indexWord64 arr i
           in if w .&. hi == 0
                then tailAscii1 (i + 8) ((i + 8 - off) - byteSum16 (asciiStep hi s7 nl nnAcc w))
                else sliceCountsUtf8 hi s7 nl arr off end len i nnAcc
      | otherwise = tailAscii1 i ((i - off) - byteSum16 nnAcc)
    tailAscii1 !i !nls
      | i >= end = let !(I# len#) = len; !(I# l#) = nls in (# len#, len#, l# #)
      | otherwise =
          let !b = byteAt arr i
           in if b < 0x80
                then tailAscii1 (i + 1) (nls + fromEnum (b == 0x0A))
                else sliceCountsTail1 arr end len (i + 1) (fromEnum (isContByte b)) (fromEnum (b >= 0xF0)) nls
{-# NOINLINE sliceCountsSmall #-}

sliceCountsUtf8 :: Word64 -> Word64 -> Word64 -> ByteArray -> Int -> Int -> Int -> Int -> Word64 -> (# Int#, Int#, Int# #)
sliceCountsUtf8 !hi !s7 !nl !arr !off !end !len !i0 !nnAcc0 = go16 i0 0 0 nnAcc0
  where
    go16 !i !cAcc !fAcc !nnAcc
      | i + 16 <= end =
          let !w0 = indexWord64 arr i; !w1 = indexWord64 arr (i + 8)
           in if (w0 .|. w1) .&. hi == 0
                then go16 (i + 16) cAcc fAcc (asciiStep hi s7 nl (asciiStep hi s7 nl nnAcc w0) w1)
                else case utf8Step hi s7 nl cAcc fAcc nnAcc w0 of
                  (# c1, f1, n1 #) -> case utf8Step hi s7 nl c1 f1 n1 w1 of
                    (# c2, f2, n2 #) -> go16 (i + 16) c2 f2 n2
      | otherwise = go8 i (byteSum16 cAcc) (byteSum16 fAcc) ((i - off) - byteSum16 nnAcc)
    go8 !i !conts !fours !nls
      | i + 8 <= end =
          let !w = indexWord64 arr i
           in if w .&. hi == 0
                then sliceCountsTail1 arr end len (i + 8) conts fours (nls + 8 - byteSum (asciiStep hi s7 nl 0 w))
                else case utf8Step hi s7 nl 0 0 0 w of
                  (# c', f', n' #) -> sliceCountsTail1 arr end len (i + 8) (conts + byteSum c') (fours + byteSum f') (nls + 8 - byteSum n')
      | otherwise = sliceCountsTail1 arr end len i conts fours nls
{-# NOINLINE sliceCountsUtf8 #-}

sliceCountsTail1 :: ByteArray -> Int -> Int -> Int -> Int -> Int -> Int -> (# Int#, Int#, Int# #)
sliceCountsTail1 !arr !end !len = go1
  where
    go1 !i !conts !fours !nls
      | i >= end = let !(I# c#) = len - conts; !(I# u#) = len - conts + fours; !(I# l#) = nls in (# c#, u#, l# #)
      | otherwise =
          let !b = byteAt arr i
           in go1 (i + 1) (conts + fromEnum (isContByte b)) (fours + fromEnum (b >= 0xF0)) (nls + fromEnum (b == 0x0A))
{-# NOINLINE sliceCountsTail1 #-}

-- | Aligned 0-based scan for a newly allocated chunk of length @<= 1920@ using
-- word-indexed loads and hoisted SWAR masks.
scanZeroBased :: Word64 -> Word64 -> Word64 -> ByteArray# -> Int# -> (# Int#, Int#, Int# #)
scanZeroBased !hi !s7 !nl ba len = goAscii 0# 0
  where
    !wEnd = uncheckedIShiftRA# len 3#
    goAscii j !nnAcc
      | isTrue# (j +# 2# <=# wEnd) =
          let !w0 = W64# (indexWord64Array# ba j)
              !w1 = W64# (indexWord64Array# ba (j +# 1#))
           in if (w0 .|. w1) .&. hi == 0
                then goAscii (j +# 2#) (asciiStep hi s7 nl (asciiStep hi s7 nl nnAcc w0) w1)
                else scanZeroBasedUtf8 hi s7 nl ba len j wEnd nnAcc
      | isTrue# (j <# wEnd) =
          let !w = W64# (indexWord64Array# ba j)
           in if w .&. hi == 0
                then tailAscii1 (wEnd `uncheckedIShiftL#` 3#) (I# (wEnd `uncheckedIShiftL#` 3#) - byteSum16 (asciiStep hi s7 nl nnAcc w))
                else scanZeroBasedUtf8 hi s7 nl ba len j wEnd nnAcc
      | otherwise = tailAscii1 (j `uncheckedIShiftL#` 3#) (I# (j `uncheckedIShiftL#` 3#) - byteSum16 nnAcc)
    tailAscii1 i !nls
      | isTrue# (i >=# len) = let !(I# l#) = nls in (# len, len, l# #)
      | otherwise =
          let !b = W8# (indexWord8Array# ba i)
           in if b < 0x80
                then tailAscii1 (i +# 1#) (nls + fromEnum (b == 0x0A))
                else sliceCountsTail1 (ByteArray ba) (I# len) (I# len) (I# (i +# 1#)) (fromEnum (isContByte b)) (fromEnum (b >= 0xF0)) nls
{-# NOINLINE scanZeroBased #-}

scanZeroBasedUtf8 :: Word64 -> Word64 -> Word64 -> ByteArray# -> Int# -> Int# -> Int# -> Word64 -> (# Int#, Int#, Int# #)
scanZeroBasedUtf8 !hi !s7 !nl ba len j0 wEnd !nnAcc0 = go j0 0 0 nnAcc0
  where
    go j !cAcc !fAcc !nnAcc
      | isTrue# (j +# 2# <=# wEnd) =
          let !w0 = W64# (indexWord64Array# ba j)
              !w1 = W64# (indexWord64Array# ba (j +# 1#))
           in if (w0 .|. w1) .&. hi == 0
                then go (j +# 2#) cAcc fAcc (asciiStep hi s7 nl (asciiStep hi s7 nl nnAcc w0) w1)
                else case utf8Step hi s7 nl cAcc fAcc nnAcc w0 of
                  (# c1, f1, n1 #) -> case utf8Step hi s7 nl c1 f1 n1 w1 of
                    (# c2, f2, n2 #) -> go (j +# 2#) c2 f2 n2
      | isTrue# (j <# wEnd) =
          let !w = W64# (indexWord64Array# ba j)
           in if w .&. hi == 0
                then finish cAcc fAcc (asciiStep hi s7 nl nnAcc w)
                else case utf8Step hi s7 nl cAcc fAcc nnAcc w of
                  (# c', f', n' #) -> finish c' f' n'
      | otherwise = finish cAcc fAcc nnAcc
    finish !cAcc !fAcc !nnAcc =
      let !i = wEnd `uncheckedIShiftL#` 3#
       in sliceCountsTail1 (ByteArray ba) (I# len) (I# len) (I# i) (byteSum16 cAcc) (byteSum16 fAcc) (I# i - byteSum16 nnAcc)
{-# NOINLINE scanZeroBasedUtf8 #-}

-- | Return @(# chars, utf16Units #)@ for @len@ valid UTF-8 bytes without counting newlines.
lineSliceCounts :: ByteArray -> Int -> Int -> (# Int#, Int# #)
lineSliceCounts !arr !off !len = go8 off 0 0
  where
    !end = off + len
    go8 !i !conts !fours
      | i + 8 <= end =
          let !w = indexWord64 arr i
           in if w .&. highs == 0
                then go8 (i + 8) conts fours
                else go8 (i + 8) (conts + byteSum (contBits w)) (fours + byteSum (fourBits w))
      | otherwise = go1 i conts fours
    go1 !i !conts !fours
      | i >= end = let !(I# c#) = len - conts; !(I# u#) = len - conts + fours in (# c#, u# #)
      | otherwise =
          let !b = byteAt arr i
           in go1 (i + 1) (conts + fromEnum (isContByte b)) (fours + fromEnum (b >= 0xF0))
{-# NOINLINE lineSliceCounts #-}

countNewlines :: ByteArray -> Int -> Int -> Int
countNewlines !arr !off !len
  | len > 1920 = long off 0
  | otherwise = go16 off 0
  where
    !end = off + len
    long !i !acc
      | i >= end = acc
      | otherwise = let !n = min 1920 (end - i) in long (i + n) (acc + countNewlines arr i n)
    go16 !i !nAcc
      | i + 16 <= end =
          let !w0 = indexWord64 arr i; !w1 = indexWord64 arr (i + 8)
              !nn = if (w0 .|. w1) .&. highs == 0 then asciiNonNlBits w0 + asciiNonNlBits w1 else nonNlBits w0 + nonNlBits w1
           in go16 (i + 16) (nAcc + (twos - nn))
      | otherwise = go8 i (byteSum16 nAcc)
    go8 !i !n
      | i + 8 <= end =
          let !w = indexWord64 arr i
           in go8 (i + 8) (n + 8 - byteSum (if w .&. highs == 0 then asciiNonNlBits w else nonNlBits w))
      | otherwise = go1 i n
    go1 !i !n
      | i >= end = n
      | otherwise = go1 (i + 1) (n + fromEnum (byteAt arr i == 0x0A))
{-# NOINLINE countNewlines #-}

-- | Largest code point boundary @<= i@. Caller ensures a boundary exists at or before @i@.
roundDownFrom :: ByteArray -> Int -> Int
roundDownFrom !arr (I# i) = I# (go i)
  where
    go j
      | isContByte (byteAt arr (I# j)) = go (j -# 1#)
      | otherwise = j
{-# INLINE roundDownFrom #-}

roundDown :: ByteArray -> Int -> Int
roundDown arr i
  | i <= 0 = 0
  | i >= sizeofByteArray arr = sizeofByteArray arr
  | otherwise = roundDownFrom arr i

roundUp :: ByteArray -> Int -> Int
roundUp arr = go
  where
    !len = sizeofByteArray arr
    go !j
      | j >= len || not (isContByte (byteAt arr j)) = j
      | otherwise = go (j + 1)

-- | Offset of the first @\\n@ at or after @from@, or the chunk size.
findNewline :: ByteArray -> Int -> Int
findNewline !arr = go16
  where
    !len = sizeofByteArray arr
    go16 !i
      | i + 16 <= len =
          let !m0 = nlMaskFirst (indexWord64 arr i)
              !m1 = nlMaskFirst (indexWord64 arr (i + 8))
           in if m0 .|. m1 == 0
                then go16 (i + 16)
                else case targetByteOrder of
                  LittleEndian
                    | m0 /= 0 -> i + (countTrailingZeros m0 `unsafeShiftR` 3)
                    | otherwise -> i + 8 + (countTrailingZeros m1 `unsafeShiftR` 3)
                  BigEndian -> go1 i
      | otherwise = go8 i
    go8 !i
      | i + 8 <= len =
          let !m = nlMaskFirst (indexWord64 arr i)
           in if m == 0
                then go8 (i + 8)
                else case targetByteOrder of
                  LittleEndian -> i + (countTrailingZeros m `unsafeShiftR` 3)
                  BigEndian -> go1 i
      | otherwise = go1 i
    go1 !i
      | i >= len || byteAt arr i == 0x0A = i
      | otherwise = go1 (i + 1)
{-# NOINLINE findNewline #-}

-- | Offset of the last @\\n@ before @to@, or @-1@.
findNewlineBack :: ByteArray -> Int -> Int
findNewlineBack !arr = go16
  where
    go16 !i
      | i >= 16 =
          let !w1 = indexWord64 arr (i - 8)
              !w0 = indexWord64 arr (i - 16)
              !m1 = nlMaskFirst w1
              !m0 = nlMaskFirst w0
           in if m0 .|. m1 == 0
                then go16 (i - 16)
                else case targetByteOrder of
                  LittleEndian
                    | m1 /= 0 -> i - 1 - (countLeadingZeros (nlMask w1) `unsafeShiftR` 3)
                    | otherwise -> i - 9 - (countLeadingZeros (nlMask w0) `unsafeShiftR` 3)
                  BigEndian -> go1 i
      | otherwise = go8 i
    go8 !i
      | i >= 8 =
          let !w = indexWord64 arr (i - 8)
           in if nlMaskFirst w == 0
                then go8 (i - 8)
                else case targetByteOrder of
                  LittleEndian -> i - 1 - (countLeadingZeros (nlMask w) `unsafeShiftR` 3)
                  BigEndian -> go1 i
      | otherwise = go1 i
    go1 !i
      | i <= 0 = -1
      | byteAt arr (i - 1) == 0x0A = i - 1
      | otherwise = go1 (i - 1)
{-# NOINLINE findNewlineBack #-}

dropLowBits :: Int -> Word64 -> Word64
dropLowBits !r !m = if r <= 0 then m else dropLowBits (r - 1) (m .&. (m - 1))
{-# INLINE dropLowBits #-}

clearTopBit :: Word64 -> Word64
clearTopBit !m = m `xor` (0x8000000000000000 `unsafeShiftR` countLeadingZeros m)
{-# INLINE clearTopBit #-}

dropTopBits :: Int -> Word64 -> Word64
dropTopBits !r !m = if r <= 0 then m else dropTopBits (r - 1) (clearTopBit m)
{-# INLINE dropTopBits #-}

-- | Offset just after the @k@-th @\\n@ (@k >= 1@) starting at @from@, or the chunk size.
scanLinesFrom :: Int -> Int -> ByteArray -> Int
scanLinesFrom !k !from !arr
  | k <= 0 = from
  | otherwise = go16 from 0
  where
    !len = sizeofByteArray arr
    go16 !i !n
      | i + 16 <= len = let !c = nlCount16 arr i in if n + c < k then go16 (i + 16) (n + c) else go8 i n
      | otherwise = go8 i n
    go8 !i !n
      | i + 8 <= len =
          let !m = nlMask (indexWord64 arr i)
              !c = byteSum (m `unsafeShiftR` 7)
           in if n + c < k
                then go8 (i + 8) (n + c)
                else case targetByteOrder of
                  LittleEndian -> i + (countTrailingZeros (dropLowBits (k - n - 1) m) `unsafeShiftR` 3) + 1
                  BigEndian -> go1 i n
      | otherwise = go1 i n
    go1 !i !n
      | i >= len = len
      | byteAt arr i == 0x0A = if n + 1 == k then i + 1 else go1 (i + 1) (n + 1)
      | otherwise = go1 (i + 1) n
{-# NOINLINE scanLinesFrom #-}

scanLines :: Int -> ByteArray -> Int
scanLines k = scanLinesFrom k 0
{-# INLINE scanLines #-}

-- | Start and terminating @\\n@ byte offsets of a line within a chunk.
-- Missing endpoints equal the chunk size.
data ChunkLine = ChunkLine {-# UNPACK #-} !Int {-# UNPACK #-} !Int
  deriving (Eq, Show)

-- | Locate line @k@'s start and terminating @\\n@ in one forward pass.
lineSpan :: Int -> ByteArray -> ChunkLine
lineSpan !k !arr
  | k <= 0 = ChunkLine 0 (findNewline arr 0)
  | otherwise = go16 0 0
  where
    !len = sizeofByteArray arr
    go16 !i !n
      | i + 16 <= len = let !c = nlCount16 arr i in if n + c < k then go16 (i + 16) (n + c) else go8 i n
      | otherwise = go8 i n
    go8 !i !n
      | i + 8 <= len =
          let !m = nlMask (indexWord64 arr i)
              !c = byteSum (m `unsafeShiftR` 7)
           in if n + c < k
                then go8 (i + 8) (n + c)
                else case targetByteOrder of
                  LittleEndian ->
                    let !m1 = dropLowBits (k - n - 1) m
                        !from = i + (countTrailingZeros m1 `unsafeShiftR` 3) + 1
                        !m2 = m1 .&. (m1 - 1)
                        !lf = if m2 /= 0 then i + (countTrailingZeros m2 `unsafeShiftR` 3) else findNewline arr (i + 8)
                     in ChunkLine from lf
                  BigEndian -> go1 i n
      | otherwise = go1 i n
    go1 !i !n
      | i >= len = ChunkLine len len
      | byteAt arr i == 0x0A = if n + 1 == k then ChunkLine (i + 1) (findNewline arr (i + 1)) else go1 (i + 1) (n + 1)
      | otherwise = go1 (i + 1) n
{-# NOINLINE lineSpan #-}

-- | Locate the line terminated by the @r@-th @\\n@ from the end (@r >= 1@) in one backward pass.
lineSpanBack :: Int -> ByteArray -> ChunkLine
lineSpanBack !r !arr = go16 (sizeofByteArray arr) 0
  where
    go16 !i !n
      | i >= 16 = let !c = nlCount16 arr (i - 16) in if n + c < r then go16 (i - 16) (n + c) else go8 i n
      | otherwise = go8 i n
    go8 !i !n
      | i >= 8 =
          let !m = nlMask (indexWord64 arr (i - 8))
              !c = byteSum (m `unsafeShiftR` 7)
           in if n + c < r
                then go8 (i - 8) (n + c)
                else case targetByteOrder of
                  LittleEndian ->
                    let !m1 = dropTopBits (r - n - 1) m
                        !lf = i - 1 - (countLeadingZeros m1 `unsafeShiftR` 3)
                        !m2 = clearTopBit m1
                        !from = if m2 /= 0 then i - (countLeadingZeros m2 `unsafeShiftR` 3) else findNewlineBack arr (i - 8) + 1
                     in ChunkLine from lf
                  BigEndian -> go1 i n
      | otherwise = go1 i n
    go1 !i !n
      | i <= 0 = ChunkLine 0 0
      | byteAt arr (i - 1) == 0x0A = if n + 1 == r then ChunkLine (findNewlineBack arr (i - 1) + 1) (i - 1) else go1 (i - 1) (n + 1)
      | otherwise = go1 (i - 1) n
{-# NOINLINE lineSpanBack #-}

-- | Advance up to @k@ code points (or UTF-16 units when @wide@ is 'True') from
-- code point boundary @from@ within @[from, to)@, returning @(# endByte#, chars#, utf16# #)@.
scanColumn :: Bool -> Int -> ByteArray -> Int -> Int -> (# Int#, Int#, Int# #)
scanColumn !wide !k !arr !from !to
  | k <= 0 || from >= to = let !(I# f#) = from in (# f#, 0#, 0# #)
  | otherwise = go8 from 0 0 0
  where
    done !b !conts !fours =
      let !d = b - from
          !(I# b#) = b
          !(I# c#) = d - conts
          !(I# u#) = d - conts + fours
       in (# b#, c#, u# #)
    go8 !i !n !conts !fours
      | i + 8 <= to =
          let !w = indexWord64 arr i
           in if w .&. highs == 0
                then if n + 8 <= k then go8 (i + 8) (n + 8) conts fours else done (i + (k - n)) conts fours
                else
                  let !cb = byteSum (contBits w)
                      !fb = byteSum (fourBits w)
                      !step = if wide then 8 - cb + fb else 8 - cb
                   in if n + step <= k then go8 (i + 8) (n + step) (conts + cb) (fours + fb) else go1 i n conts fours
      | otherwise = go1 i n conts fours
    go1 !i !n !conts !fours
      | i >= to = done to conts fours
      | isContByte b = go1 (i + 1) n (conts + 1) fours
      | n + u > k = done i conts fours
      | otherwise = go1 (i + 1) (n + u) conts (fours + fromEnum is4)
      where
        !b = byteAt arr i
        !is4 = b >= 0xF0
        !u = if wide && is4 then 2 else 1
{-# NOINLINE scanColumn #-}

scanUnits :: Bool -> Int -> ByteArray -> Int -> Int -> Int
scanUnits !wide !k !arr !from !to
  | k <= 0 || from >= to = from
  | otherwise = go8 from 0
  where
    go8 !i !n
      | i + 8 <= to =
          let !w = indexWord64 arr i
           in if w .&. highs == 0
                then if n + 8 <= k then go8 (i + 8) (n + 8) else i + (k - n)
                else
                  let !step = if wide then 8 - byteSum (contBits w) + byteSum (fourBits w) else 8 - byteSum (contBits w)
                   in if n + step <= k then go8 (i + 8) (n + step) else go1 i n
      | otherwise = go1 i n
    go1 !i !n
      | i >= to = to
      | isContByte b = go1 (i + 1) n
      | n + u > k = i
      | otherwise = go1 (i + 1) (n + u)
      where
        !b = byteAt arr i
        !u = if wide && b >= 0xF0 then 2 else 1
{-# NOINLINE scanUnits #-}

-- | End of a line's content before a @\\n@ at @lf@, stripping a preceding @\\r@.
contentEnd :: ByteArray -> Int -> Int -> Int
contentEnd arr from lf = if lf > from && byteAt arr (lf - 1) == 0x0D then lf - 1 else lf
{-# INLINE contentEnd #-}
