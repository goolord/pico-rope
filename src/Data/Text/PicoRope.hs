{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE UnboxedTuples #-}
{-# LANGUAGE ViewPatterns #-}

-- |
-- Module      : Data.Text.PicoRope
-- Copyright   : (c) 2026 goolord
-- License     : MIT
--
-- Persistent UTF-8 text rope for editors and language servers.
--
-- Import qualified:
--
-- > import Data.Text.PicoRope (Rope, Unit (..), Position (..))
-- > import qualified Data.Text.PicoRope as Rope
--
-- Offsets are zero-based, clamped to the document, and rounded down to code
-- point boundaries. Ranges are half-open @[i, j)@. 'Chars' counts Unicode
-- code points. Only @\\n@ starts a new line.
module Data.Text.PicoRope
  ( -- * Rope
    Rope

    -- * Units and metrics
  , Unit (..)
  , Metrics (..)
  , count

    -- * Construction
  , empty
  , singleton
  , fromText
  , fromLazyText

    -- * Deconstruction
  , toText
  , toLazyText
  , toString
  , toChunks
  , foldrChunks
  , foldlChunks'
  , chunkAt

    -- * Output
  , hPutUtf8
  , writeFileUtf8

    -- * Queries
  , null
  , length
  , lineCount
  , metrics

    -- * Combining and breaking
  , append
  , splitAt
  , take
  , drop
  , slice
  , sliceText

    -- * Editing
  , insert
  , delete
  , replace

    -- * Lines
  , getLine
  , lines

    -- * Unit conversion
  , metricsAt
  , convert

    -- * Positions
  , Position (..)
  , splitAtPosition
  , metricsAtPosition
  , metricsAtLineAndPosition
  , metricsToPosition
  , offsetToPosition
  , positionToOffset

    -- * Read cursor
  , Cursor
  , cursor
  , cursorGetLine
  , cursorMetricsAtPosition
  , cursorMetricsAtLineAndPosition
  , cursorSliceText

    -- * Predicate search
  , splitWhere
  , metricsWhere

    -- * Diagnostics
  , height
  , invariants
  ) where

import Control.DeepSeq (NFData (..))
import qualified Data.List as L
import Data.String (IsString (..))
import Data.Text (Text)
import qualified Data.Text as T
import qualified Data.Text.Array as A
import qualified Data.Text.Internal as TI
import qualified Data.Text.Lazy as TL
import Data.Text.PicoRope.Internal.Bytes
import Data.Text.PicoRope.Internal.Query
import Data.Text.PicoRope.Internal.Tree
import GHC.Exts (Int (..))
import System.IO (Handle, IOMode (..), withBinaryFile)
import Prelude hiding (drop, getLine, length, lines, null, splitAt, take)

------------------------------------------------------------------------------
-- Representation and typing buffer

-- | Cached target leaf for an active typing burst.
data TypingFocus = TypingFocus
  { tfLeafBefore :: {-# UNPACK #-} !Metrics
  , tfLeafMetrics :: {-# UNPACK #-} !PackedMetrics
  , tfLeafArr :: {-# UNPACK #-} !ByteArray
  , tfLeafOff :: {-# UNPACK #-} !Int
  , tfStartMetrics :: {-# UNPACK #-} !Metrics
  }

-- | Persistent UTF-8 text rope.
data Rope
  = Settled
      Node
      !Unit
      {-# UNPACK #-} !Int
      {-# UNPACK #-} !Int
  | Typing
      LazyNode
      Node
      !TypingFocus
      !Unit
      {-# UNPACK #-} !Int
      {-# UNPACK #-} !ByteArray
      {-# UNPACK #-} !PackedMetrics
      {-# UNPACK #-} !Int

rootOf :: Rope -> Node
rootOf (Settled root _ _ _) = root
rootOf (Typing (LazyNode root) _ _ _ _ _ _ _) = root
{-# INLINE rootOf #-}

pattern Rope :: Node -> Rope
pattern Rope root <- (rootOf -> root)
  where
    Rope root = Settled root Bytes (-1) 0

{-# COMPLETE Rope #-}

locateFocus :: Unit -> Int -> Node -> TypingFocus
locateFocus !u !k = go mempty (max 0 k)
  where
    go !acc !j node = case node of
      Leaf pm arr ->
        let !b = leafOffset u j pm arr
         in TypingFocus acc pm arr b (acc <> leafPrefixMetrics pm arr b)
      Inner total h cs -> case seekChild u h j total cs of
        (# i#, bb#, bc#, bu#, bl# #) ->
          let !bef = Metrics (I# bb#) (I# bc#) (I# bu#) (I# bl#)
           in go (acc <> bef) (j - count u bef) (indexChildren cs (I# i#))
{-# NOINLINE locateFocus #-}

typingWith :: Node -> TypingFocus -> Unit -> Int -> ByteArray -> PackedMetrics -> Int -> Rope
typingWith base focus u start run typed room =
  let !bOff = bytes (tfStartMetrics focus)
      root = LazyNode (edited Bytes bOff bOff (chunkText run) base)
   in Typing root base focus u start run typed room
{-# INLINE typingWith #-}

typingNext :: Unit -> Int -> PackedMetrics -> Int
typingNext u start typed = start + packedLane (unitShift u) typed
{-# INLINE typingNext #-}

typingLineText :: Int -> LazyNode -> Node -> TypingFocus -> ByteArray -> PackedMetrics -> Text
typingLineText !l lazyRoot base focus run typed
  | l > newlines (nodeMetrics base) + rLines = T.empty
  | l < l0 = lineTextNode l base
  | l > l0 + vLines = lineTextNode (l - rLines) base
  | l == curLine && (curLine > l0 || bytes leafBefore == 0) && pLines < packedLines leafPm =
      let !fromP = if rLines == 0 && pLines > 0 then findNewlineBack leafArr leafOff + 1 else 0
          !toP = if rLines == 0 then leafOff else 0
          !fromR = if rLines == 0 then 0 else findNewlineBack run runSize + 1
          !lf = findNewline leafArr leafOff
       in joinLine3 leafArr fromP toP run fromR runSize leafArr leafOff lf
  | otherwise = case lazyRoot of LazyNode root -> lineTextNode l root
  where
    !leafBefore = tfLeafBefore focus
    !leafPm = tfLeafMetrics focus
    !leafArr = tfLeafArr focus
    !leafOff = tfLeafOff focus
    !runSize = sizeofByteArray run
    !l0 = newlines leafBefore
    !pLines = newlines (tfStartMetrics focus) - l0
    !rLines = packedLines typed
    !vLines = packedLines leafPm + rLines
    !curLine = l0 + pLines + rLines
{-# NOINLINE typingLineText #-}

typingLinePosition :: Bool -> Unit -> Int -> Int -> LazyNode -> Node -> TypingFocus -> ByteArray -> PackedMetrics -> Span
typingLinePosition !wanted !u !l0 !c lazyRoot base focus run typed
  | l < l0Leaf = linePositionNode wanted u l0 c base
  | l > l0Leaf + vLines = case linePositionNode wanted u (l - rLines) c base of
      Span s a -> Span (s <> runM) (a <> runM)
  | l == curLine && (curLine > l0Leaf || bytes leafBefore == 0) && pLines < packedLines leafPm = cursorSpan
  | otherwise = case lazyRoot of LazyNode root -> linePositionNode wanted u l0 c root
  where
    !l = max 0 l0
    !leafBefore = tfLeafBefore focus
    !leafPm = tfLeafMetrics focus
    !leafArr = tfLeafArr focus
    !leafOff = tfLeafOff focus
    !startM = tfStartMetrics focus
    !runM = unpackMetrics typed
    !runSize = sizeofByteArray run
    !l0Leaf = newlines leafBefore
    !pLines = newlines startM - l0Leaf
    !rLines = packedLines typed
    !vLines = packedLines leafPm + rLines
    !curLine = l0Leaf + pLines + rLines
    cursorSpan
      | u /= Lines && c == count u preM + count u midM && (lf > leafOff || runSize == fromR || byteAt run (runSize - 1) /= 0x0D) =
          Span lineStart curM
      | otherwise = cursorCol
      where
        !fromP = if rLines == 0 && pLines > 0 then findNewlineBack leafArr leafOff + 1 else 0
        !toP = if rLines == 0 then leafOff else 0
        !fromR = if rLines == 0 then 0 else findNewlineBack run runSize + 1
        !lf = findNewline leafArr leafOff
        !preM = if toP > fromP then sliceOfLine leafPm leafArr fromP toP else mempty
        !midM = if rLines == 0 then runM else sliceOfLine typed run fromR runSize
        !curM = startM <> runM
        !lineStart = curM `subMetrics` (preM <> midM)
        cursorCol
          | c <= 0 = Span lineStart lineStart
          | u == Lines = Span lineStart (lineStart <> preM <> segR <> sliceOfLine leafPm leafArr leafOff endS)
          | c < uP = Span lineStart (lineStart <> sliceOfLine leafPm leafArr fromP (columnOf u c leafPm leafArr fromP toP))
          | c < uP + uR = Span lineStart ((lineStart <> preM) <> sliceOfLine typed run fromR (columnOf u (c - uP) typed run fromR endR))
          | otherwise = Span lineStart ((lineStart <> preM <> segR) <> sliceOfLine leafPm leafArr leafOff (columnOf u (c - uP - uR) leafPm leafArr leafOff endS))
          where
            !endS = if lf > leafOff then contentEnd leafArr leafOff lf else leafOff
            !endR = if lf == leafOff && runSize > fromR then contentEnd run fromR runSize else runSize
            !segR = if endR == runSize then midM else sliceOfLine typed run fromR endR
            !uP = count u preM
            !uR = count u segR
{-# NOINLINE typingLinePosition #-}

typingMetricsAt :: Unit -> Int -> Node -> TypingFocus -> ByteArray -> PackedMetrics -> Metrics
typingMetricsAt !u !k base focus run typed
  | k <= 0 = mempty
  | k <= startU = metricsAtNode u k base
  | inRun =
      let !k' = k - startU
          !b = leafOffset u k' typed run
       in startM <> (if u == Lines then leafPrefixWithLines typed run b k' else leafPrefixMetrics typed run b)
  | otherwise = metricsAtNode u (k - runU) base <> unpackMetrics typed
  where
    !startM = tfStartMetrics focus
    !startU = count u startM
    !runU = packedLane (unitShift u) typed
    !inRun = if u == Lines then k <= startU + runU else k < startU + runU
{-# NOINLINE typingMetricsAt #-}

insertText :: Unit -> Int -> Text -> Rope -> Rope
insertText u i t@(TI.Text (A.ByteArray ba) off len) r = case r of
  Typing lazyRoot base focus ru start run typed room
    | len <= room && u /= Lines && matchesRun ru start focus typed ->
        let !tm = slicePacked src off len
         in typingWith base focus ru start (concatSlices run 0 (sizeofByteArray run) src off len) (typed + tm) (room - len)
    | otherwise -> case lazyRoot of
        LazyNode root -> settled root ru (typingNext ru start typed) room
  Settled root hu hint room -> settled root hu hint room
  where
    src = ByteArray ba
    matchesRun !ru !start !focus !typed
      | ru == u && typingNext ru start typed == i = True
      | otherwise =
          let !startM = tfStartMetrics focus
           in start == count ru startM && i == count u startM + packedLane (unitShift u) typed
    {-# INLINE matchesRun #-}
    settled root !hu !hint !room
      | hint == i && i >= 0 && hu == u && len <= min room maxPending =
          let !focus = locateFocus u i root
              !tm = slicePacked src off len
           in typingWith root focus u i (cloneByteArray src off len) tm (min room maxPending - len)
      | otherwise = case editRoot u i i t root of
          (# root', room' #) ->
            let !grown = count u (nodeMetrics root') - count u (nodeMetrics root)
             in Settled root' u (if u == Lines then -1 else max 0 i + grown) (I# room')

deleteRange :: Unit -> Int -> Int -> Rope -> Rope
deleteRange u i j r = case r of
  Typing _ base focus ru start run typed room
    | u /= Lines && start == count ru startM && j == startU + packedLane (unitShift u) typed && i >= startU ->
        let !size = sizeofByteArray run
            !keep = leafOffset u (i - startU) typed run
         in if keep <= 0
              then Settled base u startU (room + size)
              else
                let !typed' = typed - slicePacked run keep (size - keep)
                 in typingWith base focus ru start (cloneByteArray run 0 keep) typed' (room + size - keep)
    where
      !startM = tfStartMetrics focus
      !startU = count u startM
  _ -> Rope (edited u i j T.empty (rootOf r))

------------------------------------------------------------------------------
-- Instances

instance Eq Rope where
  Rope a == Rope b = nodeMetrics a == nodeMetrics b && compareNodes a b == EQ

instance Ord Rope where
  compare (Rope a) (Rope b) = compareNodes a b

instance Show Rope where
  showsPrec p = showsPrec p . toLazyText

instance Semigroup Rope where
  (<>) = append
  {-# INLINE (<>) #-}

instance Monoid Rope where
  mempty = empty
  {-# INLINE mempty #-}

instance IsString Rope where
  fromString = fromText . T.pack
  {-# INLINE fromString #-}

instance NFData Rope where
  rnf (Rope root) = go root
    where
      go Leaf{} = ()
      go (Inner _ _ cs) = children cs 0
      children cs !i
        | i >= sizeofChildren cs = ()
        | otherwise = go (indexChildren cs i) `seq` children cs (i + 1)

------------------------------------------------------------------------------
-- Construction

-- | The empty rope.
empty :: Rope
empty = Rope (emptyNode (# #))
{-# NOINLINE empty #-}

-- | Rope containing a single character.
singleton :: Char -> Rope
singleton = fromText . T.singleton
{-# INLINE singleton #-}

-- | /O(n)/. Build a rope from strict 'Text'.
fromText :: Text -> Rope
fromText t = Rope (fromTextNode t)
{-# INLINE fromText #-}

-- | /O(n)/. Build a rope from lazy 'TL.Text'.
fromLazyText :: TL.Text -> Rope
fromLazyText = TL.foldlChunks (\acc t -> acc <> fromText t) empty

------------------------------------------------------------------------------
-- Deconstruction

-- | /O(n)/. Flatten to strict 'Text'. Single-chunk ropes are zero-copy.
toText :: Rope -> Text
toText (Rope root) = sliceToText 0 (nodeBytes root) root

-- | /O(n)/. Convert to lazy 'TL.Text', sharing chunk buffers.
toLazyText :: Rope -> TL.Text
toLazyText = TL.fromChunks . toChunks

-- | /O(n)/. Decode to 'String'.
toString :: Rope -> String
toString = TL.unpack . toLazyText

-- | Non-empty chunk views in document order.
toChunks :: Rope -> [Text]
toChunks = foldrChunks (:) []

-- | Lazy right fold over non-empty chunks.
foldrChunks :: (Text -> b -> b) -> b -> Rope -> b
foldrChunks f z = \(Rope root) -> foldrNode (f . chunkText) z root
{-# INLINE foldrChunks #-}

-- | Strict left fold over non-empty chunks.
foldlChunks' :: (b -> Text -> b) -> b -> Rope -> b
foldlChunks' f z = \(Rope root) -> foldlNode' (\acc arr -> f acc (chunkText arr)) z root
{-# INLINE foldlChunks' #-}

-- | /O(log n)/. Zero-copy view of the remainder of the chunk at an offset.
chunkAt :: Unit -> Int -> Rope -> Text
chunkAt u k (Rope root) = chunkAtNode u k root

------------------------------------------------------------------------------
-- Output

-- | /O(n)/. Write raw UTF-8 bytes to a 'Handle' through a 32 KiB buffer.
hPutUtf8 :: Handle -> Rope -> IO ()
hPutUtf8 h (Rope root) = hPutUtf8Node h root

-- | /O(n)/. Write raw UTF-8 bytes to a file via 'hPutUtf8'.
writeFileUtf8 :: FilePath -> Rope -> IO ()
writeFileUtf8 path rope@(Rope _) = withBinaryFile path WriteMode (`hPutUtf8` rope)

------------------------------------------------------------------------------
-- Queries

-- | /O(1)/. True when empty.
null :: Rope -> Bool
null r = bytes (metrics r) == 0
{-# INLINE null #-}

-- | /O(1)/. Length in the given unit. For 'Lines', this is the number of @\\n@.
length :: Unit -> Rope -> Int
length u = count u . metrics
{-# INLINE length #-}

-- | /O(1)/. Number of lines (@length Lines r + 1@).
lineCount :: Rope -> Int
lineCount r = newlines (metrics r) + 1
{-# INLINE lineCount #-}

-- | /O(1)/. Total t'Metrics' of the rope.
metrics :: Rope -> Metrics
metrics (Settled root _ _ _) = nodeMetrics root
metrics (Typing _ base _ _ _ _ typed _) = nodeMetrics base <> unpackMetrics typed
{-# INLINE metrics #-}

------------------------------------------------------------------------------
-- Combining and breaking

-- | /O(log n)/. Concatenate two ropes.
append :: Rope -> Rope -> Rope
append (Rope l) (Rope r) = Rope (appendNode l r)

-- | /O(log n)/. Split at a clamped, code-point-aligned offset.
splitAt :: Unit -> Int -> Rope -> (Rope, Rope)
splitAt u k (Rope root) = case splitRoot u k root of
  (# l, r #) -> (Rope l, Rope r)

-- | /O(log n)/. Prefix before an offset.
take :: Unit -> Int -> Rope -> Rope
take u k (Rope root) = Rope (takeRoot u k root)

-- | /O(log n)/. Suffix from an offset.
drop :: Unit -> Int -> Rope -> Rope
drop u k (Rope root) = Rope (dropRoot u k root)

-- | /O(log n)/. Half-open sub-rope @[i, j)@.
slice :: Unit -> Int -> Int -> Rope -> Rope
slice u i j (Rope root)
  | j <= i || j <= 0 = empty
  | beyondEnd u j (nodeMetrics root) = Rope (dropRoot u i root)
  | otherwise = Rope (sliceNode u (max 0 i) j root)

-- | /O(log n + result bytes)/. Half-open range @[i, j)@ as strict 'Text'.
sliceText :: Unit -> Int -> Int -> Rope -> Text
sliceText u i j (Rope root)
  | j <= i || j <= 0 = T.empty
  | beyondEnd u j (nodeMetrics root) = sliceToText (byteOffsetAtNode u i root) (nodeBytes root) root
  | otherwise = sliceTextNode u (max 0 i) j root

------------------------------------------------------------------------------
-- Editing

-- | /O(log n + inserted bytes)/. Insert text at an offset. Consecutive
-- insertions at the cursor are buffered in /O(1)/ up to 128 bytes.
insert :: Unit -> Int -> Text -> Rope -> Rope
insert u i t r
  | T.null t = r
  | otherwise = insertText u i t r
{-# INLINE insert #-}

-- | /O(log n)/. Delete the half-open range @[i, j)@. Suffix deletions of
-- buffered typing run in /O(1)/.
delete :: Unit -> Int -> Int -> Rope -> Rope
delete u i j = replace u i j T.empty
{-# INLINE delete #-}

-- | /O(log n + inserted bytes)/. Replace @[i, j)@ with @t@. Inserts at @i@
-- when @j <= i@.
replace :: Unit -> Int -> Int -> Text -> Rope -> Rope
replace u i j t r
  | j <= i = insert u i t r
  | T.null t = deleteRange u i j r
  | otherwise = Rope (edited u i j t (rootOf r))

------------------------------------------------------------------------------
-- Lines

-- | /O(log n + line length)/. Zero-based line content without @\\r?\\n@.
getLine :: Int -> Rope -> Text
getLine l r
  | l < 0 = T.empty
  | otherwise = case r of
      Settled root _ _ _ -> lineTextNode l root
      Typing lazyRoot base focus _ _ run typed _ -> typingLineText l lazyRoot base focus run typed

-- | /O(n)/. Lines without @\\r?\\n@ terminators. Empty for an empty rope;
-- omits a trailing empty line after a final @\\n@.
lines :: Rope -> [Text]
lines (Rope root) = linesNode root

------------------------------------------------------------------------------
-- Unit conversion

-- | /O(log n)/. Prefix t'Metrics' at a clamped, code-point-aligned offset.
metricsAt :: Unit -> Int -> Rope -> Metrics
metricsAt u k (Settled root _ _ _) = metricsAtNode u k root
metricsAt u k (Typing _ base focus _ _ run typed _) = typingMetricsAt u k base focus run typed

-- | /O(log n)/. Convert an offset from unit @from@ to unit @to@.
convert :: Unit -> Unit -> Int -> Rope -> Int
convert from Bytes k (Settled root _ _ _) = byteOffsetAtNode from k root
convert from to k r = count to (metricsAt from k r)
{-# INLINE convert #-}

------------------------------------------------------------------------------
-- Positions

-- | /O(log n)/. Split at a zero-based line and column (column in unit @u@).
splitAtPosition :: Unit -> Position -> Rope -> (Rope, Rope)
splitAtPosition u pos r = splitAt Bytes (positionToOffset u Bytes pos r) r
{-# INLINE splitAtPosition #-}

-- | /O(log n)/. Prefix t'Metrics' at a clamped t'Position'.
metricsAtPosition :: Unit -> Position -> Rope -> Metrics
metricsAtPosition u (Position l c) (Settled root _ _ _) = case linePositionNode False u l c root of
  Span _ at -> at
metricsAtPosition u (Position l c) (Typing lazyRoot base focus _ _ run typed _) =
  case typingLinePosition False u l c lazyRoot base focus run typed of
    Span _ at -> at

-- | /O(log n)/. Prefix t'Metrics' of the line start and the position together.
metricsAtLineAndPosition :: Unit -> Position -> Rope -> (Metrics, Metrics)
metricsAtLineAndPosition u (Position l c) (Settled root _ _ _) = case linePositionNode True u l c root of
  Span line at -> (line, at)
metricsAtLineAndPosition u (Position l c) (Typing lazyRoot base focus _ _ run typed _) =
  case typingLinePosition True u l c lazyRoot base focus run typed of
    Span line at -> (line, at)
{-# INLINE metricsAtLineAndPosition #-}

-- | /O(log n)/. Position (column in unit @u@) for prefix t'Metrics' from this rope.
metricsToPosition :: Unit -> Metrics -> Rope -> Position
metricsToPosition u m (Rope root) = positionOfMetrics u m root

-- | /O(log n)/. Convert an offset in unit @from@ to a t'Position' with column in @to@.
offsetToPosition :: Unit -> Unit -> Int -> Rope -> Position
offsetToPosition from to k (Rope root) = positionAtNode from to k root

-- | /O(log n)/. Convert a t'Position' (column in @from@) to an offset in @to@.
positionToOffset :: Unit -> Unit -> Position -> Rope -> Int
positionToOffset from to pos r = count to (metricsAtPosition from pos r)
{-# INLINE positionToOffset #-}

------------------------------------------------------------------------------
-- Read cursor

-- | /O(log n)/. Create a read 'Cursor' positioned at the start of the rope.
cursor :: Rope -> Cursor
cursor (Rope root) = cursorNode root

-- | Like 'getLine', advancing the cursor.
cursorGetLine :: Int -> Cursor -> (Text, Cursor)
cursorGetLine l cur = case cursorGetLine' l cur of
  CursorText t cur' -> (t, cur')
{-# INLINE cursorGetLine #-}

-- | Like 'metricsAtPosition', advancing the cursor.
cursorMetricsAtPosition :: Unit -> Position -> Cursor -> (Metrics, Cursor)
cursorMetricsAtPosition u (Position l c) cur = case cursorLinePosition u l c cur of
  (# _, _, _, l1, b2, c2, u2, cur' #) -> (Metrics (I# b2) (I# c2) (I# u2) (I# l1), cur')
{-# INLINE cursorMetricsAtPosition #-}

-- | Like 'metricsAtLineAndPosition', advancing the cursor.
cursorMetricsAtLineAndPosition :: Unit -> Position -> Cursor -> (Metrics, Metrics, Cursor)
cursorMetricsAtLineAndPosition u (Position l c) cur = case cursorLinePosition u l c cur of
  (# b1, c1, u1, l1, b2, c2, u2, cur' #) ->
    (Metrics (I# b1) (I# c1) (I# u1) (I# l1), Metrics (I# b2) (I# c2) (I# u2) (I# l1), cur')
{-# INLINE cursorMetricsAtLineAndPosition #-}

-- | Like 'sliceText', returning a zero-copy view in /O(1)/ when a 'Bytes'
-- range lies inside the active leaf or cached two-leaf line.
cursorSliceText :: Unit -> Int -> Int -> Cursor -> Text
cursorSliceText = cursorSliceTextNode
{-# INLINE cursorSliceText #-}

------------------------------------------------------------------------------
-- Predicate search

-- | /O(log n)/. Split after the longest code-point-aligned prefix where a
-- monotone predicate is false.
splitWhere :: (Metrics -> Bool) -> Rope -> (Rope, Rope)
splitWhere p r = splitAt Bytes (bytes (metricsWhere p r)) r
{-# INLINE splitWhere #-}

-- | /O(log n)/. Prefix t'Metrics' at the split point chosen by 'splitWhere'.
metricsWhere :: (Metrics -> Bool) -> Rope -> Metrics
metricsWhere p (Rope root) = metricsWhereNode p root

------------------------------------------------------------------------------
-- Diagnostics

-- | Height of the underlying B-tree (0 for a single leaf).
height :: Rope -> Int
height (Rope root) = nodeHeight root

-- | Structural invariant violations; empty for every valid rope.
invariants :: Rope -> [String]
invariants rope = case rope of
  Settled root _ _ _ -> invariantsNode True root
  Typing (LazyNode root) base focus u start run typed room ->
    invariantsNode True root
      ++ map ("base: " ++) (invariantsNode True base)
      ++ [ "run size/room out of bounds"
         | sizeofByteArray run <= 0 || room < 0 || sizeofByteArray run + room > maxPending
         ]
      ++ [ "typing run by lines" | u == Lines ]
      ++ [ "negative typing start" | start < 0 ]
      ++ [ "focus start metrics mismatch" | tfStartMetrics focus /= metricsAtNode u start base ]
      ++ [ "focus leaf metrics mismatch" | unpackMetrics (tfLeafMetrics focus) /= naive (tfLeafArr focus) ]
      ++ [ "focus leaf offset mismatch"
         | tfLeafBefore focus <> leafPrefixMetrics (tfLeafMetrics focus) (tfLeafArr focus) (tfLeafOff focus) /= tfStartMetrics focus
         ]
      ++ [ "typing run metrics mismatch" | unpackMetrics typed /= naive run ]
      ++ [ "rope metrics mismatch" | metrics rope /= nodeMetrics root ]
  where
    naive arr =
      let bs = [byteAt arr i | i <- [0 .. sizeofByteArray arr - 1]]
          cs = L.length (filter (not . isContByte) bs)
       in Metrics (L.length bs) cs (cs + L.length (filter (>= 0xF0) bs)) (L.length (filter (== 0x0A) bs))
