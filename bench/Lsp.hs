{-# LANGUAGE CPP #-}
{-# LANGUAGE OverloadedStrings #-}

-- | Language-server workloads (typing, completion prefix, rename, semantic
-- tokens, UTF-16/code-point conversion, line range reads).
module Lsp
  ( LspEnv (..)
  , mkLspEnv
  , lspBenchmarks
  , verifyLsp
  ) where

import Control.DeepSeq (NFData (..))
import Data.Char (isAlpha, isAlphaNum, ord)
import qualified Data.List as L
import Data.Text (Text)
import qualified Data.Text as T
import Data.Text.PicoRope (Metrics (..), Position (..), Rope, Unit (..))
import qualified Data.Text.PicoRope as Pico
import Rand (rands)
import Test.Tasty.Bench

#ifdef COMPARE_TEXT_ROPE
import qualified Data.Text.Rope as TR
import qualified Data.Text.Utf16.Rope as TR16
import qualified Data.Text.Utf16.Rope.Mixed as TRM
#endif

#ifdef COMPARE_NANO_ROPE
import qualified Data.Text.NanoRope as Nano
#endif

------------------------------------------------------------------------------
-- Document and traces

moduleText :: Int -> Text
moduleText n = T.concat (zipWith line [0 :: Int ..] (L.take n (rands 5)))
  where
    line i r =
      T.concat
        [ T.replicate (r `mod` 4) "  "
        , case r `mod` 7 of
            0 -> "import qualified Data.Map.Strict as Map"
            1 -> "  where go acc (x : xs) = go (acc <> render x) xs"
            2 -> ""
            _ -> T.concat ["let value", T.pack (show i), " = compute (arg", T.pack (show (r `mod` 1000)), ") Map.empty"]
        , case r `mod` 97 of
            0 -> " -- caf\233 \20013\25991 \128512"
            1 -> " -- na\239ve r\233sum\233"
            _ -> ""
        , "\n"
        ]

data Change = Change !Position !Position !Text

data Step = Step !Change !Position

instance NFData Change where
  rnf (Change _ _ t) = rnf t

instance NFData Step where
  rnf (Step c _) = rnf c

snippets :: [Text]
snippets =
  [ "\n  where\n    go acc (x : xs) = go (acc <> render x) xs\n    go acc [] = acc"
  , " -- TODO: na\239ve, see the r\233sum\233 \128512"
  , "\nimport qualified Data.Map.Strict as Map"
  , "\n    , fieldName :: !(Maybe Text)"
  , "\n\nhelper :: Monad m => Int -> m [Int]\nhelper n = traverse (pure . (+ 1)) [0 .. n]"
  , " <> mempty"
  , "\n  let result = fromMaybe defaultValue (Map.lookup key table)\n  pure result"
  ]

width16 :: Char -> Int
width16 c = if ord c > 0xFFFF then 2 else 1

utf16Length :: Text -> Int
utf16Length = T.foldl' (\n c -> n + width16 c) 0

typing :: Int -> Rope -> ([Step], Rope)
typing bursts rope0 = go bursts (rands 7) rope0
  where
    go :: Int -> [Int] -> Rope -> ([Step], Rope)
    go n (r1 : r2 : rs) rope
      | n > 0 =
          let line = r1 `mod` Pico.lineCount rope
              col = utf16Length (Pico.getLine line rope)
              steps = keys (T.unpack (snippets !! (r2 `mod` L.length snippets))) (1 :: Int) line col
              rope' = L.foldl' (\r (Step c _) -> picoApplyChange r c) rope steps
              (rest, final) = go (n - 1) rs rope'
           in (steps ++ rest, final)
    go _ _ rope = ([], rope)

    keys [] _ _ _ = []
    keys (c : cs) i line col
      | i `mod` 17 == 0 =
          Step (Change (Position line col) (Position line col) "x") (Position line (col + 1))
            : Step (Change (Position line col) (Position line (col + 1)) "") (Position line col)
            : keys (c : cs) (i + 1) line col
      | c == '\n' = Step (Change (Position line col) (Position line col) "\n") (Position (line + 1) 0) : keys cs (i + 1) (line + 1) 0
      | otherwise =
          let col' = col + width16 c
           in Step (Change (Position line col) (Position line col) (T.singleton c)) (Position line col') : keys cs (i + 1) line col'

renaming :: Int -> Text -> [Change]
renaming edits text =
  [ Change (Position l 2) (Position l 6) "renamedIdentifier"
  | l <- L.reverse (L.nub (L.sort [candidates !! (r `mod` L.length candidates) | r <- L.take edits (rands 11)]))
  ]
  where
    candidates = [l | (l, line) <- zip [0 ..] (T.lines text), T.length line >= 8, T.all (< '\x80') line]

data Token = Token !Int !Int !Int !Int

instance NFData Token where
  rnf !_ = ()

tokens :: Text -> [Token]
tokens text = concat (zipWith (\l -> go l 0 0) [0 ..] (T.lines text))
  where
    go l !col !col16 t =
      let (skipped, rest) = T.break (\c -> isAlpha c || c == '_') t
          (word, rest') = T.span (\c -> isAlphaNum c || c == '_' || c == '\'') rest
          from = col + T.length skipped
          from16 = col16 + utf16Length skipped
          to = from + T.length word
       in if T.null word
            then []
            else Token l from to from16 : go l to (from16 + utf16Length word) rest'

------------------------------------------------------------------------------
-- pico-rope

picoUtf16PosToBytes :: Position -> Rope -> Maybe Int
picoUtf16PosToBytes pos@(Position l c) str
  | reached line loc == c = Just (bytes loc)
  | uncurry reached (Pico.metricsAtLineAndPosition Utf16 (Position l (c + 1)) str) == c + 1 = Nothing
  | otherwise = Just (bytes loc)
  where
    (line, loc) = Pico.metricsAtLineAndPosition Utf16 pos str
    reached from m = utf16Units m - utf16Units from
{-# INLINE picoUtf16PosToBytes #-}

picoApplyChange :: Rope -> Change -> Rope
picoApplyChange str (Change start finish new)
  | start == finish = case picoUtf16PosToBytes start str of
      Nothing -> str
      Just i -> Pico.replace Bytes i i new str
  | otherwise = case picoUtf16PosToBytes finish str of
      Nothing -> str
      Just j -> case picoUtf16PosToBytes start str of
        Nothing -> str
        Just i -> Pico.replace Bytes (min i j) j new str
{-# INLINE picoApplyChange #-}

picoCompletionPrefix :: Rope -> Position -> Int
picoCompletionPrefix rope (Position l c)
  | l < lastLine || l == lastLine && not (T.null txt) =
      T.length (T.takeWhileEnd (\x -> isAlphaNum x || x == '.' || x == '_' || x == '\'') (T.take c txt))
  | otherwise = 0
  where
    lastLine = Pico.lineCount rope - 1
    txt = Pico.getLine l rope

picoReplay :: (Rope -> Position -> Int) -> Rope -> [Step] -> Int
picoReplay observe = go 0
  where
    go !acc !rope [] = acc + Pico.length Chars rope
    go !acc !rope (Step c cur : steps) =
      let rope' = picoApplyChange rope c
       in go (acc + observe rope' cur) rope' steps
{-# INLINE picoReplay #-}

picoSemanticTokensCursor :: Rope -> [Token] -> Int
picoSemanticTokensCursor rope = go 0 (Pico.cursor rope)
  where
    go !acc !_ [] = acc
    go !acc !cur (Token l from to _ : rest) =
      let !(line1, s1, cur1) = Pico.cursorMetricsAtLineAndPosition Chars (Position l from) cur
       in if newlines line1 == l && chars s1 - chars line1 == from
            then
              let !(line2, s2, cur2) = Pico.cursorMetricsAtLineAndPosition Chars (Position l to) cur1
               in if newlines line2 == l && chars s2 - chars line2 == to
                    then
                      let !ncs = utf16Units s1 - utf16Units line1
                          !nce = utf16Units s2 - utf16Units line2
                          !tok = Pico.cursorSliceText Bytes (bytes s1) (bytes s2) cur2
                       in go (acc + ncs + nce + T.length tok) cur2 rest
                    else go (acc - 1) cur2 rest
            else go (acc - 1) cur1 rest

picoSemanticTokensStateless :: Rope -> [Token] -> Int
picoSemanticTokensStateless rope = L.foldl' step 0
  where
    step !acc (Token l from to _) =
      let (line1, s1) = Pico.metricsAtLineAndPosition Chars (Position l from) rope
          (line2, s2) = Pico.metricsAtLineAndPosition Chars (Position l to) rope
       in if newlines line1 == l && chars s1 - chars line1 == from && newlines line2 == l && chars s2 - chars line2 == to
            then
              let !ncs = utf16Units s1 - utf16Units line1
                  !nce = utf16Units s2 - utf16Units line2
                  !tok = Pico.sliceText Bytes (bytes s1) (bytes s2) rope
               in acc + ncs + nce + T.length tok
            else acc - 1

picoConvertPosition :: Unit -> Unit -> Rope -> Position -> Maybe Position
picoConvertPosition from to text pos@(Position l c)
  | (line, loc) <- Pico.metricsAtLineAndPosition from pos text
  , newlines line == l
  , Pico.count from loc - Pico.count from line == c =
      Just (Position l (Pico.count to loc - Pico.count to line))
  | l < Pico.lineCount text =
      let lineStart = Pico.metricsAt Lines l text
          lineEnd = Pico.metricsAt Lines (l + 1) text
          target = Pico.count from lineStart + c
          loc = Pico.metricsAt from target text
       in if target <= Pico.count from lineEnd && Pico.count from loc == target
            then Just (Position l (Pico.count to loc - Pico.count to lineStart))
            else Nothing
  | otherwise = Nothing
{-# INLINE picoConvertPosition #-}

picoConvertPositionCursor :: Unit -> Unit -> Rope -> Pico.Cursor -> Position -> (Maybe Position, Pico.Cursor)
picoConvertPositionCursor from to rope cur pos@(Position l c) =
  let !(line, loc, cur') = Pico.cursorMetricsAtLineAndPosition from pos cur
   in if newlines line == l && Pico.count from loc - Pico.count from line == c
        then (Just (Position l (Pico.count to loc - Pico.count to line)), cur')
        else (picoConvertPosition from to rope pos, cur')
{-# INLINE picoConvertPositionCursor #-}

picoConvertPositionsCursor :: Rope -> [Position] -> Int
picoConvertPositionsCursor rope = go 0 (Pico.cursor rope)
  where
    go !acc !_ [] = acc
    go !acc !cur (p : ps) = case picoConvertPositionCursor Utf16 Chars rope cur p of
      (Just cp, cur1) -> case picoConvertPositionCursor Chars Utf16 rope cur1 cp of
        (Just (Position l c), cur2) -> go (acc + l + c) cur2 ps
        (Nothing, cur2) -> go (acc - 1) cur2 ps
      (Nothing, cur1) -> go (acc - 1) cur1 ps

picoConvertPositionsStateless :: Rope -> [Position] -> Int
picoConvertPositionsStateless rope = L.foldl' step 0
  where
    step !n p = case picoConvertPosition Utf16 Chars rope p of
      Just cp | Just (Position l c) <- picoConvertPosition Chars Utf16 rope cp -> n + l + c
      _ -> n - 1

picoReadLines :: Rope -> [Position] -> Int
picoReadLines rope = L.foldl' step 0
  where
    step !n (Position l _) =
      n
        + T.length (Pico.sliceText Lines l (l + 3) rope)
        + sum (map T.length (Pico.lines (Pico.slice Lines l (l + 3) rope)))

picoRename :: Rope -> [Change] -> Int
picoRename rope changes = T.length (Pico.toText (L.foldl' picoApplyChange rope changes))

------------------------------------------------------------------------------
-- nano-rope (optional)

#ifdef COMPARE_NANO_ROPE
toNanoPos :: Position -> Nano.Position
toNanoPos (Position l c) = Nano.Position l c
{-# INLINE toNanoPos #-}

nanoUtf16PosToBytes :: Position -> Nano.Rope -> Maybe Int
nanoUtf16PosToBytes pos@(Position l c) str
  | reached line loc == c = Just (Nano.bytes loc)
  | uncurry reached (Nano.metricsAtLineAndPosition Nano.Utf16 (Nano.Position l (c + 1)) str) == c + 1 = Nothing
  | otherwise = Just (Nano.bytes loc)
  where
    (line, loc) = Nano.metricsAtLineAndPosition Nano.Utf16 (toNanoPos pos) str
    reached from m = Nano.utf16Units m - Nano.utf16Units from
{-# INLINE nanoUtf16PosToBytes #-}

nanoApplyChange :: Nano.Rope -> Change -> Nano.Rope
nanoApplyChange str (Change start finish new)
  | start == finish = case nanoUtf16PosToBytes start str of
      Nothing -> str
      Just i -> Nano.replace Nano.Bytes i i new str
  | otherwise = case nanoUtf16PosToBytes finish str of
      Nothing -> str
      Just j -> case nanoUtf16PosToBytes start str of
        Nothing -> str
        Just i -> Nano.replace Nano.Bytes (min i j) j new str
{-# INLINE nanoApplyChange #-}

nanoCompletionPrefix :: Nano.Rope -> Position -> Int
nanoCompletionPrefix rope (Position l c)
  | l < lastLine || l == lastLine && not (T.null txt) =
      T.length (T.takeWhileEnd (\x -> isAlphaNum x || x == '.' || x == '_' || x == '\'') (T.take c txt))
  | otherwise = 0
  where
    lastLine = Nano.lineCount rope - 1
    txt = Nano.getLine l rope

nanoReplay :: (Nano.Rope -> Position -> Int) -> Nano.Rope -> [Step] -> Int
nanoReplay observe = go 0
  where
    go !acc !rope [] = acc + Nano.length Nano.Chars rope
    go !acc !rope (Step c cur : steps) =
      let rope' = nanoApplyChange rope c
       in go (acc + observe rope' cur) rope' steps
{-# INLINE nanoReplay #-}

nanoSemanticTokensCursor :: Nano.Rope -> [Token] -> Int
nanoSemanticTokensCursor rope = go 0 (Nano.cursor rope)
  where
    go !acc !_ [] = acc
    go !acc !cur (Token l from to _ : rest) =
      let !(line1, s1, cur1) = Nano.cursorMetricsAtLineAndPosition Nano.Chars (Nano.Position l from) cur
       in if Nano.newlines line1 == l && Nano.chars s1 - Nano.chars line1 == from
            then
              let !(line2, s2, cur2) = Nano.cursorMetricsAtLineAndPosition Nano.Chars (Nano.Position l to) cur1
               in if Nano.newlines line2 == l && Nano.chars s2 - Nano.chars line2 == to
                    then
                      let !ncs = Nano.utf16Units s1 - Nano.utf16Units line1
                          !nce = Nano.utf16Units s2 - Nano.utf16Units line2
                          !tok = Nano.cursorSliceText Nano.Bytes (Nano.bytes s1) (Nano.bytes s2) cur2
                       in go (acc + ncs + nce + T.length tok) cur2 rest
                    else go (acc - 1) cur2 rest
            else go (acc - 1) cur1 rest

nanoConvertPositionsCursor :: Nano.Rope -> [Position] -> Int
nanoConvertPositionsCursor rope = go 0 (Nano.cursor rope)
  where
    conv from to cur pos@(Nano.Position l c) =
      let !(line, loc, cur') = Nano.cursorMetricsAtLineAndPosition from pos cur
       in if Nano.newlines line == l && Nano.count from loc - Nano.count from line == c
            then (Just (Nano.Position l (Nano.count to loc - Nano.count to line)), cur')
            else (Nothing, cur')
    go !acc !_ [] = acc
    go !acc !cur (p : ps) = case conv Nano.Utf16 Nano.Chars cur (toNanoPos p) of
      (Just cp, cur1) -> case conv Nano.Chars Nano.Utf16 cur1 cp of
        (Just (Nano.Position l c), cur2) -> go (acc + l + c) cur2 ps
        (Nothing, cur2) -> go (acc - 1) cur2 ps
      (Nothing, cur1) -> go (acc - 1) cur1 ps

nanoReadLines :: Nano.Rope -> [Position] -> Int
nanoReadLines rope = L.foldl' step 0
  where
    step !n (Position l _) =
      n
        + T.length (Nano.sliceText Nano.Lines l (l + 3) rope)
        + sum (map T.length (Nano.lines (Nano.slice Nano.Lines l (l + 3) rope)))

nanoRename :: Nano.Rope -> [Change] -> Int
nanoRename rope changes = T.length (Nano.toText (L.foldl' nanoApplyChange rope changes))
#endif

------------------------------------------------------------------------------
-- text-rope (optional)

#ifdef COMPARE_TEXT_ROPE
trApplyChange :: TRM.Rope -> Change -> TRM.Rope
trApplyChange str (Change (Position sl sc) (Position fl fc) new) =
  case TRM.utf16SplitAtPosition (TR16.Position (fromIntegral fl) (fromIntegral fc)) str of
    Nothing -> str
    Just (before, after) -> case TRM.utf16SplitAtPosition (TR16.Position (fromIntegral sl) (fromIntegral sc)) before of
      Nothing -> str
      Just (before', _) -> before' <> TRM.fromText new <> after

trExtractLine :: TRM.Rope -> Word -> Maybe TRM.Rope
trExtractLine rope l
  | l <= TR16.posLine (TRM.utf16LengthAsPosition rope) =
      let (_, suffix) = TRM.splitAtLine l rope
          (prefix, _) = TRM.splitAtLine 1 suffix
       in Just prefix
  | otherwise = Nothing

trCodePointToUtf16 :: TRM.Rope -> Position -> Maybe Position
trCodePointToUtf16 rope (Position l c) = do
  lineRope <- trExtractLine rope (fromIntegral l)
  let cw = fromIntegral c
  if cw <= TRM.charLength lineRope
    then Just (Position l (fromIntegral (TRM.utf16Length (fst (TRM.charSplitAt cw lineRope)))))
    else Nothing

trUtf16ToCodePoint :: TRM.Rope -> Position -> Maybe Position
trUtf16ToCodePoint rope (Position l c) = do
  lineRope <- trExtractLine rope (fromIntegral l)
  let cw = fromIntegral c
  if cw <= TRM.utf16Length lineRope
    then Position l . fromIntegral . TRM.charLength . fst <$> TRM.utf16SplitAt cw lineRope
    else Nothing

trRangeLines :: TRM.Rope -> Int -> Int -> Text
trRangeLines rope lf lt =
  let (_, s1) = TRM.splitAtLine (fromIntegral lf) rope
      (s2, _) = TRM.splitAtLine (fromIntegral (lt - lf)) s1
   in TRM.toText s2

trTakeLineRange :: Int -> Int -> TRM.Rope -> [Text]
trTakeLineRange from to rope
  | to < from = []
  | otherwise = TRM.lines (fst (TRM.splitAtLine (fromIntegral (to - from + 1)) (snd (TRM.splitAtLine (fromIntegral from) rope))))

trCompletionPrefix :: TRM.Rope -> Position -> Int
trCompletionPrefix rope (Position l c) = case trTakeLineRange l l rope of
  curLine : _ -> T.length (T.takeWhileEnd (\x -> isAlphaNum x || x == '.' || x == '_' || x == '\'') (T.take c curLine))
  [] -> 0

trReplay :: (TRM.Rope -> Position -> Int) -> TRM.Rope -> [Step] -> Int
trReplay observe = go 0
  where
    go !acc !rope [] = acc + fromIntegral (TRM.charLength rope)
    go !acc !rope (Step c cur : steps) =
      let rope' = trApplyChange rope c
       in go (acc + observe rope' cur) rope' steps
{-# INLINE trReplay #-}

trSemanticTokens :: TRM.Rope -> [Token] -> Int
trSemanticTokens rope0 = go 0 rope0 (TR.Position 0 0) 0
  where
    go !acc !_ !_ !_ [] = acc
    go !acc !r !cur !col16 (Token l from to _ : rest) =
      let startPos = TR.Position (fromIntegral l) (fromIntegral from)
          endPos = TR.Position (fromIntegral l) (fromIntegral to)
       in case (sub startPos cur, sub endPos startPos) of
            (Just gapOff, Just tokOff) ->
              let (gapRope, afterGap) = TRM.charSplitAtPosition gapOff r
               in if TRM.charLengthAsPosition gapRope /= gapOff
                    then go (acc - 1) r cur col16 rest
                    else
                      let (tokRope, remains) = TRM.charSplitAtPosition tokOff afterGap
                       in if TRM.charLengthAsPosition tokRope /= tokOff
                            then go (acc - 1) r cur col16 rest
                            else
                              let gapTxt = TRM.toText gapRope
                                  tokTxt = TRM.toText tokRope
                                  !ncs = newCol col16 gapTxt
                                  !nce = newCol ncs tokTxt
                               in go (acc + ncs + nce + T.length tokTxt) remains endPos nce rest
            _ -> go (acc - 1) r cur col16 rest
    sub (TR.Position l1 c1) (TR.Position l2 c2)
      | l1 == l2 && c1 >= c2 = Just (TR.Position 0 (c1 - c2))
      | l1 > l2 = Just (TR.Position (l1 - l2) c1)
      | otherwise = Nothing
    newCol !n txt = case T.breakOnEnd "\n" txt of
      ("", nEnd) -> n + trUtf16Len nEnd
      (_, nEnd) -> trUtf16Len nEnd
    trUtf16Len = fromIntegral . TR16.length . TR16.fromText

trConvertPositions :: TRM.Rope -> [Position] -> Int
trConvertPositions rope = L.foldl' step 0
  where
    step !n p = case trUtf16ToCodePoint rope p of
      Just cp | Just (Position l c) <- trCodePointToUtf16 rope cp -> n + l + c
      _ -> n - 1

trReadLines :: TRM.Rope -> [Position] -> Int
trReadLines rope = L.foldl' step 0
  where
    step !n (Position l _) =
      n + T.length (trRangeLines rope l (l + 3)) + sum (map T.length (trTakeLineRange l (l + 2) rope))

trRename :: TRM.Rope -> [Change] -> Int
trRename rope changes = T.length (TRM.toText (L.foldl' trApplyChange rope changes))
#endif

------------------------------------------------------------------------------
-- Environment and benchmarks

data LspEnv = LspEnv
  { lspInitial :: !Rope
  , lspEdited :: !Rope
  , lspTyping :: ![Step]
  , lspRename :: ![Change]
  , lspTokens :: ![Token]
  , lspPositions :: ![Position]
  , lspLineReads :: ![Position]
#ifdef COMPARE_NANO_ROPE
  , lspInitialNano :: !Nano.Rope
  , lspEditedNano :: !Nano.Rope
#endif
#ifdef COMPARE_TEXT_ROPE
  , lspInitialTR :: !TRM.Rope
  , lspEditedTR :: !TRM.Rope
#endif
  }

instance NFData LspEnv where
  rnf e =
    rnf (lspInitial e)
      `seq` rnf (lspEdited e)
      `seq` rnf (lspTyping e)
      `seq` rnf (lspRename e)
      `seq` rnf (lspTokens e)
      `seq` rnf (lspPositions e)
      `seq` rnf (lspLineReads e)
#ifdef COMPARE_NANO_ROPE
      `seq` rnf (lspInitialNano e)
      `seq` rnf (lspEditedNano e)
#endif
#ifdef COMPARE_TEXT_ROPE
      `seq` rnf (lspInitialTR e)
      `seq` rnf (lspEditedTR e)
#endif

mkLspEnv :: Int -> LspEnv
mkLspEnv nLines =
  LspEnv
    { lspInitial = initial
    , lspEdited = edited
    , lspTyping = steps
    , lspRename = renaming 200 editedText
    , lspTokens = toks
    , lspPositions = [Position l col16 | Token l _ _ col16 <- L.take 20000 toks]
    , lspLineReads = [Position (r `mod` Pico.lineCount edited) 0 | r <- L.take 2000 (rands 13)]
#ifdef COMPARE_NANO_ROPE
    , lspInitialNano = Nano.fromText text
    , lspEditedNano = Nano.fromText editedText
#endif
#ifdef COMPARE_TEXT_ROPE
    , lspInitialTR = TRM.fromText text
    , lspEditedTR = TRM.fromText editedText
#endif
    }
  where
    text = moduleText nLines
    initial = Pico.fromText text
    (steps, edited) = typing 40 initial
    editedText = Pico.toText edited
    toks = tokens editedText

lspBenchmarks :: LspEnv -> [Benchmark]
lspBenchmarks e =
  [ bgroup
      "typing, edits alone"
      ( [bench "pico-rope" (whnf (picoReplay (\r _ -> r `seq` 1) (lspInitial e)) (lspTyping e))]
#ifdef COMPARE_NANO_ROPE
          ++ [bench "nano-rope" (whnf (nanoReplay (\r _ -> r `seq` 1) (lspInitialNano e)) (lspTyping e))]
#endif
#ifdef COMPARE_TEXT_ROPE
          ++ [bench "text-rope" (whnf (trReplay (\r _ -> r `seq` 1) (lspInitialTR e)) (lspTyping e))]
#endif
      )
  , bgroup
      "typing, completion prefix"
      ( [bench "pico-rope" (whnf (picoReplay picoCompletionPrefix (lspInitial e)) (lspTyping e))]
#ifdef COMPARE_NANO_ROPE
          ++ [bench "nano-rope" (whnf (nanoReplay nanoCompletionPrefix (lspInitialNano e)) (lspTyping e))]
#endif
#ifdef COMPARE_TEXT_ROPE
          ++ [bench "text-rope" (whnf (trReplay trCompletionPrefix (lspInitialTR e)) (lspTyping e))]
#endif
      )
  , bgroup
      "rename, 200 edits"
      ( [bench "pico-rope" (whnf (picoRename (lspEdited e)) (lspRename e))]
#ifdef COMPARE_NANO_ROPE
          ++ [bench "nano-rope" (whnf (nanoRename (lspEditedNano e)) (lspRename e))]
#endif
#ifdef COMPARE_TEXT_ROPE
          ++ [bench "text-rope" (whnf (trRename (lspEditedTR e)) (lspRename e))]
#endif
      )
  , bgroup
      "semantic tokens"
      ( [ bench "pico-rope" (whnf (picoSemanticTokensCursor (lspEdited e)) (lspTokens e))
        , bench "pico-rope (stateless)" (whnf (picoSemanticTokensStateless (lspEdited e)) (lspTokens e))
        ]
#ifdef COMPARE_NANO_ROPE
          ++ [bench "nano-rope" (whnf (nanoSemanticTokensCursor (lspEditedNano e)) (lspTokens e))]
#endif
#ifdef COMPARE_TEXT_ROPE
          ++ [bench "text-rope" (whnf (trSemanticTokens (lspEditedTR e)) (lspTokens e))]
#endif
      )
  , bgroup
      "position conversions"
      ( [ bench "pico-rope" (whnf (picoConvertPositionsCursor (lspEdited e)) (lspPositions e))
        , bench "pico-rope (stateless)" (whnf (picoConvertPositionsStateless (lspEdited e)) (lspPositions e))
        ]
#ifdef COMPARE_NANO_ROPE
          ++ [bench "nano-rope" (whnf (nanoConvertPositionsCursor (lspEditedNano e)) (lspPositions e))]
#endif
#ifdef COMPARE_TEXT_ROPE
          ++ [bench "text-rope" (whnf (trConvertPositions (lspEditedTR e)) (lspPositions e))]
#endif
      )
  , bgroup
      "reading lines"
      ( [bench "pico-rope" (whnf (picoReadLines (lspEdited e)) (lspLineReads e))]
#ifdef COMPARE_NANO_ROPE
          ++ [bench "nano-rope" (whnf (nanoReadLines (lspEditedNano e)) (lspLineReads e))]
#endif
#ifdef COMPARE_TEXT_ROPE
          ++ [bench "text-rope" (whnf (trReadLines (lspEditedTR e)) (lspLineReads e))]
#endif
      )
  ]

-- | Check that all compiled implementations produce identical checksums.
verifyLsp :: LspEnv -> [(String, Bool)]
verifyLsp e =
  [ ("semantic tokens (cursor vs stateless)", picoSem == picoSemS)
  , ("position conversions (cursor vs stateless)", picoConv == picoConvS)
  ]
#ifdef COMPARE_NANO_ROPE
    ++ [ ("typing vs nano-rope", picoTyp == nanoReplay (\r _ -> r `seq` 1) (lspInitialNano e) (lspTyping e))
       , ("completion vs nano-rope", picoComp == nanoReplay nanoCompletionPrefix (lspInitialNano e) (lspTyping e))
       , ("rename vs nano-rope", picoRen == nanoRename (lspEditedNano e) (lspRename e))
       , ("semantic tokens vs nano-rope", picoSem == nanoSemanticTokensCursor (lspEditedNano e) (lspTokens e))
       , ("positions vs nano-rope", picoConv == nanoConvertPositionsCursor (lspEditedNano e) (lspPositions e))
       , ("read lines vs nano-rope", picoLines == nanoReadLines (lspEditedNano e) (lspLineReads e))
       ]
#endif
#ifdef COMPARE_TEXT_ROPE
    ++ [ ("typing vs text-rope", picoTyp == trReplay (\r _ -> r `seq` 1) (lspInitialTR e) (lspTyping e))
       , ("completion vs text-rope", picoComp == trReplay trCompletionPrefix (lspInitialTR e) (lspTyping e))
       , ("rename vs text-rope", picoRen == trRename (lspEditedTR e) (lspRename e))
       , ("semantic tokens vs text-rope", picoSem == trSemanticTokens (lspEditedTR e) (lspTokens e))
       , ("positions vs text-rope", picoConv == trConvertPositions (lspEditedTR e) (lspPositions e))
       , ("read lines vs text-rope", picoLines == trReadLines (lspEditedTR e) (lspLineReads e))
       ]
#endif
  where
#if defined(COMPARE_NANO_ROPE) || defined(COMPARE_TEXT_ROPE)
    picoTyp = picoReplay (\r _ -> r `seq` 1) (lspInitial e) (lspTyping e)
    picoComp = picoReplay picoCompletionPrefix (lspInitial e) (lspTyping e)
    picoRen = picoRename (lspEdited e) (lspRename e)
    picoLines = picoReadLines (lspEdited e) (lspLineReads e)
#endif
    picoSem = picoSemanticTokensCursor (lspEdited e) (lspTokens e)
    picoSemS = picoSemanticTokensStateless (lspEdited e) (lspTokens e)
    picoConv = picoConvertPositionsCursor (lspEdited e) (lspPositions e)
    picoConvS = picoConvertPositionsStateless (lspEdited e) (lspPositions e)
