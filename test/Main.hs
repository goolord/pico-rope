{-# OPTIONS_GHC -Wno-orphans #-}
{-# LANGUAGE OverloadedStrings #-}

-- | Model-based QuickCheck tests, instance laws, and SWAR scan checks.
-- Built with both 512-byte and 16-byte chunks; see pico-rope.cabal.
module Main (main) where

import Control.Exception (bracket)
import qualified Data.ByteString as B
import qualified Data.List as L
import Data.Maybe (fromMaybe)
import Data.Proxy (Proxy (..))
import Data.String (IsString (..))
import Data.Text (Text)
import qualified Data.Text as T
import qualified Data.Text.Array as A
import qualified Data.Text.Encoding as TE
import qualified Data.Text.Internal as TI
import qualified Data.Text.Lazy as TL
import Data.Text.PicoRope (Metrics (..), Position (..), Rope, Unit (..), height, invariants)
import qualified Data.Text.PicoRope as Rope
import Data.Text.PicoRope.Internal.Bytes
  ( ByteArray (..)
  , ChunkLine (..)
  , byteAt
  , cloneByteArray
  , countNewlines
  , findNewline
  , findNewlineBack
  , isContByte
  , lineSpan
  , scanLines
  , scanUnits
  , sizeofByteArray
  )
import Data.Text.PicoRope.Internal.Tree (maxChunk, sliceMetrics)
import Data.Text.Unsafe (dropWord8, takeWord8)
import Data.Word (Word8)
import System.Directory (getTemporaryDirectory, removeFile)
import System.IO (Handle, hClose, openBinaryTempFile)
import Test.QuickCheck.Classes.Base
  ( Laws (..)
  , commutativeMonoidLaws
  , eqLaws
  , monoidLaws
  , ordLaws
  , semigroupLaws
  , semigroupMonoidLaws
  , showLaws
  )
import Test.Tasty (TestTree, adjustOption, defaultMain, localOption, testGroup)
import Test.Tasty.QuickCheck

main :: IO ()
main =
  defaultMain $
    testGroup
      ("pico-rope, chunks of " ++ show maxChunk ++ " bytes")
      [ testGroup
          "conversions"
          [ testProperty "fromText / toText" prop_roundtrip
          , testProperty "fromText sliced offsets" prop_fromTextSliced
          , testProperty "lazy text" prop_lazy
          , testProperty "toChunks" prop_chunks
          , testProperty "chunkAt" prop_chunkAt
          , testProperty "hPutUtf8 / writeFileUtf8" prop_output
          , testProperty "output larger than buffer" (once prop_outputLarge)
          ]
      , testGroup
          "combining and breaking"
          [ testProperty "append" prop_append
          , testProperty "mconcat" prop_mconcat
          , testProperty "splitAt / take / drop" prop_splitAt
          , testProperty "slice / sliceText" prop_slice
          ]
      , testGroup
          "editing"
          [ testProperty "operation sequences" prop_ops
          , testProperty "typing and erasing at cursor" prop_typing
          , testProperty "consecutive keystrokes" prop_run
          , testProperty "branching from buffered rope" prop_branching
          , testProperty "insertions near buffered run" prop_nearRun
          , testProperty "reads and erasures through buffer" prop_typingReads
          ]
      , testGroup
          "units and positions"
          [ testProperty "metricsAt" prop_metricsAt
          , testProperty "convert" prop_convert
          , testProperty "metricsAtPosition / metricsAtLineAndPosition / splitAtPosition" prop_position
          , testProperty "offsetToPosition / metricsToPosition" prop_toPosition
          , testProperty "position round trip" prop_positionRoundtrip
          ]
      , testGroup
          "lines"
          [ testProperty "lines / lineCount" prop_lines
          , testProperty "getLine" prop_getLine
          ]
      , testGroup
          "cursor"
          [ testProperty "sorted and random positions" prop_cursorPositions
          , testProperty "sequential and random lines" prop_cursorLines
          , testProperty "sliceText" prop_cursorSlice
          ]
      , testGroup
          "predicate search"
          [ testProperty "splitWhere by unit" prop_splitWhereUnit
          , testProperty "splitWhere by weighted metrics" prop_splitWhereWeighted
          ]
      , testGroup
          "instances"
          [ testProperty "Eq ignores tree shape" prop_eq
          , testProperty "Ord agrees with Text" prop_ord
          , testProperty "Show agrees with Text" prop_show
          ]
      , testGroup
          "laws"
          [ testProperty "law generator coverage" prop_lawRopes
          , adjustOption (\(QuickCheckTests n) -> QuickCheckTests (max 500 n)) $
              lawsOf "Rope" $
                map ($ Proxy @Rope) [eqLaws, ordLaws, eqOrdLaws, semigroupLaws, monoidLaws, semigroupMonoidLaws, showLaws]
                  ++ [homomorphismLaws, isStringLaws]
          , lawsOf "Metrics" $ map ($ Proxy @Metrics) [semigroupLaws, monoidLaws, commutativeMonoidLaws, semigroupMonoidLaws]
          ]
      , testGroup
          "tall tree"
          [ localOption (QuickCheckTests 5) (testProperty "height >= 2" prop_big)
          ]
      , testGroup
          "chunk scans"
          [ testProperty "sliceMetrics / countNewlines" prop_scanMetrics
          , testProperty "findNewline" prop_scanNext
          , testProperty "findNewlineBack" prop_scanPrevious
          , testProperty "scanLines / lineSpan" prop_scanLine
          , testProperty "scanUnits" prop_scanUnits
          ]
      ]

------------------------------------------------------------------------------
-- Reference model

utf8Len, utf16Len :: Char -> Int
utf8Len c
  | c < '\x80' = 1
  | c < '\x800' = 2
  | c < '\x10000' = 3
  | otherwise = 4
utf16Len c = if c < '\x10000' then 1 else 2

naiveMetrics :: Text -> Metrics
naiveMetrics t =
  Metrics
    { bytes = sum (map utf8Len s)
    , chars = L.length s
    , utf16Units = sum (map utf16Len s)
    , newlines = L.length (filter (== '\n') s)
    }
  where
    s = T.unpack t

charsAt :: Unit -> Int -> Text -> Int
charsAt u k t
  | k <= 0 = 0
  | otherwise = case u of
      Chars -> min k (T.length t)
      Bytes -> fitting utf8Len
      Utf16 -> fitting utf16Len
      Lines -> case L.drop (k - 1) [i + 1 | (i, '\n') <- zip [0 ..] s] of
        p : _ -> p
        [] -> L.length s
  where
    s = T.unpack t
    fitting w = L.length (takeWhile (<= k) (drop 1 (scanl (+) 0 (map w s))))

charRange :: Unit -> Int -> Int -> Text -> (Int, Int)
charRange u i j t = (ni, if j <= i then ni else charsAt u j t)
  where
    ni = charsAt u i t

lineTable :: Text -> [(Int, Text)]
lineTable = go 0 . T.splitOn "\n"
  where
    go _ [] = []
    go s [final] = [(s, final)]
    go s (l : ls) = (s, fromMaybe l (T.stripSuffix "\r" l)) : go (s + T.length l + 1) ls

naiveLines :: Text -> [Text]
naiveLines t
  | T.null t || T.last t == '\n' = L.init table
  | otherwise = table
  where
    table = map snd (lineTable t)

charsAtPosition :: Unit -> Position -> Text -> Int
charsAtPosition u (Position l c) t = case L.drop (max 0 l) (lineTable t) of
  [] -> T.length t
  (s, content) : _ -> s + charsAt u c content

naivePosition :: Unit -> Int -> Text -> Position
naivePosition u n t = Position (T.count "\n" before) (Rope.count u (naiveMetrics column))
  where
    before = T.take n t
    column = T.takeWhileEnd (/= '\n') before

------------------------------------------------------------------------------
-- Generators

sizeFactor :: Int
sizeFactor = maxChunk `quot` 16

genPiece :: Gen String
genPiece =
  frequency
    [ (12, pure <$> elements "abcxyz ")
    , (3, pure "\n")
    , (1, pure "\r")
    , (1, pure "\r\n")
    , (2, pure <$> elements "\233\223\241")
    , (2, pure <$> elements "\8364\20013\12354")
    , (2, pure <$> elements "\128512\119070\127881")
    ]

genAsciiPiece :: Gen String
genAsciiPiece =
  frequency
    [ (12, pure <$> elements "abcxyz ")
    , (3, pure "\n")
    , (1, pure "\r\n")
    ]

genText :: Int -> Gen Text
genText n = do
  oneLine <- frequency [(4, pure False), (1, pure True)]
  piece <-
    frequency
      [ (3, pure genPiece)
      , (2, pure genAsciiPiece)
      , (1, pure (frequency [(40 * sizeFactor, genAsciiPiece), (1, genPiece)]))
      ]
  t <- T.pack . concat <$> vectorOf n piece
  pure (if oneLine then T.filter (/= '\n') t else t)

shrinkText :: Text -> [Text]
shrinkText t =
  [half | h > 0, half <- [T.take h t, T.drop h t]]
    ++ [T.take i t <> T.drop (i + 1) t | i <- [0 .. min 30 (n - 1)]]
  where
    n = T.length t
    h = n `quot` 2

newtype Doc = Doc Text
  deriving (Show)

instance Arbitrary Doc where
  arbitrary = do
    n <- frequency [(1, pure 0), (2, choose (0, 8)), (8, choose (0, 200 * sizeFactor))]
    Doc <$> genText n
  shrink (Doc t) = Doc <$> shrinkText t

newtype Snippet = Snippet Text
  deriving (Show)

instance Arbitrary Snippet where
  arbitrary = do
    n <- frequency [(4, choose (0, 3)), (2, choose (0, 40)), (1, choose (0, 80 * sizeFactor))]
    Snippet <$> genText n
  shrink (Snippet t) = Snippet <$> shrinkText t

instance Arbitrary Unit where
  arbitrary = elements [minBound .. maxBound]

newtype Offset = Offset Int
  deriving (Show)

instance Arbitrary Offset where
  arbitrary = Offset <$> choose (0, 1000)
  shrink (Offset k) = Offset <$> shrink k

resolve :: Unit -> Offset -> Text -> Int
resolve u (Offset k) t = k * (Rope.count u (naiveMetrics t) + 5) `quot` 1000 - 2

data Op
  = Insert Unit Offset Snippet
  | Delete Unit Offset Offset
  | Replace Unit Offset Offset Snippet
  | Append Snippet
  | Prepend Snippet
  | Take Unit Offset
  | Drop Unit Offset
  | Slice Unit Offset Offset
  | Rejoin Unit Offset
  | Typed Unit Offset [Snippet] Int
  deriving (Show)

instance Arbitrary Op where
  arbitrary =
    frequency
      [ (6, Insert <$> arbitrary <*> arbitrary <*> arbitrary)
      , (6, Delete <$> arbitrary <*> arbitrary <*> nearby)
      , (4, Replace <$> arbitrary <*> arbitrary <*> nearby <*> arbitrary)
      , (2, Append <$> arbitrary)
      , (2, Prepend <$> arbitrary)
      , (1, Take <$> arbitrary <*> arbitrary)
      , (1, Drop <$> arbitrary <*> arbitrary)
      , (1, Slice <$> arbitrary <*> arbitrary <*> arbitrary)
      , (3, Rejoin <$> arbitrary <*> arbitrary)
      , (4, Typed <$> arbitrary <*> arbitrary <*> resize 6 (listOf arbitrary) <*> choose (0, 4))
      ]
    where
      nearby = Offset <$> frequency [(5, choose (0, 20)), (1, choose (0, 1000))]
  shrink op = case op of
    Insert u i s -> Insert u i <$> shrink s
    Replace u i j s -> Delete u i j : (Replace u i j <$> shrink s)
    Append s -> Append <$> shrink s
    Prepend s -> Prepend <$> shrink s
    Typed u i ss erased -> [Typed u i ss' erased | ss' <- shrink ss] ++ [Typed u i ss 0 | erased > 0]
    _ -> []

range :: Unit -> Offset -> Offset -> Text -> ((Int, Int), (Int, Int))
range u i (Offset len) t = ((a, b), charRange u a b t)
  where
    a = resolve u i t
    b = a + len * (Rope.count u (naiveMetrics t) + 5) `quot` 1000

apply :: Op -> (Rope, Text) -> (Rope, Text)
apply op (r, t) = case op of
  Insert u i s -> let (r', t', _) = keystroke u (r, t, resolve u i t) s in (r', t')
  Delete u i j ->
    let ((a, b), (na, nb)) = range u i j t
     in (Rope.delete u a b r, T.take na t <> T.drop nb t)
  Replace u i j (Snippet s) ->
    let ((a, b), (na, nb)) = range u i j t
     in (Rope.replace u a b s r, T.take na t <> s <> T.drop nb t)
  Append (Snippet s) -> (r <> Rope.fromText s, t <> s)
  Prepend (Snippet s) -> (Rope.fromText s <> r, s <> t)
  Take u i ->
    let k = resolve u i t
     in (Rope.take u k r, T.take (charsAt u k t) t)
  Drop u i ->
    let k = resolve u i t
     in (Rope.drop u k r, T.drop (charsAt u k t) t)
  Slice u i j ->
    let ((a, b), (na, nb)) = range u i j t
     in (Rope.slice u a b r, T.take (nb - na) (T.drop na t))
  Rejoin u i ->
    let (a, b) = Rope.splitAt u (resolve u i t) r
     in (a <> b, t)
  Typed u i snippets erased ->
    let (r', t', cursor) = L.foldl' (keystroke u) (r, t, resolve u i t) snippets
        (na, nb) = charRange u (cursor - erased) cursor t'
     in (Rope.delete u (cursor - erased) cursor r', T.take na t' <> T.drop nb t')

keystroke :: Unit -> (Rope, Text, Int) -> Snippet -> (Rope, Text, Int)
keystroke u (r, t, cursor) (Snippet s) =
  (Rope.insert u cursor s r, T.take n t <> s <> T.drop n t, max 0 cursor + Rope.count u (naiveMetrics s))
  where
    n = charsAt u cursor t

data Edited = Edited Rope Text

instance Show Edited where
  show (Edited r t) = show t ++ " (height " ++ show (height r) ++ ")"

instance Arbitrary Edited where
  arbitrary = do
    Doc t <- arbitrary
    ops <- resize 8 (listOf arbitrary)
    pure (uncurry Edited (L.foldl' (flip apply) (Rope.fromText t, t) ops))
  shrink (Edited _ t) = [Edited (Rope.fromText t') t' | t' <- shrinkText t]

------------------------------------------------------------------------------
-- Properties

holds :: Rope -> Text -> Property
holds r t =
  conjoin
    [ counterexample "invariants" (invariants r === [])
    , counterexample "text" (Rope.toText r === t)
    , counterexample "metrics" (Rope.metrics r === naiveMetrics t)
    ]

prop_roundtrip :: Doc -> Property
prop_roundtrip (Doc t) = holds (Rope.fromText t) t

prop_fromTextSliced :: Doc -> Property
prop_fromTextSliced (Doc t) =
  forAll (choose (0, min 15 (T.length t))) $ \d ->
    forAll (choose (0, max 0 (T.length t - d))) $ \n ->
      let s = T.take n (T.drop d t)
       in holds (Rope.fromText s) s

prop_lazy :: [Doc] -> Property
prop_lazy docs =
  holds (Rope.fromLazyText lazy) (TL.toStrict lazy)
    .&&. Rope.toLazyText (Rope.fromLazyText lazy) === lazy
    .&&. Rope.toString (Rope.fromLazyText lazy) === TL.unpack lazy
  where
    lazy = TL.fromChunks [t | Doc t <- docs]

prop_chunks :: Edited -> Property
prop_chunks (Edited r t) =
  T.concat chunks === t
    .&&. counterexample "empty chunk" (not (any T.null chunks))
    .&&. counterexample "oversized chunk" (all ((<= maxChunk) . bytes . naiveMetrics) chunks)
    .&&. Rope.foldrChunks (\c n -> T.length c + n) 0 r === T.length t
    .&&. reverse (Rope.foldlChunks' (flip (:)) [] r) === chunks
  where
    chunks = Rope.toChunks r

prop_output :: Edited -> Property
prop_output (Edited r t) = ioProperty $ do
  (written, replaced) <- withTempFile $ \path h -> do
    B.hPut h "before "
    Rope.hPutUtf8 h r
    hClose h
    written <- B.readFile path
    Rope.writeFileUtf8 path r
    replaced <- B.readFile path
    pure (written, replaced)
  pure (written === "before " <> TE.encodeUtf8 t .&&. replaced === TE.encodeUtf8 t)

prop_outputLarge :: Property
prop_outputLarge = ioProperty $ do
  written <- withTempFile $ \path h -> do
    Rope.hPutUtf8 h (Rope.fromText t)
    hClose h
    B.readFile path
  pure (written == TE.encodeUtf8 t)
  where
    t = T.replicate 9000 "na\239ve \20013\25991 \128512\r\n"

withTempFile :: (FilePath -> Handle -> IO a) -> IO a
withTempFile act = do
  dir <- getTemporaryDirectory
  bracket
    (openBinaryTempFile dir "pico-rope.txt")
    (\(path, h) -> hClose h >> removeFile path)
    (uncurry act)

prop_chunkAt :: Edited -> Unit -> Offset -> Property
prop_chunkAt (Edited r t) u i =
  counterexample (show chunk) $
    (chunk `T.isPrefixOf` rest) .&&. (T.null chunk === T.null rest)
  where
    k = resolve u i t
    chunk = Rope.chunkAt u k r
    rest = T.drop (charsAt u k t) t

prop_append :: Edited -> Edited -> Property
prop_append (Edited a ta) (Edited b tb) = holds (a <> b) (ta <> tb)

prop_mconcat :: [Snippet] -> Property
prop_mconcat snippets =
  holds (mconcat (map Rope.fromText ts)) (T.concat ts)
    .&&. holds (L.foldl' (\acc t -> Rope.fromText t <> acc) mempty ts) (T.concat (reverse ts))
  where
    ts = [t | Snippet t <- snippets]

prop_splitAt :: Edited -> Unit -> Offset -> Property
prop_splitAt (Edited r t) u i =
  counterexample (show (u, k)) $
    holds a (T.take n t)
      .&&. holds b (T.drop n t)
      .&&. holds (Rope.take u k r) (T.take n t)
      .&&. holds (Rope.drop u k r) (T.drop n t)
  where
    k = resolve u i t
    n = charsAt u k t
    (a, b) = Rope.splitAt u k r

prop_slice :: Edited -> Unit -> Offset -> Offset -> Property
prop_slice (Edited r t) u i j =
  counterexample (show (u, a, b)) $
    holds (Rope.slice u a b r) expected .&&. Rope.sliceText u a b r === expected
  where
    ((a, b), (na, nb)) = range u i j t
    expected = T.take (nb - na) (T.drop na t)

prop_ops :: Doc -> [Op] -> Property
prop_ops (Doc t0) = go (1 :: Int) (Rope.fromText t0, t0)
  where
    go _ (r, t) [] = holds r t
    go i (r, t) (op : ops) =
      holds r t .&&. counterexample ("op " ++ show i) (go (i + 1) (apply op (r, t)) ops)

data Burst
  = Typing Text Int
  | Erasing Int
  deriving (Show)

instance Arbitrary Burst where
  arbitrary =
    oneof
      [ Typing <$> (choose (1, 3) >>= genText) <*> choose (1, 8 * sizeFactor)
      , Erasing <$> choose (1, 16 * sizeFactor)
      ]

prop_typing :: Doc -> Offset -> Property
prop_typing (Doc t0) start = forAll (resize 10 (listOf arbitrary)) $ \bursts ->
  let cursor = charsAt Chars (resolve Chars start t0) t0
   in go (Rope.fromText t0, t0, cursor) bursts
  where
    go (r, t, _) [] = holds r t
    go st@(r, t, _) (b : bs) = holds r t .&&. counterexample (show b) (go (burst b st) bs)
    burst (Typing s n) st = L.foldl' (\acc _ -> keystroke Chars acc (Snippet s)) st [1 .. n]
    burst (Erasing n) st = L.foldl' (\acc _ -> eraseOne acc) st [1 .. n]
    eraseOne st@(r, t, c)
      | c <= 0 = st
      | otherwise = (Rope.delete Chars (c - 1) c r, T.take (c - 1) t <> T.drop c t, c - 1)

prop_run :: Edited -> Unit -> Offset -> Property
prop_run (Edited r0 t0) u i = forAll (resize 12 (listOf arbitrary)) $ \snippets ->
  let steps = L.scanl (keystroke u) (r0, t0, resolve u i t0) snippets
      (unread, final, _) = L.foldl' (keystroke u) (r0, t0, resolve u i t0) snippets
   in counterexample (show (u, resolve u i t0)) $
        holds unread final .&&. conjoin [holds r t | (r, t, _) <- steps]

prop_nearRun :: Edited -> Unit -> Offset -> Property
prop_nearRun (Edited r0 t0) u i = forAll ((,) <$> key <*> key) $ \(s1, s2) ->
  let (r, t, _) = L.foldl' (keystroke u) (r0, t0, start) [Snippet "a", Snippet s1, Snippet s2]
      typed = Rope.count Bytes (naiveMetrics t) - Rope.count Bytes (naiveMetrics t0)
   in conjoin
        [ counterexample (show (u, start, k)) (holds (Rope.insert u k "-" r) (T.take n t <> "-" <> T.drop n t))
        | k <- [start - 1 .. start + typed + 1]
        , let n = charsAt u k t
        ]
  where
    start = resolve u i t0
    key = choose (1, 2) >>= genText

prop_branching :: Edited -> Offset -> Snippet -> Snippet -> Snippet -> Property
prop_branching (Edited r0 t0) i s1 s2 s3 =
  conjoin
    [ counterexample "branch a" (holds ra ta)
    , counterexample "branch b" (holds rb tb)
    , counterexample "erased" (holds rc tc)
    , counterexample "base" (holds r t)
    ]
  where
    start = charsAt Chars (resolve Chars i t0) t0
    (r, t, cursor) = L.foldl' (keystroke Chars) (r0, t0, start) [Snippet "ab", s1]
    (ra, ta, _) = keystroke Chars (r, t, cursor) s2
    (rb, tb, _) = keystroke Chars (r, t, cursor) s3
    rc = Rope.delete Chars (cursor - 1) cursor r
    tc = T.take (cursor - 1) t <> T.drop cursor t

prop_typingReads :: Edited -> Unit -> Offset -> Property
prop_typingReads (Edited r0 t0) u i =
  u /= Lines ==>
    forAll ((,,,) <$> resize 6 (listOf1 (choose (1, 3) >>= genText)) <*> choose (0, 3) <*> arbitrary <*> arbitrary) $
      \(pieces, delUnits, delUnit, qUnit) ->
        let start = resolve u i t0
            (r1, t1, cursor) = L.foldl' (keystroke u) (r0, t0, start) (Snippet "a" : map Snippet pieces)
            (r, t)
              | delUnits > 0 && delUnit /= Lines =
                  let curInDel = Rope.count delUnit (naiveMetrics (T.take (charsAt u cursor t1) t1))
                      (na, nb) = charRange delUnit (curInDel - delUnits) curInDel t1
                   in (Rope.delete delUnit (curInDel - delUnits) curInDel r1, T.take na t1 <> T.drop nb t1)
              | otherwise = (r1, t1)
            table = lineTable t
         in forAll ((,,) <$> genPosition t <*> choose (-1, L.length table + 1) <*> arbitrary) $ \(pos, l, off) ->
              let k = resolve qUnit off t
                  n = charsAtPosition qUnit pos t
                  (lineM, atM) = Rope.metricsAtLineAndPosition qUnit pos r
               in conjoin
                    [ counterexample "getLine" (Rope.getLine l r === (if l < 0 then "" else maybe "" snd (L.lookup l (zip [0 ..] table))))
                    , counterexample "metricsAt" (Rope.metricsAt qUnit k r === naiveMetrics (T.take (charsAt qUnit k t) t))
                    , counterexample "convert Bytes" (Rope.convert qUnit Bytes k r === bytes (naiveMetrics (T.take (charsAt qUnit k t) t)))
                    , counterexample "metricsAtPosition" (Rope.metricsAtPosition qUnit pos r === naiveMetrics (T.take n t))
                    , counterexample "metricsAtLineAndPosition line" (lineM === naiveMetrics (T.take (charsAt Lines (posLine pos) t) t))
                    , counterexample "metricsAtLineAndPosition at" (atM === naiveMetrics (T.take n t))
                    , counterexample "positionToOffset Bytes" (Rope.positionToOffset qUnit Bytes pos r === bytes (naiveMetrics (T.take n t)))
                    , holds r t
                    ]

prop_metricsAt :: Edited -> Unit -> Offset -> Property
prop_metricsAt (Edited r t) u i =
  counterexample (show (u, k)) $
    Rope.metricsAt u k r === naiveMetrics (T.take (charsAt u k t) t)
  where
    k = resolve u i t

prop_convert :: Edited -> Unit -> Unit -> Offset -> Property
prop_convert (Edited r t) from to i =
  counterexample (show (from, to, k)) $
    Rope.convert from to k r === Rope.count to (naiveMetrics (T.take (charsAt from k t) t))
  where
    k = resolve from i t

genPosition :: Text -> Gen Position
genPosition t =
  Position
    <$> choose (-1, T.count "\n" t + 1)
    <*> frequency [(6, choose (-1, 12)), (2, choose (0, 40 * sizeFactor)), (1, pure maxBound)]

prop_position :: Edited -> Unit -> Property
prop_position (Edited r t) u = forAll (genPosition t) $ \pos ->
  let n = charsAtPosition u pos t
      (a, b) = Rope.splitAtPosition u pos r
      (line, at) = Rope.metricsAtLineAndPosition u pos r
   in Rope.metricsAtPosition u pos r === naiveMetrics (T.take n t)
        .&&. at === naiveMetrics (T.take n t)
        .&&. line === naiveMetrics (T.take (charsAt Lines (posLine pos) t) t)
        .&&. Rope.toText a === T.take n t
        .&&. Rope.toText b === T.drop n t
        .&&. Rope.positionToOffset u Chars pos r === n

prop_toPosition :: Edited -> Unit -> Unit -> Offset -> Property
prop_toPosition (Edited r t) from to i =
  counterexample (show (from, to, k)) $
    Rope.offsetToPosition from to k r === expected
      .&&. Rope.metricsToPosition to (Rope.metricsAt from k r) r === expected
  where
    k = resolve from i t
    expected = naivePosition to (charsAt from k t) t

prop_positionRoundtrip :: Edited -> Unit -> Unit -> Offset -> Property
prop_positionRoundtrip (Edited r t) u via i =
  via /= Lines && not insideTerminator ==>
    Rope.offsetToPosition via u (Rope.positionToOffset u via pos r) r === pos
  where
    n = charsAt Chars (resolve Chars i t) t
    pos = naivePosition u n t
    insideTerminator = T.take 1 (T.drop n t) == "\n" && T.takeEnd 1 (T.take n t) == "\r"

prop_lines :: Edited -> Property
prop_lines (Edited r t) =
  Rope.lines r === naiveLines t
    .&&. Rope.lineCount r === T.count "\n" t + 1
    .&&. Rope.length Lines r === T.count "\n" t

prop_getLine :: Edited -> Property
prop_getLine (Edited r t) = forAll (choose (-1, L.length table + 1)) $ \l ->
  Rope.getLine l r === (if l < 0 then "" else maybe "" snd (L.lookup l (zip [0 ..] table)))
  where
    table = lineTable t

prop_cursorPositions :: Edited -> Property
prop_cursorPositions (Edited r t) =
  forAll (listOf ((,) <$> arbitrary <*> genPosition t)) $ \qs ->
    let sorted = L.sortOn snd qs
     in counterexample "sorted" (checkSeq sorted)
          .&&. counterexample "random" (checkSeq qs)
  where
    checkSeq = snd . L.foldl' step (Rope.cursor r, property True)
    step (cur, acc) (u, pos) =
      let (l1, a1, cur1) = Rope.cursorMetricsAtLineAndPosition u pos cur
          (a2, cur2) = Rope.cursorMetricsAtPosition u pos cur1
          (el, ea) = Rope.metricsAtLineAndPosition u pos r
          tok = Rope.cursorSliceText Bytes (bytes el) (bytes ea) cur2
          etok = Rope.sliceText Bytes (bytes el) (bytes ea) r
       in ( cur2
          , acc
              .&&. counterexample (show (u, pos)) ((l1, a1) === (el, ea))
              .&&. counterexample (show (u, pos)) (a2 === ea)
              .&&. counterexample ("slice " ++ show (u, pos)) (tok === etok)
          )

prop_cursorLines :: Edited -> Property
prop_cursorLines (Edited r t) =
  forAll (listOf (choose (-1, n + 1))) $ \randLines ->
    counterexample "sequential" (checkSeq ([-1 .. n + 1] ++ [0 .. n]))
      .&&. counterexample "random" (checkSeq randLines)
  where
    n = T.count "\n" t
    checkSeq = snd . L.foldl' step (Rope.cursor r, property True)
    step (cur, acc) l =
      let (line, cur') = Rope.cursorGetLine l cur
       in (cur', acc .&&. counterexample (show l) (line === Rope.getLine l r))

prop_cursorSlice :: Edited -> Unit -> Offset -> Offset -> Property
prop_cursorSlice (Edited r t) u i j =
  forAll (genPosition t) $ \pos ->
    let (_, cur) = Rope.cursorMetricsAtPosition Chars pos (Rope.cursor r)
        a = resolve u i t
        b = resolve u j t
     in counterexample (show (pos, u, a, b)) $
          Rope.cursorSliceText u a b cur === Rope.sliceText u a b r

longestPrefix :: (Text -> Bool) -> Text -> Int
longestPrefix p t = L.length (takeWhile (not . p) (drop 1 (T.inits t)))

prop_splitWhereUnit :: Edited -> Unit -> Offset -> Property
prop_splitWhereUnit (Edited r t) u i =
  u /= Lines ==>
    Rope.metricsWhere (\m -> Rope.count u m > k) r === Rope.metricsAt u k r
  where
    k = max 0 (resolve u i t)

prop_splitWhereWeighted :: Edited -> Offset -> Property
prop_splitWhereWeighted (Edited r t) (Offset k) =
  counterexample (show limit) $
    holds a (T.take n t) .&&. holds b (T.drop n t)
  where
    weight m = bytes m + 3 * newlines m + utf16Units m
    whole = weight (naiveMetrics t)
    limit = k * (whole + 5) `quot` 1000 - 2
    (a, b) = Rope.splitWhere (\m -> weight m > limit) r
    n = longestPrefix (\p -> weight (naiveMetrics p) > limit) t

prop_eq :: Edited -> Property
prop_eq (Edited r t) =
  r === Rope.fromText t
    .&&. compare r (Rope.fromText t) === EQ
    .&&. (r /= Rope.fromText (t <> "!")) === True
    .&&. (r == Rope.fromText swapped) === (t == swapped)
  where
    swapped = T.map (\c -> case c of 'a' -> 'b'; 'b' -> 'a'; _ -> c) t

prop_ord :: Edited -> Edited -> Offset -> Property
prop_ord (Edited a ta) (Edited b tb) i =
  compare a b === compare ta tb
    .&&. (a == b) === (ta == tb)
    .&&. compare a (Rope.fromText grafted) === compare ta grafted
  where
    grafted = T.take (resolve Chars i ta) ta <> tb

prop_show :: Edited -> Property
prop_show (Edited r t) = show r === show t

------------------------------------------------------------------------------
-- Laws

lawsOf :: String -> [Laws] -> TestTree
lawsOf name sets =
  testGroup name [testGroup cls [testProperty law p | (law, p) <- properties] | Laws cls properties <- sets]

lawTexts :: [(Int, Text)]
lawTexts =
  [ (1, "")
  , (3, stem <> "xyz")
  , (2, stem <> "xzy")
  , (2, stem <> "xyz\128512")
  , (2, T.replicate 8 stem <> "xyz")
  , (1, T.replicate 8 stem <> "xzy")
  ]
  where
    stem = T.take (2 * maxChunk) (T.replicate maxChunk "ab\nc\233 \8364\r\n\128512xyz")

ropeOf :: Text -> Gen Rope
ropeOf t =
  oneof
    [ pure (Rope.fromText t)
    , do
        cuts <- L.sort <$> resize 6 (listOf (choose (0, n)))
        pure (mconcat [Rope.fromText (T.take (j - i) (T.drop i t)) | (i, j) <- zip (0 : cuts) (cuts ++ [n])])
    , do
        k <- choose (max 0 (n - 8 * sizeFactor), n)
        pure (L.foldl' (\r (i, c) -> Rope.insert Chars i (T.singleton c) r) (Rope.fromText (T.take k t)) (zip [k ..] (T.unpack (T.drop k t))))
    , do
        i <- choose (0, n)
        j <- choose (i, n)
        pure (Rope.insert Chars i (T.take (j - i) (T.drop i t)) (Rope.fromText (T.take i t <> T.drop j t)))
    , do
        Snippet before <- arbitrary
        Snippet after <- arbitrary
        let i = T.length before
        pure (Rope.slice Chars i (i + n) (Rope.fromText (before <> t <> after)))
    ]
  where
    n = T.length t

instance Arbitrary Rope where
  arbitrary = frequency [(w, pure t) | (w, t) <- lawTexts] >>= ropeOf
  shrink r = Rope.fromText <$> shrinkText (Rope.toText r)

prop_lawRopes :: Rope -> Rope -> Property
prop_lawRopes a b =
  checkCoverage $
    cover 10 (a == b && Rope.toChunks a /= Rope.toChunks b) "equal, different chunks" $
      cover 5 (a /= b && Rope.metrics a == Rope.metrics b) "different, same metrics" $
        holds a (Rope.toText a) .&&. holds b (Rope.toText b)

eqOrdLaws :: forall a. (Ord a, Arbitrary a, Show a) => Proxy a -> Laws
eqOrdLaws _ =
  Laws
    "Eq and Ord"
    [ ("Negation", property $ \(a :: a) b -> (a /= b) === not (a == b))
    , ("compare EQ iff ==", property $ \(a :: a) b -> (compare a b == EQ) === (a == b))
    , ("antisymmetry", property $ \(a :: a) b -> compare a b === opposite (compare b a))
    ,
      ( "operators"
      , property $ \(a :: a) b ->
          let o = compare a b
           in conjoin [(a < b) === (o == LT), (a <= b) === (o /= GT), (a > b) === (o == GT), (a >= b) === (o /= LT)]
      )
    , ("min and max", property $ \(a :: a) b -> (min a b, max a b) === (if a <= b then (a, b) else (b, a)))
    ]
  where
    opposite LT = GT
    opposite EQ = EQ
    opposite GT = LT

homomorphismLaws :: Laws
homomorphismLaws =
  Laws
    "Monoid homomorphisms"
    [ ("toText", homomorphism Rope.toText)
    , ("metrics", homomorphism Rope.metrics)
    ]
  where
    homomorphism :: (Monoid b, Eq b, Show b) => (Rope -> b) -> Property
    homomorphism f = property $ \a b -> f (a <> b) === f a <> f b .&&. f mempty === mempty

isStringLaws :: Laws
isStringLaws =
  Laws
    "IsString"
    [ ("fromString agrees with Text", forAll genString $ \s -> holds (fromString s) (fromString s))
    , ("toString . fromString", forAll genString $ \s -> Rope.toString (fromString s) === T.unpack (fromString s))
    ]
  where
    genString = concat <$> listOf (frequency [(9, genPiece), (1, vectorOf 1 (choose ('\xD800', '\xDFFF')))])

instance Arbitrary Metrics where
  arbitrary = (\(Snippet t) -> naiveMetrics t) <$> arbitrary

prop_big :: Property
prop_big = forAll (genText (6000 * sizeFactor)) $ \t0 ->
  forAll (vectorOf 30 arbitrary) $ \ops ->
    let r0 = Rope.fromText t0
     in counterexample ("height " ++ show (height r0)) $
          height r0 >= 2 .&&. prop_ops (Doc t0) ops

------------------------------------------------------------------------------
-- SWAR chunk scans

data Scanned = Scanned Text ByteArray

instance Show Scanned where
  show (Scanned t _) = show t

scanned :: Text -> Scanned
scanned t@(TI.Text (A.ByteArray ba) off len) = Scanned t (cloneByteArray (ByteArray ba) off len)

instance Arbitrary Scanned where
  arbitrary =
    scanned
      <$> frequency
        [ (6, choose (0, 1100) >>= \n -> T.pack . concat <$> vectorOf n genPiece)
        , (3, choose (0, 1100) >>= \n -> T.pack . concat <$> vectorOf n (frequency [(1, pure "\n"), (60, filter (/= '\n') <$> genPiece)]))
        , (1, genPiece >>= \p -> choose (2000, 3000) >>= \n -> pure (T.pack (concat (replicate n p))))
        ]
  shrink (Scanned t _) = scanned <$> shrinkText t

byteList :: ByteArray -> [Word8]
byteList arr = [byteAt arr i | i <- [0 .. sizeofByteArray arr - 1]]

genSlice :: Int -> Gen (Int, Int)
genSlice size = do
  off <- frequency [(1, pure 0), (4, choose (0, size))]
  len <- frequency [(1, pure (size - off)), (2, choose (0, min 40 (size - off))), (2, choose (0, size - off))]
  pure (off, len)

prop_scanMetrics :: Scanned -> Property
prop_scanMetrics (Scanned _ arr) = forAll (genSlice (sizeofByteArray arr)) $ \(off, len) ->
  let bs = L.take len (L.drop off (byteList arr))
      cs = len - L.length (filter isContByte bs)
      m = Metrics len cs (cs + L.length (filter (>= 0xF0) bs)) (L.length (filter (== 0x0A) bs))
   in (sliceMetrics arr off len, countNewlines arr off len) === (m, newlines m)

lineFeeds :: ByteArray -> [Int]
lineFeeds arr = [i | (i, b) <- zip [0 ..] (byteList arr), b == 0x0A]

prop_scanNext :: Scanned -> Property
prop_scanNext (Scanned _ arr) = forAll (choose (0, size)) $ \from ->
  findNewline arr from === fromMaybe size (L.find (>= from) (lineFeeds arr))
  where
    size = sizeofByteArray arr

prop_scanPrevious :: Scanned -> Property
prop_scanPrevious (Scanned _ arr) = forAll (choose (0, sizeofByteArray arr)) $ \to ->
  findNewlineBack arr to === last (-1 : [i | i <- lineFeeds arr, i < to])

prop_scanLine :: Scanned -> Property
prop_scanLine (Scanned _ arr) = forAll (choose (-1, L.length lfs + 2)) $ \n ->
  let from
        | n <= 0 = 0
        | otherwise = case L.drop (n - 1) lfs of i : _ -> i + 1; [] -> size
      lf = fromMaybe size (L.find (>= from) lfs)
   in lineSpan n arr === ChunkLine from lf
        .&&. (if n >= 1 then scanLines n arr === from else property True)
  where
    size = sizeofByteArray arr
    lfs = lineFeeds arr

prop_scanUnits :: Scanned -> Bool -> Property
prop_scanUnits (Scanned t arr) wide = forAll (genSlice (L.length bounds - 1)) $ \(i, n) ->
  let from = bounds !! i
      to = bounds !! (i + n)
      piece = T.unpack (takeWord8 (to - from) (dropWord8 from t))
      units c = if wide then utf16Len c else 1
      model k = go from 0 piece
        where
          go b _ [] = b
          go b u (c : cs)
            | u + units c > k = b
            | otherwise = go (b + utf8Len c) (u + units c) cs
   in forAll (choose (-1, sum (map units piece) + 2)) $ \k ->
        scanUnits wide k arr from to === model k
  where
    bounds = scanl (+) 0 (map utf8Len (T.unpack t))
