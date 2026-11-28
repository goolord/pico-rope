{-# LANGUAGE CPP #-}
{-# LANGUAGE OverloadedStrings #-}

-- | 100k-line rope benchmarks, 8k-line LSP workloads, live-heap footprint
-- measurement (@--memory@), and cross-library checksum verification (@--verify@).
module Main (main) where

import Control.DeepSeq (NFData (..))
import Control.Exception (evaluate)
import Control.Monad (forM_, unless)
import qualified Data.List as L
import Data.Text (Text)
import qualified Data.Text as T
import Data.Text.PicoRope (Position (..), Unit (..))
import qualified Data.Text.PicoRope as Pico
import GHC.Stats (getRTSStatsEnabled)
import Lsp (lspBenchmarks, mkLspEnv, verifyLsp)
import Memory (footprint, fresh)
import Rand (rands)
import System.Environment (getArgs, withArgs)
import System.Exit (exitFailure)
import Test.Tasty.Bench
import Text.Printf (printf)

#ifdef COMPARE_TEXT_ROPE
import qualified Data.Text.Rope as TR
import qualified Data.Text.Utf16.Rope as TR16
#endif

#ifdef COMPARE_NANO_ROPE
import qualified Data.Text.NanoRope as Nano
#endif

------------------------------------------------------------------------------
-- Synthetic 100k-line source document

sourceText :: Int -> Text
sourceText n = T.concat (zipWith line [0 :: Int ..] (L.take n (rands 1)))
  where
    line i r =
      T.concat
        [ T.replicate (r `mod` 5) "  "
        , "let value"
        , T.pack (show i)
        , " = compute (arg"
        , T.pack (show (r `mod` 1000))
        , ")"
        , case r `mod` 16 of
            0 -> " -- caf\233 \20013\25991 \128512"
            1 -> " -- na\239ve r\233sum\233"
            _ -> ""
        , "\n"
        ]

data Ropes r = Ropes {ropeFresh :: !r, ropeOneLine :: !r, ropeEdited :: !r}

ropes :: (Text -> r) -> ([Int] -> r -> r) -> Text -> [Int] -> Ropes r
ropes load edit text offsets = Ropes r (load (T.filter (/= '\n') text)) (edit offsets r)
  where
    r = load text

data Env = Env
  { envText :: !Text
  , envPico :: !(Ropes Pico.Rope)
  , envChars :: ![Int]
  , envBursts :: ![(Int, Int)]
  , envPositions :: ![Position]
  , envByteOffsets :: ![Int]
#ifdef COMPARE_NANO_ROPE
  , envNano :: !(Ropes Nano.Rope)
#endif
#ifdef COMPARE_TEXT_ROPE
  , envTR :: !(Ropes TR.Rope)
  , envTR16 :: !TR16.Rope
#endif
  }

instance NFData Env where
  rnf e =
    rnf (envChars e)
      `seq` rnf (envBursts e)
      `seq` rnf (envPositions e)
      `seq` rnf (envByteOffsets e)

mkEnv :: Int -> Int -> Env
mkEnv nLines nOps =
  Env
    { envText = text
    , envPico = pico
    , envChars = offsets
    , envBursts = [(i, Pico.convert Chars Lines i (ropeFresh pico)) | i <- L.take 100 offsets]
    , envPositions = [Position (r `mod` nLines) (r `mod` 40) | r <- L.take nOps (rands 3)]
    , envByteOffsets = [r `mod` (Pico.length Bytes (ropeFresh pico) + 1) | r <- L.take nOps (rands 4)]
#ifdef COMPARE_NANO_ROPE
    , envNano = ropes Nano.fromText (edits nanoOps) text offsets
#endif
#ifdef COMPARE_TEXT_ROPE
    , envTR = ropes TR.fromText (edits trOps) text offsets
    , envTR16 = TR16.fromText text
#endif
    }
  where
    text = sourceText nLines
    pico = ropes Pico.fromText (edits picoOps) text offsets
    offsets = editOffsets nOps text

editOffsets :: Int -> Text -> [Int]
editOffsets nOps text = [r `mod` (chars + 1) | r <- L.take nOps (rands 2)]
  where
    chars = T.length text

------------------------------------------------------------------------------
-- Shared workloads

type Workloads = [(String, Benchmarkable)]

afterEdits :: String -> String
afterEdits w = "after 10k edits, " ++ w

data Ops r = Ops
  { opLoad :: Text -> Benchmarkable
  , opToText :: r -> Text
  , opInsert :: Int -> r -> r
  , opDelete :: Int -> r -> r
  , opSize :: r -> Int
  , opSplit :: Int -> r -> Int
  , opGetLine :: Int -> r -> Text
  }

edits :: Ops r -> [Int] -> r -> r
edits ops offsets = \r0 -> L.foldl' (flip (opInsert ops)) r0 offsets
{-# INLINE edits #-}

typing :: Ops r -> Int -> [Int] -> r -> Int
typing ops n offsets = \r0 -> opSize ops (L.foldl' burst r0 offsets)
  where
    burst r i = L.foldl' (\acc k -> opInsert ops (i + k) acc) r [0 .. n - 1]
{-# INLINE typing #-}

typingRead :: Ops r -> (Int -> r -> Text) -> [(Int, Int)] -> r -> Int
typingRead ops lineOf bursts = \r0 -> snd (L.foldl' burst (r0, 0) bursts)
  where
    burst acc (i, l) = L.foldl' (key i l) acc [0 .. 99 :: Int]
    key i l (r, n) k =
      let r' = opInsert ops (i + k) r
          !n' = n + T.length (lineOf l r')
       in (r', n')
{-# INLINE typingRead #-}

workloads :: Ops r -> Ropes r -> Env -> Workloads
workloads ops rs e =
  concat
    [ [("fromText", opLoad ops (envText e))]
    , both "toText" (whnf (opToText ops))
    , both "10k random inserts" (whnf (opSize ops . edits ops (envChars e)))
    , both "100 bursts of 100 keystrokes" (whnf (typing ops 100 (L.take 100 (envChars e))))
    , both "10k keystrokes in one spot" (whnf (typing ops 10000 (L.take 1 (envChars e))))
    , [("10k random deletes", whnf (\r0 -> opSize ops (L.foldl' (flip (opDelete ops)) r0 (envChars e))) (ropeFresh rs))]
    , both "10k random splits" (whnf (\r -> L.foldl' (\n i -> n + opSplit ops i r) 0 (envChars e)))
    , [("one long line, 10k random inserts", whnf (opSize ops . edits ops (envChars e)) (ropeOneLine rs))]
    , [("100 bursts of 100 keystrokes, reading line after each", whnf (typingRead ops (opGetLine ops) (envBursts e)) (ropeFresh rs))]
    , both "10k getLine" (whnf (\r -> L.foldl' (\n (Position l _) -> n + T.length (opGetLine ops l r)) 0 (envPositions e)))
    ]
  where
    both w run = [(w, run (ropeFresh rs)), (afterEdits w, run (ropeEdited rs))]
{-# INLINE workloads #-}

picoOps :: Ops Pico.Rope
picoOps =
  Ops
    { opLoad = whnf Pico.fromText
    , opToText = Pico.toText
    , opInsert = \i -> Pico.insert Chars i "x"
    , opDelete = \i -> Pico.delete Chars i (i + 1)
    , opSize = \r -> if T.null (Pico.chunkAt Bytes 0 r) then 0 else Pico.length Chars r
    , opSplit = \i r -> let (a, b) = Pico.splitAt Chars i r in Pico.length Lines a + Pico.length Lines b
    , opGetLine = Pico.getLine
    }

picoWorkloads :: Env -> Workloads
picoWorkloads e =
  workloads picoOps (envPico e) e
    ++ [ ("10k edits at UTF-16 positions", whnf (opSize picoOps . lspEdits) rope)
       , ("10k byte offsets to UTF-16 positions", whnf byteToPosition rope)
       ]
  where
    rope = ropeFresh (envPico e)
    lspEdits r0 = L.foldl' (\r pos -> Pico.insert Bytes (Pico.positionToOffset Utf16 Bytes pos r) "x" r) r0 (envPositions e)
    byteToPosition r = L.foldl' (\n i -> n + posColumn (Pico.offsetToPosition Bytes Utf16 i r)) 0 (envByteOffsets e)

#ifdef COMPARE_NANO_ROPE
nanoOps :: Ops Nano.Rope
nanoOps =
  Ops
    { opLoad = whnf Nano.fromText
    , opToText = Nano.toText
    , opInsert = \i -> Nano.insert Nano.Chars i "x"
    , opDelete = \i -> Nano.delete Nano.Chars i (i + 1)
    , opSize = \r -> if T.null (Nano.chunkAt Nano.Bytes 0 r) then 0 else Nano.length Nano.Chars r
    , opSplit = \i r -> let (a, b) = Nano.splitAt Nano.Chars i r in Nano.length Nano.Lines a + Nano.length Nano.Lines b
    , opGetLine = Nano.getLine
    }

nanoWorkloads :: Env -> Workloads
nanoWorkloads e =
  workloads nanoOps (envNano e) e
    ++ [ ("10k edits at UTF-16 positions", whnf (opSize nanoOps . lspEdits) rope)
       , ("10k byte offsets to UTF-16 positions", whnf byteToPosition rope)
       ]
  where
    rope = ropeFresh (envNano e)
    lspEdits r0 = L.foldl' (\r (Position l c) -> Nano.insert Nano.Bytes (Nano.positionToOffset Nano.Utf16 Nano.Bytes (Nano.Position l c) r) "x" r) r0 (envPositions e)
    byteToPosition r = L.foldl' (\n i -> n + Nano.posColumn (Nano.offsetToPosition Nano.Bytes Nano.Utf16 i r)) 0 (envByteOffsets e)
#endif

#ifdef COMPARE_TEXT_ROPE
trOps :: Ops TR.Rope
trOps =
  Ops
    { opLoad = whnf TR.fromText
    , opToText = TR.toText
    , opInsert = \i r -> let (a, b) = TR.splitAt (fromIntegral i) r in a <> "x" <> b
    , opDelete = \i r ->
        let (a, b) = TR.splitAt (fromIntegral i) r
            (_, c) = TR.splitAt 1 b
         in a <> c
    , opSize = fromIntegral . TR.length
    , opSplit = \i r -> let (a, b) = TR.splitAt (fromIntegral i) r in lineBreaks a + lineBreaks b
    , opGetLine = \l -> TR.toText . TR.getLine (fromIntegral l)
    }
  where
    lineBreaks = fromIntegral . TR.posLine . TR.lengthAsPosition

trWorkloads :: Env -> Workloads
trWorkloads e = workloads trOps (envTR e) e ++ [("10k edits at UTF-16 positions", whnf lspEdits (envTR16 e))]
  where
    lspEdits r0 = fromIntegral (TR16.length (L.foldl' edit r0 (envPositions e))) :: Int
    edit r (Position l c) = case TR16.splitAtPosition (TR16.Position (fromIntegral l) (fromIntegral c)) r of
      Just (a, b) -> a <> "x" <> b
      Nothing -> r
#endif

documentLines, workloadOps, lspLines :: Int
documentLines = 100000
workloadOps = 10000
lspLines = 8000

libraries :: [(String, Env -> Workloads)]
libraries =
  [("pico-rope", picoWorkloads)]
#ifdef COMPARE_NANO_ROPE
    ++ [("nano-rope", nanoWorkloads)]
#endif
#ifdef COMPARE_TEXT_ROPE
    ++ [("text-rope", trWorkloads)]
#endif

benchmarks :: [Benchmark]
benchmarks =
  [ env (pure (mkEnv documentLines workloadOps)) $ \e ->
      bgroup
        "100k lines"
        [ bgroup w [bench name run | (name, have) <- libraries, Just run <- [lookup w (have e)]]
        | (w, _) <- picoWorkloads e
        ]
  , env (pure (mkLspEnv lspLines)) $ \e ->
      bgroup "language server, 8k lines" (lspBenchmarks e)
  ]

showMiB :: Double -> String
showMiB b = printf "%.2f MiB" (b / (1024 * 1024))

measureMemory :: IO ()
measureMemory = do
  stats <- getRTSStatsEnabled
  unless stats $ putStrLn "Pass +RTS -T to measure live heap."
  if not stats
    then pure ()
    else do
      offsets <- fresh (editOffsets workloadOps) (sourceText documentLines)
      _ <- evaluate (rnf offsets)
      txt <- footprint sourceText documentLines id rnf
      printf "%-12s %-8s %s\n" ("Text" :: String) ("raw" :: String) (showMiB txt)
      let showLib name load edit deep = do
            f <- footprint sourceText documentLines load deep
            e <- footprint sourceText documentLines (edit offsets . load) deep
            printf "%-12s %-8s %s\n" (name :: String) ("fresh" :: String) (showMiB f)
            printf "%-12s %-8s %s\n" (name :: String) ("edited" :: String) (showMiB e)
      showLib "pico-rope" Pico.fromText (edits picoOps) rnf
#ifdef COMPARE_NANO_ROPE
      showLib "nano-rope" Nano.fromText (edits nanoOps) rnf
#endif
#ifdef COMPARE_TEXT_ROPE
      showLib "text-rope" TR.fromText (edits trOps) rnf
#endif

main :: IO ()
main = do
  args <- getArgs
  case args of
    "--memory" : rest -> do
      measureMemory
      unless (null rest) $ withArgs rest (defaultMain benchmarks)
    "--verify" : _ -> do
      let lsp = mkLspEnv lspLines
          checks = verifyLsp lsp
      forM_ checks $ \(name, ok) ->
        printf "  [%s] %s\n" (if ok then "OK" else "FAIL" :: String) name
      unless (all snd checks) exitFailure
    _ -> defaultMain benchmarks
