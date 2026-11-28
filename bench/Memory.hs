{-# OPTIONS_GHC -fno-full-laziness #-}

-- | Live-heap footprint measurement via RTS statistics (+RTS -T).
module Memory
  ( fresh
  , footprint
  ) where

import Control.Exception (evaluate)
import Foreign.StablePtr (freeStablePtr, newStablePtr)
import GHC.Stats (GCDetails (..), RTSStats (..), getRTSStats)
import System.Mem (performMajorGC)

fresh :: (n -> a) -> n -> IO a
fresh make n = evaluate (make n)
{-# NOINLINE fresh #-}

liveBytes :: IO Double
liveBytes = do
  performMajorGC
  fromIntegral . gcdetails_live_bytes . gc <$> getRTSStats

footprint :: (n -> i) -> n -> (i -> a) -> (a -> ()) -> IO Double
footprint make n build deep = do
  before <- liveBytes
  input <- fresh make n
  let a = build input
  _ <- evaluate (deep a)
  keep <- newStablePtr (a, build)
  after <- liveBytes
  freeStablePtr keep
  pure (after - before)
{-# NOINLINE footprint #-}
