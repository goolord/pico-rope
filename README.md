# pico-rope

Persistent UTF-8 text rope for editors and language servers.

## Design

- **Unlifted 2-constructor B-tree** (`UnliftedDatatypes`):
  - `Leaf`: 3 words (packed 64-bit metrics + UTF-8 `ByteArray`, up to 512 bytes).
  - `Inner`: 7 words (4 unpacked `Int` metrics + height + `SmallArray# Node`, up to 16 children).
- **Four tracked units** in every node: UTF-8 `Bytes`, Unicode code points (`Chars`),
  UTF-16 code units (`Utf16`), and `\n` line breaks (`Lines`).
- **SWAR chunk scans**: 16-byte batched ASCII fast path with 16-bit lane sums,
  16-byte unrolled newline search, and bidirectional single-pass line-span scanning.
- **Typing buffer**: two-stroke activation buffers consecutive inserts and suffix
  deletions in O(1) up to 128 bytes without slowing down random edits. Cursor-area
  `getLine`, `metricsAt`, and position queries read through the buffer without
  flushing the tree.
- **Read cursor**: `Cursor` caches the active leaf (and two-leaf boundary lines)
  for O(1) amortized sorted position and line passes.

## Usage

```haskell
import Data.Text.PicoRope (Metrics (..), Position (..), Rope, Unit (..))
import qualified Data.Text.PicoRope as Rope

applyChange :: Position -> Position -> Text -> Rope -> Rope
applyChange from to new rope = Rope.replace Bytes i j new rope
  where
    i = Rope.positionToOffset Utf16 Bytes from rope
    j = Rope.positionToOffset Utf16 Bytes to rope
```

## Benchmarks

Standalone suite on GHC 9.14.1 (`-O2 +RTS -A32m -T`): 100,000 generated lines
(4.03 MB text) plus 8,000-line language-server workloads. Fresh rope live heap
is 4.52 MB; after 10,000 random inserts, 4.50 MB (vs 5.08 MB / 11.6 MB for
`text-rope`).

![Timings, allocation, and live heap: pico-rope, text-rope, yi-rope, core-text](bench/results.svg)

[Raw CSV](bench/results.csv) · [Benchmark harness](bench/Main.hs) ·
[LSP workloads](bench/Lsp.hs)

## Testing and benchmarking

```sh
cabal test all                          # runs 512-byte and 16-byte chunk suites
cabal bench pico-rope-bench             # standalone benchmarks
cabal run pico-rope-bench -- --memory   # live heap footprint
cabal run pico-rope-bench -- --verify   # cross-library checksum verification
```

Regenerate the comparison chart and CSV:

```sh
cabal bench -f compare-text-rope -f compare-yi-rope -f compare-core-text \
  --benchmark-options="--chart bench/results.svg"
```

Add `--redraw` inside `--benchmark-options` to re-render the SVG from the
existing CSV (live heap is re-measured).
