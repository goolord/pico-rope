# pico-rope

Persistent UTF-8 text rope for editors and language servers.

## Design

- **Unlifted 2-constructor B-tree** (`UnliftedDatatypes`):
  - `Leaf`: 3 words (packed 64-bit metrics + UTF-8 `ByteArray`, up to 512 bytes).
  - `Inner`: 7 words (4 unpacked `Int` metrics + height + `SmallArray# Node`, up to 16 children).
- **Four tracked units** in every node: UTF-8 `Bytes`, Unicode code points (`Chars`),
  UTF-16 code units (`Utf16`), and `\n` line breaks (`Lines`).
- **SWAR chunk scans**: 32-byte unrolled ASCII fast path with 16-bit batched lane
  sums, 16-byte unrolled newline search, and single-pass line-span scanning.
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

Measured on Windows x86-64 (Ryzen 9 5900XT, GHC 9.14.1, `-O2 +RTS -A32m -T`).
`text-rope` is `Data.Text.Rope` / `Data.Text.Utf16.Rope.Mixed` (0.3);
`nano-rope` is built with AVX2 C scans enabled.

### Live heap (100k lines, 3.84 MiB raw `Text`)

| Library | Fresh | After 10k edits |
| --- | ---: | ---: |
| `pico-rope` | 4.28 MiB | 4.29 MiB |
| `nano-rope` | 4.34 MiB | 4.36 MiB |
| `text-rope` | 4.84 MiB | 7.29 MiB |

### 100k-line document (3.84 MiB, mixed UTF-8)

| Workload | `pico-rope` | `nano-rope` | `text-rope` |
| --- | ---: | ---: | ---: |
| `fromText` | 1.23 ms | 830 µs | 2.69 ms |
| `toText` (fresh / edited) | 226 µs / 253 µs | 244 µs / 235 µs | 47.7 ns / 635 µs |
| `10k random inserts` (fresh / edited) | 3.52 ms / 4.00 ms | 3.61 ms / 4.00 ms | 18.4 ms / 22.3 ms |
| `100 bursts of 100 keystrokes` | 433 µs | 372 µs | 4.20 ms |
| `10k keystrokes in one spot` | 311 µs | 302 µs | 2.88 ms |
| `10k random deletes` | 3.71 ms | 3.61 ms | >1 s |
| `10k random splits` (fresh / edited) | 7.52 ms / 8.01 ms | 6.25 ms / 6.54 ms | 1.53 s / 19.5 ms |
| `100 bursts × 100 keys, reading line` | 1.26 ms | 1.04 ms | 219 ms |
| `10k getLine` (fresh / edited) | 1.59 ms / 1.61 ms | 1.28 ms / 1.33 ms | >1 s / 15.2 ms |
| `10k edits at UTF-16 positions` | 5.57 ms | 5.37 ms | 40.6 ms |

### Language server workloads (8k lines)

| Workload | `pico-rope` | `nano-rope` | `text-rope` |
| --- | ---: | ---: | ---: |
| Typing, edits alone | 204 µs | 204 µs | 5.76 ms |
| Typing, completion prefix | 342 µs | 351 µs | 7.32 ms |
| Rename, 200 edits | 146 µs | 134 µs | 8.15 ms |
| Semantic tokens (cursor) | 2.17 ms | 2.12 ms | 38.1 ms |
| Position conversions (cursor) | 580 µs | 580 µs | 202 ms |
| Reading lines | 1.25 ms | 952 µs | 44.1 ms |

## Testing and benchmarking

```sh
cabal test all                          # runs 512-byte and 16-byte chunk suites
cabal bench pico-rope-bench             # standalone benchmarks
cabal run pico-rope-bench -- --memory   # live heap footprint
cabal run pico-rope-bench -- --verify   # cross-library checksum verification
```

Pass `-f compare-text-rope` to benchmark against `text-rope`.
