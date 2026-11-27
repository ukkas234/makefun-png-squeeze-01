# makefun-png-squeeze-01

Lossless PNG compressor for the make.fun `png-squeeze-01` competition.
One file, Node built-ins only, deterministic.

## How it works

Per instance (`/input/<id>/image.png` → `/output/<id>/image.png`):

1. **Decode** the PNG to RGBA (own decoder: all colour types 0/2/3/4/6,
   unfiltering, PLTE/tRNS).
2. **Screen** the representation: palette (by count / by luminance),
   grey / grey+alpha / RGB / RGBA, with a transparent-key (tRNS) form when
   applicable; per form, fixed filters (0/1/2/4) plus per-row `minsum` and
   `pairs` heuristics. Each candidate is weighed by zlib level 6 (plus
   PLTE/tRNS chunk bytes); the smallest wins.
3. **Deflate (optimal parsing, written from scratch)**: hash-chain LZ77
   matching, dynamic-programming parse with a Huffman cost model refined
   over 2 iterations, 256 KiB blocks, per-block fixed-vs-dynamic Huffman
   chosen by exact bit cost, length-limited Huffman codes (15 / 7 bits)
   with an exact Kraft-sum repair. A zlib level 9 stream of the same data
   is kept as a safety net and used only when it is smaller.
4. **Write** the PNG (IHDR/PLTE/tRNS/IDAT/IEND, CRC-32).

## Run

```sh
node main.ts
# or locally:
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Wall budget: ~40 s for a set of 8 (1280×720) on one CPU.

## Practice results (local)

705,102 total points (mean 705.1 / 1000), all 8 instances byte-exact
lossless, every output well under 4 MiB. Beats the house baseline
(fixed-paeth, 420,399) and scale+zlib-9 (697,728).

## License

MIT.
