# Local DNA alignment

This sample finds matching regions even when two reads have different flanks
or an insertion. Run it from the repository root with the release tools.

```sh
./target/release/xtask sample-gate --filter samples/programs/scientific/dna_smith_waterman --no-cache
```

- `packing.omg` packs up to 32 uppercase bases into a 64-bit word. A, C, G
  and T map to 00, 01, 10 and 11. The last base occupies the low pair.
  The codec rejects longer reads and ambiguous bases.
- `alignment.omg` scores borrowed byte slices in a bounded grid with a zero
  border. A match earns 3 and a mismatch costs 2. A gap of length *k* costs
  4 + (*k* − 1). The first row-major maximum wins. Within a cell, ties favor
  a diagonal, then a vertical gap step, then a horizontal step. Traceback
  follows each gap to its opening and returns zero-based, half-open ranges.
- `main.omg` checks the packed words and decoded bytes before aligning the
  decoded slices in both orders. Ten matches and a three-base gap score
  30 − 6 = 24. A separate five-base gap tests traceback through a cell
  whose best path differs from the active gap. A substitution and a pair
  with no shared bases exercise the diagonal and zero-score cases.

The program checks scores and coordinates. The gate compares the rendered
rows with `expected_stdout.txt` on both Native and Psi.
