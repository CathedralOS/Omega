# Generic data + match

User-declared generic data and `match`
expressions — the first sample to declare a multi-parameter `data`, to
instantiate a generic machine across two type parameters, and to branch
with `match` producing fresh enum/record values.

- `Pair<A, B>` is ordinary generic data; field reads on a concrete
  instance erase to the selected types.
- `swap<A, B>` is a generic machine specialized per call site.
- `match` yields values (enum constructors in the arms).
- transitions on an enum value destructure its payload case.

The machine swaps `Pair<20u64, 1i32>` into `Pair<1i32, 20u64>`, classifies
code 7 to `Verdict::Fresh(7)`, and accepts only when the swapped fields
and the fresh payload agree.

The program exits 0 when its checks pass and traps on a wrong result.

```sh
mbx xtask sample-gate --filter samples/cli/probes/generic_data_match
```
