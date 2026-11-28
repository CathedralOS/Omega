# Optional float accumulator

An `Optional<f64>` presence-case dispatch
inside an f64 accumulation loop. It is the first sample to exercise
`Optional` as user data (its only prior uses are internal carriers inside
the system packages) and to run a float accumulator across a state-machine
counter without the standard-library package.

`term(n)` returns `Optional::Some` for `n` in 1..=8 — the first eight
reciprocals — and `Optional::None` afterwards. The `fold` state reads each
term through a case dispatch on `Optional`, and `step` adds each value through the eighth term. At 9, `term` returns `None` and ends the fold. `judge` accepts a harmonic partial sum
in `(2.71, 2.72)`; the true value is `H8 = 2.717857…`.

The program exits 0 when its checks pass and traps on a wrong result.

```sh
mbx xtask sample-gate --filter samples/cli/probes/optional_float_accumulator
```
