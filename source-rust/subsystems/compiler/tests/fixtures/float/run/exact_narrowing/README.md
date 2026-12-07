# Exact float narrowing

An `f64` value can change to `f32` with `as` when the checker proves that the
conversion preserves its exact value. This **LOWERED-FORM-CHECKER** witness
first widens an actual `f32` parameter, then narrows that result. The widening
call guarantees representability before the narrowing cast runs.

[The program](main.omg) checks distinct finite values, both zero signs,
positive infinity and NaN through ordinary parameters and results. Its
`requires true` helpers cannot infer narrower input contracts. Division
distinguishes the zero signs and infinity from finite values; NaN remains
unordered under IEEE comparisons.

[The reject twin](../../fail/exact_narrowing/main.omg) adds exactly
2^-30 to the widened value. At 1.5, this increment survives binary64 arithmetic
but lies between adjacent binary32 values. A range bound alone cannot prove
that the cast preserves the value, so the checker must reject it.

The checker cites the equation that says `wide` came from widening `value`.
The kernel then applies its theorem that narrowing a widened binary32 value
recovers the original meaning. The proof keeps the dependencies of the cited
equation. Float meaning distinguishes positive and negative zero and treats
NaN as equal to itself. IEEE comparison and raw bit equality have different
rules. [Kernel rule admission](../../../../../../../../wiki/spec/proofs/foundation.md#admitting-an-arithmetic-rule)

Both Build files bind Linux and macOS on x86-64 and ARM64, and Windows on
x86-64. Each runtime observation covers the host on which the program ran.
