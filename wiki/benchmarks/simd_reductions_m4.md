# Wrapping word reductions on Apple M4

A scalar sum feeds the next addition on every iteration. The [counted-loop selector](../../source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses/src/auto_vectorize/unroll.rs) already compares one, two and four vectors for independent maps. A reduction also has to price the recurrence through each accumulator.

For a wrapping 32-bit sum, each input contributes its low 32 bits once. The same holds for the low word of a product, whether the second factor comes from another array or a loop invariant. Adding the partial sums in a tree, reducing the four lanes with `addv.4s` and adding the scalar seed once preserves the result modulo 2³². The original scalar loop handles the last zero to three elements. This argument does not apply to checked overflow or floating-point addition.

The [M4 calibration](simd_unroll_m4.md#calibration-and-limits) measured two cycles for dependent vector adds and three for multiply-accumulates. Four independent accumulators let four vectors advance in one such interval, subject to load bandwidth and register pressure. Each paired load still transfers two Q registers.
