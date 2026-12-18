# Wrapping word reductions on Apple M4

A scalar sum feeds the next addition on every iteration. The [counted-loop selector](../../source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses/src/auto_vectorize/unroll.rs) already compares one, two and four vectors for independent maps. A reduction also has to price the recurrence through each accumulator.

For a wrapping 32-bit sum, each input contributes its low 32 bits once. The same holds for the low word of a product, whether the second factor comes from another array or a loop invariant. Adding the partial sums in a tree, reducing the four lanes with `addv.4s` and adding the scalar seed once preserves the result modulo 2³². The original scalar loop handles the last zero to three elements. This argument does not apply to checked overflow or floating-point addition.

The [M4 calibration](simd_unroll_m4.md#calibration-and-limits) measured two cycles for dependent vector adds and three for multiply-accumulates. Four independent accumulators let four vectors advance in one such interval, subject to load bandwidth and register pressure. Each paired load still transfers two Q registers.

## Cycles per call

Each row gives the median of 456 matched rounds across six passes, including every retained interval. Speedup divides the scalar Omega median by the vectorized median. Lower cycle counts are better.

| Count | Kernel | Omega before | Omega after | Clang -O3 | Speedup |
| --- | --- | ---: | ---: | ---: | ---: |
| Fixed 256 | Sum | 506.29 | 35.46 | 29.33 | 14.28× |
| Fixed 256 | Dot | 549.79 | 51.19 | 52.87 | 10.74× |
| Fixed 256 | Scaled | 558.30 | 34.04 | 29.32 | 16.40× |
| Runtime 251 | Sum | 496.64 | 39.78 | 32.49 | 12.49× |
| Runtime 251 | Dot | 548.04 | 54.44 | 54.47 | 10.07× |
| Runtime 251 | Scaled | 543.26 | 44.89 | 36.46 | 12.10× |
| Runtime 256 | Sum | 508.85 | 37.92 | 31.93 | 13.42× |
| Runtime 256 | Dot | 568.24 | 53.43 | 52.54 | 10.63× |
| Runtime 256 | Scaled | 556.71 | 32.44 | 29.50 | 17.16× |
| Runtime 1,024 | Sum | 2085.35 | 137.18 | 127.91 | 15.20× |
| Runtime 1,024 | Dot | 2286.73 | 220.37 | 214.43 | 10.38× |
| Runtime 1,024 | Scaled | 2280.57 | 167.91 | 157.30 | 13.58× |

The median speedup over scalar Omega ranged from 10.07× to 17.16×. Clang led the sums and scaled sums. Its largest percentage advantage came at 251 words, where both kernels finish with three scalar steps.

The dot products were close. Their medians differed by at most 3.2% across these counts. For fixed 256, Omega had the lower overall median but beat Clang in only 182 of 456 matched rounds. Dividing Omega cycles by Clang cycles within each round and taking the median gives 1.018 for fixed 256 and 1.003, 1.015 and 1.003 for runtime 251, 256 and 1,024. The shared host makes small differences difficult to interpret.

## Generated code

The fixed sum reads 16 words per iteration. Each of the four additions writes a different accumulator.

```asm
add  x2, x3, x1
ldp  q4, q5, [x2]
ldp  q6, q7, [x2, #0x20]
add.4s  v2, v4, v2
add.4s  v0, v5, v0
add.4s  v3, v6, v3
add.4s  v1, v7, v1
add  x1, x1, #0x40
cmp  x1, #0x3c4
b.lo  0x100000284
```

The runtime dot product reads two 64-byte spans. The first loop below handles 16 products, the second handles four. The epilogue folds the vectors, adds the original seed and sign-extends the low word before the scalar remainder.

```asm
add  x8, x4, x3
ldp  q18, q4, [x8]
ldp  q5, q6, [x8, #0x20]
add  x8, x5, x3
ldp  q19, q7, [x8]
ldp  q16, q17, [x8, #0x20]
mla.4s  v2, v18, v19
mla.4s  v0, v4, v7
mla.4s  v3, v5, v16
mla.4s  v1, v6, v17
add  x3, x3, #0x40
cmp  x3, x7
b.lo  0x1000006a0
cmp  x3, x2
b.hs  0x1000006f4
ldr  q4, [x4, x3]
ldr  q5, [x5, x3]
mla.4s  v2, v4, v5
add  x3, x3, #0x10
cmp  x3, x2
b.lo  0x1000006dc
lsr  x2, x3, #2
add.4s  v2, v2, v3
add.4s  v0, v0, v1
add.4s  v0, v2, v0
addv.4s  s31, v0
fmov  w3, s31
add  x0, x0, x3
sxtw  x0, w0
```

The scaled loop broadcasts its coefficient once with `dup.4s` and uses that register as the second operand of all four multiply-accumulates. The wide sum, dot and scaled loops have 10, 13 and 10 instructions respectively. None spills to the stack. Clang fully unrolls the fixed loops. Its runtime dot loop uses post-indexed paired loads and a flag-setting decrement, taking ten instructions for the same 16 products.

## Measurement protocol

The six shared-library exports compute wrapping i32 sums, dot products and scaled sums. Each takes a runtime seed. The scaled case also takes a runtime coefficient. Fixed loops process 256 words. Runtime loops accept counts through 1,024 and return the seed for larger counts. The Clang reference uses unsigned 32-bit arithmetic to give the same low bits on overflow. The three libraries use the same external argument order and the same driver. Apple Clang 21.0.0 compiled the reference with `-O3 -dynamiclib`.

Both Omega builds use the [earlier M4 comparison](simd_unroll_m4.md#cycles-per-call) selections with `TargetScalarCleanup` enabled. The control disables reduction matching. Its library matches the one produced by the archived #21138 compiler byte for byte (SHA-256 `884317ae411209ceab6046d6e7a239f6609e145807b93b8433863fc3a5243f19`).

The driver first checks each of 18 functions on 2,060 trials against a separate scalar calculation. Inputs include aliased arrays, sixteen word offsets from 64-byte-aligned arrays, sign-bit and all-ones patterns, nonzero seeds, every runtime count from 0 through 1,024 twice, 1,025 and the largest u64. A second check places each read-only input against an inaccessible page and tests counts 1,008 through 1,024. This catches a final load that crosses the end of the array.

The timer reads process cycles with `proc_pid_rusage` on an Apple M4 running macOS 27.2.1. It measures 12,000 complete indirect calls per interval, checks the returned checksum against the scalar calculation and records minor faults. The calls use hot, aligned arrays. Each pass rotates the order of all 36 measurements, discards 19 warmup rounds and retains 76 rounds. Alternating the direction reverses the order within a round.

Other builds shared the host. Following the earlier comparison, we report all rounds and a second cohort where all three intervals reached at least 3.5 process cycles per elapsed nanosecond. This cutoff was set before timing. It does not establish core affinity. Three of the 16,416 timed intervals recorded nonzero changes in the minor-fault counter (+2, +2 and −1). The negative delta makes that counter unreliable as a fault total. We kept all three intervals in the overall results.

### Rounds above the common cutoff

The following table applies the cutoff to all three implementations together. Only one round per 1,024-word case qualified, so those entries are single observations. Use the full table above for comparisons at that length.

| Count | Kernel | Rounds | Omega before | Omega after | Clang -O3 |
| --- | --- | ---: | ---: | ---: | ---: |
| Fixed 256 | Sum | 34 | 476.15 | 26.28 | 22.50 |
| Fixed 256 | Dot | 34 | 494.39 | 44.45 | 44.46 |
| Fixed 256 | Scaled | 36 | 485.15 | 26.33 | 23.62 |
| Runtime 251 | Sum | 52 | 471.41 | 34.25 | 28.33 |
| Runtime 251 | Dot | 38 | 487.40 | 44.89 | 45.28 |
| Runtime 251 | Scaled | 50 | 478.25 | 34.28 | 30.28 |
| Runtime 256 | Sum | 36 | 481.48 | 27.33 | 25.31 |
| Runtime 256 | Dot | 32 | 497.12 | 44.19 | 44.12 |
| Runtime 256 | Scaled | 44 | 485.94 | 27.32 | 26.08 |
| Runtime 1,024 | Sum | 1 | 2025.38 | 104.46 | 103.81 |
| Runtime 1,024 | Dot | 1 | 2130.70 | 174.45 | 174.68 |
| Runtime 1,024 | Scaled | 1 | 2088.67 | 134.77 | 131.93 |

## Selection

The [matcher](../../source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses/src/auto_vectorize/reduction.rs) follows the carried word from the backedge through copies and its sign or zero extension. It accepts a wrapping add of one load or a wrapping product. A product can use two input arrays, the same input twice or one input and an invariant. Reading overlapping ranges is safe because these loops have no output stores. When the compiler still represents borrowed parameters as frame slots, the matcher checks that each backedge writes the very pointer loaded from that slot. It keeps those loads ahead of the vector guard. A changing coefficient, a second use of the running sum, a missing word normalization or an additional live result keeps the scalar loop.

The loop selector and the [expression extractor](../../source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/src/aegraph/dp_extract/simd.rs) use the [same arithmetic and spill costs](../../source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses/src/simd_cost.rs). The extractor handles acyclic expressions. The loop selector sees the backedge and charges the latency of one update per independent accumulator. It prices the maximum of that latency, load bandwidth, arithmetic throughput and decode demand, plus spills. Pairs save instruction slots and transfer the same number of bytes.

These scores compare the same 16 words of steady-state work. The 1× candidate repeats four times, the 2× candidate twice and the 4× candidate once. Each score is in quarter cycles. The vector count includes live loads, partial sums and any broadcast. All three 4× candidates fit the M4 model's budget of 24 vector registers.

| Kernel | 1× indexed | 2× paired | 4× paired | 4× instructions | 4× live vectors |
| --- | ---: | ---: | ---: | ---: | ---: |
| Sum | 32 | 16 | 8 | 10 | 8 |
| Dot product | 48 | 24 | 12 | 13 | 12 |
| Scaled sum | 48 | 24 | 12 | 10 | 9 |

The selector can choose one or two accumulators when fewer vectors fit or when a wider group would spill. For a runtime count it uses a guard before entering a wide group. If the count is 251 and the start is zero, 15 groups consume 240 elements, two indexed vectors handle eight more and the original scalar loop finishes the last three. The one-vector loop updates the first accumulator before the shared reduction. Short inputs that never reach a complete vector keep their original seed and index.

To reproduce the choice trace and pressure tests in a worker, run

```sh
timeout 1200 mbx test --release -p selected-instruction-analyses --lib auto_vectorize -- --nocapture --test-threads=1 </dev/null
```
