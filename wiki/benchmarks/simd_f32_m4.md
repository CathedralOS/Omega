# Apple M4 elementwise binary32 loops

[AutoVectorize](../../source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses/src/auto_vectorize.rs) already issued a single indexed vector per branch for two-array binary32 arithmetic. A scalar coefficient kept the whole scale-add loop scalar. [PR #21231](https://github.com/CathedralOS/Omega/pull/21231) broadcasts each invariant once and lets the [group selector](../../source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses/src/auto_vectorize/unroll.rs) price one, two or four independent vectors. The original indexed loop handles remaining groups of four. The scalar loop handles the last zero to three elements.

Scale-add took 59.37 cycles per fixed call on M4, down from 478.52. Clang took 57.12 cycles with contraction disabled. The largest remaining gap showed up on the short tail. For 251 elements Omega took 70.03 cycles and noncontracting Clang took 63.29.

## Cycles per call

Each time column gives the median process cycles for one whole call. Both Clang columns use `-O3`. “Off” adds `-ffp-contract=off`. Default Clang emits `fmla.4s` and scalar `fmadd` for scale-add. These can produce different bits. Speedup is the median of the 456 paired before/after ratios in each row. Wins count the pairs in which the new Omega code was faster. The last column gives the 10th and 90th percentiles for that code.

| Length | Operation | Before | After | Clang off | Clang default | Speedup | Wins | After p10–p90 |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Fixed 256 | Add | 84.81 | 56.17 | 56.47 | 57.15 | 1.475× | 408 | 46.0–97.8 |
| Fixed 256 | Multiply | 85.55 | 57.61 | 57.04 | 58.34 | 1.490× | 409 | 45.9–97.6 |
| Fixed 256 | Scale-add | 478.52 | 59.37 | 57.12 | 57.42 | 7.853× | 456 | 45.8–97.9 |
| Runtime 256 | Add | 89.41 | 59.61 | 58.24 | 57.54 | 1.492× | 407 | 47.4–99.9 |
| Runtime 256 | Multiply | 87.51 | 60.00 | 56.21 | 58.72 | 1.464× | 400 | 48.7–100.4 |
| Runtime 256 | Scale-add | 482.93 | 62.37 | 58.10 | 56.06 | 7.548× | 456 | 50.4–101.0 |
| Runtime 251 | Add | 93.88 | 67.61 | 56.12 | 60.77 | 1.390× | 410 | 54.8–104.8 |
| Runtime 251 | Multiply | 96.19 | 66.51 | 58.69 | 57.14 | 1.408× | 410 | 54.3–104.9 |
| Runtime 251 | Scale-add | 463.29 | 70.03 | 63.29 | 59.33 | 6.494× | 456 | 56.4–107.0 |

Concurrent builds contributed to wide spreads. Only 2–19 rounds per case met the 3.5 cycles/ns threshold on all four sides. The table retains all rounds, including three intervals with six minor faults. In particular, the small differences between Omega and Clang on fixed counts do not establish a winner. At runtime length 251 the medians are 11–20% above noncontracting Clang.

## Confirmation after integration

The compiler at `8245d29b3` on `ee8c82217` changed how the runtime tail branches to the exit. We repeated all six passes with that compiler, keeping the same control, driver and Clang libraries. The following results include intervening changes on `main`. We report them separately because both the emitted code and scheduling conditions changed. Here 68–157 rounds per case met the same threshold, and all 16,416 intervals had zero minor faults.

| Length | Operation | Before | After | Clang off | Clang default | Speedup | Wins | After p10–p90 |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Fixed 256 | Add | 74.21 | 48.23 | 48.22 | 48.24 | 1.48× | 429 | 45.39–97.40 |
| Fixed 256 | Multiply | 73.08 | 48.19 | 48.21 | 48.23 | 1.49× | 419 | 45.23–97.46 |
| Fixed 256 | Scale-add | 437.45 | 50.30 | 48.20 | 48.20 | 7.47× | 456 | 45.26–98.26 |
| Runtime 256 | Add | 75.19 | 49.19 | 48.19 | 48.19 | 1.49× | 413 | 46.51–99.52 |
| Runtime 256 | Multiply | 73.91 | 49.20 | 48.09 | 48.18 | 1.49× | 430 | 46.74–99.38 |
| Runtime 256 | Scale-add | 427.84 | 53.22 | 48.93 | 48.18 | 7.09× | 456 | 50.12–100.95 |
| Runtime 251 | Add | 81.87 | 52.22 | 49.21 | 49.21 | 1.49× | 417 | 51.00–103.52 |
| Runtime 251 | Multiply | 81.55 | 52.20 | 49.39 | 49.48 | 1.50× | 432 | 50.82–103.48 |
| Runtime 251 | Scale-add | 443.41 | 55.86 | 53.32 | 49.82 | 6.63× | 456 | 53.19–104.88 |

The runtime 251 medians were 4.8–6.1% above noncontracting Clang. Scale-add won every paired comparison against the control in both runs. In the second library the fixed loop below starts at `0x570`, the runtime loop at `0x670`, its indexed cleanup at `0x6c8` and its scalar tail at `0x6ec`. Both candidates passed the same ordered-bit checks.

## What must agree

Omega [rounds the product and sum separately](../spec/language/numeric_values.md#floating-formats-and-operations). With binary32 inputs `(1 + 2⁻²³) × (1 − 2⁻²³) − 1`, the required result is positive zero. A fused operation produces −2⁻⁴⁶. Keeping the scalar operand order also matters when both operands carry different NaNs. AArch64 can propagate a payload while Psi can compute a canonical NaN. The [registered tests](../../source-rust/application/tests/fixtures/simd/positive/auto_vectorize_f32/main.omg) compare each engine's result with its own ordered scalar operation and require a NaN. They check literal bit patterns for the finite rounding witness, signed zeros, gradual underflow and infinity.

The range [1, 24) exercises an unaligned group of 16, one indexed vector and three scalar lanes, with guards at both ends. Substituting an explicit fused operation in the fixture made the rounding test fail on both engines. Reversing the two NaN operands in the loop made the ordering test fail on M4. The Psi test still passed for that reversal.

Both Omega libraries matched the ordered scalar oracle on all 4,980,736 output and guard words per library. The inputs included 9,190 distinct-NaN pairs for addition. A fused scale-add differed in 7,610 lanes, including 4,969 with finite results on both sides. Reversed operands accounted for every Clang NaN discrepancy. With contraction off these affected 3,069 additive offsets, 12 scalar products and 12 scale-adds. Default Clang had the same offset and scalar product differences against its fused reference.

## Emitted scale-add

We also changed the fixed trip count while keeping the 256-element arrays. At seven elements the add kernel emitted one indexed `ldr q` per input, one `fadd.4s` and one `str q`. At eleven it emitted one `ldp q` per input, two `fadd.4s` instructions and one `stp q`, advancing by 32 bytes. Both counts leave three scalar lanes. At 256 all 16 fixed and runtime exports in the measured library have a four-vector body. The ten exports with a scalar operand each have exactly one `dup.4s`.

For `output[lane] = source[lane] * factor + bias[lane]`, the fixed export starts with `fmov w4, s0` and `dup.4s v1, w4` to preserve all 32 coefficient bits. The following loop is from `otool -tvV` at offset `0x568`. The byte counter advances by 64 after storing 16 results.

```asm
add     x4, x0, x3
ldp     q2, q3, [x4]
ldp     q4, q5, [x4, #0x20]
fmul.4s v2, v2, v1
fmul.4s v3, v3, v1
fmul.4s v4, v4, v1
fmul.4s v5, v5, v1
add     x4, x1, x3
ldp     q17, q16, [x4]
ldp     q7, q6, [x4, #0x20]
fadd.4s v2, v2, v17
fadd.4s v3, v3, v16
fadd.4s v4, v4, v7
fadd.4s v5, v5, v6
add     x4, x2, x3
stp     q2, q3, [x4]
stp     q4, q5, [x4, #0x20]
add     x3, x3, #0x40
cmp     x3, #0x3c4
b.lo    0x100000568
```

The runtime export has the same four-vector body at `0x668`. At `0x6c0` the one-vector cleanup indexes each array with the same byte offset and increments it by 16. The scalar path at `0x6e4` uses the original factor in `s0`. Neither `fmla` nor `fmadd` appears in the Omega library.

## M4 instruction costs

We ran 4,096 repetitions of 64 arithmetic instructions after four warmups, with 31 samples per case. A single dependent chain measures latency. Sixteen independent chains estimate issue throughput. We used the [previous M4 experiment's](simd_unroll_m4.md) threshold of 3.5 process cycles per elapsed nanosecond to separate scheduling conditions. It does not establish core affinity.

| Instruction | Dependent median, all | Dependent median, above threshold | Independent minimum, above threshold | Qualifying samples, dependent / independent |
| --- | ---: | ---: | ---: | ---: |
| `fadd.4s` | 2.123 | 2.100 | 0.255 | 19 / 21 |
| `fsub.4s` | 2.123 | 2.100 | 0.255 | 18 / 21 |
| `fmul.4s` | 3.124 | 3.066 | 0.258 | 15 / 22 |

All costs are cycles per instruction, including amortized measurement overhead. The grouped loop and arithmetic selector therefore use the same M4 prices for these operations as for integer add/subtract and multiply. A scale-add pays for both arithmetic instructions. The allocator must also keep an FP coefficient for the scalar tail in addition to the broadcast vector.

## Comparison protocol

We timed libraries built by the release compilers at `3dd80f653` and
`377942a4f`. Both builds selected
`AutoVectorize` and the same native optimizations as the integer experiment.
[PR #21188](https://github.com/CathedralOS/Omega/pull/21188) made nine of those
passes opt-in. Adding just `InvariantBlockParameterElimination` restored the
indexed loop over forwarded array parameters. Selecting all nine reproduced
the earlier control library byte for byte (SHA-256
`a129d99709dfc3c9ef5c91262908d279934319f990626138e11751ddc2d22b95`).
The scalar build with the missing opt-ins is excluded from timings.

We used macOS 27.2.1 on Apple M4 and Apple Clang 21.0.0. The libraries read disjoint hot arrays and receive the coefficient at runtime. Each runtime kernel returns without writing when the count exceeds 256. The fixed functions always process 256 elements. The 251-element case runs fifteen groups, two indexed vectors and three scalar iterations. Other builds shared this machine.

The driver checks 16 exports per library on 1,024 inputs each, including every length from 0 through 256, 257, the largest unsigned 64-bit count, four alignments, quiet and signaling NaNs, both infinities, subnormal boundaries and random bits. An independent scalar AArch64 oracle checks all 304 output and guard words per call. It uses separate ordered instructions for Omega and noncontracting Clang, and an explicit fused operation for default Clang scale-add. The driver checks Clang's reversed NaN operands separately. It allows no difference for Omega.

The external timing driver calls each library through a matching function pointer. It rotates the order of all 36 combinations, with 19 warmup rounds followed by 76 measured rounds per pass. Six passes alternate forward and reverse order. Each interval measures 12,000 calls with the process cycle counter from `proc_pid_rusage`. Timed inputs are multiples of 2⁻¹⁵ with a factor of 0.75 so the product is exactly representable. The verification inputs separately distinguish fusion.

## Repository checks

The CLI regression runs the two registered tests with all independent stage validators. On Apple Silicon it also checks that the same function contains the broadcast, paired loads and stores, separate packed arithmetic and scalar cleanup.

```sh
timeout 2400 mbx test --release -j 4 -p selected-instruction-analyses -p target-operations-to-selected-instructions -p selected-instructions-to-selected-instructions -p isa-aarch64 --lib --tests --no-fail-fast </dev/null
timeout 1500 mbx test --release -j 4 -p omega --test packed_integer counted_f32 </dev/null
```

## Reference check

On 2026-12-17 we checked the instruction forms and the floating-point contraction setting. The searches were `site:developer.arm.com A64 FADD vector FPAdd FPCR FMUL Advanced SIMD 4S` and `site:clang.llvm.org -ffp-contract=off on clang floating-point contraction`. Arm's [A64 overview](https://developer.arm.com/-/media/Files/pdf/graphics-and-multimedia/ARMv8_InstructionSetOverview.pdf#page=36) shows the four single-precision lanes. Clang's [command reference](https://clang.llvm.org/docs/ClangCommandLineReference.html#cmdoption-ffp-contract) distinguishes disabled contraction from same-statement contraction. We checked both choices in the emitted code. Disabling contraction alone does not guarantee the same operand order for two NaNs.
