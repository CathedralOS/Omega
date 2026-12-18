# Apple M4 counted integer loops

The indexed loop from [#21082](https://github.com/CathedralOS/Omega/pull/21082) took a branch every four i32 elements. [#21138](https://github.com/CathedralOS/Omega/pull/21138) gives the selector a choice of one, two or four vectors and either single or paired transfers for the wider loops. Each loop still accepts nonzero starts. After a group, the one-vector loop consumes the remaining complete vectors and the scalar loop consumes the last zero to three words.

## Selection

For 256 words the multiply-add reads 128 Q registers and writes 64. [M4 performance core measurements](https://jia.je/hardware/2025/05/21/apple-m4/#loadstore) give peaks of three 16-byte loads, two stores, or four combined transfers per cycle. The lower bound for this traffic is `max(128/3, 64/2, 192/4) = 48` cycles in L1. A pair instruction still transfers two registers. This estimate excludes entry, exit, misses and other work on the machine.

The [loop DP](../../source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses/src/auto_vectorize/unroll.rs) compares equal amounts of work at each doubling. Its only carried dependency is the byte counter. It prices transfer bandwidth, arithmetic issue and front-end pressure, then charges spills separately for the integer and vector register banks. The [arithmetic DP](../../source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/src/aegraph/dp_extract/simd.rs) also measures the longest producer path in each acyclic region, including copies after placement.

The multiply-add trace before arithmetic fusion gave these costs. The unit is a quarter cycle. Each entry in the last column covers the same four vectors.

| Group | Transfers | Group cost | Instructions per group | Cost for four vectors |
| --- | --- | ---: | ---: | ---: |
| 1× | Indexed | 4 | 8 | 16 |
| 2× | Single | 7 | 16 | 14 |
| 2× | Paired | 6 | 13 | 12 |
| 4× | Single | 12 | 26 | 12 |
| 4× | Paired | 12 | 20 | 12 |

At equal throughput the four-vector paired body wins on dynamic instruction count. Its nine estimated vector registers include the invariant coefficient. The multiply and add kernels each score 8 quarter cycles at width four, using five estimated vector registers. A later rewrite turns four multiply/add pairs into four MLA instructions. The six memory operations, four MLAs, three address adds and three loop-control instructions make 16 instructions per group. There are no stack transfers in that loop. The independent pairing pass can still combine adjacent single transfers, so disabling pairs in the loop selector alone does not isolate the cost of hardware pairing.

## Measurement protocol

The control was built at `7ca9f45a6`. Its shared library matched the output from the archived #21082 compiler byte for byte. Both builds enabled AutoVectorize, LoopFusion, PgoBlockLayout, PostAllocPeephole, selected vector promotion and bounded exact extraction with the same fixture. The reference was Apple Clang 21.0.0 with `-O3`, disjoint inputs and unsigned arithmetic modulo 2³². The Omega and Clang runtime kernels leave the output untouched above 256. The coefficient is a runtime argument in both fixed and variable length functions.

The macOS driver calls three shared libraries through matched function pointers. It checks each function on 1,024 inputs against an independent scalar calculation, including all lengths from 0 to 256, 257, the largest u64, alignment offsets and guard words. The native/Psi suite separately exercises nonzero starts, inverted ranges and tails. A 251-element call uses 15 four-vector groups, two indexed vectors and three scalars.

Each pass rotates the measurements through 19 warmup rounds followed by 76 retained rounds. A round times 12,000 complete calls per case using `proc_pid_rusage` process cycles. A changing-count run calls every length from 241 through 256 equally often. The driver runs three forward and reverse pairs for the final release comparison. Its timing thread requests user-interactive QoS for all three libraries. The data measure small hot buffers on one Apple M4 running macOS 27.2.1.

## Cycles per call

Other Omega and Rust builds ran concurrently. A first release comparison showed two clusters near 2.8 and 3.9 process cycles per elapsed nanosecond. Across its 456 matched rounds, fixed multiply-add measured 83.94 / 60.38 / 56.66 cycles for the control, change and Clang. Runtime 256 measured 85.76 / 63.11 / 57.31. The timings below come from a fresh confirmation run.

Before that run we set a common cutoff of 3.5 process cycles per elapsed nanosecond. Each of the three measurements in a round had to meet it. This separates faster sustained execution from slower or interrupted intervals without asserting core affinity. The first three numeric columns give the medians for those matched rounds. The last column includes **all 456 rounds** per case. No timed interval incurred a minor page fault, and the three sampled output words agreed in every round.

| Count | Operation | Before | After | Clang -O3 | Rounds | All rounds, before / after / Clang |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| Fixed 256 | Multiply-add | 71.34 | 48.40 | 48.38 | 235 | 74.71 / 51.05 / 49.81 |
| Fixed 256 | Multiply | 71.20 | 36.78 | 36.19 | 237 | 72.30 / 39.55 / 37.45 |
| Fixed 256 | Add | 71.22 | 37.44 | 36.34 | 213 | 73.34 / 42.33 / 38.95 |
| Runtime 256 | Multiply-add | 75.19 | 50.24 | 48.53 | 218 | 78.16 / 55.19 / 51.90 |
| Runtime 256 | Multiply | 74.08 | 37.18 | 36.52 | 238 | 76.17 / 40.56 / 39.87 |
| Runtime 256 | Add | 73.23 | 37.80 | 36.93 | 235 | 76.15 / 41.77 / 41.24 |
| Runtime 251 | Multiply-add | 80.19 | 55.43 | 51.14 | 219 | 83.41 / 60.06 / 53.00 |
| Runtime 251 | Multiply | 79.16 | 40.27 | 37.16 | 228 | 82.20 / 43.82 / 41.27 |
| Runtime 251 | Add | 80.15 | 40.14 | 37.21 | 241 | 83.16 / 44.48 / 41.69 |
| Runtime 241–256 | Multiply-add | 91.14 | 52.89 | 49.33 | 218 | 95.01 / 58.16 / 52.14 |
| Runtime 241–256 | Multiply | 88.59 | 36.91 | 36.28 | 245 | 91.04 / 40.66 / 40.54 |
| Runtime 241–256 | Add | 91.17 | 37.67 | 36.20 | 239 | 94.36 / 42.39 / 42.00 |

For fixed multiply-add the change beat the control in all 235 qualifying rounds and 417 of 456 overall. The faster group's 10th–90th percentiles were 70.28–77.53 cycles before, 45.67–54.76 after and 45.81–52.27 for Clang. The 0.02-cycle median difference from Clang is below the run-to-run variation. Runtime 256 still costs 1.71 cycles more than Clang in this group. Runtime 251 leaves a 4.29-cycle gap.

In a separate 152-round comparison, limiting the selector to two vectors with pairs gave 50.21 cycles for fixed multiply-add versus 48.53 at four vectors and 48.40 for Clang. Four vectors won 117 rounds. With a runtime count of 256 the corresponding medians were 51.64, 50.86 and 48.67. Four vectors won 89 rounds. These include all rounds of that experiment. A control comparing identical one-vector code gave a median paired ratio of 1.00 for both counts.

## Emitted multiply-add

The old loop at `0x404` loaded two vectors with indexed `ldr`, computed one `mla.4s`, stored one vector and advanced 16 bytes. This is the new steady-state loop and cleanup check from `otool -tvV` for `_input_mac`. Addresses are offsets from the image base.

```asm
0x590  add  x5, x1, x2
0x594  ldp  q16, q6, [x5]
0x598  ldp  q3, q1, [x5, #0x20]
0x59c  add  x5, x3, x2
0x5a0  ldp  q5, q7, [x5]
0x5a4  ldp  q4, q2, [x5, #0x20]
0x5a8  mla.4s  v5, v16, v0
0x5ac  mla.4s  v7, v6, v0
0x5b0  mla.4s  v4, v3, v0
0x5b4  mla.4s  v2, v1, v0
0x5b8  add  x5, x4, x2
0x5bc  stp  q5, q7, [x5]
0x5c0  stp  q4, q2, [x5, #0x20]
0x5c4  add  x2, x2, #0x40
0x5c8  cmp  x2, #0x3c4
0x5cc  b.lo  0x100000590
0x5d0  cmp  x2, #0x3f4
0x5d4  b.hs  0x1000005f4
```

The group cutoff is 964 bytes, so the last group starts at byte 960 and ends at 1024. The indexed cleanup uses the original cutoff of 1012 bytes. The runtime loop at `0x874` has the same operations, with a register bound in `x8`. It first checks the unsigned distance to the one-vector cutoff. The distance must exceed 48 bytes before the grouped loop can use the smaller bound. A short range takes the existing cleanup path even if the subtraction used to form the group bound wrapped.

Clang's multiply-add uses post-indexing on the second pair per array and a decrementing loop count. Omega computes each base plus the common byte index. The runtime version also retains the range and shift-overflow checks.

## Calibration and limits

We timed 4,096 repetitions of 64 explicit NEON instructions, using the same process counter and 3.5 cycles/ns cutoff as the confirmation run. Each case had four warmups and 31 samples. A dependent chain measured latency. Sixteen independent destination registers measured issue rate. For `mla`, feeding the previous result to either the accumulator or a product input gave the same latency.

| Operation | i32x4 dependent median | i32x4 independent minimum | i16x8 dependent median | i16x8 independent minimum |
| --- | ---: | ---: | ---: | ---: |
| ADD | 2.006 | 0.255 | 2.006 | 0.261 |
| MUL | 3.006 | 0.256 | 3.006 | 0.255 |
| MLA | 3.006 | 0.256 | 3.006 | 0.256 |

All values are cycles per instruction including the amortized loop and measurement overhead. The [shared model](../../source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses/src/simd_cost.rs) uses two, three and three cycles of latency respectively. Rounding reciprocal throughput to quarter cycles gives one unit for each operation. The compiler previously priced independent MUL and MLA at two units. The multiply-add loop stays limited by memory transfers with either price.

The [compiler's host calibrator](../../source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/src/aegraph/bytes/cost_calibrator.rs) measured a 5.67-cycle stack round trip. Its pricing rule rounds to six cycles and adds one for a vector spill. The selector estimates the excess over a budget of 24 registers in each bank. Final allocation determines actual spills. The loop model omits startup, branch prediction, cache misses and out-of-order simulation.

## Checks

The workload uses the same expression in each backend. In the multiply-add case, input and bias are disjoint from output, and the expression is `output[lane] = (source[lane] *% factor) +% bias[lane]`. The two other variants keep just the product or compute `source[lane] +% factor`. The native/Psi runs used `omega build --offline --every-validator --compare-tests --target macos_arm64` on three test applications. The new application alone checks 332 ranges, including ends of 39 and 40, and verifies all untouched positions.

To print the selector's five multiply-add scores and exercise both spill thresholds, run the following from the repository root in a worker.

```sh
timeout 120 mbx test --release -p selected-instruction-analyses --lib auto_vectorize::unroll -- --nocapture </dev/null
timeout 120 mbx test --release -p selected-instructions-to-selected-instructions --lib dp_extract::simd -- --nocapture </dev/null
```

The SIMD extraction tests distinguish two independent multiplies followed by an add from the shorter, serial multiply-accumulate sequence. They also cover a shared expression where issue pressure changes the winner, and a target missing a constituent row.
