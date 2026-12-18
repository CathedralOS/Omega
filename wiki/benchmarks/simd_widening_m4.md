# Widening integer maps on Apple M4

[PR #21863](https://github.com/CathedralOS/Omega/pull/21863) cuts the fixed 256-element signed MAC from 74.13 to **49.81 cycles** and byte scale-add from 74.12 to **43.13 cycles**. Apple Clang -O3 took 47.44 and 41.24 cycles in the same run. Both fixed cases take about 5% more cycles than Clang. The largest remaining gap is scale-add at 251 elements, where Omega takes 9.99 more cycles.

## Unrolling on M4

The experiment used the original kernels, Clang 21.0.0 reference and driver described [below](#measurement). The one-vector control built from `238fb2bf933` with the stale inline-body destructuring corrected produced the exact library bytes from #21248. All three libraries passed 12,288 oracle checks in total. Each row reports the median of all 240 rounds. Other compiler jobs ran on the host.

| Operation | Elements | 1× | 4× with cleanup | Clang | 4× p10–p90 | Instructions (1× / 4× / Clang) |
|---|---|---:|---:|---:|---:|---:|
| i16 MAC | fixed 256 | 74.13 | 49.81 | 47.44 | 48.88–50.15 | 544 / 293 / 168 |
| i16 MAC | runtime 256 | 77.12 | 50.62 | 48.11 | 50.49–51.10 | 549 / 298 / 193 |
| i16 MAC | runtime 251 | 83.62 | 56.12 | 51.59 | 55.12–57.14 | 572 / 337 / 252 |
| i16 MAC | runtime 241–256 | 91.97 | 51.82 | 49.95 | 51.58–52.19 | 552 / 316 / 238 |
| u8 scale-add | fixed 256 | 74.12 | 43.13 | 41.24 | 42.12–43.54 | 609 / 390 / 275 |
| u8 scale-add | runtime 256 | 75.13 | 44.12 | 39.16 | 43.13–47.12 | 614 / 395 / 306 |
| u8 scale-add | runtime 251 | 84.13 | 51.12 | 41.13 | 48.13–54.13 | 629 / 424 / 333 |
| u8 scale-add | runtime 241–256 | 89.95 | 49.45 | 44.49 | 48.88–50.49 | 612 / 406 / 322 |

### How the selector chose four vectors

The [unroller](../../source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses/src/auto_vectorize/unroll.rs) counts narrow loads and shared extensions once per input register. Each paired memory instruction still consumes two transfer slots. A diagnostic build recorded the following costs for both fixed and runtime bounds. Each cell gives quarter cycles and instruction count for one body. These scores rank steady-state alternatives and exclude entry, cleanup and call overhead.

| Operation | 1× | 2× paired | 4× paired | Choice |
|---|---:|---:|---:|---|
| i16 MAC | 4 / 8 | 6 / 12 | 12 / 16 | 4× paired |
| u8 scale-add | 6 / 9 | 10 / 14 | 20 / 22 | 4× paired |

For equal work, two 2× bodies tie one 4× body on throughput. Four vectors win on instruction count in both cases. At 251 elements the loop executes 15 groups of 16, two groups of four and three scalar steps. When a fixed upper bound permits only two or three word vectors, a 2× body needs only an eight-byte source load. The single-vector cleanup reads four bytes.

The first 4× MAC recomputed the destination address for the stores. It took 51.26 cycles and 310 instructions at fixed 256. Sharing that address saves one instruction on each of 16 trips. Comparing the group count directly at entry saves one more. The first run had a wide p10–p90 interval of 50.42–101.25 cycles, so the instruction reduction is stronger evidence than the small timing difference.

The complete fixed MAC body from `otool -tvV` processes 16 elements.

```asm
add	x11, x6, x9, lsl #3
ldp	q5, q0, [x11]
add	x11, x7, x9, lsl #3
ldp	q6, q1, [x11]
add	x11, x8, x9, lsl #4
ldp	q3, q7, [x11]
ldp	q4, q2, [x11, #0x20]
smlal.4s	v3, v5, v6
smlal2.4s	v7, v5, v6
smlal.4s	v4, v0, v1
smlal2.4s	v2, v0, v1
stp	q3, q7, [x11]
stp	q4, q2, [x11, #0x20]
add	x9, x9, #0x4
cmp	x9, x10
b.lo	0x100000290
```

The scale-add body reads 16 bytes once. The zero-shift forms below are UXTL, UXTL2, SXTL and SXTL2. The remaining instructions copy the invariant bias for each MLA and store two pairs of Q registers.

```asm
add	x11, x7, x9, lsl #2
ldr	q3, [x11]
ushll.8h	v2, v3, #0x0
ushll2.8h	v3, v3, #0x0
sshll.4s	v6, v2, #0x0
sshll2.4s	v5, v2, #0x0
sshll.4s	v2, v3, #0x0
sshll2.4s	v3, v3, #0x0
```

The [registered fixture](../../source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses/tests/fixtures/widening/positive/counted_maps/tests.omg) preserves the 11-element case and adds 43 updates starting at lane one. The latter exercises both cleanup paths for word and halfword results and checks untouched guards.

## Original single-vector results

On 256 elements, widening signed multiply-accumulate fell from 331.83 to 74.18 cycles per call. Unsigned byte scale-add fell from 318.15 to 74.15. Apple Clang took 48.14 and 41.28 cycles respectively. [PR #21248](https://github.com/CathedralOS/Omega/pull/21248) groups four word results or eight halfword results. The scalar loop branched once per element. Each vector load now reads only the number of input elements that fit the wider output. This matters at the last complete group, where a 16-byte source read could run past the end.

## Which values can use a long multiply?

The [selector](../../source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses/src/auto_vectorize/widening.rs) keeps both extensions in the expression until it can match the operands. Two signed halfwords use SMULL or SMLAL. Two unsigned bytes with a halfword result use UMULL or UMLAL. For word results, zero-extending a byte first leaves the halfword in 0 through 255, so the signed halfword forms are also exact. A full-width factor stays in word lanes. The arithmetic in these measurements wraps modulo 2³².

A read of the destination is safe only at the same address, stride and index before the store. A separate input must be disjoint from the destination. The original scalar loop handles the remaining lanes starting at `start + floor((end - start) / lanes) * lanes` after the entry guard proves there is a complete group. For example, 251 words use 62 groups and three scalar iterations.

## Measurement

The host was an Apple M4 running macOS 27.2.1. Apple Clang 21.0.0 compiled a separate shared library with `-O3`, unsigned output arithmetic and disjoint pointers. The fixed kernels process 256 elements. Runtime counts above 256 leave the destination untouched. In the varying case every count from 241 to 256 occurs equally often. Both scale arguments are runtime i32 values, including in the fixed loop.

The two inner loops compute these expressions, with `lane` ranging from zero to the exclusive bound.

```omega
output[lane] = ((left[lane] as i32) *% (right[lane] as i32)) +% output[lane];
output[lane] = ((source[lane] as i32) *% factor) +% bias;
```

The driver calls each shared library through a function pointer on the same thread with user-interactive QoS. It measures process cycles and retired instructions with `proc_pid_rusage`. Each interval covers 12,000 calls with hot buffers. The schedule rotates all six library orders and checks the entire output after each interval. Before timing, an independent scalar oracle checks 1,024 cases per kernel per library, including every count from 0 through 257, the largest u64, extreme values, varying vector alignment and untouched guards.

The table gives median process cycles per call over 240 rounds after 18 warmups. The control disabled only `AutoVectorize`. Its library matched the pre-change compiler output byte for byte. Omega was built from `0393dbdb5` with the release profile and Rust optimizer level 1. This setting affects the compiler executable. Both generated libraries used the same Omega optimization plan apart from the control switch.

| Operation | Elements | Before | After | Clang | Speedup | After / Clang | After p10–p90 | Instructions (before / after / Clang) |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| i16 MAC | fixed 256 | 331.83 | 74.18 | 48.14 | 4.47× | 1.54× | 73.15–76.14 | 2839 / 544 / 168 |
| i16 MAC | runtime 256 | 333.59 | 75.18 | 48.13 | 4.44× | 1.56× | 74.14–78.17 | 2842 / 549 / 193 |
| i16 MAC | runtime 251 | 327.89 | 83.15 | 51.60 | 3.94× | 1.61× | 79.15–88.04 | 2787 / 572 / 252 |
| i16 MAC | runtime 241–256 | 324.43 | 91.62 | 50.01 | 3.54× | 1.83× | 89.21–95.45 | 2762 / 552 / 238 |
| u8 scale-add | fixed 256 | 318.15 | 74.15 | 41.28 | 4.29× | 1.80× | 73.15–77.14 | 2327 / 609 / 275 |
| u8 scale-add | runtime 256 | 321.23 | 75.16 | 39.18 | 4.27× | 1.92× | 74.14–78.19 | 2331 / 614 / 306 |
| u8 scale-add | runtime 251 | 314.30 | 81.16 | 41.15 | 3.87× | 1.97× | 78.14–86.79 | 2286 / 629 / 333 |
| u8 scale-add | runtime 241–256 | 311.74 | 88.95 | 44.06 | 3.50× | 2.02× | 87.00–91.79 | 2265 / 612 / 322 |

Speedup divides the before median by the after median. The next column divides the after median by Clang’s median. All rounds contribute, and instruction counts are rounded to the nearest instruction per call. The host ran other compiler jobs with no CPU affinity for this experiment. Running identical scalar libraries in the two Omega slots over 48 rounds gave median within-round ratios of 0.95–1.07 across the eight cases. Treat small differences with caution.

The final compiler at `e26eedc82` produced byte-identical control and NEON libraries to the measured revision. An earlier run at `3888bd329` used the same bytes. Fixed MAC took 336.66, 75.55 and 47.74 cycles for the control, candidate and Clang respectively. Fixed scale-add took 324.77, 74.89 and 41.62. The table uses the later run throughout.

## Code generation

Clang unrolls the fixed MAC across the whole buffer, pairing Q-register loads and stores and alternating SMLAL with SMLAL2. For scale-add it uses both halves of the byte and halfword vectors, copies the broadcast bias and issues MLA. Omega uses a shared group index. Each base absorbs the starting displacement in the preheader, so no access in the body needs a separate address add.

The fixed signed MAC updates four outputs per iteration. The only ADD advances the group index.

```asm
ldr  d1, [x7, x5, lsl #3]
ldr  d2, [x8, x5, lsl #3]
ldr  q0, [x9, x5, lsl #4]
smlal.4s  v0, v1, v2
str  q0, [x9, x5, lsl #4]
add  x5, x5, #0x1
cmp  x5, x6
b.lo  0x100000284
```

The fixed scale-add reads four bytes and uses the zero-shift forms of USHLL and SSHLL (UXTL and SXTL). A copy preserves the broadcast bias across iterations.

```asm
ldr  s2, [x8, x6, lsl #2]
ushll.8h  v2, v2, #0x0
sshll.4s  v3, v2, #0x0
mov.16b  v2, v1
mla.4s  v2, v3, v0
str  q2, [x9, x6, lsl #4]
add  x6, x6, #0x1
cmp  x6, x7
b.lo  0x1000003f0
```

## Checks

The four benchmark entry points passed 12,288 oracle comparisons across three libraries. A separate set of 39 native/Psi tests covered wrapping arithmetic, proved exact arithmetic and intermediate truncation. The nine cases that truncate before widening emitted no long multiplies. Each comparison also passed all three stage validators.

The [registered comparison](../../source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses/tests/fixtures/widening/positive/counted_maps/tests.omg) checks signed MAC, unsigned halfword MAC and a negative full-width factor. Each starts at one, ends at twelve and verifies both guard elements.

```sh
fixture=source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses/tests/fixtures/widening/positive/counted_maps
timeout 90 target/release/omega build --target macos_arm64 --offline --every-validator --compare-tests "$fixture/build.omg" </dev/null
```

## Instruction references

See `vmlal_s16` and `vmlal_u8` in [Arm's Advanced SIMD intrinsics reference](https://arm-software.github.io/acle/neon_intrinsics/advsimd.html) and the scaling bit for [SIMD register-offset loads](https://www.scs.stanford.edu/~zyedidia/arm64/ldr_reg_fpsimd.html). The encoder tests pin words checked against the Apple integrated assembler.
