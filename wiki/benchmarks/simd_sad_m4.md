# Apple M4 absolute differences and sums

A scalar SAD loop computed both subtractions, normalized them and selected one result for every element. The [matcher](../../source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses/src/auto_vectorize/absolute_difference.rs) proves which subtraction the select takes and how the result reaches the store or wrapping sum. The fixed 256-byte kernel went from 663.19 to 15.40 median process cycles per call. Apple Clang took 33.45. For 251 bytes and for signed words, the two compilers’ timing ranges overlapped.

## Measurements

I measured calls into three native arm64 shared libraries on a 10-core Apple M4 with 16 GB of RAM, macOS 27.2.1 and Apple Clang 21.0.0. The two Omega builds used identical sources and optimizations except for `--disable-optimization AutoVectorize` on the control. The control image matched the pre-change image byte for byte. The C reference used `clang -O3 -dynamiclib`, compared signed words before subtracting as unsigned words and accumulated modulo 2³². All three libraries checked the same runtime upper bound of 256.

Each cell gives the median cycles per call and the 10th–90th percentile interval. Speedup is the median of the control-to-candidate ratio **within each round**. Other compiler jobs were running on this machine. The first table includes the [AArch64 loop-control change](https://github.com/CathedralOS/Omega/commit/47bcf66710be4b73622abbb083641ee02cdc6c08).

| Input | Count | Omega control | Omega NEON | Clang -O3 | Paired speedup |
| --- | --- | ---: | ---: | ---: | ---: |
| u8 | fixed 256 | 663.19 (506.36–867.45) | 15.40 (12.20–22.46) | 33.45 (25.39–37.02) | 38.88× |
| u8 | runtime 256 | 653.46 (506.19–866.60) | 16.13 (14.16–25.59) | 30.91 (30.40–44.64) | 35.57× |
| u8 | runtime 251 | 631.96 (496.70–842.55) | 36.62 (29.82–62.06) | 34.75 (33.59–57.59) | 16.13× |
| i32 | fixed 256 | 648.28 (529.56–820.28) | 50.51 (44.22–70.75) | 51.48 (43.64–67.52) | 12.02× |
| i32 | runtime 256 | 575.37 (497.95–862.28) | 47.17 (44.20–76.67) | 43.84 (43.62–68.35) | 11.27× |
| i32 | runtime 251 | 655.90 (488.51–841.16) | 50.72 (45.06–83.93) | 46.08 (44.81–76.14) | 10.36× |

The driver used `proc_pid_rusage` process cycles around 12,000 calls through a function pointer, rotated and reversed the library order, warmed up for 12 rounds and kept all 96 measured rounds. It checked each group’s checksum. Running the same control in both Omega slots gave paired ratios from 0.988 to 1.025. Inputs were warm and aligned during measurement. The driver checked 1,024 input pairs per width and library separately, including offsets, signed extrema and counts outside the accepted range.

### Earlier run before the loop-control change

The new pass redirected two guard branches in each runtime kernel. The fixed kernels, scalar control and Clang image stayed byte-identical, yet their medians also moved. That variation limits what we can infer from small differences across runs. Paired control-to-control ratios in the earlier run ranged from 0.974 to 1.011.

| Input | Count | Omega control | Omega NEON | Clang -O3 | Paired speedup |
| --- | --- | ---: | ---: | ---: | ---: |
| u8 | fixed 256 | 609.78 (505.92–862.88) | 15.15 (12.15–21.94) | 25.48 (25.38–35.83) | 39.60× |
| u8 | runtime 256 | 672.46 (516.51–821.02) | 18.27 (15.20–25.97) | 35.12 (30.46–44.19) | 31.74× |
| u8 | runtime 251 | 629.13 (496.48–817.76) | 31.01 (30.19–59.96) | 34.58 (33.69–56.88) | 16.39× |
| i32 | fixed 256 | 650.03 (502.56–864.61) | 49.00 (44.04–71.28) | 47.07 (43.58–66.03) | 11.76× |
| i32 | runtime 256 | 647.91 (502.95–862.29) | 46.91 (44.23–76.57) | 44.22 (43.64–69.43) | 11.43× |
| i32 | runtime 251 | 642.50 (493.49–825.04) | 47.53 (44.89–83.24) | 45.43 (44.82–76.78) | 10.92× |

## Emitted code

The [regression build](../../source-rust/application/tests/fixtures/arch_aarch64/positive/auto_vectorize_sad/build.omg) selects four rules. Inlining exposes the loop body, invariant parameter elimination keeps the input pointers in registers, and packed vector promotion lets AutoVectorize see the comparison after if-conversion. Removing any one of those four rules left these benchmark kernels scalar. The timed builds also enabled the same nine scheduling and cleanup rules in both Omega variants.

In the control, `ldrb` or `ldrsw` loads two values. Two `sub` operations and a `cmp` feed `csel` with `hs` for unsigned bytes or `ge` for signed words. The branch on the count remains. The choice of magnitude was already branchless.

These excerpts from `otool -tvV` show the first of four independent accumulators and the horizontal fold in each fixed kernel. Each group advances both inputs by 64 bytes. Clang unrolled the entire fixed byte kernel and used `saba.4s` to fuse absolute difference and addition for words.

```asm
uabd.16b  v16, v16, v19
uadalp.8h v2, v16
// After the complete vectors
add.8h    v2, v2, v3
add.8h    v0, v0, v1
add.8h    v0, v2, v0
uaddlv.8h s31, v0
fmov      w4, s31

sabd.4s   v16, v16, v19
add.4s    v2, v16, v2
// After the complete vectors
add.4s    v2, v2, v3
add.4s    v0, v0, v1
add.4s    v0, v2, v0
addv.4s   s31, v0
fmov      w4, s31
```

The 251-byte case leaves 11 scalar iterations. Initially each one branched back to the vector guards. Routing a plain backedge to the scalar header reduced the median from 48.91 to 31.01 cycles in the earlier experiment. Eleven bytes cannot fill another vector. The 251-word case leaves three scalar iterations.

## Correctness checks

A pair of byte magnitudes contributes at most 510 to a halfword. A batch of 128 vectors reaches at most 65,280 even after combining all four partial sums. A 129th vector could reach 65,790. The generated loop therefore widens the horizontal sum after at most 2,048 bytes and starts a fresh batch. The scalar accumulator receives each batch once.

For `i32::MAX` and `i32::MIN`, comparing the operands first selects a difference with all bits set. Taking the absolute value after wrapping the subtraction gives 1, so that form uses `sub.4s` and `abs.4s`. For signed halfwords the magnitude 65,535 adds 65,535 after widening the inputs, or −1 after narrowing and sign extension. The corresponding pair accumulations use `uadalp.4s` and `sadalp.4s`.

An independent scalar calculation checked 251,757 combinations across 16 exported maps and sums, including guard bytes, nonzero starts and seeds, reversed ranges and inputs up to 4,144 bytes. The [regression fixture](../../source-rust/application/tests/fixtures/arch_aarch64/positive/auto_vectorize_sad/main.omg) checks expected values in Psi and native code. The integration test also disassembles the enabled and disabled exports.

```sh
timeout 2100 mbx test --release -p omega --test build_evaluation arch_aarch64_auto_vectorizes_absolute_differences </dev/null
timeout 2400 mbx test --release -p selected-instruction-analyses -p selected-instructions -p isa-aarch64 -p isa-x86_64 -p target-aarch64 -p target-x86_64 -p register-model --lib </dev/null
```

## Instruction reference

I checked the [Arm Neon intrinsics tables](https://arm-software.github.io/acle/neon_intrinsics/advsimd.html) on 2026-12-17 for `vpadalq_u8`, `vaddlvq_u16` and `vabdq_s32` using the search `site:arm-software.github.io ACLE vpadalq_u8 vaddlvq_u16 vabdq_s32 NEON`. Pairwise accumulation widens by one lane size. The horizontal widening sum from halfwords produces a word.
