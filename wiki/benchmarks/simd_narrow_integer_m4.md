# Narrow integer loops on Apple M4

The byte add, XOR and AND loops in [#21244](https://github.com/CathedralOS/Omega/pull/21244) ran **1.43–1.74× faster** than the previous one-vector loops on hot buffers. Halfword XOR improved by 1.38–1.62×. Halfword add and multiply already used four-vector groups. Their six disassemblies were identical across builds and their median paired speedups were 1.000×.

For 512 fixed elements, the candidate and Clang took about 24 cycles per byte-array call and 48 per halfword-array call. At a runtime count of 501, the candidate still took 5–15% more cycles than Clang on bytes and 19–21% more on halfwords. These measurements include the guards, remainder and function call.

## Cycles per call

Each row gives median process cycles for 384 matched rounds. Speedup is the median of the within-round ratios of previous to new Omega cycles. The last column repeats that calculation for rounds where all three intervals reached 3.5 process cycles per elapsed nanosecond. The count in parentheses gives the size of this subset. The threshold does not identify the physical core.

| Elements | Operation | Previous | New | Clang -O3 | Speedup | Higher-rate subset |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| fixed 256 | u8 add | 22.76 | 12.60 | 12.17 | 1.741× | 1.815× (214) |
| fixed 256 | u8 xor | 22.73 | 12.61 | 12.16 | 1.739× | 1.811× (219) |
| fixed 256 | u8 and | 23.15 | 12.49 | 12.16 | 1.742× | 1.809× (226) |
| fixed 256 | i16 xor | 39.25 | 24.18 | 24.18 | 1.620× | 1.633× (219) |
| fixed 256 | i16 add | 24.23 | 24.25 | 24.18 | 1.000× | 1.000× (187) |
| fixed 256 | i16 mul | 24.18 | 24.18 | 24.19 | 1.000× | 0.999× (191) |
| fixed 512 | u8 add | 39.28 | 24.19 | 24.17 | 1.620× | 1.636× (198) |
| fixed 512 | u8 xor | 39.23 | 24.16 | 24.18 | 1.620× | 1.636× (205) |
| fixed 512 | u8 and | 39.25 | 24.21 | 24.18 | 1.617× | 1.634× (202) |
| fixed 512 | i16 xor | 72.11 | 48.22 | 48.19 | 1.478× | 1.496× (184) |
| fixed 512 | i16 add | 48.17 | 48.19 | 48.19 | 1.000× | 1.000× (200) |
| fixed 512 | i16 mul | 48.16 | 48.18 | 48.18 | 1.000× | 1.000× (189) |
| runtime 512 | u8 add | 41.13 | 25.20 | 24.17 | 1.596× | 1.603× (199) |
| runtime 512 | u8 xor | 40.37 | 25.23 | 24.18 | 1.581× | 1.597× (195) |
| runtime 512 | u8 and | 40.39 | 25.25 | 24.20 | 1.591× | 1.597× (197) |
| runtime 512 | i16 xor | 75.14 | 50.20 | 48.19 | 1.463× | 1.485× (172) |
| runtime 512 | i16 add | 50.20 | 50.20 | 48.18 | 1.000× | 1.000× (176) |
| runtime 512 | i16 mul | 50.13 | 50.18 | 48.16 | 1.000× | 0.999× (180) |
| runtime 501 | u8 add | 52.74 | 35.27 | 33.45 | 1.428× | 1.446× (175) |
| runtime 501 | u8 xor | 53.30 | 35.44 | 31.35 | 1.433× | 1.475× (168) |
| runtime 501 | u8 and | 52.95 | 35.23 | 30.59 | 1.438× | 1.475× (185) |
| runtime 501 | i16 xor | 85.74 | 60.81 | 50.83 | 1.378× | 1.397× (150) |
| runtime 501 | i16 add | 60.13 | 60.74 | 50.24 | 1.000× | 1.001× (165) |
| runtime 501 | i16 mul | 60.55 | 60.14 | 50.21 | 1.000× | 1.000× (168) |

## What changed

The [earlier selector](simd_unroll_m4.md) already chose four vectors for i16 addition, subtraction, multiplication, AND and OR. The selector required a nonzero scaling shift even though the byte index already had the right units. The cost model also skipped byte addition, subtraction and XOR. The same XOR instruction implements halfword XOR, so that case missed grouping too.

The [loop matcher](../../source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses/src/auto_vectorize.rs) now distinguishes an index measured in bytes from an index that needs conversion. One full byte vector fits when the unsigned distance to the end is at least 16. That guard makes `end - 15` safe to use as the first invalid vector start, even when code motion computes the subtraction early. A four-vector iteration needs another 48 bytes. The group guard checks that the distance to the one-vector cutoff exceeds 48 before using the smaller cutoff. This also works when a short range would wrap the subtraction. The single-vector loop and the scalar tail both use the same unscaled index.

For example, a runtime count of 501 bytes from zero uses seven 64-byte groups, three indexed vectors and five scalar operations. The halfword loop processes the same element count in fifteen groups, two indexed vectors and five scalar operations. It retains the shift-overflow check and recovers the scalar index once on exit.

## Group selection and machine code

The [selector](../../source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses/src/auto_vectorize/unroll.rs) compares equal amounts of work. For two inputs, one simple vector operation and one output, its scores below assume no spill charge. A pair still transfers two registers.

| Vectors | Transfers | Quarter cycles per group | Instructions per group | Quarter cycles for four vectors |
| ---: | --- | ---: | ---: | ---: |
| 1 | Indexed | 4 | 7 | 16 |
| 2 | Single | 6 | 14 | 12 |
| 2 | Paired | 6 | 11 | 12 |
| 4 | Single | 12 | 22 | 12 |
| 4 | Paired | 12 | 16 | 12 |

Four paired vectors win the tie on instruction count. The constant-bound tests use a single vector for 16–31 bytes, one pair at 32 and 63 bytes, and two pairs at 64 and 256 bytes. A runtime bound permits four vectors with a guarded entry. Run `mbx test --release -p selected-instruction-analyses --lib auto_vectorize:: -- --nocapture --test-threads=1` for the decisions and register estimates.

The following group from `otool -tvV` on `_fixed256_u8_add` starts at offset `0x684`. The byte index is in `x3`. The three array bases stay in `x0`, `x1` and `x2`.

```asm
add      x4, x0, x3
ldp      q4, q5, [x4]
ldp      q2, q0, [x4, #0x20]
add      x4, x1, x3
ldp      q7, q6, [x4]
ldp      q3, q1, [x4, #0x20]
add.16b  v4, v4, v7
add.16b  v5, v5, v6
add.16b  v2, v2, v3
add.16b  v0, v0, v1
add      x4, x2, x3
stp      q4, q5, [x4]
stp      q2, q0, [x4, #0x20]
add      x3, x3, #0x40
cmp      x3, #0xc1
b.lo     0x100000684
```

Across 39 exports, each candidate had a 64-byte group, an indexed 16-byte loop and a scalar store. None used the stack. The scale and mask exports each issued one `dup.8h` or `dup.16b` before the grouped and indexed operations. The arithmetic kernels used `add.8h`, `sub.8h`, `mul.8h`, `add.16b` and `sub.16b`. Both element sizes use `eor.16b`, `and.16b` and `orr.16b` for bitwise operations.

## How to reproduce the comparison

Use two disjoint input arrays and one exclusively borrowed output. For each operation, count from zero to the exclusive end, incrementing by one. The Omega expressions are `source[lane] +% other[lane]`, `source[lane] *% other[lane]` (halfwords only), `source[lane] ^ other[lane]` and `source[lane] & other[lane]` (bytes in the timed AND case). The Clang reference uses unsigned arithmetic with explicit truncation. The runtime exports leave the output unchanged above 512.

Build the shared libraries for `macos_arm64` with `--offline --every-validator`. The build plan selects LoopFusion, AutoVectorize, InvariantBlockParameterElimination, PgoBlockLayout, PostAllocPeephole, ControlFlowCleanup, SparseConditionalConstantPropagation, CopyPropagation, DeadPureScalarElimination, ProofCheckElision, UnsignedPowerOfTwoRemainderMask, SelectedAcyclicCallInlining, SelectedPackedVectorPromotion and SelectedBoundedExactExtraction.

[PR #21188](https://github.com/CathedralOS/Omega/pull/21188) made invariant block parameter elimination optional. With the old build file, the newer compiler repeatedly saved and reloaded the three pointers on the stack and emitted scalar loops. Adding just InvariantBlockParameterElimination reproduced the earlier library from `b2e7ab0c0` byte for byte (SHA-256 `d79e8c276837cc6287536fe553121e82cc64687b4dba4b284001b0bebaf7c073`). The control compiler from `8a54736cd` and the candidate from `8efa5f325` both used the updated build plan.

The driver calls all three dynamic libraries through matching function pointers on an Apple M4 running macOS 27.2.1. Apple Clang 21.0.0 built the C reference with `-O3`. The driver requests user-interactive quality of service. Each round rotates the order of operations and libraries. Each timed interval measures 12,000 calls on hot buffers with `proc_pid_rusage` process cycles. A 96-round run with identical Omega binaries gave median paired ratios of 0.998–1.004 across the 24 cases. Four measured passes alternated forward and reverse traversal. Each ran nine warmup rounds and 96 recorded rounds. The 27,648 timed intervals include one with a minor page fault. Other builds were active on the machine.

## Correctness checks

Before timing, a scalar reference checked the full output and both guards for 39 exports in each of the three libraries. Each export ran 2,060 cases at offsets 0, 1, 3 and 7 elements. The runtime counts included every value from 0 through 512, plus 513 and the maximum unsigned 64-bit value. The inputs exercised signed extrema, wrapping and varying scalar operands.

Two separate Omega programs ran 22 runtime and 16 fixed-bound tests with `omega build --offline --every-validator --compare-tests --target macos_arm64 build.omg`. They checked nonzero starts, empty and reversed ranges, partial groups, scalar tails and unchanged sentinels. All native and Psi results agreed, both executables exited successfully and all three stage validators passed.
