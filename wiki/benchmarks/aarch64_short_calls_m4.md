# Short AArch64 calls and counted loops on Apple M4

[PR #21259](https://github.com/CathedralOS/Omega/pull/21259) changes how Omega passes arguments to a sibling function and how counted loops get back to their tests. The [#21138 benchmark](simd_unroll_m4.md) has two useful configurations. Inlining removes the wrapper entirely. A separate tail-call configuration exposes the eight moves and the unconditional branch in the original report.

## Published code

The non-inlined `_fixed_mul` wrapper inserts a zero index in `x1`. It must shift four pointers up one register. Copying in descending order avoids three temporary registers. The next machine begins immediately after the last move in both the macOS Mach-O and Linux ELF output.

```asm
// Before
mov x6, x1
mov x7, x2
mov x8, x3
mov x5, x4
mov x1, #0
mov x2, x6
mov x3, x7
mov x4, x8
b   helper
helper:
mov x0, #0x2aab
```

```asm
// After
mov x5, x4
mov x4, x3
mov x3, x2
mov x2, x1
mov x1, #0
helper:
mov x0, #0x2aab
```

The countdown probe computes `value * 123 + remaining` with wrapping arithmetic. Both versions retain the initial `cbz x0, exit`. Originally every iteration jumped to that test. The new latch branches straight to the body and falls through on the last trip.

```asm
header: cbz  x0, exit
body:   sub  x3, x0, #1
        madd x1, x1, x2, x0
        mov  x0, x3
        cbnz x0, body        // was b header
exit:   mov  x0, x1
        ret
```

There is a separate encoding test for an adjacent subtraction, comparison with zero and conditional backedge. The placed words are `f1000463` (`subs x3, x3, #1`), `54ffffe1` (`b.ne` back four bytes) and `d65f03c0` (`ret`).

The inlined `_runtime_mac` entry already rejects counts above 256. This makes the later overflow check against 2⁶² redundant. The compiler removes the constant, comparison and branch. It also takes the known exit or scalar path directly when a range test repeats.

The three instructions removed from the multiply-add export were

```asm
mov  x6, #0x4000000000000000
// ... setup and range tests ...
cmp  x1, x6
b.hs cleanup
```

The entry check remains `cmp x1, #257`, `b.lo accepted`, `ret`.

The scalar loop used to end with `add x3, x3, #1` and an unconditional branch to a block containing just `cmp x3, x1` and `b.hs exit`. Now it ends with the following sequence.

```asm
add  x3, x3, #1
cmp  x3, x1
b.lo check_remaining
ret
```

The four-vector loop still uses `add x3, x3, #64`, `cmp x3, x8`, `b.lo group`. At count 256 its cutoff is 964 bytes. The counter visits 960 and 1024, skipping 964. A branch on inequality would miss the exit. Memory addresses and the one-vector cleanup also use the live byte offset.

## Cycles per call

All three libraries ran side by side on an Apple M4 with macOS 27.2.1. The first table measures wrapping multiply-add. Each number includes the call, range checks and any cleanup. The one-element tail call exercises the argument shuffle with little arithmetic. The zero-element runtime call includes the entry check and return. Neither is a measurement of a bare call instruction.

The host was shared with other compiler builds. As in [#21138](simd_unroll_m4.md#cycles-per-call), the matched sample requires at least 3.5 process cycles per elapsed nanosecond from **each** library in a round. This filter does not identify the core. The first three columns give medians within that sample. The paired change is the median of after minus before within each matched round, which can differ from subtracting column medians. The last column includes every round. A negative change means fewer cycles.

| Kernel | Before | After | Clang -O3 | Matched rounds | Median paired change | All 456 rounds, before / after / Clang |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Fixed 256 | 47.28 | 47.14 | 47.80 | 151 | -0.012 | 48.68 / 49.34 / 48.58 |
| Runtime 256 | 50.13 | 48.14 | 48.02 | 160 | -1.685 | 51.91 / 49.22 / 49.18 |
| Runtime 251 | 54.17 | 51.16 | 51.06 | 137 | -3.002 | 56.72 / 54.26 / 52.16 |
| Runtime 241–256 | 51.45 | 49.06 | 49.10 | 133 | -2.370 | 54.56 / 53.38 / 50.12 |
| Runtime 0 | 6.01 | 5.01 | 4.01 | 126 | -1.001 | 6.03 / 5.03 / 4.03 |
| Runtime 1 | 8.02 | 5.01 | 4.01 | 119 | -3.001 | 9.22 / 5.41 / 4.73 |
| Tail call, fixed 256 | 48.82 | 47.34 | 47.98 | 154 | -0.504 | 49.35 / 51.03 / 49.39 |
| Tail call, fixed 1 | 6.01 | 5.01 | 3.01 | 113 | -1.000 | 7.91 / 5.04 / 3.03 |

Runtime 256 improved in 155 of 160 matched rounds. Runtime 251 improved in all 137. The remaining differences against Clang were 0.12 and 0.10 cycles respectively. The paired changes across all rounds were −1.30 and −2.69 cycles. Fixed 256 had the same loop instructions and a paired change near zero.

The macOS inlined library went from 488 to 482 instructions. The non-inlined version went from 582 to 547. The one-element wrapper still does useful work, and the measured reduction includes all changes to its code path. The measurements cover these kernels on one M4. They do not establish a speedup for an entire Prism workload.

The prior publication measured 50.24 versus 48.53 cycles for runtime 256 and 55.43 versus 51.14 for runtime 251. Clang varies between runs, so compare it with Omega in the same row. A preliminary run using the identical control twice gave 50.136 and 50.129 cycles for runtime 256, with a paired change of −0.027 across 31 qualifying rounds out of 152.

### Confirmation on the same binaries

A second inlined run used six more passes under concurrent compiler load. The two runs put runtime 256 on opposite sides of Clang by less than 0.36 cycles. At 251 elements the matched medians stayed within 0.19 cycles of Clang in both runs. Unfiltered medians at 251 were farther apart. These results support an improvement over the original Omega build. They do not settle a sub-cycle ranking against Clang.

| Kernel | Before | After | Clang -O3 | Matched rounds | Median paired change | All 456 rounds, before / after / Clang |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Fixed 256 | 47.63 | 47.30 | 47.81 | 95 | -0.005 | 50.57 / 49.29 / 49.95 |
| Runtime 256 | 50.08 | 47.38 | 47.73 | 96 | -2.815 | 53.84 / 50.60 / 50.77 |
| Runtime 251 | 54.20 | 51.15 | 50.97 | 104 | -3.097 | 60.62 / 55.70 / 54.04 |
| Runtime 241–256 | 51.55 | 49.05 | 48.96 | 97 | -2.546 | 58.22 / 53.10 / 53.27 |

### Other operations

The multiply and add results use the first inlined run.

| Kernel | Before | After | Clang -O3 | Matched rounds | Median paired change | All 456 rounds, before / after / Clang |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Fixed 256, multiply | 35.85 | 35.87 | 36.00 | 167 | 0.017 | 37.29 / 37.40 / 37.35 |
| Fixed 256, add | 35.93 | 36.04 | 36.02 | 157 | 0.010 | 37.73 / 38.77 / 37.40 |
| Runtime 256, multiply | 36.52 | 36.16 | 36.05 | 167 | -0.354 | 37.52 / 38.27 / 37.09 |
| Runtime 256, add | 36.54 | 36.30 | 36.12 | 160 | -0.321 | 37.96 / 37.96 / 37.65 |
| Runtime 251, multiply | 39.24 | 36.35 | 35.79 | 165 | -2.909 | 41.51 / 38.70 / 37.91 |
| Runtime 251, add | 39.19 | 36.33 | 35.91 | 161 | -2.813 | 41.27 / 38.78 / 38.00 |
| Runtime 241–256, multiply | 36.13 | 35.82 | 35.77 | 157 | -0.269 | 38.58 / 38.10 / 37.66 |
| Runtime 241–256, add | 36.77 | 35.86 | 35.80 | 163 | -0.712 | 38.89 / 38.32 / 37.72 |

## What the compiler can prove

* The allocator favors one incoming X-register view through forward copy links when the candidate domains permit it. The interference and legality tests still decide which homes are possible.
* For a direct AAPCS64 sibling transfer, the emitter tracks the source of each final argument, protects hidden and extended inputs, and schedules moves after the last use of the old destination. A cycle keeps its original scratch sequence. An adjacent machine must occupy the exact next address in dense Mach-O or ELF text. Its zero-width tail record still carries the call and return edge.
* A subtraction can supply all flags of a compare of the same unchanged operands. Comparing its result with zero is different. Equality is sufficient only if neither successor can observe the changed flags. A latch can repeat an isolated header test when the exit is adjacent. A register guard leaves flags untouched. A counter update followed by the original compare restores all four flags.
* A repeated range test can be bypassed when the earlier guard determines its outcome. Crossing a fallthrough block additionally requires a unique incoming edge, unchanged inputs and dead flags after the redirect.
* To omit a later unsigned bounds guard, the entry rejection must return, the input must stay unchanged and the bound register must have exactly one definition and one use. Validation must recover the proof and both original edges. The frame decoder counts both register transfers and the read of SP for each generated save or restore pair. It rejects writeback and overlapping load destinations.

The emitted instructions establish which pairs are available for fusion. The timing data measure whole calls. They cannot tell us whether M4 fused a specific pair.

## Reproduction

Use the #21138 fixture and paired foreground driver described in [the unroll experiment](simd_unroll_m4.md). Keep the inlined plan and explicitly select `InvariantBlockParameterElimination`, `TargetInstructionFusion` and `TargetScalarCleanup` to restore formerly implicit rules. The control shared library has SHA-256 `2c7e362c26f1dd0ed7d3482a8c9f9fafb497db59b3b0da596cbcc6826b3a79be`. For the sibling wrapper, replace `SelectedAcyclicCallInlining` with `TargetTailCallOptimization`. For the one-element measurement also change the fixed loop end from 256 to 1 in both implementations and the expected result. Keep the buffers, runtime exports and guards intact.

Compile the C reference and driver with Apple Clang 21.0.0 at `-O3`. Each run first checks 1,024 inputs per function across three operations, two entry forms and three libraries, comparing all 256 output positions and 48 guard words. Runtime counts include 0 through 256, 257 and `UINT64_MAX`. Rotate all three libraries through the same typed function pointers and alternate order across six runs. Each run contains 19 warm-up rounds and 76 measured rounds, with 12,000 calls per row for the original workload and 120,000 for short calls. The timer records process cycles via `proc_pid_rusage` and elapsed nanoseconds via `CLOCK_UPTIME_RAW`. No call or timer overhead is subtracted.

### Commands

From the fixture directory, set `OMEGA` to the release compiler, `OMEGA_LIBRARY_ROOT` to its source library and `output` to a separate directory for each build. Use the same explicit selections on each side. For the Linux code check, use the ELF exports and `--target linux_arm64` and inspect the shared object with `xcrun llvm-objdump -d`.

```sh
timeout 105 "$OMEGA" build --every-validator --offline --target macos_arm64 --build-dir "$PWD/$output" build.omg </dev/null
otool -tvV "$output/libcoeff.dylib" > "$output.s"
xcrun dyld_info -exports "$output/libcoeff.dylib" > "$output.syms"
timeout 25 clang -O3 -Wall -Wextra -Werror -dynamiclib reference.c -o clang.dylib </dev/null
timeout 25 clang -O3 -Wall -Wextra -Werror -I. paired-qos.c -o paired-qos </dev/null
timeout 60 ./paired-qos before/libcoeff.dylib ./clang.dylib after/libcoeff.dylib verify </dev/null
for trial in 0 1 2 3 4 5
do
    timeout 90 ./paired-qos before/libcoeff.dylib ./clang.dylib after/libcoeff.dylib "$((trial % 2))" </dev/null > "paired-$trial.csv" || break
done
```

For each native/Psi fixture, run the following commands from its own directory.

```sh
timeout 195 "$OMEGA" build --every-validator --offline --compare-tests --target macos_arm64 --build-dir "$PWD/$output" build.omg </dev/null
timeout 16 "./$output/omega-program" </dev/null
```
