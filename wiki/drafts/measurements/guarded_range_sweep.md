# Testing guarded integer returns against direct implementations

The compiler can simplify guarded shifts but misses equally simple masks.
A local change to return if-conversion removed both missed choices, including a
second mask reserved for validation. It improved a dependent loop but gave mixed results for independent calls.
This report and fixture leave production behavior unchanged.

## Test design

The [fixture](../../../source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/fact_preservation/positive/range_sweep/main.omg)
contains nine groups of three functions. Every group has a guarded return,
a direct implementation and a control that increases the cutoff by one.
On the low path, `word < 2^k` forces `word >> k` to zero. For a nonzero
constant mask the analogous cutoff is the value of its lowest set bit.
The masked result is zero below that cutoff. OR and XOR with zero both
preserve the other input. On the high path the direct expression is already
the required result.

The mask rule uses the incoming block range and rejects a local definition
of the shift or mask input. A result defined on one arm cannot supply
evidence about the other. The case `word = 512, salt = 512, mask = 2560`
shows why the cutoff matters. The direct expression returns 512. Increasing
the cutoff from 512 to 513 requires XOR and gives zero.

We compared two dev compilers from `96ce87116ab` on Linux x86-64 with
the same Build options. The only compiler difference was the local change
to `return_source_on_path` shown below. The first eight groups exposed the
single-bit mask gap. We then added the sparse mask with reverse branch
order before building the trial. This holds out an expression shape within
the same family. It does not test generalization to unrelated applications.

| Test group | Stock instructions | Trial instructions | Direct instructions | Wider control, both |
| --- | ---: | ---: | ---: | ---: |
| Shifts by 1 and 7 | 4 | 4 | 4 | 8 |
| Shifts by 16, 31 and 63 | 4 | 4 | 4 | 9 |
| Reversed comparison, shift by 5 | 4 | 4 | 4 | 8 |
| Different shifts by 6 and 9 | 4 | 4 | 4 | 9 |
| AND with 256 | 9 | 4 | 4 | 9 |
| AND with 2560 | 9 | 4 | 4 | 9 |

Counts include the return and exclude padding. Compare each function from
its call target through the first return. The trial matched all nine direct
bodies byte for byte. Stock matched seven. All nine controls and the direct
implementations were unchanged. Each mask body shrank from 35 to 11 bytes.
The entire fixture stayed at 926 selected instructions, fell from 706 to
698 after optimization and retained those counts through framing. Object
size fell from 2,672 to 2,608 bytes and executable size from 6,808 to 6,744.

The registered boundary checks passed in Psi and natively for both builds.
Each native entry also compared nine pairs for every word from 0 to 65,535
with salt `word ^ 43690` (589,824 comparisons per build). Separate assertions
cover the much larger cutoffs. This samples one salt per word. The existing
[bitset sieve](../../../samples/programs/collections/bitset_sieve/main.omg)
produced identical binaries, reported ten primes and exited with the
expected code 70 under both compilers. It provides a regression check only.

## Speed and layout

Two timing variants increase the native iteration limit. The mixed variant
compares all nine pairs for 4,194,304 iterations. The mask variant compares
only the last two pairs for 16,777,216 iterations. The loop executes the
guarded and direct calls and checks their answers. These are process wall
times on a shared Linux x86-64 host, including calls, reference computations,
checks and startup. A lower median in one batch does not establish a win.

| Workload | CPU | Pairs | Stock median (ms) | Trial median (ms) | Trial wins |
| --- | ---: | ---: | ---: | ---: | ---: |
| Mixed | 1 | 16 | 146 | 133.5 | 10 |
| Mixed | 2 | 24 | 146 | 143 | 14 |
| Masks | 1 | 16 | 139 | 145 | 5 |
| Masks | 2 | 24 | 147 | 149.5 | 12 |

A third batch interleaved stock, trial and a fixed-address control on CPU 2.
In a disposable copy of each stock test image we replaced the two 35-byte
leaf functions' first 11 bytes with the corresponding trial bodies through
return. Both bodies use only argument registers and immediates. No relocation
is needed. Only three bytes differed across both functions combined. All
other code stayed at the same address. This control is for timing only.
Independent validators ran on compiler-produced images.

| Workload | Stock (ms) | Trial (ms) | Fixed addresses (ms) | Trial wins vs stock | Fixed wins vs stock |
| --- | ---: | ---: | ---: | ---: | ---: |
| Mixed | 123 | 123 | 121 | 10/24 | 14/24 |
| Masks | 124 | 129.5 | 126 | 9/24 | 11/24 |

Keeping addresses fixed narrowed the median gap in the mask run. Neither
version won a majority there. These runs cannot attribute a stable cost to
layout. The original loop and its direct checks may hide the effect of the
shorter computation.

## When the result feeds the next call

In a separate variant the loop carries a single dependency across 33,554,432
iterations. Starting at zero, update `previous` with
`masked(cursor ^ previous, cursor >> 7)` for consecutive cursors starting
at zero. Check the final value against 262143. Both compilers emitted
identical bytes for the caller from 0x1020 through 0x104f and called the
same address, 0x16a0. No manual layout control was needed here.

| CPU | Pairs | Stock median (ms) | Trial median (ms) | Trial wins |
| --- | ---: | ---: | ---: | ---: |
| 1 | 24 | 95.5 | 82 | 20 |
| 2 | 24 | 133 | 111 | 20 |

The reductions of 14.1% and 16.5% are specific to this dependency chain.
The comparison and conditional move lie on the path to the next iteration
in the original. The repeated calls in the independent tests can overlap.
The experiments also differ in loop structure and inputs, so dependence
alone has not been isolated. Treat dependency depth as a candidate input
to a cost model. Validate it on previously unseen applications before
setting thresholds. This experiment establishes neither a general speedup
nor an estimate of release compiler overhead.

## Reproduction

Use two isolated builds at the measurement revision with the fixture
copied into both. Apply the patch below only to the trial. In each checkout
use a separate target directory. The local smoke test used a shared
Linux x86-64 host. Timings include the timeout and affinity launchers.
For each two-way batch alternate the execution order within pairs.
For three-way runs cycle through all six orders four times.

```sh
fixture=source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/fact_preservation/positive/range_sweep
export OMEGA_LIBRARY_ROOT=$PWD/source/library
export CARGO_PROFILE_DEV_OPT_LEVEL=0 CARGO_PROFILE_TEST_OPT_LEVEL=0
timeout 1300 mbx build --locked -p omega --bin omega </dev/null
compiler=${CARGO_TARGET_DIR:-target}/debug/omega
timeout 380 mbx test --locked -p selected-instructions-to-selected-instructions --lib if_convert </dev/null
timeout 240 "$compiler" build --target linux_x86_64 --compare-tests "$fixture/build.omg" </dev/null
timeout 210 "$compiler" build --target linux_x86_64 --timings-tsv --build-dir /tmp/range-check --validator TargetOperationCorrespondence --validator FixedFrameCorrespondence "$fixture/build.omg" </dev/null
timeout 8 /tmp/range-check/omega-program </dev/null
objdump -D -b binary -m i386:x86-64 --start-address=4096 --stop-address=6800 /tmp/range-check/omega-program
```

For timing builds omit the validators, use distinct output directories,
and time the corresponding native program with
`time timeout 6 taskset -c 2 /tmp/range-check/omega-program </dev/null`
using the CPU in the table. Keep the registered checks, changing only
the loop in the native entry as described above. Recover addresses from
the emitted calls for each image. Do not assume offsets are stable.

<details>
<summary>Experimental compiler patch for the measurement revision</summary>

```diff
diff --git a/source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/src/selected_rewrites/vector_promotion/control_flow/if_convert.rs b/source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/src/selected_rewrites/vector_promotion/control_flow/if_convert.rs
index e6d4d0ac9d5..9c5ece16ce5 100644
--- a/source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/src/selected_rewrites/vector_promotion/control_flow/if_convert.rs
+++ b/source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/src/selected_rewrites/vector_promotion/control_flow/if_convert.rs
@@ -1433,27 +1433,34 @@ fn return_source_on_path(
         })
     };
     let is_zero = |register| {
-        let (source, shift) = match definition(register) {
+        let (source, low_bits) = match definition(register) {
             None => (register, 0),
             Some(row) => {
-                let Kind::ShiftRightU64Immediate { shift } = row.kind else {
+                // A right shift discards the low bits. An AND with a
+                // constant also discards every bit below its first one.
+                let low_bits = if let Kind::BitwiseAndI64Immediate { mask } = row.kind {
+                    mask.trailing_zeros()
+                } else if let Kind::ShiftRightU64Immediate { shift } = row.kind
+                    && shift < 64
+                {
+                    u32::from(shift)
+                } else {
                     return false;
                 };
                 let [input, output] = row.operands.as_slice() else {
                     return false;
                 };
-                if shift >= 64
-                    || output.virtual_register != register
+                if output.virtual_register != register
                     || definition(input.virtual_register).is_some()
                 {
                     return false;
                 }
-                (input.virtual_register, shift)
+                (input.virtual_register, low_bits)
             }
         };
         ranges
             .range_at_block(source, path)
-            .is_some_and(|range| range.min >= 0 && range.max < (1i128 << shift))
+            .is_some_and(|range| range.min >= 0 && range.max < (1i128 << low_bits))
     };
     for row in instructions.iter().rev() {
         match (row.kind, row.operands.as_slice()) {
```

</details>
