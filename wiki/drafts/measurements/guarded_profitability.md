# Predicting when to simplify a guarded mask

[Earlier measurements](guarded_range_sweep.md) found that removing a conditional
move can help a dependent loop and hurt independent calls. This experiment
tests a selection rule in an [Omega fixture](../../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/fact_preservation/positive/profitability/main.omg).
The rule improved on stock but failed to beat always simplifying on both
CPUs. Only feedback through the masked word showed consistent gains.
The compiler defaults stay unchanged.

## Decision fixed before timing

Use the direct expression only with proof of equivalence, exactly one
loop-carried chain through the transformed calls, strictly shorter dependency
depth on that chain, no increase in peak live integer values or stack traffic
and unchanged caller loop layout. Count one step per dependent ALU operation
or conditional move, zero for register copies. Count the leaf's live data
values excluding flags and the stack pointer. Require the same caller loop
address, size and instruction sequence except relocated call displacements.
Reject unknown inputs. Supply these observations manually from disassembly.

For mask 1056 the lowest set bit is 32. Below 32 both arms return the salt.
The wider guard admits 32 and must retain XOR there. The word path loses a
conditional move (3 to 2 steps), as does the salt path (2 to 1). Predict
a gain for word_chain and salt_chain if the layout and pressure checks pass.
Keep stock for dual_chain and independent. The independent reductions carry
state but their results never feed a masked call.

Compare equal-weight geometric means of per-loop median trial/stock time
ratios with both always-stock and always-direct on each CPU. Require a win
over both on each CPU, no selected slowdown above 3% and two independent
applications with actual decisions before recommending adoption. Check
the existing bitset and string_hash applications for coverage.

## What reached machine code

Both builds agreed on the registered checks between Psi and native.
All eight loop images passed TargetOperationCorrespondence and
FixedFrameCorrespondence and returned successfully after 33,554,433
iterations. The word and salt checks expect 1,049,632. The two-lane
check expects 1,049,632 and 66,592. The independent reductions expect
1,048,576 and 65,536. These final values check the timed runs but do
not prove all intermediate states.

Every stock leaf computes both expressions and selects with `cmp` and
`cmovae`. The trial emits `mov; and; or; ret` (4 instructions, 11 bytes,
down from 9 instructions, 32 bytes). Stock has four simultaneously live
registers before its second AND (RDI, RSI, RAX and R10). The trial has
two. Neither leaf accesses the stack. In each pair the code bytes before the
leaf agree. File offsets for the loop and leaf are shown below. The
startup stub after the leaf moves 16 bytes earlier.

| Entry | Loop start | Loop end (exclusive) | Leaf | Choice |
| --- | --- | --- | --- | --- |
| word_chain | 0x1030 | 0x1050 | 0x10a0 | direct |
| salt_chain | 0x1030 | 0x1050 | 0x10a0 | direct |
| dual_chain | 0x1030 | 0x106c | 0x10d0 | stock |
| independent | 0x1030 | 0x1066 | 0x10d0 | stock |

Both repository applications produced byte-identical stock and trial
executables, identical stdout and empty stderr. Both validators passed.
The bitset membership checks returned 70 and the FNV-1a hash returned 40
as expected. Neither program exercised a change in generated code.
Coverage therefore fails the adoption criterion independently of timing.

## Local timing results

We fixed the rule in draft commit `1b58376085e` before timing. The fixture
then updated the pressure test inputs to match observed liveness and
named the rejection cases. The timed entry bodies and rule stayed the same.
Each entry ran 24 pairs per logical CPU on one shared Linux x86-64 Intel
Xeon Platinum 8573C host. Times are wall-clock medians in milliseconds.
The last three columns give median paired trial/stock ratios for all
pairs and the two execution orders (12 pairs each).

| CPU | Entry | Stock | Trial | Trial wins | Paired | Stock first | Trial first |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | word_chain | 72.98 | 65.26 | 23 | 0.8959 | 0.8816 | 0.9108 |
| 1 | salt_chain | 63.54 | 66.37 | 13 | 0.9678 | 1.0664 | 0.9270 |
| 1 | dual_chain | 118.68 | 115.94 | 12 | 0.9986 | 1.0313 | 0.9898 |
| 1 | independent | 129.20 | 121.04 | 16 | 0.9636 | 0.9594 | 0.9715 |
| 2 | word_chain | 104.69 | 88.63 | 19 | 0.9240 | 0.8243 | 0.9562 |
| 2 | salt_chain | 89.23 | 91.15 | 10 | 1.0039 | 1.0692 | 0.9328 |
| 2 | dual_chain | 153.93 | 152.71 | 14 | 0.9639 | 0.9405 | 1.0044 |
| 2 | independent | 152.20 | 157.67 | 11 | 1.0127 | 1.0474 | 0.9975 |

| CPU | Stock | Rule | Always direct |
| ---: | ---: | ---: | ---: |
| 1 | 1.0000 | 0.9649 | 0.9557 |
| 2 | 1.0000 | 0.9814 | 0.9754 |

Only the word chain improved on both CPUs in both orders. The salt chain
looks faster when the trial runs first and slower when it runs second.
The paired median can differ from the ratio of the separate medians.
Using that latter statistic changes the CPU 2 ordering (0.9644 for the
rule versus 0.9710 for always direct) while CPU 1 still favors always
direct (0.9831 versus 0.9615). The small aggregate differences give no
basis for a general preference. The two CPUs share a machine and the four
loops share a leaf.

The next test should distinguish the operand that carries the recurrence.
The word must pass through AND before OR, while the salt can arrive after
AND completes. Both remove one nominal step, yet only one reliably pays
here. Test that distinction on fresh callers before assigning it a cost.
Neither pressure nor layout varied within the pairs, so their predictive
value remains open.

## Reproduction

Use the two dev compiler builds at `96ce87116ab` and the trial patch from
[the earlier study](guarded_range_sweep.md#reproduction). These measurements
isolate that patch. They do not qualify newer optimizer changes on main.
Both builds used the same bundled library. The policy runs only in the
test group. It adds no work to the timed loops. This procedure measures
execution time and does not estimate the compiler cost of extracting features.

```sh
fixture=source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/fact_preservation/positive/profitability
export OMEGA_LIBRARY_ROOT=$PWD/source/library
timeout 210 "$compiler" build --target linux_x86_64 --compare-tests --validator TargetOperationCorrespondence --validator FixedFrameCorrespondence --build-dir "$output" "$fixture/build.omg" </dev/null
timeout 6 "$output/omega-program" </dev/null
```

For each loop, copy both fixture files to a fresh directory, replace
`|app|::main` in the copy of build.omg with the entry from the table
(for example `|app|::word_chain`), and repeat the build without
`--compare-tests`. Use distinct output and cache directories for the two
compilers. For application coverage use the original build roots under
`samples/programs/collections/bitset` and `samples/programs/text/string_hash`
with a 540 second timeout. Compare the resulting images with `cmp`.

```sh
objdump -D -b binary -m i386:x86-64 --start-address=4096 --stop-address=4720 --no-show-raw-insn "$output/omega-program"
time timeout 6 taskset -c 1 "$output/omega-program" </dev/null
```

Repeat on CPU 2. Start with the table order, rotate the first entry by
one each round and alternate stock-first and trial-first according to the
parity of the zero-based round plus the original entry index (stock first
when even). Include launcher time. Divide trial wall time by stock wall
time within each pair, take the median per entry and use 1 for retained
stock entries when aggregating the policy. Lower ratios are better.
