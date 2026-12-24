# Rewrite selected instructions

`optimize_selected_instructions` receives instruction selection's issued
[`SelectedInstructionBody`](../../../representations/selected-instructions/selection),
runs the requested rewrite phase, and publishes a
[`SelectedBody`](../../../representations/selected-instructions/published) for
register allocation. An identity run still publishes completed liveness and
live ranges; a rewrite can also publish its allocation-legality facts.

The driver passes the published body directly to register allocation.
Tests check rewrite repeatability and postconditions. Explicit validation
with [FactTransportAccounting](../../../verification/stage_validators.rs)
retains intermediate plans to check how proofs cross the stage.

The [packed operation table](src/selected_rewrites/vector_promotion/vector_promotion.rs) supplies operand widths and the promotion form. Slot planning and block rewriting resolve the same target keys. Block rewriting also checks addresses before passing the selected form to [instruction lowering](src/selected_rewrites/vector_promotion/vectors/packed_inst_promotion.rs).

When automatic vectorization and packed promotion are enabled, the
[straight-line pass](src/selected_rewrites/vector_promotion/vectors/slp.rs)
walks back from consecutive stores through single-use arithmetic trees.
For example, four word sums can read bytes 0–15 and 64–79 from one base
and write bytes 128–143. Every instruction in the span must belong to the
trees. Unknown pointer relationships, overlapping ranges, intervening calls
and escaping results keep the original scalar code. The pass compares issue
costs and uses the [packed forms](../../../representations/selected-instructions/analyses/src/auto_vectorize/straight_line.rs)
proved for that block. It can use NEON or SSE2, AVX2 and AVX-512, with
AVX-512BW required for byte and halfword lanes.

A signed conversion helper can become a sign extension after inlining
and packed promotion. When selection allowed automatic vectorization,
promotion checks those newly exposed maps with the same
[counted-loop analysis](../../../representations/selected-instructions/analyses/src/auto_vectorize.rs)
used in instruction selection. Once it proves the two indexed fields
disjoint across the full loop, it can process four words on AArch64
and x86-64, or eight words when the deployment guarantees AVX2.
The [x86 width decision](../../../representations/selected-instructions/analyses/src/auto_vectorize/x86.rs)
uses the selected program's deployment features. SSE2 covers the basic
integer operations. A doubleword multiply also requires SSE4.1.
The scalar loop handles the tail and any case without that proof.

After if-conversion, the
[absolute difference matcher](../../../representations/selected-instructions/analyses/src/auto_vectorize/idioms/absolute_difference.rs)
checks both arms of the select against the comparison. Ordering the inputs
allows NEON `UABD` or `SABD`. Testing the sign of a wrapped subtraction
requires `SUB` followed by `ABS` at the original width. A map needs an
exclusive output disjoint from both inputs. A read-only sum instead needs
a wrapping word accumulator. For byte sums, each pair adds at most 510
to a halfword. The loop widens and combines at most 128 vectors at a time
before starting the next batch. The running total receives each batch sum once.

The same pass recognizes a wrapping 32-bit to 16-bit store with an
optional invariant left shift. It traces each inlined pointer back to a
distinct caller parameter and checks that the destination is exclusive.
AArch64 indexes groups of four from the initial element, scaling one
counter by 16 for the load and 8 for the store. On x86-64 the counter
stays in elements. Each address uses a scale of four for the load or
two for the store. The AVX2 path sign-extends the retained 16 bits
before packing and restores the original lane order. Narrowing before the
shift is exact because a left shift cannot move discarded high bits
into the low halfword. The original five-bit count is preserved, so
counts from 16 through 31 leave a zero halfword. The x86 scalar tail
uses CL for variable shifts. The matcher follows copies of the masked
count into that fixed register, and PSLLW reads the unsigned count
from the low quadword of one XMM register.

On AArch64, for signed word loads, the [saturation matcher](../../../representations/selected-instructions/analyses/src/auto_vectorize/idioms/saturating.rs)
checks both signed comparisons and both selected endpoints. A clamp to
[-32768, 32767] narrows four words to four signed halfwords. A clamp to
[0, 255] can use the same first step because every byte value survives
it. The second step saturates the halfwords to unsigned bytes. The store
writes exactly eight or four bytes, respectively.

An invariant flag may choose between the original word and a biased
arithmetic right shift of that word. Both arms must read the same element.
The packed add wraps at 32 bits before the shift. Retaining a carry in a
rounding shift would change the result near the signed maximum.

A copied call keeps its enclosing operation as the caller's owner.
Its `inline_path` records the ordered machine and operation pairs below
that owner. When both calls already have paths, the splice preserves the
outer path, the callee occurrence and the inner path in that order.
Instruction renumbering leaves these identities intact.

Tests and builds with the `dag-bytes` feature and `OMEGA_DAG_CALLS` set
check each splice before CFG cleanup, including calls into leaf functions.
For register arguments, the audit finds the selected source by matching
the original use to the formal’s fixed ABI view. It checks the fresh
receiver and the copy instruction, including both conversions through a
scratch register for floating-point transfers. It compares carried
obligation IDs without counting copies as additional proof occurrences.
Stack argument delivery remains outside this check.
The check pairs calls by block and order, verifies the copied contracts and
typed operands, and checks tail continuations and target register effects.
It assumes the selected inputs and does not prove their Psi origins or
the eventual physical argument locations.

Start at [`optimize_selected_instructions.rs`](optimize_selected_instructions.rs).
The shared [`selected-instructions/analyses`](../../../representations/selected-instructions/analyses)
crate computes liveness, ranges and legality for rewrites and register-pressure
recovery without stage 07 linking stage 06. Its private staged views are analysis
scratch; completed inter-stage facts belong to the representation.

[Choosing when to share an intermediate value](src/aegraph/README.md) explains
how instruction selection compares plans and what the measurements support.

## Following an integer bound through a rewrite

An integer range describes the values a word can hold. Its live range
describes when the allocator must keep the word available. To trace a
missed simplification, first identify the machine, the register definition
and the block that uses it.

[Selection](../01_abstract-operations-to-selected-instructions/instruction-selection/src/instruction_selection/selection/scalar_graph/fact_transport.rs)
projects proved intervals onto canonical, single-definition words. It excludes
raw inputs still awaiting normalization. The [selected range table](../../../representations/selected-instructions/src/program/value_ranges.rs)
stores function-wide bounds separately from refinements that hold only in
particular blocks.

| Where to look | What survives | What can end the proof's use |
| --- | --- | --- |
| [Plan publication](optimize_selected_instructions.rs) after SIMD, addressing or a structural rewrite | An unchanged function keeps its table even when another function disappears or the list is rebuilt. | A changed or removed body loses its selected table. Reintroducing the body cannot restore that table. |
| [Packed promotion](src/selected_rewrites/vector_promotion/vector_promotion.rs) before its internal graph pass | [Entry matching](src/aegraph/analysis/entry_ranges.rs) checks the complete parameter declaration apart from the compacted register number. | A different source value, type or ABI view prevents a match. This remap excludes instruction results and block refinements. |
| [Graph extraction](src/aegraph/mod.rs) | Explicit graph selection (`SelectedBoundedExactExtraction`, `SelectedPlacementRevisiting`, `SelectedExtendedSearchBudget`, `SelectedRegionLookback`, or `SelectedPackedVectorPromotion`) can use the selected ranges still valid at graph entry. An empty selection does not run graph extraction. A guard can narrow a single-definition word inside its own block. | Function-wide propagation runs before block refinements. Leaving the block restores the previous bound. |

The [regressions](src/aegraph/tests/dag_tests.rs) distinguish three ways a byte
extension can disappear incorrectly. A proof on the extension's output says
nothing about its input. A dead byte's old register number can name a wider
input after compaction. A guard on one successor cannot justify a rewrite on
its sibling. For an input in `0..=256`, only the `word < 256` arm can replace
`ZeroExtendU8` followed by `BitwiseNotI64` with the inversion alone.

Run the selected-instruction checks from the repository root.

```sh
timeout 1100 mbx test -p selected-instructions-to-selected-instructions --lib aegraph::dag_tests </dev/null
```

These tests count selected operations on Linux x86-64 and Arm64 models.
The [native evidence ledger](../../../../../../../wiki/development/fact_preservation.md)
separately records emitted bytes, executions and the scope of live accounting.
A complete provenance record alone cannot show that the graph used a bound.

## Reducing register pressure before allocation

`SelectedPressureAwareScheduling` uses the remaining call reduction budget
for x86-64 scalar and packed integer windows and AArch64 packed integer
windows. It tracks live values across loop edges and counts overlapping
vector views together, separately from GPRs. The machine context supplies
the available registers at the block. A block can use the larger AVX-512
bank for full-width operations or when all short forms support the
required EVEX encodings and the block has the necessary features.

Vector windows span up to 256 instructions in functions with up to 1,024
virtual registers, 128 blocks and 4,096 combined registers, blocks and
instructions. Scalar-only windows retain the 64-instruction limit.
Each candidate spends one work unit per remaining row at each issue.
A 256-row window therefore needs 32,896 units plus function analysis.

The [scheduler](src/pressure_order/dag.rs) prefers ready last uses,
then avoids splitting a copy from its source’s last use. Sethi–Ullman
demand orders independent subtrees. Loads retain their relative order.
Stores, calls, trapping operations and implicit flag accesses end a window.
The last clobber of each unit stays last. A candidate must lower peak
pressure without increasing the other bank’s peak or the number of copies
whose sources survive the move.

Allocation rebuilds interference on the selected order. A legal exchange
can trade two cold moves for one depth-two move removed. The research
solver represents each copy by up to 16 identical unit penalties, using
the same depth weights as placement. It remains an independent check.

On Linux x86-64 with GNU objdump, run the [loop comparison](tests/scalar_pressure.rs)
against a freshly built CLI.

```sh
timeout 1200 mbx build --release -p omega </dev/null
timeout 600 mbx test --release -p selected-instructions-to-selected-instructions --test scalar_pressure </dev/null
```

## Measuring arithmetic scheduling before allocation

Issuing an independent multiply early can hide a dependency delay while
keeping more products live. The optional `schedule-research` feature lets
an x86-64 Build that selects `SelectedPressureAwareScheduling` compare
three alternatives in place of that pass. Use separate caches and outputs.
Unset or unrecognized `OMEGA_RESEARCH_SCHEDULE` values leave the usual pass
in place.

- `original` keeps the incoming order as a control.
- `near` considers up to four rows beyond the first pending instruction.
- `height` considers the entire window of up to 32 movable instructions.

For a single-machine comparison, set `OMEGA_RESEARCH_SCHEDULE_MACHINE` to
the numeric machine ID in the baseline optimizer report. Other functions
keep incoming order. Match IDs again after changing the Build or compiler.
An invalid ID string falls back to the usual pass.

The model issues one instruction per cycle. It favors the earliest ready
operation, then the longest remaining dependency path, then original order.
It charges three cycles for wrapping word multiplication and one for other
admitted arithmetic. These weights describe the experiment, not measured
hardware latencies. Moving instructions alone preserves the true dependency
graph. Changes in physical homes and spill recovery can alter it later.

The experiment only visits single-block functions with up to 1,024 rows.
Calls, memory, unsupported operations, fixed or tied operands and implicit
accesses split windows. The last clobber of each unit stays fixed. Each
permutation must independently preserve all register conflicts before the
stage renumbers instructions. An optimizer report records each changed
function with `schedule arithmetic windows=`. Compare the emitted binaries
and execution time with and without the allocator's
[`allocation-research` retention modes](../../02_allocate/03_selected-instructions-to-bound-framed-machine/README.md#compare-accumulator-spill-priorities).

```sh
timeout 600 mbx test -p selected-instructions-to-selected-instructions --features schedule-research --lib pressure_order < /dev/null
```

## Finding connected word reductions

Enable `SelectedReductionReassociation` and call
`Optimizations::emit_report(@mutable builder.optimizations)` to inspect
the input to the pass. Each `reduction_site` identifies a machine, block
and root instruction before any renumbering. Follow direct register edges
within that block for XOR, AND, OR, wrapping addition or wrapping multiplication
on 64-bit words. Copies and different operators end a path. Only maximal
roots of depth two or greater appear.

- `depth` counts operations on the longest same-kind path to the root.
- `shared` flags an intermediate register with multiple uses anywhere in
  the function, including terminators and edge transports. Reused register
  IDs can conservatively flag unrelated reads.
- `constrained` flags a row that fails the pass's movement checks, including
  operand, provenance and unsigned-word requirements.

The scan visits up to 262,144 combined functions, blocks, registers and
ordinary instruction rows per invocation and emits up to 256 sites.
A `reduction_scan` event identifies which limit truncated the scan.
Sites can overlap and include reductions the pass later changes. Check
rewrite events and measure runtime separately before drawing conclusions.

## Loop-carried XOR under reduction reassociation

An XOR chain that reads the preceding iteration’s result first makes
every subsequent XOR wait. With `SelectedReductionReassociation` enabled,
the compiler can put that input last. For example, it can evaluate
`((shifted ^ previous) ^ other) ^ cursor` as
`((shifted ^ cursor) ^ other) ^ previous`. Both expressions produce
the same unsigned 64-bit word, including when inputs alias.

The [loop pass](src/pressure_order/feedback.rs) follows a direct scalar
call’s result through copies and the loop edge back to a header parameter.
It checks which argument carries the XOR result using the fixed argument
register. A small single-block callee must have at least two dependent
operations from that argument to the return. Copies cost zero. The model
recognizes immediate masks, logical right shifts and OR. An argument
used only by the final OR does not qualify.

Only the two input register references change. Both must be parameters
of the same header, unchanged throughout the chain. Each intermediate
must be a private scratch definition used only by the next XOR, counting
terminators and edge transports. The pass leaves the final destination,
instruction order, constraints, calls and work records intact. It uses
the budget left after single-block call reductions and changes at most
one chain per function. The extra live time of the previous result may
increase pressure. This experimental choice is off by default.

Compare the [fixture](tests/fixtures/pressure_order/positive/xor_feedback/build.omg)
on Linux x86-64 with the option enabled and disabled. From the repository
root, point `fixture` at the directory containing that build file.

```sh
timeout 240 omega build --target linux_x86_64 --compare-tests --validator TargetOperationCorrespondence --validator FixedFrameCorrespondence --build-dir /tmp/xor-on "$fixture/build.omg" </dev/null
timeout 240 omega build --target linux_x86_64 --disable-optimization SelectedReductionReassociation --compare-tests --validator TargetOperationCorrespondence --validator FixedFrameCorrespondence --build-dir /tmp/xor-off "$fixture/build.omg" </dev/null
timeout 10 /tmp/xor-on/omega-program </dev/null
timeout 10 /tmp/xor-off/omega-program </dev/null
```

The short test checks the recurrence after 8,193 iterations. The native
entry checks 33,554,433 iterations. The optimization report marks an
accepted chain with `reduce xor_feedback`.

## Guarded returns

After checking that both return arms can execute unconditionally, if-conversion
can use one arm for both paths when it also produces the right result on
the other path. For example, `(word & 256) | salt` returns `salt` whenever
an unsigned `word < 256`. Widening the guard to `word < 257` admits
`word = salt = 256`, where OR returns 256 and XOR returns zero.

Check the incoming word's range on the path being tested. A moved arm's
own result range might hold only on its original path. Immediate masks
use the same interval test as instruction selection.

## Arm64 unsigned fields

When a right shift feeds a low mask or a zero extension, the graph can extract
the field from the original input in one UBFX instruction. Its first bit must
be above bit zero and its last bit must be at most 63. That upper limit keeps
the sign fill of an arithmetic shift out of the result. The graph retains
the shift for other users and compares both choices under the same placement
rules. A later peephole can also combine adjacent operations, so an earlier
saving in a graph trace may leave the emitted code unchanged.

## How the selector compares encoded sizes

The extractor ranks [AArch64 and x86-64 vector arithmetic](src/aegraph/README.md#encoded-size-and-latency) by estimated critical path or issue demand, whichever is larger, plus spill cost. Encoded size breaks ties. Scalar covers compare bytes before their latency and register-pressure scores. The target encoders use the [same assumed registers as the measurements](src/aegraph/measurements/byte_measurements.md). If an alternative has no price, the entire comparison omits byte costs. No alternative is discarded for lack of a price. The offline solver still chooses its own cover independently.

A sign-extended x86-64 factor can occupy the immediate field of a multiply. For example, multiplying by 48 costs four bytes in this form. A register multiply costs seven bytes with the assumed distinct low registers, plus five bytes if it alone needs the constant. A shifted add followed by a shift costs eleven bytes. When another output needs 48, the immediate product still costs four bytes, but its plan must also pay for that output. The graph keeps all legal alternatives. It preserves a checked product's obligation and accepted fact only when the result and both original operands match.

The tree estimate can charge a shared expression twice. A second estimate assumes all potentially shared expressions are available. The selector scores both complete schedules and then tries reuse of only the values in the better schedule. For example, reading two multiply inputs again in an Arm64 multiply-add can require saving them across an earlier output. An add using their existing product can avoid those saves. These estimates propose plans and do not guarantee a minimum.

The last comparison prices the original and proposed sequences after placement, with copies and preserved inputs included. AArch64 and x86-64 regions made entirely of eligible vector instructions compare their estimated bottlenecks first. Only the winning sequence publishes new registers and instruction IDs. The model estimates register pressure before final register assignment, coalescing and spill insertion.

## Checking which instructions reached the graph

With packed vector promotion enabled, a scalar function containing a foreign call used to skip graph selection entirely. The pass now sends the function to the same scalar graph optimizer used after vector promotion. The call, its scalar argument producers and its result transfers remain barriers. Independent expressions on either side can still be optimized. The scalar path skips slot and vector rewrites and compacts instruction IDs only when selection changes the function.

A byte trace can omit a region without changing the optimum on any remaining graph. Building with the `dag-bytes` feature always records the population census and checks it during replay. Use one process per trace and retain every line of stderr.

```sh
timeout 1800 mbx build --release -p omega -p selected-instructions-to-selected-instructions --features selected-instructions-to-selected-instructions/dag-bytes < /dev/null
timeout 300 target/release/omega build --target linux_x86_64 --target linux_arm64 --build-dir target/sites samples/programs/algorithms/dijkstra_binary_heap/build.omg < /dev/null 2>target/sites.trace
OMEGA_DAG_TRACES="$PWD/target/sites.trace" timeout 600 mbx test -p selected-instructions-to-selected-instructions --lib --features dag-bytes aegraph::byte_replay::compare_production_traces -- --nocapture < /dev/null
```

The [recorder](src/aegraph/bytes/byte_sites/byte_sites.rs) takes a census of the input and output plans, including terminators. It scans each function again before graph optimization. The [reader](src/aegraph/bytes/byte_site_replay/byte_site_replay.rs) pairs the plans, checks their instruction counts and reconstructs the expected regions from each visit's admission and flag markers. Each `DAGBYTES5` record must match one visit, block ordinal, starting position and width. Replacing a missing record with another occurrence of a different region fails. Only `DAGBYTES5` traces with their matching census records are accepted.

Plan instruction counts and graph visit counts have different denominators. A function can bypass the pass, change before the pass or run through it twice. The operation counts use distinct operation IDs claimed by input instructions within a machine and stage invocation. They report how many appear on admitted instructions and how many still appear in the output. Rewriting or eliminating an instruction can remove its claim. These counts alone cannot establish fact loss, semantic equivalence or complete target coverage. The check relies on the production admission predicate and on a complete capture of the compiler process. It rejects overlapping invocations of this stage on the same architecture when machine IDs would be ambiguous.

The `DAG absent` line partitions input operation IDs missing from the output. A machine may have no visits (`unvisited`). Otherwise, an ID may appear in no visit (`never_seen`), appear only in earlier visits (`earlier_visit`), or appear in the final visit. The recorder assigns visit serials before optimization. Replay compares them within each machine even when trace lines arrive out of order.

In that final visit, `final_excluded` counts IDs found only outside graph regions and `final_mixed` counts IDs found both inside and outside. For IDs found only inside regions, `final_empty` requires every region carrying the ID to report an explicit empty graph rewritten to zero bytes. The rest count as `final_other`. Replay checks that these seven counts plus surviving IDs equal the entire input population. These categories locate the last recorded references. Proving why a value became unnecessary still requires evidence from the rewrite that removed it.

## Strict SIMD validation

Use `optimize_selected_instructions_strict` with a `SimdLoweringRequest`
for each explicit SIMD machine or proved-width kernel. Supply the machine ID,
proved features and required width even when selection emitted no packed
operations. The validator checks reachable instructions before the stage
publishes its result. A scalar memory cycle, missing machine or insufficient
packed width stops publication. Only a declared NEON composition permits a
wide request to use 128-bit parts in the same block. The check remains opt-in for
ordinary optimization while lowering gaps remain.
