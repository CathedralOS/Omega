# Register allocation and spill evidence

Greedy assignment can strand a value even when the function fits. The [three-value example](allocation_math.md#a-failure-at-width-two) has a legal assignment on both targets. The allocator now tries moving one blocker when exactly one domain lacks a home. It tests the original legal lists, checks both affected conflict rows including directional early writes, and moves the entire tied component. The search stops after 4,096 pair probes. An incomplete search leaves the original failure for recovery. Multiple failures keep their original order. After a complete assignment, the allocator also revisits domains with 3 through 16 copy preferences. It tries the legal view with the strongest loop-weighted support among zero-penalty alternatives. A move must strictly improve support after charging every existing match the displaced neighbor could lose and every preference between the movers. A blocker with more than 16 preferences or a replacement with a preservation or avoidance penalty disqualifies that exchange. This pass has its own limit of 4,096 conflict probes per function. The score guides a local choice and need not minimize unweighted preferences, frame size or code bytes.

## Where the costs come from

The [allocation stage](../../../source-rust/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/src/allocation/README.md) takes the optimized selected body, validates the chosen recovery policy and reuses compatible legality. No instruction extraction or scheduling choices change here.

* Liveness tracks half-open fragments inside blocks, before and after each instruction, linked by successor transfers. Separate physical-unit ranges describe implicit uses, definitions and clobbers. Register classes, reservations, fixed operands and calls constrain legal views on each span. Tied operands and edge transfers require equality. Interference excludes overlapping read or write footprints. An early definition cannot overwrite a still-needed input.
* The solver filters lists after each assignment. It prioritizes fewest viable views and higher remaining degree, then first live point and stable register order. Loop-weighted copy votes, two-address and tuple preferences and preservation costs help choose among legal views. The compact mask path and wide list path use the same relations.
* x86-64 subregisters alias their parent. Microsoft x64 preserves RSI and RDI in addition to the System V nonvolatile GPR set. AArch64 W and X views alias, scalar and packed vector views can write different units, and only part of V8–V15 is preserved by AAPCS64. Direct acyclic internal calls can use computed clobbers. Foreign, unknown and recursive calls retain conservative ABI effects. Preferences consider multiple conventions. Frame planning uses the actual target ABI and modified units.
* Fixed-use copies isolate constrained occurrences. Recovery can split lifetimes, rematerialize cheap immediates or local addresses when effects permit, or spill values whose definitions reach their uses. Candidate ranking considers direct interference, useful relief, next use and loop-weighted use density over a capped live extent. Reloads can share an open span until a conflicting use or clobber closes it. Changed graphs require fresh analyses. Frame storage reuse, later reload removal and encoding can all change final costs.

## Paired results on 12 December 2026

These are the original measurements with the first enumeration algorithm. [The follow-up study](allocation_structure.md) independently certified the remaining 64 instances and found nine additional cases above the restricted minimum. It also describes the new graph and problem captures.

The candidate made 19 more copies share a register and reduced the two Prism code sections by 80 bytes combined. The 12 image files occupied the same number of bytes in both settings. The ten non-Prism images had identical hashes. No measured spill or reload disappeared. An earlier run that enabled only pressure repair produced identical images for all 12 pairs. Its benefit is demonstrated on the constructed example.

These measurements use the same release compiler for each pair, from `685b80e24dd3` based on `537975822e79`. Totals include library functions and count each target separately. Windows x86-64 ran locally and macOS ARM64 ran on a LAN Mac.

| Per pair of targets | Functions | Completed searches | At minimum before → after | Certified width above two | Maximum width |
| --- | ---: | ---: | ---: | ---: | ---: |
| Watershed | 107 | 91 | 91 → 91 | 26 | 9 |
| Packed tape | 135 | 112 | 112 → 112 | 54 | 10 |
| Squalr tolerance | 12 | 10 | 10 → 10 | 6 | 7 |
| Prism predictor | 32 | 13 | 12 → 13 | 24 | 12 |
| 12 live call results | 10 | 8 | 8 → 8 | 2 | 12 |
| 32 live call results | 10 | 8 | 8 → 8 | 2 | 10 |
| Total | 306 | 242 | 241 → 242 | 114 | 12 |

The oracle completed 79.1% of final assignments. Another 58 reached the trial budget and six exceeded the supported size. It found no invalid production assignments. Of 306 admitted interference graphs, 296 were chordal. The largest admitted peak was 13 live virtual values. The maximum length was 575 live points and all lengths summed to 57,578 points. Width two fails even on application kernels. These observations cannot isolate the effect of ownership or proof information from instruction order, target constraints and recovery.

The Windows Prism dispatcher went from 31 to 21 missed preferences with zero marked units. Its PE code section fell from 3,014 to 2,966 bytes. The ARM64 dispatcher went from 31 to 22 missed preferences with zero marked units. Its reference search exhausted the budget, leaving the optimum unknown. The Mach-O code section fell from 2,792 to 2,760 bytes. These are section sizes for the entire kernel program.

| Static measurement over all builds | Baseline | Candidate |
| --- | ---: | ---: |
| Copies with identical homes out of 2,452 | 1,645 | 1,664 |
| Inserted copy instruction IDs | 124 | 124 |
| Modified preserved units | 593 | 593 |
| Spill stores / reloads | 50 / 110 | 50 / 110 |
| Spill traffic / observed frame traffic in bytes | 1,280 / 4,268 | 1,280 / 4,268 |
| Unit-cost operations at admission | 967 | 948 |
| Code section bytes | 29,564 | 29,484 |
| Image bytes | 255,744 | 255,744 |

The unit-cost estimate adds one per different-home copy and one per spill access without loop weights. It cannot predict cycles or final instruction counts. Allocation recorded no splits or rematerializations in these workloads.

Seven of 353 assignment attempts failed for pressure. The frozen Windows packed-tape attempt was infeasible. The remaining six attempts exceeded the domain limit, all in the 32-call workload, where the maximum pre-recovery width was 32 and peak demand was 33. Its two admitted stress functions account for all spills. Windows emitted 24 stores and 54 reloads at admission and the Mac target had 26 and 56. The extra-word model covered all 160 transfers in 66 windows with no improvement and no unresolved spill address. Whether other splits, spill victims or recomputations can reduce traffic remains open.

Timing-only stage medians summed to 97.122 ms for the baseline and 97.815 ms for the candidate across the 12 builds (+0.71%). There were three observations per setting per build. Variation on the shared host exceeds that difference. The corresponding single full captures summed to 530.844 and 453.141 ms, including reference search and trace I/O. Neither comparison measures end-to-end application speed.

## Capture

Build from the repository root. Use closed stdin and a bounded timeout for each command. The extra feature on the allocation package unifies with the compiler dependency in this build.

```text
mbx build --release -p omega -p selected-instructions-to-bound-framed-machine --features selected-instructions-to-bound-framed-machine/allocation-research
mbx clippy -p selected-instructions-to-bound-framed-machine --all-targets --features allocation-research -- -D warnings
mbx test -p selected-instructions-to-bound-framed-machine --features allocation-research --lib
```

Create an empty directory per compiler invocation and set `OMEGA_ALLOCATION_DIR` to its absolute path. Use a fresh build directory to force native compilation. For example, run the following commands with distinct output paths.

```text
omega build --target windows_x86_64 --build-dir target/study/windows tests/bootstrap/compiled_vm/packed_tape/build.omg
omega build --target macos_arm64 --build-dir target/study/mac tests/bootstrap/compiled_vm/packed_tape/build.omg
```

Set `OMEGA_RESEARCH_BASELINE=1` to disable both single-blocker repair and copy exchanges. Unset it for the candidate. Set `OMEGA_ALLOCATION_TIMING_ONLY=1` for timing without per-function capture or reference searches. Unset it to collect traces. Ordinary builds compile out all three switches, the clock, reference search, and file output. Compare the same compiler, workload, optimization settings and target. Keep capture, timing-only and ordinary wall times separate. Never include solver time in a claim about production latency.

## Replaying the workloads

Run each case once with full capture, then three times with timing only in fresh output directories. Pair the two settings per target, running the candidate first on the second repetition. Compare exit status and both streams independently with expected results and with `omega run --target <target> <path>`. Use the native executable on its own target.

* Omega uses `samples/programs/scientific/watershed_spill_analysis/build.omg`. Bootstrap uses `tests/bootstrap/compiled_vm/packed_tape/build.omg`. Both can exercise success and invalid input with the same binary.
* The [fixtures](../../../source-rust/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/tests/fixtures/allocation_research/positive) include `pressure12` and `pressure32`. They hold live results across calls before reducing them by XOR. Each entry checks its result.
* For each external kernel, copy the corresponding fixture's two `.omg.in` files to an empty directory, dropping the `.in` suffix. Place the unchanged kernel beside them. Build the resulting `build.omg`. Use Prism `2ce2ae9ff7ca9736708c845b2461875b5fe1c781`, `dsp/filter/vp8_predict.omg` with `prism`, and Squalr-Omega `33acfb3a2332382a5726c7d027ea48f3ba930d86`, `squalr-engine-api/src/structures/data_types/floating_point_tolerance.omg` with `tolerance`. These are kernel measurements. The external application workspaces depend on other versions of the language or package layout.

The Prism dispatch fixture also works without either external checkout. Run the allocation crate tests above with `prism_dispatch_has_ten_excess_broken_affinities` as the filter. In the recorded Windows problem, 56 of 61 domains are fixed by their lists. At zero marked units, each of the other five has seven choices. Exhaustive enumeration of all 16,807 combinations leaves 351 legal assignments, six with 21 broken preferences. The original assignment breaks 31. This example isolates the cost of early home choices with the selected instructions held constant. It does not establish that changing extraction or placement would improve a real workload.

## Reading a capture

* `stage.csv` records allocation through frame planning for each submitted body, including admission and optional capture. Its clock stops before writing this row. A failed compile may have partial evidence. Check publication and process exit before aggregating.
* `attempts.csv` counts solver calls, including retries. Only `pressure` attempts feed `failures.csv`. A successful reference search here proves a zero-spill assignment for that frozen input. There is no ABI save score at this site. Other errors remain separate. No inference about emitted stores follows from a retry alone.
* `homes.csv` contains final admitted functions. The observer reconstructs legal lists from spans and early points and groups equality links by graph traversal. It uses finalized callee summaries, which can be more precise than those available to an earlier retry. The measured peak counts simultaneously live virtual fragments across classes before tying. Lengths sum covered instruction points, excluding holes. Fixed sites, transfers, early definitions, copy affinities and interference rows are input counts. Consecutive tuples, unresolved transitions and ambiguous projections are unsupported.
* [The exact solver](allocation_math.md) minimizes distinct assigned write units marked callee-saved by the target ABI, then broken affinities. Implicit writes and a home that is only read can make this differ from observed preservation. Some affinities represent destructive operations. A broken preference does not establish an emitted move. Width excludes preference edges. Restrict optimality to comparable, completed searches.
* `witnesses.csv` preserves numeric inputs for feasible pressure failures and score gaps. Attempt zero denotes a final function. A view is `id:read:write:saved`, dots separate unit or view IDs, spaces separate views, component lists or pairs, and early pairs run from definition to use. The homes column follows component order. Machine IDs are body-local. Each witness stands alone.
* [The traffic model](allocation_traffic.md) counts admitted spill accesses independently and tests a separate one-word scheduling projection. Its transfer gap assumes an additional register. Stack bytes, image file bytes and a static estimate of memory operations have distinct units. No cycle model or speedup follows from them.
