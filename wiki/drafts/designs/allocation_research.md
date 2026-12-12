# Register allocation and spill evidence

Greedy assignment can strand a value even when the function fits. The [three-value example](allocation_math.md#a-failure-at-width-two) has a legal assignment on both targets. The allocator now tries moving one blocker when exactly one domain lacks a home. It tests the original legal lists, checks both affected conflict rows including directional early writes, and moves the entire tied component. The search stops after 4,096 pair probes. An incomplete search leaves the original failure for recovery. Multiple failures keep their original order. Successful greedy assignments never search.

## Where the costs come from

The [allocation stage](../../../source-rust/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/src/allocation/README.md) takes the optimized selected body, validates the chosen recovery policy and reuses compatible legality. No instruction extraction or scheduling choices change here.

* Liveness tracks half-open fragments inside blocks, before and after each instruction, linked by successor transfers. Separate physical-unit ranges describe implicit uses, definitions and clobbers. Register classes, reservations, fixed operands and calls constrain legal views on each span. Tied operands and edge transfers require equality. Interference excludes overlapping read or write footprints. An early definition cannot overwrite a still-needed input.
* The solver filters lists after each assignment. It prioritizes fewest viable views and higher remaining degree, then first live point and stable register order. Loop-weighted copy votes, two-address and tuple preferences and preservation costs help choose among legal views. The compact mask path and wide list path use the same relations.
* x86-64 subregisters alias their parent. Microsoft x64 preserves RSI and RDI in addition to the System V nonvolatile GPR set. AArch64 W and X views alias, scalar and packed vector views can write different units, and only part of V8–V15 is preserved by AAPCS64. Direct acyclic internal calls can use computed clobbers. Foreign, unknown and recursive calls retain conservative ABI effects. Preferences consider multiple conventions. Frame planning uses the actual target ABI and modified units.
* Fixed-use copies isolate constrained occurrences. Recovery can split lifetimes, rematerialize cheap immediates or local addresses when effects permit, or spill values whose definitions reach their uses. Candidate ranking considers direct interference, useful relief, next use and loop-weighted use density over a capped live extent. Reloads can share an open span until a conflicting use or clobber closes it. Changed graphs require fresh analyses. Frame storage reuse, later reload removal and encoding can all change final costs.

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

Set `OMEGA_RESEARCH_BASELINE=1` to disable repair. Unset it for the candidate. Set `OMEGA_ALLOCATION_TIMING_ONLY=1` for timing without per-function capture or reference searches. Unset it to collect traces. Ordinary builds compile out all three switches, the clock, reference search, and file output. Compare the same compiler, workload, optimization settings and target. Keep capture, timing-only and ordinary wall times separate. Never include solver time in a claim about production latency.

## Reading a capture

* `stage.csv` records allocation through frame planning for each submitted body, including admission and optional capture. Its clock stops before writing this row. A failed compile may have partial evidence. Check publication and process exit before aggregating.
* `attempts.csv` counts solver calls, including retries. Only `pressure` attempts feed `failures.csv`. A successful reference search here proves a zero-spill assignment for that frozen input. There is no ABI save score at this site. Other errors remain separate. No inference about emitted stores follows from a retry alone.
* `homes.csv` contains final admitted functions. The observer reconstructs legal lists from spans and early points and groups equality links by graph traversal. It uses finalized callee summaries, which can be more precise than those available to an earlier retry. The measured peak counts simultaneously live virtual fragments across classes before tying. Lengths sum covered instruction points, excluding holes. Fixed sites, transfers, early definitions, copy affinities and interference rows are input counts. Consecutive tuples, unresolved transitions and ambiguous projections are unsupported.
* [The exact solver](allocation_math.md) minimizes distinct assigned write units marked callee-saved by the target ABI, then broken affinities. Implicit writes and a home that is only read can make this differ from observed preservation. Some affinities represent destructive operations. A broken preference does not establish an emitted move. Width excludes preference edges. Restrict optimality to comparable, completed searches.
* `witnesses.csv` preserves numeric inputs for feasible pressure failures and score gaps. Attempt zero denotes a final function. A view is `id:read:write:saved`, dots separate unit or view IDs, spaces separate views, component lists or pairs, and early pairs run from definition to use. The homes column follows component order. Machine IDs are body-local. Each witness stands alone.
* [The traffic model](allocation_traffic.md) counts admitted spill accesses independently and tests a separate one-word scheduling projection. Its transfer gap assumes an additional register. Stack bytes, image file bytes and a static estimate of memory operations have distinct units. No cycle model or speedup follows from them.
