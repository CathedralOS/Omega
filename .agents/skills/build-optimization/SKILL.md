---
name: build-optimization
disable-model-invocation: true
description: Use when explicitly asked for build-optimization to reduce Omega build or publication time, CPU work or peak memory, or to audit a claimed build speedup. Require matched comparisons, unchanged semantics and repeatable results.
---

# Optimize Omega builds

Read the [repository rules](../../../AGENTS.md) and [publication measurement protocol](../../../wiki/development/publication_costs.md). Use the authorized host and worker budget. Keep raw evidence outside the checkout. A request to audit results stops at a verdict and the next discriminating measurement unless repairs were requested.

## Define the result before measuring

Identify the command the user wants faster. Distinguish building the Rust compiler, using Omega to build a program, publishing source to Psi, inspecting an existing artifact and running the result. Time the requested command end to end. A faster executable does not establish a faster build.

Write the [experiment record](references/experiment.md) before changing code. Set the workload, baseline, candidate, allowed differences, cache state, success thresholds, acceptable regressions and repeat count. Use the user's criteria. If none were supplied, measure improvement against the baseline and report uncertainty. Never invent a passing threshold after seeing results.

- Freeze the compiler revision and its local diff separately from the application tree, imported sources, library root and dependency resolution. Keep a copy of each compiler. A change to the compiler may also change its self-hosting input. Run both binaries on one pinned input.
- Match toolchain, profile, flags, target, allocator, machine, CPU affinity, worker count, memory limit, validators and output mode. Run each timed job alone. Compare ordinary builds first. Give any opt-in configuration its own measurements and reproduction instructions.
- [Check effective settings](references/experiment.md#verify-the-effective-setting) on the saved binary before timing. Record the requested value, the value actually applied and its units. An environment variable alone cannot establish that the process honored it.
- Use a new empty Omega cache for every cold observation. For a warm measurement, name the priming command and reuse only its cache. Distinguish an empty Omega cache from a cold filesystem or a clean Rust build. Hold the evaluation workload out of training and disclose shared dependencies. Charge training and build time separately when evaluating a deployment tradeoff.

## Find the next useful experiment

1. Reproduce the symptom and the closest rejection on the baseline. Record exit status, diagnostics, outputs and the last completed stage. Stop an unsafe run. A timeout is a lower bound on completion time. A refusal before a stage leaves that stage unmeasured.
2. Split the critical path using [the trace recipe](references/experiment.md#capture-a-source-publication). Separate dependency Build joins, handoff, Product publication, inspection and release. Split the dominant stage again. For proof work separate discovery, validation and independent verification. Never sum nested timers or overlapping worker durations. A missing timer is unknown.
3. For a time goal, subtract the goal from the observed wall time. Compare that gap with the removable **critical-path** time. If eliminating the entire operation cannot close the gap, identify another contributor before paying for another full build. For memory, identify what was simultaneously live at the high-water mark. Track allocation volume, retained bytes, RSS and cache disk usage separately. The last stage reporting a peak may have inherited it.
4. Write one prediction with a falsifier. Name the owner, the repeated operation, its count, the proposed change and the observation that would reject it. Rank candidates by plausible benefit, cost to test and semantic risk. Start with the smallest input that crosses the same boundary.
5. Change one cause. Check the predicted counter or lifetime first. If the prediction fails, discard the experiment or explain the new evidence before expanding it. Preserve the negative result in the record. If the bottleneck moves, measure the new critical path. Do not stack allocator, compiler flag and source changes and attribute the result to one of them.

| Symptom | First discriminating check |
| --- | --- |
| Source analysis takes minutes | Compare source publication with explicit admission and inspection of its Psi. Optimize the phase that consumed the time. |
| Many packages repeat the same work | Count distinct immutable inputs, exact matches, misses, restores and bytes copied. Vary package count and shared fan-out independently. |
| A costly helper runs twice | Time construction and repeat lookups separately. Trace which parts each later consumer reads. Check whether deferral avoids work or moves it to another stage. |
| An unchanged crate keeps rebuilding | Inspect `mbx[cache]` and `mbx[gc]` together. Compare free space on the cache volume with the reported minimum. Check whether retained benchmark files are triggering eviction. |
| A batch waits for its slowest job | [Check the proposed schedule](references/experiment.md#check-the-worker-budget) against the actual workers, dependency order and live inputs before changing the scheduler. |
| Peak RSS rises during lowering | Inspect owners live across the transition. Release one proven last use and check whether the high-water mark moved to a different stage. |
| Wall time falls while CPU work rises | Compare serial and bounded concurrent execution, worker overlap, retained inputs and the first refusal in traversal order. |
| A tuned build wins once | Recheck the ordinary profile, repeat in reversed order and inspect the full distribution. Keep the complete settings of each observation. |

Use `omega source analyze` for structural leads and [source complexity](../../../source-rust/subsystems/source/complexity/README.md) for scaling hypotheses in Omega code. Test representative sizes and confirm the effect on the measured host. For Rust compiler internals use phase counters and a sampled CPU or heap profile. If the cost is building Rust itself, split dependency compilation, code generation and linking. Check mbx hits and misses. Separate clean and incremental rebuilds and hold the edited file fixed. Keep profiling opt-in and use identically instrumented binaries for each comparison.

## Spend the build budget deliberately

- Budget space for the next trial and the build cache. If space is tight, compress your own completed snapshots and verify them against the originals before retiring redundant copies. Repeat the same build and check for a cache hit or an already up-to-date crate. Each cold application trial still needs an empty Omega cache.
- Reuse a saved binary for runtime-only experiments. Rebuild only the affected packages during investigation. Confirm a changed hot path with a counter, a narrow trace or a small workload before another whole-application trial.
- Before training a compiler, compare isolated settings such as optimization level or link-time optimization. Estimate the break-even invocation count as extra build and training seconds divided by seconds saved per invocation. A nonpositive saving never repays the cost.
- When one change improves time and worsens memory, keep both numbers together. Reject a move outside a hard constraint. For multiple viable candidates prefer the simpler one unless the improvement survives measurement noise. Stop when the stated goal is verified. If two experiments fail the same prediction, re-profile the owner before another variant.

## Protect the contract

Make the smallest general repair in the owning stage. Carry checked facts only within their [valid execution context](../../../wiki/spec/build/scoped_execution.md#execution-contexts-and-reuse) and [storage lifetime](../../../wiki/spec/build/compiler_storage.md). A hash may narrow lookup. Compare full identity. Invalidate on a changed premise. Preserve independent checks, proof obligations, diagnostic precedence and deterministic ordering.

Require an accepted case, a nearby invalid case and a real application. For changes to reuse or persistence, [replay the cache after an input change](references/experiment.md#replay-a-populated-cache). Mutate one premise such as an input byte, authority, target or dependency edge. Verify the intended refusal and absence of stale output. Compare deterministic artifacts byte for byte, proof counters and observable behavior. A matching advisory report alone cannot certify Psi equivalence. Investigate differences before claiming success. Reproduce pre-existing failures on the exact baseline and disclose them. Run affected tests, Clippy and the repository gates for the change.

## Decide and carry the result forward

Use the [decision rules and worked cases](references/experiment.md#decide). Report every trial, matched deltas, spread, worst peak and all missed limits. A default result and an opt-in result must remain distinguishable. Name the next experiment only if a gap remains. On a rebase or merge, verify the delivered revision. Start a new comparison if inputs or settings changed.

Keep one reusable lesson when it changes the next decision. Add a diagnostic row or a worked counterexample with its check. Keep volatile numbers in the experiment record. Remove obsolete instructions and verify any added commands. Leave the skill unchanged when the existing procedure already caught the issue.
