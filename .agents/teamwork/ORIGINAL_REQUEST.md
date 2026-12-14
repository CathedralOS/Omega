# Original User Request

## Initial Request — 2026-12-13T03:48:08Z

**Yes, it's a foundational dependency for several projects, but it shouldn't block all other work.** I'd elevate it to a primary compiler architecture Goal and parallelize it aggressively.

The mistake would be attempting to implement zero fact loss one optimization at a time. We should establish a shared mechanism that makes missing transport visible across the entire compiler.

## 1. Establish the common infrastructure first

Every relevant established fact needs an identifiable:

- Origin and producing stage.
- Subject and value identity.
- Validity scope.
- Supporting evidence.
- Transformation history where necessary.
- Disposition when crossing a stage boundary.

Use Omega's existing frozen representations, dense IDs, proof seals and additive side tables wherever possible.

Avoid introducing a universal heavyweight fact database.

## 2. Parallelize by responsibility

I'd divide the work into eight assignments.

| Agent | Responsibility |
|---|---|
| **1. Architecture** | Define shared fact identity, transport and disposition contracts. |
| **2. Inventory** | Inventory every established fact, producer, consumer and rediscovery site. |
| **3. Source checker** | Preserve established arithmetic, relational, ownership and lifetime evidence. |
| **4. Psi publication** | Preserve relevant facts across publication, serialization and loading. |
| **5. Native lowering** | Translate identities and eliminate redundant semantic reconstruction. |
| **6. Optimization** | Preserve evidence through rewriting, merging, specialization and extraction. |
| **7. Self-hosting** | Establish equivalent mechanisms in the Omega-written compiler. |
| **8. Independent verification** | Build loss detection, mutation tests, coverage reports and regression checks. |

The inventory and independent verification agents can start immediately. Implementation agents can begin auditing their boundaries while the shared contract is established.

## 3. Identify which projects actually depend on it

| Project | Dependency |
|---|---|
| Independent semantic correspondence | 🔴 Direct |
| Proof-preserving graph rebuilding | 🔴 Direct |
| Zero fact rediscovery | 🔴 Direct |
| PSISYNC production integration | 🔴 Related effect-preservation requirement |
| Publication performance | 🟡 Significant opportunity |
| Joint extraction and placement | 🟡 Partial |
| Register allocation | 🟡 Partial |
| Pressure-aware scheduling | 🟡 Partial |
| Static analysis tooling | 🟡 Partial |
| Benchmark infrastructure | 🟢 Independent |
| Build configuration | 🟢 Independent |

I wouldn't suspend the optimization research. Its counterexamples are helping identify precisely which facts need preservation.

## 4. Make the goal measurable

I'd want a dashboard reporting these independently for every stage boundary.

| Metric | Target |
|---|---:|
| Inventoried relevant fact families accounted for | 100% |
| Unexplained fact loss | 0 |
| Avoidable semantic rediscovery | 0 |
| Invalidated facts incorrectly reused | 0 |
| Silent evidence substitution | 0 |
| Undetected supported mutation cases | 0 |
| Rust/Omega transport agreement | 100% of qualified cases |

The distinction between **lost knowledge** and **incorrectly retained knowledge** is critical. The latter can cause miscompilations.

## 5. The Goal I'd launch

I'd create a fresh parent Goal with this prompt:

> # Zero Silent Fact Loss — Compiler-wide semantic evidence preservation
>
> Establish an independently verifiable invariant that every established semantic fact remains available to downstream consumers wherever valid and relevant. Every such fact crossing a representation boundary must be preserved, translated, legitimately invalidated, discharged or retained as required provenance.
>
> Eliminate unnecessary semantic fact rediscovery throughout both the Rust and Omega-written compilers.
>
> **Architecture**
>
> - Audit existing evidence contracts, proof seals, identity mechanisms, fact inventories and representation boundaries before introducing new machinery.
> - Reuse frozen representations, dense identities and additive zero-copy side tables.
> - Preserve precise subjects, storage versions, field paths, validity scopes and supporting judgments.
> - Support many-to-one physical realization without silently losing independent semantic proof identities.
> - Keep target-independent semantic evidence separate from genuinely new target-specific derivations.
> - Preserve existing trust boundaries and never weaken the checker.
> - Establish explicit rules for relevance, invalidation and discharge. Prevent these categories from becoming escape hatches for unexplained loss.
>
> **Existing investigation inputs**
>
> - Native fact transport inventory.
> - PRs #13927, #15126, #15131, #15179 and #15205.
> - The 93 previously unmatched exact-operation tokens.
> - The 60 previously unmatched scalar observations.
> - The 23 entry-bound dependencies requiring independent validation.
> - The three duplicate-definition graph rebuilding counterexamples.
> - The original same-cost operand-substitution reproducer.
> - PSISYNC synchronization-effect publication limitations.
>
> Reconcile these historical findings against current `main` before implementing changes.
>
> **Independent verification**
>
> - Implement deterministic, opt-in stage-boundary fact accounting.
> - Independently validate identity mappings, translated evidence and justified dispositions.
> - Introduce mutation tests for dropped facts, incorrect substitutions, stale facts, invalid scope widening, incorrect field invalidation and lost proof obligations.
> - Verify both positive and negative cases.
> - Preserve unsupported and unresolved cases in all reporting denominators.
> - Measure compiler time, memory consumption, artifact size and duplicated proof work.
> - Keep expensive audit instrumentation outside ordinary compilation.
>
> **Execution**
>
> Use parallel agents divided by compiler boundary and independent verification responsibility. Coordinate shared contracts before dependent implementation changes. Use the existing local machine and LAN VMs. No GitHub-hosted execution infrastructure is required.
>
> Land independently reviewed improvements incrementally. Maintain a live evidence dashboard, reproducible fixtures and a compiler-wide inventory of remaining gaps. Escalate genuine specification decisions to Jarod and Zac with precise alternatives.
>
> **Completion criteria**
>
> Every inventoried relevant fact family has an independently verified transport contract. All identified silent losses are resolved. All avoidable rediscovery sites are removed or explicitly justified. No stale or invalid evidence is accepted. Existing semantic, publication and native correctness guarantees remain intact.
>
> Distinguish demonstrated corpus coverage from universal architectural guarantees. Do not declare universal completion without establishing the completeness of the inventory itself.

---

## 6. How I'd organize your existing sessions

| Session | Assignment |
|---|---|
| **New Zero Silent Fact Loss Goal** | Own the shared architectural invariant |
| Existing instruction verification | Coordinate native evidence transport with the new Goal |
| Publication performance | Identify redundant proof and qualification work |
| Register spill research | Continue production qualification independently |
| Analyze tooling | Consume and validate shared evidence interfaces |
| Build policy | Finished |
| Research papers | Continue documenting established results |

**The fastest route is to build the machinery that finds missing facts automatically.** Otherwise, you'll keep discovering them accidentally through increasingly sophisticated optimization experiments.

Once that machinery exists, every future compiler stage and optimization can be checked against the same invariant.

## Follow-up — 2026-12-13T18:50:22Z
User steering instruction: "batch compile batch edit". Please propagate this immediately to orchestrator_main_gen2 and all active/future sub-orchestrators and workers: batch related file edits together before invoking compilation/tests, and batch compilation/test invocations (e.g. single multi-crate mbx test/clippy/build passes rather than frequent one-crate-at-a-time edit-compile loops) to maximize throughput and reduce host build contention.

## Follow-up — 2026-12-13T22:50:45Z
Owner architectural feedback from Zac (co-owner of Omega):
"yeah I'd be curious to see
My intuition would be that its more a discipline than an architecture, because any architecture that actually has zero fact loss basically would require a dumping grounds of information
Technically nothing is lost this way, but then it becomes spaghetti
like just forwarding all previous stage facts technically loses 0 but now you're reaching across multi-layer information"

Please propagate this to orchestrator_main_gen3 and all active/upcoming tracks (M3, M4, M5, M6, M7, verifiers, and Victory Audit) as an explicit architectural guardrail:
1. Never satisfy "zero silent fact loss" by forwarding raw prior-stage bags / dumping grounds of unused facts across boundaries or letting downstream stages reach across multiple representation layers.
2. Each stage boundary must translate only the facts relevant to its next representation into that representation's native vocabulary/identities, and explicitly discharge or legitimately invalidate everything else at the boundary—keeping the discipline auditable via opt-in accounting without polluting production IRs with pass-through spaghetti.
3. Please also briefly confirm back how M1 (PR #15698) and the active Wave 2a designs (M3, M4, M6) + planned M5 adhere to this (or if any current design risks pass-through/multi-layer reach-back and should be tightened).
