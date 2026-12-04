# Compiler work ownership and bounded parallelism

Omega loses the gains of parallel parsing whenever later stages copy unrelated
program storage or force independent bodies through one mutable state. This
draft proposes shared read-only interfaces and independently owned body results
so expensive work can run in parallel without multiplying thread pools.

**Status: the full flow is still a design.** Final machine checks after Psi 06
inference now share the invocation's existing workers; the
[measurement report](../measurements/parallel_machine_checks_2026_11_15.md)
separates generated-workload scaling from ordinary builds. That change does not
implement the other body boundaries below. The
[repair queue](../../../OWNER_CODE_CONCERNS.md#entries) lists observed defects;
this note sets the target direction and acceptance criteria. The
[visual comparison](https://squalr-omega-parallelism.zcanann.chatgpt.site)
shows the full proposal beside Squalr. This file is the reviewable source; the
hosted illustration may change on its own.

## What Squalr contributes

Squalr's scan path gathers region bytes, prepares shared scan inputs, and scans
independent spans with local encoders. Nested Rayon tasks share one worker
pool; nested tasks do not spawn new thread pools. Compact result batches cross
boundaries directly without being flattened first.

In the compiler, the parallel pattern is frozen shared interfaces plus owned
bodies. Unlike captured memory, some compiler inputs depend on facts inferred
from other bodies. Those dependencies are real, but they do not require running
an entire stage on one thread. The goal is compact shared setup and separable
body work—not removing every barrier or copying memory-scanner SIMD.

## Observed implementation and proposed boundaries

The rows below were checked at `a8f13149a1ecf9f43012a8ca169627884f2c5043` and
reconciled at `2e5ca2da570`. Links point to current stage owners; the proposed
splits are not existing APIs. The Psi 05 and 06 rows were re-checked at
`d0e4a86579627`, and the final-check batch described here landed right after.

| Stage | Observed ownership or dependency | Proposed work boundary |
| --- | --- | --- |
| Psi 00–01 | [Source groups](../../../omega-rust/psi/compilation/source-compiler/src/lib.rs) lex and parse each file with reusable scratch; groups run concurrently on the invocation's [execution budget](../../../omega-rust/psi/foundation/execution-admission/README.md). Logical-module discovery parses each file into a standalone page that admission adopts under the admitted source identity without re-parsing. | Keep semantic source authority separate from retained syntax. |
| Psi 02 | [Resolution](../../../omega-rust/psi/compilation/pipeline/02_syntax-trees-to-symbol-resolved-trees/src/resolver.rs#L256) runs normalization, identities, constants, and selections through one mutable owner, because later phases depend on earlier facts. | Prepare declaration, scope, and selection tables first, then resolve independent body uses into owned tables. Keep each phase's preconditions; do not treat all resolution as independent. |
| Psi 03 | [Typing](../../../omega-rust/psi/compilation/pipeline/03_symbol-resolved-trees-to-typed-trees/src/lowerer.rs#L1596) walks declaration families with one mutable lowerer, then closes the cohort. Shared-snapshot completion can clone owned arenas. | Share immutable declaration, type, and signature tables; produce body-local tables and explicit closure inputs. Keep required cohort closure before consumers read results. |
| Psi 04 | [Specialization](../../../source-rust/subsystems/compiler/source-to-psi/pipeline/04_typed-trees-to-prepared-typed-trees/src/passes/specialization/specialization.rs#L83) appends generated machines and scans prior instances linearly. | Deduplicate canonical instance requests with an exact key index, reserve IDs, and generate independent bodies through a bounded queue once `LOWERED-FORM-CHECKER` stabilizes Psi 04. Keep pass order and stop/refusal behavior. |
| Psi 05 | [Structural lowering](../../../omega-rust/psi/compilation/pipeline/05_typed-trees-to-terminal-psi/src/lib.rs#L882) prepares shared signatures, outcomes, compact SCC call components (#3201), and records. `lower::machine` returns owned results but still mutates the module's qualification and identity catalog. `outcome.rs` settles outcomes callee-first over components, iterating only inside cycles. | Give qualification publication its own setup and join step before fanning out bodies. If lowering time justifies it, schedule independent lowering jobs dynamically and assemble in `MachineId` order. Keep recursive call groups and source links intact. |
| Psi 06 | [Discharge](../../../omega-rust/psi/compilation/pipeline/06_terminal-psi-to-terminal-psi/src/lib.rs#L380) runs result inference, private-input inference, then result inference again, and builds indexed per-machine branch and carried-proof inputs (#3212). Dominance uses a linear-sized forest and proof origins expand on demand. Final checks over disjoint `MachineTables` now use the invocation budget. | Keep the three inference passes in order. Later, if critical-path cost justifies it, schedule independent ready summary branches on the same budget. Keep cycle rules and proof admission intact. |
| Omega 00–09 | Native jobs run the [numbered representation pipeline](../../../omega-rust/pipeline.md#connected-program-route); native completion runs up to four jobs at once on the same invocation budget as Psi parsing. | Keep the stage sequence inside each native job; no per-stage thread pool. |

## Full proposed flow

This diagram keeps stage handoffs intact. It does not promise cross-stage
streaming or removing a whole-program barrier before its real dependencies are
known. Read it as the eventual ownership direction, not a scheduler checklist:
cut repeated sequential work first, test one existing independent boundary, and
defer specialization discovery and summary concurrency until measurements
justify them.

```mermaid
flowchart TD
    A["Discovery frontier"] --> B["Psi 00 lex → Psi 01 parse: parallel source groups"]
    B --> C["Adopt syntax pages; discover further imports"]
    C --> A
    C --> D["Psi 02: settle declaration, scope, constant and selection inputs"]
    D --> E["Psi 02: independent body resolution"]
    E --> F["Psi 03: shared typing inputs → independent typed bodies → required closure"]
    F --> G["Psi 04: canonical instance registry"]
    G --> H["Psi 04: independent specialization bodies"]
    H -->|"new instance requests"| G
    H --> I["Close discovery; finish preparation; freeze"]
    I --> J["Psi 05: shared preparation → independent lowering → assembly"]
    J --> K["Psi 06: result summaries, callees before callers"]
    K --> L["Psi 06: private inputs, callers before callees"]
    L --> M["Psi 06: result summaries again"]
    M --> N["Psi 06: independent machine checks"]
    N --> O["All required judgments succeed → accepted publication"]
    O --> P["Independent native jobs: Omega 00 → 01 → 02 → 03 → 04"]
    P --> Q["Omega 05 → 06 → 07 → 08 → 09 → emission"]
```

Summary inference can still have independent ready branches inside each ordered
pass. Recursive groups need a fixed deterministic rule; scheduling must never
assume an unproved summary around a cycle. Private-input inference is only
inference, not proof evidence—the final checker and acceptance closure remain
mandatory.

## Representation and execution contract

**Shared interfaces, owned bodies.** Dense, stable declaration IDs index
immutable declaration, signature, and type tables. Body-local IDs or owned
pages hold expressions, statements, lowered operations, and checking scratch.
Cross-body references use explicit declaration IDs and check owner and
generation before indexing. A directory adopts finished body pages without
cloning untouched bodies or flattening everything into a new global arena.
Shared interned types and signatures still need canonical identity so
body-local allocation never gives equal instances different meanings.

Each stage outputs the facts its next consumer needs. Worker scratch stays
private—never a side channel for semantic data or a callback to an earlier
stage. Freeze only the shared inputs needed at that boundary. This is an
ownership contract, not a mandate to replace every bounded Vec with paged
storage.

**Ownership unit versus scheduling unit.** Each body owns its tables, while the
job boundary follows the dependencies of the pass:

| Work | Initial scheduling unit |
| --- | --- |
| Ordinary lowering or final checking | One demanded body/check form, or a batch of small ones |
| Specialization, if later parallelized | One exact template application, deduplicated by canonical arguments |
| Recursive summary inference, if later parallelized | The relevant dependency group with its defined cycle rule |
| Expressions, statements, and ordinary obligations | Sequential work inside the owning job |

Mutually dependent summaries may need group handling without serializing later
passes over those bodies. Conversely, two bodies are not independent while one
still needs facts inferred from the other. Unlike Squalr's uniform byte spans,
compiler body costs are heavy-tailed: one machine with deep branching, borrows,
or proofs can take orders of magnitude longer than dozens of small helpers.
Body parallelism must therefore work-steal individual large machines
dynamically (batching only genuinely tiny bodies) instead of cutting `1..=N`
into static equal chunks like `par_chunks_mut`.

Separate semantic identity from storage layout. Canonical declarations and
exact specializations need stable IDs; local nodes can use dense vectors and
body-local IDs. Avoid global interning or canonical numbering in hot loops;
publish deterministically at the ownership join.

Keep discovery retention selective: hold compact module/import data and
reusable syntax where it saves work, then drop syntax once ownership allows.
Invocation-scoped reuse does not mean keeping every discovered file's full
syntax tree until exit.

**One execution budget across the Psi/Omega firewall.** One budget covers
source groups, product/target jobs, and machine batches across the invocation.
Because `psi/` cannot import `omega/` crates, the shared budget lives in the
target-neutral [`execution-admission`](../../../omega-rust/psi/foundation/execution-admission/README.md)
foundation crate. The CLI creates one `ExecutionBudget` per invocation and runs
the command on it. Lexing, parsing, and native completion share those workers,
bounding active workers and their 256 MiB stacks once. The budget caps workers,
not memory: native completion keeps its own cap of four in-flight jobs beneath
it. Those 256 MiB stacks exist for recursive syntax and type walks; widening
concurrency further pairs with moving those walks onto flat tables
(`PIPELINE-ARCHITECTURE-ENFORCEMENT`) so stack reservations do not multiply.
Use coarse independent work first when it fills the budget, and expose ready
body jobs when it does not. Nested work reuses admission or runs inline; never
hold all permits while waiting on child jobs that need them. Body walks and
obligation loops stay sequential inside a job, with small jobs batched. No
universal query engine is required to start.

Bound active workers, queued payloads, and in-flight intermediate bytes. Final
retained program storage grows with input size; the limit caps extra live work,
not total program size. Define how oversized jobs behave so backpressure never
deadlocks or drops a build silently. Queued jobs hold only lightweight keys and
shared references; workers allocate heavy local tables and proof contexts only
after admission. Keep estimated memory reservations (used to pick concurrency)
separate from enforced limits: proof work can grow after admission, so an
estimate is not a hard memory cap. Handle actual exhaustion through the normal
resource-limit refusal, and report missing enforcement rather than claiming
estimates guarantee containment.

**Deterministic ownership joins.** Derive canonical IDs from stable inputs,
never completion order. Merge diagnostics in defined source or machine order,
and publish only the exact module and evidence that checking accepted. Where
sequential loops short-circuit via `?` in `1..=N` `MachineId` order (both
`lower::machine` in Psi 05 and `machine` in Psi 06), parallel runs must still
report the lowest failing `MachineId` rather than whichever worker fails
first—for instance, using an atomic `first_failed_machine_id` watermark so
workers skip only strictly higher `MachineId`s and join in `MachineId` order.
Cancellation or rejection must release reservations and scratch without
exposing partial output as accepted. Thread timing must never decide which
proof gets its work budget: a shared proof-fuel counter raced by workers can
change acceptance with worker count. Assign logical budgets independently of
completion order, and never let the first error to finish accidentally win as
the chosen diagnostic.

## Experiments and acceptance

A smooth CPU graph or a target count of hourglass pinches proves nothing. Extra
work can saturate CPUs, while a faster algorithm may burn fewer CPU seconds.
Measure elapsed critical-path time and account for every remaining wait.

### Evidence proportional to the repair

| Change | Required evidence |
| --- | --- |
| Remove repeated work | Preservation tests; fewer visits, copies, or allocations; a focused benchmark with no material regression on the affected path |
| Refactor ownership | Untouched storage stays shared; edits do not copy unrelated bodies; preservation tests and relevant time/memory checks |
| Introduce concurrency | The scheduling baseline and closure protocol below: end-to-end speedup, scaling, bounded execution, memory, and schedule-independent results |

The full multi-worker and idle-trace protocol applies only when concurrency
changes. Indexing per-machine inputs alone does not need a scheduler study.
Combined changes must satisfy the evidence for each kind; never hide a
concurrency change inside a storage refactor.

### Optional adjacent-stage overlap

Once bodies own their outputs, separate cheap joins, waiting on unrelated
stragglers, and genuine shared-fact closure. A stage boundary does not have to
be a whole-program barrier: a body can advance as soon as its own input and
required shared facts are ready. Keep cheap joins that do not strand real
downstream work. An API taking one whole-program owner does not by itself prove
every consumer needs that barrier.

Test one adjacent pair with no unresolved cross-body inference, keeping the
same transforms, execution budget, and other joins. The driver may continue
straight into the next ready transform without a queue hop, while stages still
read their declared representations. Blocked work releases workers and permits,
and backpressure caps in-flight storage. Keep settled-summary and
final-acceptance gates intact. Retain the overlap only if it passes the
elapsed-time, CPU, memory, and determinism checks below. This is a follow-on
experiment, not a mandate to rewrite the scheduler or a queue defect on its
own.

### Baseline and decision before changing scheduling

Pick a small workload set, not a new fixture corpus: a large representative
program with many independent bodies; a dependency-heavy case with helper
chains, recursion, and repeated specializations; and a tiny invocation that
exposes scheduler overhead. Prefer existing runnable programs. If a missing
feature blocks a workload, report that limit and use a clearly labeled focused
workload; never claim whole-compiler throughput from a stage-only benchmark.

Record exact commits, commands, compiler profile, host/target, CPU budget,
memory limit, and input sizes. Run fresh invocations under the compiler-storage
contract and keep warm OS file cache separate from cold runs under fixed
conditions. Compare the baseline, the candidate at 1 worker, and the candidate
at several worker counts up to the host budget. Run at least five timed trials
per setup, report all runs plus median and spread, and account for host noise
instead of cherry-picking the best run.

After gathering the baseline and before testing the candidate, lock in numeric
targets for primary elapsed-time gain, tiny-input regression, peak memory, and
scheduler overhead, derived from baseline cost and noise. Without those targets
and measurements, a threading change has no performance claim. Never move the
targets after seeing results.

### Closure criteria for an implementation

| Criterion | Required evidence |
| --- | --- |
| Elapsed-time benefit | Primary workload hits its predeclared speedup target; tiny and dependency-heavy controls stay within regression limits. Report per-stage and end-to-end times, including setup, joins, and publication. |
| Useful scaling | Results at 1, few, and full budget workers show where speedup flattens out. Explain limits from dependency depth, memory bandwidth, allocation, locks, scheduling, or scarce ready work; high CPU usage alone proves nothing. |
| Bounded execution | Trace peak active workers, queued payloads, and live in-flight jobs and bytes across nested builds. Separate estimated reservations from enforced caps and test the resource-exhaustion path. Rejection, cancellation, and oversized jobs finish cleanly without leaked permits or deadlock. |
| Ownership and work | Rebuilding a changed body reuses untouched storage. Count parses, graph walks, metadata scans, and copied bytes for the repair. Introduce no whole-program clone, hot central lock, or mandatory flatten/rebuild just to add threads. |
| Semantic preservation | Varying worker counts and completion orders keeps accept/reject verdicts, diagnostic order, and canonical artifact identity intact. Focused negatives hit real obligations, including recursion and inferred contracts, with no lost proof or validation-subject coverage. |
| Explained idle time | Traces separate running jobs, queued ready jobs, dependency-blocked jobs, and I/O waits. Explain every gap above a predeclared threshold; no unexplained serialization of independent bodies remains in the repaired path. |

Every concurrency PR reports total CPU time and peak resident/live memory
beside elapsed time, plus a table listing each remaining wait with its
dependency, critical-path cost, and decision. There is no target pinch count.
Final acceptance is a real join; expensive setup that repeatedly scans all
bodies is a repair candidate, not an automatic necessity.

### Implementation order

1. Cut demonstrated repeated sequential work first. Compact SCC call components
   in Psi 05 (#3201) and indexed per-machine branch and carried-proof inputs in
   Psi 06 (#3212) have landed, along with linear-sized dominance forests
   (`06/src/graph.rs`), compact proof origins (`06/src/known.rs`), and
   invocation-scoped syntax reuse during logical-module discovery. Keep working
   through the remaining high-leverage sequential repairs in
   [OWNER_CODE_CONCERNS.md](../../../OWNER_CODE_CONCERNS.md#entries); indexed
   specialization lookup remains relevant while its producer serves the active
   route. Verify each as a standalone sequential fix without rewriting the
   scheduler.
2. Re-measure the faster compiler on the active lowered-form route. The old
   ~3,200-second Psi 05 numbers (#2788) came from the deleted checked-tree
   producer; today Psi 05 is linear structural lowering while post-inference Psi
   06 runs obligation reconstruction and proof discharge over disjoint
   `MachineTables`. Compare post-inference Psi 06 against Psi 05 on current
   workloads and parallelize a boundary only when measured compile time
   justifies it.
3. The first parallel batch now runs post-inference Psi 06 checks on the shared
   invocation budget (`execution-admission`). Jobs queue borrowed machine
   tables and allocate proof scratch only when they run. Individual bodies
   remain stealable and join in identity order. A structural refusal skips only
   unstarted higher identities while lower identities finish, so the same first
   refusal wins. Single-worker and single-machine runs stay sequential. Use the
   linked measurements to judge this boundary; they do not prove a speedup for
   the whole pipeline.

Stay aligned with `LOWERED-FORM-CHECKER` ([TASKS.md](../../../TASKS.md)): while
Psi 02–04 are changing daily to finish lowered-route language coverage, avoid
invasive frontend storage splits (`TypedTrees` / `Lowerer` body paging,
parallel specialization queues, or parallel summary inference) unless a
measured critical-path bottleneck demands one. Cross-stage streaming must earn
its complexity the same way.

## Actionable repair references

Open entries in [OWNER_CODE_CONCERNS.md](../../../OWNER_CODE_CONCERNS.md#entries)
tied directly to this ownership direction:

- **Body ownership:** eliminate whole-program cloning during selected body
  completion; keep unchanged pages and explicit signature/summary dependencies
  once `LOWERED-FORM-CHECKER` frontend churn settles.

Sequential prerequisites already landed from the initial queue:

- **Call graph (#3201):** replaced all-pairs reachability and duplicate
  component lists in `05_typed-trees-to-terminal-psi/src/components.rs` with
  one compact SCC graph.
- **Checking inputs (#3212):** grouped branches and carried-proof links once in
  `06_terminal-psi-to-terminal-psi/src/lib.rs` so each machine borrows only its
  own prepared inputs.
- **Outcome propagation:** `05_typed-trees-to-terminal-psi/src/outcome.rs`
  settles call outcomes callee-first over the #3201 components, walking each
  acyclic body once instead of once per whole-program pass.
- **Dominance and proof preparation:** per-machine dominance uses a
  linear-sized forest, and proof facts store compact origins until a query
  needs evidence.
- **Execution admission:** lexing, parsing, final Psi 06 checking, and native
  completion share one per-invocation `execution-admission` budget, replacing
  the parser's global pool and native completion's private threads. Final
  checking adds no pool or stack reservation of its own; the remaining 256 MiB
  stack cost belongs to the shared budget (`PIPELINE-ARCHITECTURE-ENFORCEMENT`).

Resolution scheduling, specialization queues, and summary scheduling remain
design ideas here, not extra queue items implying parallelism is a missing
language feature.

The governing contracts remain [compiler storage](../../spec/build/compiler_storage.md),
[validation subjects](../../spec/build/validation_subjects.md),
[local call summaries and state contracts](../../spec/language/state_contracts.md),
[generic identity](../../spec/language/generics.md), and
[pipeline ownership](../../../omega-rust/pipeline.md).
This draft proposes no persistent compiler cache, narrower validation closure,
new assumptions, or language semantic changes.
