# Compiler work ownership and bounded parallelism

A build can parse many files at once and still spend much of its time waiting
for one body at a time to pass through a mutable compiler table. Give each
expensive, independent unit its own output, then let workers take the largest
ready units first. Keep the simple sequential path wherever it wins.

**Draft for the Rust compiler.** The initial audit used
[091d61e92ce](https://github.com/CathedralOS/Omega/tree/091d61e92ce/source-rust).
The experiments propose no change to language semantics, validation scope,
proof budgets or artifact formats. A large Rust storage rewrite needs [owner
approval](../../../AGENTS.md). Delete this draft once the stage owners document the useful boundaries
and measurements settle the remaining experiments. The
[parallel compiler research](../reference/compiler_parallelism.md) supplies
background. The [earlier visual comparison](https://squalr-omega-parallelism.zcanann.chatgpt.site)
illustrates the ownership idea.

## Decisions after the first measurements

Keep the import wavefront, worker pool, machine priorities and batch limits.
In the measured runs, Psi 04 spent most of its caller sharing time in
nested compiler work. Psi 05 and 06 left little time to recover at the
ends of their parallel batches. The useful local changes removed work
around those batches and in earlier serial passes.

| Stage | What the next consumer can use directly |
| --- | --- |
| [Psi 02](https://github.com/CathedralOS/Omega/pull/14168) | Resolution borrows pending bodies by position in request order, then compacts the remaining rows in place. |
| [Psi 03](https://github.com/CathedralOS/Omega/pull/14135) | Typing consumes the source-ordered symbols found during retained declaration validation. |
| [Psi 05](https://github.com/CathedralOS/Omega/pull/14147) | Each witness job fills its own row. The wave consumes those slots in order without scattering group results. |
| [Psi 06](https://github.com/CathedralOS/Omega/pull/14062) | The evidence pass builds the final machine table from completed slots in machine order. |

The stage sections below give conditions for reopening each decision.
Resolution, typing and body discovery still have serial walks. A broader
split would need a profile showing how much time is in independently
ready bodies and a way to preserve shared identities without copying arenas.

| Observed limit | First response |
| --- | --- |
| Repeated scans or copies before jobs start | Remove repeated work and remeasure at one worker. |
| Many independent bodies behind one mutable owner | Separate immutable inputs from per-body output. |
| Enough ready work, but a few expensive jobs finish late | Start expensive jobs early and leave small jobs to fill gaps. |
| Workers wait on one genuine dependency | Keep the join unless the dominant job itself has independent parts. |
| More workers increase memory or CPU time without reducing latency | Reduce concurrent live work or keep the simpler implementation. |

Two historical observations help choose where to look.

- On the [Intel Mac at ec1079dae3b](https://github.com/CathedralOS/Omega/blob/091d61e92ce/wiki/benchmarks/data/macos_x86_64--intel-i9-8950hk-6c-16g.json),
  `filesystem` spent 1,659.9 ms in `preparation / share round callers` out of
  2,908.5 ms in Psi 04. That timer includes freezing and potentially nested
  checking. Time each part before optimizing the grouping loop.
- On the same host, `compiler_snapshot` used 17,352 ms of CPU over 3,939.7 ms
  elapsed, about 4.4 CPUs on average. The three `scale_files` sizes used
  roughly 1.6 each. This ratio of [benchmark medians](../../../tools/bench/README.md)
  covers the whole process. It cannot tell us which stage was idle or how
  much faster more workers would make it.

Reproduce the bottleneck first. If a stage takes 2% of elapsed time and we
could halve it, even perfect isolation saves just 1% of the build. That is a
poor trade for a new scheduler. A local removal of redundant work may still
be worthwhile.

## Measurements and decisions

[Psi 06 machine slots](https://github.com/CathedralOS/Omega/pull/14062)
landed in `c9a6fd86057`. Workers now fill machine-owned slots. Only the
descriptors move during sorting. The ordered pass accounts for completed
searches and builds the final machine table while collecting evidence.
This removes the result scatter and a second table construction. Keep
the existing weights and one-machine claims.

The linked PR includes every sample and the commands. On Linux x86-64
with four CPUs and a 32 GiB limit, median release check times in seconds
were 2.39 → 2.33 for `floor` (15 pairs), 3.51 → 3.58 for
`generics_heavy` and 16.39 → 15.92 for `codegen_heavy` (five pairs each).
The differences fit within run-to-run variation. Count this as less
serial data movement. All four `codegen_heavy` Psi artifacts matched
byte for byte across revisions and one and four workers.

### Combined release comparison

The control used the same Rust tree as `57f2b03ee21` with just the four
patches reversed. [The integration record](https://github.com/CathedralOS/Omega/pull/14179)
includes commands, sample order, CPU time and peak memory. The table
shows median elapsed seconds for alternating release checks without
stage timers on Linux x86-64.

| Check | Workers | Pairs | Control | Merged |
| --- | ---: | ---: | ---: | ---: |
| `floor` | 4 | 15 | 2.20 | 2.23 |
| `generics_heavy` | 1 | 5 | 5.13 | 5.03 |
| `generics_heavy` | 4 | 5 | 3.15 | 3.11 |
| `codegen_heavy` | 4 | 5 | 14.80 | 14.75 |
| `psi-to-code` | 4 | 11 | 33.65 | 35.28 |
| `psi-to-code` restricted to CPUs 0–3 | 4 | 7 | 40.48 | 39.81 |

The first compiler comparison showed 4.8% higher wall time and 5.4%
higher CPU time, crossing the 5% CPU threshold. The separate run with
fixed CPU affinity showed 1.7% lower wall time and 1.5% lower CPU time.
Five additional pairs with stage timers showed 0.3% higher total CPU
time. Product typing was slower in all five (median 2.706 → 2.873 s).
The combined measurements show no consistent end-to-end speedup or
sustained CPU regression. Isolate typing on larger inputs before
attributing its timing difference to any one change.

Keep the changes for the eliminated scans and intermediate tables.
All 22 diagnostic logs from the first compiler comparison matched.
For `codegen_heavy`, both builds produced identical Psi files and
identical native images across one and four workers. The integrated
interpreter and executable produced the expected output.

### Where the time went

On the same four-CPU host at `c9a6fd86057`, one release trace per
configuration gave these elapsed seconds. The columns show scaling
with worker count. These diagnostic runs include local timers.
Use the paired runs above to assess the code changes.

| Request | 1 | 2 | 4 |
| --- | ---: | ---: | ---: |
| Check `source/subsystems/compiler/psi-to-code/build.omg` | 81.60 | 52.74 | 36.06 |
| Check `samples/programs/systems/file_journal/build.omg` | 44.99 | 35.13 | 29.75 |
| Build `tools/bench/workloads/codegen_heavy/build.omg` | 11.84 | 9.24 | 8.05 |

Use `RAYON_NUM_THREADS=<workers> omega <action> --timings-tsv --target linux_x86_64 --build-dir <fresh-dir> <path>`
with `--check` or `build`. The [measurement PR](https://github.com/CathedralOS/Omega/pull/14096)
records CPU, memory and local timing boundaries. The stage timers overlap.
In particular, the file journal check includes three Product judgments.

- **Resolution and typing** barely scaled on the compiler check. From one
  to four workers, Product Psi 02 took 1.38 and 1.30 s and Psi 03 took
  2.67 and 3.05 s. Look for repeated work in retained declarations before
  changing body ownership. Leave the import wavefront alone.
- **Caller sharing** took 2.564 s in the four-worker file journal check.
  Grouping five plans in each of three qualifying rounds took 40 µs total across
  30 equality comparisons. Freezing took 28 ms. Nested policy judgments
  and production took 2.506 s, including 1.437 s in lowering and 1.055 s
  in checking. Each qualifying round had one group. Skip a plan index and a group
  scheduler here. The separate batched value judgments took 9.8 ms.
- **Lowering** the 3,884-machine compiler batch took 820 ms on one
  worker and 261 ms on four. On four, only 5.7 ms elapsed from the last
  body start to collection, then 27 ms for assembly. Reading bodies took
  807 ms. Keep the scheduling cutoff and claim order for now. The file
  journal check had six all-concrete witness waves and three all-stubbed
  waves. Avoid splitting homogeneous waves into groups just to restore
  row order. This sample cannot establish a benefit from mixing the two.
- **Checking** that compiler batch took 15.74 s from dispatch to return
  on four workers. The last two completions were 645 µs apart and
  ordered collection took 31 ms. Keep the nested thresholds. Product
  advisories also scaled, from 18.27 to 5.76 s. In the file journal
  check, capturing selections took 186 ms and encoding the checked
  module took 173 ms. Neither warrants another publication queue here.
- **Native code** was a small share of these builds. The four-worker
  codegen build spent 48 ms in native emission. Its 46-function
  selection batch spent 22 µs summed across worker catalog setup.
  The file journal build spent 164 ms in emission, with 88 µs in worker
  setup for 122 functions. Keep the local scratch. With both Linux x86-64
  and Arm64 requested, the codegen build took 14.45 s and reported two
  source judgments. The two emission intervals totaled 106 ms. Overlapping
  only those intervals could save at most 50 ms. The x86-64 images were
  byte-identical across all worker counts and the dual-target build.
  The file journal build spent 41 ms in framing, 7 ms encoding and
  5 ms creating body objects. Only one object reached Native 15.
  Keep spill recovery and object emission as they are on this evidence.

### Larger batches and dependency joins

At the same revision, a four-worker Foundation build reached 69
plans and 2,346 comparisons. Partitioning took 59 µs of the 18.3 ms spent
sharing callers. The separate value judgments took 65.4 ms. Even this
larger group gave little reason to build an index.

On the four-worker `generics_heavy` check, Product typed source
preparation took 78 ms across three judgments. The timer covers more
than specialization. Keep the shared specialization index and the walk
that discovers nested applications as it generates their callers.

With `OMEGA_TEST_TIMINGS=1` and the same settings, run `build --tests`
on `source/subsystems/compiler/foundation/build.omg`. The 51 registered
tests passed on Psi and native at one and four workers. Single runs took
60.62 and 31.18 s, respectively. Selection of 1,230 functions took 383
and 119 ms. Four workers spent a combined 284 µs setting up catalogs.
The cohort image interval fell from 5.743 to 3.233 s. It includes ordered
staging, publication and validation. Isolate copying within that interval
before trading the worker-sized memory bound for more concurrent images.

The four-worker codegen build spent 4.43 of 8.05 s in the dependency
join. [The join](../../../source-rust/subsystems/package-manager/project/project.rs)
can include acquisition, reuse or execution and graph checks. The root
requested one bundled `system` dependency. There were no siblings to run
together. Profile the work inside the join before treating it as idle time.

## What the data should make easy

Squalr's [element scanner](https://github.com/Squalr/Squalr/blob/91b300176988ecc49087be36331b7448783cabc1/squalr-engine-scanning/src/element_scans/element_scanner.rs#L50-L97)
gives each outer job a distinct mutable region. Within a region, independent
filter collections read the same prepared input. The owner installs the
collected results once. A single region or collection skips that level of
parallel dispatch. The region and collection boundaries give each worker a
place to put its result without locking a shared output stream.

For a compiler pass, apply that idea in three steps.

1. **Prepare once.** Freeze just the needed interfaces and enumerate ready
   inputs in their semantic order. Give each a dense result slot. Queue
   references or small descriptors, leaving bodies in place.
2. **Compute independently.** Each job reads the shared inputs and writes
   its own result with private scratch. Emit requests for new shared facts
   separately. A job that needs an unresolved fact stays off the ready list.
3. **Publish in order.** Consume slots in the original order. Deduplicate
   requests, assign canonical identities and expose the next group of ready
   work. Adopt owned pages directly where possible. Measure this step too,
   since copying every body at the join can erase the gain.

Dependencies change across stages. Two
recursive bodies may need one joint summary calculation and still be
independent jobs during final checking.

```mermaid
flowchart LR
    F["Settled inputs and ordered roster"] --> A["Body A, slot 0"]
    F --> B["Body B, slot 1"]
    F --> C["Body C, slot 2"]
    C --> M["Publish slots 0, 1, 2"]
    A --> M
    B --> M
    M -->|New requests| F
    M -->|Closure complete| N["Next stage"]
```

### When to start large jobs first

The [Psi 06 machine batch](../../../source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/src/obligations/machine_batch.rs) is the local
example. Its priority combines obligation count, four times the join
obligation count, and block count. It sorts descriptors when needed, claims
jobs dynamically and fills the original slots. Each other pass should use
a cost it already knows.

For example, take two workers and six independent bodies in declaration order
with costs `1, 1, 1, 1, 4, 8`. Assume perfect estimates and no dispatch cost.

| Claim order | Worker A | Worker B | Finish |
| --- | --- | --- | ---: |
| Declaration order | 1 + 1 + 4 | 1 + 1 + 8 | 10 |
| Largest first | 8 | 4 + 1 + 1 + 1 + 1 | 8 |

The small bodies fill the gap while the largest runs. The best possible
finish is at least the larger of the longest job and total work divided by
workers, and dependency chains can raise that bound. With costs `20, 1, 1, 1`
the long body sets the limit even if it starts immediately. Only consider
splitting that body where the pass already has independent subwork.

Use descending cost with stable slot tie breaks **only among ready jobs**.
Compare against dynamic claims in input order. Skip sorting for cheap or
uniform work, batch tiny neighbors when dispatch dominates, and leave large
jobs individually claimable. Drop the heuristic if the estimate predicts
duration poorly, locality suffers, or concurrent heavy jobs inflate memory.

## Representation and execution contract

Keep dense body-local IDs separate from shared declaration identities.
Check owner and generation when a reference crosses pages. Borrow untouched
pages on deferred completion. Put facts required downstream in the declared
representation. Keep reusable scratch private to each worker.

### One worker budget, separate memory limits

The [CLI](../../../source-rust/application/src/main.rs) runs inside the
[compiler worker pool](../../../source-rust/subsystems/compiler/foundation/worker-budget/worker_budget.rs).
It defaults to available parallelism capped at 16 workers, reserves 8 MiB
of stack per worker and honors a positive `RAYON_NUM_THREADS` override.
An embedding outside a budget gets one worker through `within_budget`.
Confirm the actual budget before diagnosing a serial run.

Reuse this pool. Indexed jobs already claim work dynamically with an atomic
index. The shared queue handles helpers, so counting queue entries alone
cannot tell us how many bodies are ready. Measure remaining claims at the
pass. Keep additional storage proportional to active work by queuing small
descriptors and allocating scratch on admission. Avoid a new pool per
target, global interning locks and copies of the whole program per worker.

Canonical IDs follow source or machine order. A failure at slot 7 can stop
unstarted slots above 7 where the sequential pass would short-circuit, but
slot 2 must still be able to supply the first error. Where the pass collects
all diagnostics, preserve the whole ordered list. Assign logical proof
budgets independently of scheduling. Publish only the exact module and
evidence accepted by the checker.

## Source to Psi

### Discovery, Psi 00 lexing and Psi 01 parsing — keep the current boundaries

[Source loading](../../../source-rust/subsystems/compiler/build/inputs/source/source_loading.rs) can load a ready
import frontier together. [Parsing](../../../source-rust/subsystems/compiler/source-to-psi/driver/parse_source_batch/batch.rs)
already assigns separate syntax pages and reuses retained files. A narrow
initial frontier is natural when imports are still unknown. Keep the wavefront.
Do not build a streaming lexer or speculative import scheduler to fill the
first few idle slots. Reopen only if a cold, many-file build shows a material
wait. If one page dominates, try balancing fresh pages by known byte lengths
while retaining file order and reuse. Check both a single large file and many
small files.

### Psi 02 resolution — isolate body uses

The [demand loop](../../../source-rust/subsystems/compiler/source-to-psi/driver/resolve_and_type/resolve_and_type.rs) selects a
batch before [lower_selected_bodies](../../../source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/deferred_bodies.rs) completes it
through one mutable lowerer. Count ready bodies and time spent completing
them separately from name assignment and equation solving.

Pilot ordinary bodies whose bindings, scopes, selections and declarations are
settled. Give each job its syntax range and a local table of uses, generated
declarations and diagnostics. Use syntax node count for skewed batches.
Reconcile generated names and hoisted symbols in the existing body order
before finishing resolution. Keep structural equations and bodies needing
new bindings on the existing path. Check duplicate names, generated declarations
and two failing bodies completed in reverse order. Stop if most batches have
one ready body or reconciliation costs more than the walk saves.

### Psi 03 typing — share signatures and own the body tables

[Typing](../../../source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/lowerer/lowerer.rs) handles both new declarations and retained
machines whose bodies were deferred. Validation now records selected
symbols in source order, so sparse completion skips a second membership
scan. The cast pass reuses the sorted index. Measure the remaining cost
of copying retained storage before changing its representation.

For wide batches, freeze signatures and known type identities. Pilot local
expression and statement rows for already declared bodies, weighted by
resolved node count. Return obligations, inferred constraints and requests
for canonical types to the owner. Resolve shared identities once, then close
the cohort before any consumer sees it. Keep mutually dependent signatures
together. Compare deferred and eager typing, shared generics and conflicting
constraints. Reject a design that requires cloning the typed program per job.

### Psi 04 preparation — separate sharing, judgment and execution

- **Shared callers.** [RoundCallers](../../../source-rust/subsystems/compiler/source-to-psi/compile_time_invocations/calls/round_callers.rs)
  groups by target and publication mode, searches for equal plans and builds
  a probe per qualifying group. Count groups, distinct plans, comparisons,
  copied bytes, freeze time and policy judgment time separately. If searches
  dominate, sort compact plan indices by an inexpensive key, confirm full
  equality and restore first occurrence order and multiplicity. If freezing
  dominates, reduce copied scope first. Try independent groups only when
  several costly groups coexist and their probes fit in memory. Preserve
  individual replay on refusal.
- **Demand rounds.** [Value settlement](../../../source-rust/subsystems/compiler/source-to-psi/compile_time_invocations/demanded_values.rs)
  judges worker-sized batches, then evaluates and installs in demand order.
  If uneven jobs strand workers, reserve callers in order and try a bounded
  window of independent judgments within one round. Consume the ready prefix
  in order and replace each consumed slot. Count completed but unconsumed
  results against the cap. A slow first result can still block progress.
  Keep the batches if that dominates. Preserve ordered execution, refusal,
  receipts and accounting. Test equal plans and a refusal in the middle.
- **Specialization.** If [specialization](../../../source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/src/passes/specialization/specialization.rs) becomes expensive,
  collect exact template and argument requests, deduplicate and reserve
  canonical slots before constructing independent instances. Merge new
  requests in stable order for the next round. Keep refusals deferred
  until the owning body is demanded. Preserve the ordering of defaults,
  conformance, constant evaluation and layout dependencies.
  Compare duplicate-heavy generics with a long chain of nested applications.
  Skip a parallel queue when only one instance is ready at a time.

### Psi 05 lowering — distinguish discovery from transformation

[Reading bodies](../../../source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/elaboration/forms.rs) advances a growing symbol list.
Reading one body can add callees. Once discovery finishes,
[lowering the discovered bodies](../../../source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/elaboration/program.rs) already has
independent machine jobs when parallelism is enabled and at least 32 bodies
are present. Keep that threshold on the evidence above. Revisit these
choices separately if a different workload exposes a bottleneck.

1. Compare the fixed cutoff with a decision based on total statements and
   the largest body. Try large bodies first on uneven rosters. Compare a
   handful of substantial machines with many small wrappers and check
   31 versus 32 bodies. Keep the cutoff if a better estimate needs a new
   tree walk or fails to improve elapsed time.
2. [Witness preparation](../../../source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/compilation/compilation.rs)
   processes stubbed rows before concrete rows. Both groups can run
   internally in parallel. A homogeneous wave visits its slots once.
   A mixed wave visits them twice to preserve the group boundary without
   building index lists. Consider concurrent groups only if costly mixed
   waves strand workers and the live closures fit the memory budget.
3. If reading dominates, isolate a snapshot of ready signatures. Read bodies
   into local rows with ordered lists of discovered callees. The owner
   assigns machine IDs in existing discovery order, resolves scalar
   applications at the required boundaries and releases the next batch.
   Start with bodies that cannot change another pending body's inputs.
   For example, if A discovers C then D, and B discovers D then E, a
   frontier ordered A, B appends C, D, E even when B finishes first.
   Keep the sequential walk for a chain. Check shared callees, recursive
   groups, entry identity and source spans.

### Psi 06 checking — check for idle workers near the end

Keep the weighted machine batch and the current summary dependencies.
[Discharge](../../../source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/src/discharge/discharge.rs) selects nested work thresholds
from the starting batch width. With multiple machines,
[join checking](../../../source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/src/control_flow/joins/checking.rs) raises its threshold
from 4 to 32 items and [inference](../../../source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/src/control_flow/joins/inference.rs)
from 2 to 16 incoming edges. This avoids dispatching many tiny nested jobs,
but it can also leave a final large machine with little help.

Measure how long one machine runs after the rest finish. Review the
[earlier contention analysis](https://github.com/CathedralOS/Omega/pull/11106)
before relaxing thresholds. If independent joins remain, try the single-machine
thresholds only when a single active job remains and all machines have been
claimed. Prefer one batch-local count at existing join boundaries. Keep
arrivals that can weaken the same target together and preserve inference
order, the constant search budget guard and evidence. Compare
`scale_joins_16x` with many small machines. Leave a single dependent proof chain alone.

If summary propagation dominates instead, reuse the existing call components.
Process ready components in the direction required by each pass, keeping
fixed-point iteration inside cycles. A caller cannot consume a guessed
callee guarantee. [Reference ends](../../../source-rust/subsystems/compiler/psi/semantics/src/references/reference_ends.rs)
illustrates scheduling ready components on the same workers.

### Psi 07 publication and portable artifacts — keep the final decision ordered

[Selection publication](../../../source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/src/source/selection_publication/questions.rs)
walks machines to retain physical joins. If this dominates publication,
collect per-machine correspondence rows against the checked module and
concatenate them in machine, head and block order. Keep provider closure,
evidence ownership and final acceptance with the issuing owner. Compare
published identities and missing-correspondence diagnostics.

Measure [wire encoding](../../../source-rust/subsystems/compiler/psi/artifact/wire/src/codecs/module_wire/module_wire.rs)
separately on a saved Psi request. The normal in-memory native route skips
that file. It already encodes up to 128 machines per chunk in parallel and
appends buffers in order. Try disjoint output ranges only when sizes are
cheap to obtain and copying dominates. Require
byte equality and successful reopen. Skip work here when publication is small.

## Native compilation and orchestration

| Boundary | Existing structure and first experiment | What limits the change |
| --- | --- | --- |
| Admission and callable discovery | [Private body planning](../../../source-rust/subsystems/compiler/psi-to-code/driver/image/plan_callables.rs) starts from the root and expands a pending list one callback at a time. If several are ready, try planning that slice against shared admitted inputs and returning local callee lists. | Enqueue discoveries in original occurrence order, deduplicate shared callees and keep provider authority and resource accounting exact. Test fan-out and a deep chain. Leave narrow frontiers serial. |
| Selection and optimization | [Instruction selection](../../../source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/src/instruction_selection/selection/construction.rs) maps functions independently, but its worker initializer rebuilds [geometry catalogs](../../../source-rust/subsystems/compiler/psi-to-code/representations/target-operations/legalized-operations/src/native_geometry.rs) from the whole roster. Measure setup separately. Share the distinct catalog inputs and keep mutable layout scratch local if repeated walks are costly. | Preserve target legality, calling contracts, optimizer budgets and instruction order. Try operation-count ordering only for a measured function tail. |
| Allocation and frames | [Spill recovery](../../../source-rust/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/src/allocation/assignment/runtime_spill/recovery/batch_loop.rs) and [frame layout](../../../source-rust/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/src/frame_planning/frame_layout/frame_layout.rs) have independent work. If retries dominate, keep scratch local to a function and prioritize costly ready functions using prior failures or live-range counts. | Preserve the retry order within each function and wait for all required handler measurements before binding stack guards. Check spill-heavy and spill-free programs and peak scratch. |
| Encoding and objects | [Object emission](../../../source-rust/subsystems/compiler/psi-to-code/driver/image/object_emission.rs) encodes and publishes the root before mapping private bodies. When both are large and layout inputs are settled, try overlapping them with separate output slots. | Keep root error precedence, private body order, callback bindings, relocations and validator originals. Stop if inner function jobs already fill the pool or live encoding buffers grow too much. |
| Images and registered tests | [Cohort image emission](../../../source-rust/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/native-artifact/src/native_artifact/native_artifact.rs) clones a base object per entry in worker-sized chunks. Measure copying separately from time waiting at chunk ends. Share immutable sections first, then try refilling freed slots for skewed cohorts. | Retain distinct entry patches, test identities and validation. Bound pending image bytes including finished images awaiting publication. Compare a single entry and a large test cohort. |
| Build and dependencies | [Build rechecks](../../../source-rust/subsystems/compiler/build/planning/source/build_recheck.rs) already overlap downstream work. If dependency waits dominate, distinguish I/O, authored waits and independent ready Products. Try sharing prepared immutable inputs for siblings before dispatching more work. | Preserve authored effects, source custody, Product-specific rechecks and failure precedence. A dependency chain offers no sibling parallelism. |
| Multiple targets | [Target preparation](../../../source-rust/subsystems/compiler/build/planning/product/checked.rs) has a parallel step within a partition. The [CLI](../../../source-rust/application/src/project_build/project_build.rs) then calls `compile_target` in sequence. Try two independent deployments sharing checked Psi, with target-local observations and buffered results. | Separate computation from output commits first. Drain diagnostics and commits in requested order, including failed rechecks and shared Psi output rules. Compare one and several targets. Keep one at a time when a target saturates memory or workers. |

### When to overlap stages

Keep stage boundaries by default. If a trace shows a costly wait for
unrelated bodies, test a single adjacent pair where all shared inputs are
settled. Pass only the declared output to the next transform. Run it inline
when possible and cap live intermediates. Keep the join if it is cheap,
guards a shared fact or prevents a surge in memory. Cross-stage streaming
and a general dependency scheduler are outside the initial experiments.

## Experiments and acceptance

A boundary is in good shape when independent expensive work can run together
or measurements explain why the simpler path wins. It is fine for one worker
to perform short setup, a true dependency chain or final publication. Spend
the next engineering hour where a user would notice a faster check or build.

1. Record commits, host, target, worker and memory limits, input sizes and
   exact commands. Build one release compiler per revision with
   `mbx build --release -p omega`.
   Start with `mbx reserve --cpus 4 -- ./target/release/xtask bench suite --runs 5` and the
   [benchmark protocol](../../../tools/bench/README.md). Compare `floor`,
   `generics_heavy`, `codegen_heavy` and the file and join scaling cases.
   Where available, replay the historical workloads above. Include a real
   compiler check such as
   `omega --check --timings source/subsystems/compiler/psi-to-code/build.omg`
   and a native build such as `omega build source/application/build.omg`.
2. Use `RAYON_NUM_THREADS` on the compiler process to compare 1, 2, 4, 8 and
   16 workers up to host capacity. Interleave baseline and candidate with the
   same inputs, target, flags, cache state and output policy. Keep cold and
   warm observations separate. Use uninstrumented runs for latency and
   separate `--timings-tsv` runs for attribution. Never sum overlapping
   timers or label the gap between passes as idle time.
3. Instrument only a suspect boundary. Record ready count, largest job,
   time from last claim to last completion, ordered merge time and peak
   retained bytes. Distinguish idle workers waiting for dependencies from
   workers unable to claim ready work. If the latter persists across
   stages, measure queue lock and wakeup costs before changing the pool.
4. Before trying a scheduling change, set numeric targets from baseline
   noise for useful elapsed time saved, acceptable tiny-build regression,
   CPU overhead and peak memory. Run at least five trials per configuration.
   Report every run, median, spread, total CPU time, peak RSS and the point
   where adding workers stops helping. Retain a scheduling change only if the
   end-to-end gain clears the target and controls pass. For a sequential
   simplification, verify fewer visits or copied bytes and check for regressions.

### Closure criteria for an implementation

- Compare one-worker and many-worker results with varied completion orders.
  Verify the same accepted subjects, refusal order and spans, proof evidence,
  deterministic bytes, Psi and native results. Include negative cases with
  two failures, recursive calls, repeated generic applications and exhausted
  proof budgets. A faster run that silently skips work fails.
- Test cancellation, an oversized job and resource refusal. Let an oversized
  job run alone if permitted, otherwise use the existing refusal. Release
  scratch on every exit. A waiting parent must never hold the last capacity
  needed by its children. Count retained output separately from transient
  storage. Estimates guide admission and cannot guarantee a hard byte limit.
- Keep the [compiler storage](../../spec/build/compiler_storage.md),
  [validation subjects](../../spec/build/validation_subjects.md),
  [state contracts](../../spec/language/state_contracts.md),
  [generic identity](../../spec/language/generics.md) and
  [pipeline](../../../source-rust/subsystems/compiler/README.md) contracts intact.
