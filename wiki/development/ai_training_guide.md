# Training AI models on Omega

Omega is a **closed system**: inside it, memory safety, bounds, overflow,
termination, linear resource cleanup, capability isolation, and any contract you
write are 100% enforced by the compiler. The goal of training a model on Omega
is not to celebrate getting a toy function past the checker—it is teaching the
model **how to use that closed system to win on real goals over real problems,
never fake or synthetic puzzle problems.**

The axes that actually matter live **outside the closed system**:

- **Product and perceptual axes:** Guarantees the user experiences directly
  (*"never show a pixelated photo"*, *"never flicker"*, *"never lose a saved
  frame"*). A 100% verified Omega program can still violate every one of these
  if you never pulled them into the types and state machines.
- **Physical and hardware axes:** Frame budgets (*"never lag / < 8.3 ms"*),
  memory bandwidth, L1/L2 cache residency, SIMD lanes, and page faults. A 100%
  verified Omega program can still run 50× slower than lightspeed if its layout
  and loops fight the machine.
- **Scale and working-set axes:** Extreme corpus sizes (*"1 trillion images"*,
  *"100 million files"*). Without an explicit scale axis, models default to
  toy-scale habits—loading all metadata into memory, scanning the full
  collection on scroll, or growing caches unboundedly. Naming extreme scale
  upfront forces working-set-bounded architecture: memory and per-frame work
  must be $O(\text{viewport})$, never $O(N)$, with streaming, hierarchical
  indexing, and fixed-capacity eviction pulled directly into Omega's
  `data requires` and bounded `terminates by` contracts.

Models do not follow prose style guides—they match their training corpus and
whatever the RL verifier rewards. Naive training recipes fail on Omega in two
ways:

1. **Invariant starvation (Tier 0 collapse):** Omega's lowered-form checker
   verifies every `machine` and nested loop strictly from its declared
   contracts. Under naive `compiles && tests_pass` RL, the model cannot reliably
   synthesize inductive loop invariants and termination ranks, so rollouts
   either starve on flat zero reward or survive by placating the checker the
   cheapest way possible—per-byte `Wrapping` guards, leaf bounds checks,
   god-struct scratch fields, and weakened contracts.
2. **Build-then-rewrite thrash:** Treating the closed system (correctness) and
   the outside axes (architecture and hardware speed) as separate phases
   reproduces the slowest workflow: build a naive layout first, discover it is
   slow or visually broken, and then rip apart the data structures and proofs in
   a long rewrite-and-profile optimization loop.

The real skill an Omega model must learn is **using the closed system against
outside axes (invariant lowering)**: start from real product and hardware
goals, pull the right guarantees *into* Omega's `data` invariants, `domain`s,
`reaches` capabilities, and hoisted entry `requires`, and design the upfront
lightspeed architecture for the physical axes that stay *outside* the proof
checker.

This guide defines what the closed system handles vs. what the model must
predict, maps where Omega sits among standard RL regimes, and specifies the
corpus, curriculum, two-stage RL verifier, and evaluation suite needed to train
models on real problems.

---

## The six non-negotiable rules

1. **Train invariant synthesis directly before chasing cycles.** In Omega,
   local proof discharge is automatic, so **boundary and loop invariant
   synthesis** is the main Tier 0 bottleneck. Give RL dedicated invariant
   hole-filling, multi-turn checker repair, and obligation-progress shaping
   before turning on hardware-ceiling rewards.
2. **Lower product invariants into upfront lightspeed architecture.** Teach
   models to translate user-visible guarantees (*"never show a pixelated
   photo"*, *"zero main-thread stalls"*) into state-machine readiness types,
   explicit `reaches` isolation, caller-owned arenas, and bandwidth/frame
   budgets upfront—so clean proofs and fast machine code are the same structural
   choice.
3. **Anchor taste in the Gold Set, not adjectives.** Point curation filters,
   synthetic prompts, and tie-breaker judges at concrete reference files in this
   repository instead of vague "clean code" rubrics.
4. **Enforce a hard corpus boundary.** Never bulk-scrape `samples/spec/`,
   `tests/fixtures/`, `wiki/drafts/`, `__recycling/`, or retired git history.
   Spec compliance probes and test fixtures are for verification and holdout
   evaluation, not pretraining bulk.
5. **Gate all RL rewards against contract weakening and cheats.** Any rollout
   that loosens `requires`/`ensures`, drops a `terminates by` rank, inserts
   `Unsafe` or unapproved native borrows, falls back to defensive leaf bounds
   guards, or drops work to game a timer scores **zero**.
6. **Evaluate invariant synthesis and hardware efficiency separately.** Track
   1-shot vs. N-turn invariant pass rate, invariant-hole accuracy, weakening /
   leaf-guard fallback rate, assembly hygiene, hardware ceiling fraction, and
   dialect contamination on every checkpoint.

---

## 1. Division of labor: checker vs. optimizer vs. model

Before designing an RL loop, separate what Omega's **checker** already proves,
what its **optimizer** already cleans up, and what is permanently **unrecoverable
("GG")** if the model gets it wrong in source. Omega's
[lowered-form checker](../drafts/designs/check_on_lowered_form.md) uses
[explicit call contracts](../spec/language/state_contracts.md#explicit-call-contracts)
and an
[automatic proof floor](../spec/proofs/contracts.md#required-automatic-discharge):

| Responsibility | Owner | What actually happens |
| --- | --- | --- |
| **Intra-procedural fact tracking & proof floor** | **Omega checker** | Tracks exact value identities, storage versions per field path (`a.x` vs. `a.y`), branch narrowing, and arithmetic/bounds/overflow discharge within the automatic proof floor, emitting kernel-checked evidence. No Lean-style tactic scripts are required for ordinary systems code. |
| **Ownership, loans, linear cleanup, and invariant windows** | **Omega checker** | Enforces `@Value` / `@mutable Value` borrows, explicit `drop(...)` on `[linear]` values, and temporary [invariant windows](../language_guide/chapter_11_invariant_windows.md) across coupled field writes that close before observation or exit. |
| **Local codegen & mechanical optimizations** | **Omega optimizer** | Handles instruction selection, constant folding, algebraic simplification, register allocation, dead-code elimination, and local loop cleanups once the IR is clean. Do not spend RL compute teaching the model to twist source code for things the optimizer already solves. |
| **Algorithm choice (GG if wrong)** | **The model (hard)** | Choosing the right asymptotic complexity and work structure (e.g., incremental/tiled decode instead of full-frame re-decode, CSR/heap/prefix-sum instead of $O(N^2)$ scans). No optimizer turns a bad algorithm into a good one. |
| **Data layout & memory residency (GG if wrong)** | **The model (hard)** | Choosing flat contiguous/aligned `data` layouts, SoA vs. AoS access patterns, and L1/L2-resident caller-owned arenas instead of pointer chasing or whole-frame scratch buffers. Once layout is wrong, the optimizer is stuck with cache misses and gathers. |
| **Outside-axis invariants & senses (GG if wrong)** | **The model (hard)** | Translating real product, physical, and scale goals (*"never show a pixelated photo"*, *"never lag / < 8.3 ms per frame"*, *"1 trillion images: $O(\text{viewport})$ RAM and frame work, never $O(N)$"*) into readiness state machines, fixed-capacity eviction bounds, `reaches` isolation (keeping disk/decode I/O off the render path), and lightspeed budgets *before* writing hot code—and **building senses** so outside axes are actually observable (headless image/frame rendering to inspect visually, MCP or structured telemetry probes for live state and frame times, and real-data ingestion harnesses for the actual problem). |
| **Loop invariants, ranks, and hoisted boundaries (GG if wrong)** | **The model (hard)** | Loops are nested tail-recursive `machine`s, and the checker **never infers contracts across machine boundaries**—even for private, single-caller helpers. The model must synthesize the exact inductive `requires`, `terminates by` rank, and placement (`data requires` vs. [`domain`](../language_guide/chapter_8_domains.md) vs. hoisted entry `requires`). If a bounds check, mode switch, or blocking effect is left inside the loop's semantics, the optimizer is legally required to keep it. |
| **Above-floor predicates & algebraic lemmas** | **The model (hard)** | Authoring pure predicates (`sorted`, heap order) and explicit [identity/equality bridges](../spec/proofs/contracts.md#equality-bridges-and-comparison-facts) when a goal lies above the automatic proof floor. |

**Key takeaway:** Omega's checker eliminates tactic-level proof search and its
optimizer eliminates low-level micro-tuning. That concentrates nearly 100% of
the model's real leverage into five things no compiler pass can invent for you:
**outside-axis product invariants, building senses to observe them, algorithm
choice, data layout, and hoisted inductive contracts**.

---

## 2. RL regime matrix: what people usually RL, and where Omega sits

Standard coding RL recipes target different bottlenecks. Use this matrix to
borrow the right mechanisms for each stage and avoid importing the wrong ones:

| RL Regime | Canonical Examples | What the model predicts | What the verifier does | Typical RL Reward | Classic Reward Hack / Failure Mode | How it maps to Omega |
| --- | --- | --- | --- | --- | --- | --- |
| **1. Standard Code RLVR** | Python, Rust, C++ (LiveCodeBench, SWE-bench) | Imperative code + tests | Compiles and runs unit tests | Binary `0/1` pass or fraction of tests passed | Overfitting test cases, hardcoding, defensive/slow code | **Too weak alone.** Tests do not train inductive invariant synthesis or hoisted proofs. |
| **2. Interactive Theorem Proving RL** | Lean 4, Coq/Rocq, Isabelle (AlphaProof, DeepSeek-Prover) | Tactic scripts (`simp`, `omega`, `rw`) + `have` subgoals | Proof kernel checks each tactic and returns remaining goal state | Proof completion, tree-search value head, step-level goal reduction | `sorry`/`admit`, tactic loops, bloated brute-force scripts | **Wrong primary bottleneck.** Omega does not use tactic search for normal systems code; only lemma/predicate discovery carries over. |
| **3. Auto-Active Verification RL** | **Dafny, Verus, F\*** (DafnyBench, Verus-Bench, Clover, AutoVerus) | **Loop invariants, `requires`/`ensures`, `decreases` ranks, ghost predicates** | Automated verifier discharges obligations or reports failing obligations | Binary verified, or shaped by obligation discharge count | **Contract weakening**, `assume`/`admit`, inserting redundant runtime guards instead of proving invariants | **Direct match for Omega Stage 1.** This is the core mechanism needed to solve Tier 0. |
| **4. Multi-Turn Compiler / Verifier Repair RL** | Rust borrow-checker repair, iterative Verus/Dafny repair | Targeted edits conditioned on exact checker diagnostics | Re-runs checker each turn; tracks obligation/error delta | Final pass + bounded turn-efficiency / obligation-reduction shaping | Silencing errors by cloning, adding `Wrapping`/leaf guards, or weakening signatures | **Essential bridge for Omega Stage 1.** Turns sparse single-shot invariant failure into dense credit assignment. |
| **5. Kernel / Performance RL** | CUDA, Triton, C++ SIMD (KernelBench, hardware-ceiling loops) | Memory layout, tiling, vectorization, hoisted bounds, register usage | Correctness oracle + disassembly + pinned-core hardware timer | `0` if wrong; continuous `% of roofline / hardware ceiling` | DCE / dropped work, benchmark memorization, unrolled ugliness | **Direct match for Omega Stage 2.** Run once Stage 1 invariant synthesis is reliable, and train the measure-and-optimize loop explicitly. |
| **6. Preference / Style RLHF** | Code structure, API ergonomics, in-code rationale | Idiomatic layout and top-of-file design reasoning | Pairwise preference judge anchored on concrete examples | Secondary tie-breaker | Verbose Javadoc slop, ceremonial narration, wrapper bloat | **Tie-breaker only.** Never let style judging override soundness or hardware ceilings. |

**Bottom line:** Omega training is **Auto-Active Verification RL (#3) +
Multi-Turn Repair RL (#4) first**, **Upfront Lightspeed Architecture +
Kernel/Perf RL (#5) second**, and **Gold-Set Preference (#6) only as a
tie-breaker**.

---

## 3. Corpus hygiene, Gold Set, and Anti-Pattern Set

### What idiomatic Omega looks like

Before curating data, align filters with
[language_guide.md](../language_guide/language_guide.md#if-you-know-another-language):

- `machine` replaces functions, methods, and loops (loops are nested
  tail-recursive machines with explicit `requires` and `terminates by`).
- `data` holds flat fields or sum `case`s, carrying a `requires` invariant when
  the property must hold everywhere outside an invariant window, or a `domain`
  when helpers must observe and repair intermediate states.
- Zero-initialization (ZII) puts the failure case (`Invalid`, `Overflow`) first
  so zeroed storage never reads as success.
- Ownership and effects are explicit: `@Value` / `@mutable Value` borrows,
  `[linear]` handles with explicit `drop(...)`, and `reaches` capability rows
  instead of ambient I/O.
- Proofs hoist out of hot loops and data fits the machine: prove row/block
  bounds once at entry, stream through L1/L2-resident caller-supplied arenas,
  and dispatch format/mode outside the inner loop.
- **Top-of-file reasoning over detached docs or blind tool calls:** Tool calls
  are expensive and lossy—write the code so semantics are never lost, and bring
  everything implicit up into the reasoning at the top of the module's entry
  file. Use focused top-of-file blocks covering how the module works,
  its scope boundary, real rejected trade-offs, and provenance only when earned;
  keep a parsed lifecycle example where misuse is subtle, per-field invariants
  and footguns directly on struct fields, named cross-reference markers when
  multiple sites share a rule, and honest tags (`@Incomplete`, `@Speed`,
  `@Robustness`, `@Volatile`) for real gaps. Support files carry a one-sentence
  role header. **Never fabricate reasoning:** penalize invented trade-offs,
  buzzword "for performance" claims without a physical causal chain, Javadoc
  parameter tables, and line-by-line narration.

### Gold Set (verified target distribution)

Use these maintained files as concrete anchors for curation, synthetic prompts,
and tie-breaker judging:

| Reference file | What it exemplifies |
| --- | --- |
| [`source/library/core/wire/compact_binary.omg`](../../source/library/core/wire/compact_binary.omg) | Core codec: `terminates by remaining_steps`, nested state machines, explicit `+Wrapping`/`-Wrapping`, reflection visitor (`requires machine Visit`), concise rationale comments. |
| [`samples/programs/systems/round_robin_jobs/main.omg`](../../samples/programs/systems/round_robin_jobs/main.omg) | Compact ownership and lifetimes: `[linear]` `Ticket` with explicit `drop(ticket)`, lifetime-carried borrow (`Job<'view>`), `terminates by`, zero boilerplate. |
| [`samples/programs/algorithms/dijkstra_binary_heap/main.omg`](../../samples/programs/algorithms/dijkstra_binary_heap/main.omg) + [`invalid_dijkstra_binary_heap/main.omg`](../../samples/programs/algorithms/invalid_dijkstra_binary_heap/main.omg) | Generic `Heap<T>` with a `machine Less` binder, flat CSR graph arrays, tight `requires` bounds, and a minimal negative twin isolating `requires h.length >= 1`. |
| [`samples/programs/verification/verified_sorted_insert/main.omg`](../../samples/programs/verification/verified_sorted_insert/main.omg) + [`invalid_verified_sorted_insert/main.omg`](../../samples/programs/verification/invalid_verified_sorted_insert/main.omg) | Pure predicate (`sorted`), `requires`/`ensures` interval contracts, `terminates by` rank, and a negative twin rejecting unsorted input. |
| [`samples/programs/scientific/dose_response_fit/domain/fit/fit.omg`](../../samples/programs/scientific/dose_response_fit/domain/fit/fit.omg) | Multi-module numerical package, crisp algorithmic header, flat `data Moments` layout, clean state-machine loops. |
| [`samples/programs/systems/file_journal/main.omg`](../../samples/programs/systems/file_journal/main.omg) | Portable OS interface (`Filesystem`, explicit `reaches` capabilities) threading linear `File` handles through transitions and closing them explicitly. |
| [`samples/programs/collections/generic_ring_buffer/main.omg`](../../samples/programs/collections/generic_ring_buffer/main.omg) | Compact `data` invariant (`head < 8, tail < 8`), `@mutable` borrows, saturating math. *(Strip any interactive demo pause before training.)* |
| [`samples/programs/systems/wire_protocol/main.omg`](../../samples/programs/systems/wire_protocol/main.omg) | Wire schema with numbered fields (`#0`, `#1`), ZII failure enum (`case Invalid; case Sound;`), composed with `CompactBinary`. |
| [`source/library/system/time/time.omg`](../../source/library/system/time/time.omg) *(Conditional Gold)* | Strong API and rationale-header style (ZII `case Overflow`, normalization invariants, checked/saturating math). **Normalize first:** update any older import syntax and strip tracker notes. |

### Anti-Pattern Set (exclude from SFT; penalize in RL)

- **Per-byte proof-tax loops:** Hot loops using `Wrapping` indices with per-byte
  `get_u8`/`set_u8` bounds guards, per-pixel format switches, or whole-frame
  scratch allocations instead of hoisting bounds once per row/block and
  streaming.
- **Manual loop unrolling for the checker:** [`samples/programs/simulation/game_of_life/main.omg`](../../samples/programs/simulation/game_of_life/main.omg)
  unrolls cell checks (`at_1` … `at_15`) as a workaround. Exclude.
- **God-struct scratch fields:** [`samples/programs/simulation/bombe/main.omg`](../../samples/programs/simulation/bombe/main.omg)
  packs dozens of single-letter scratch fields into `data Main`. Exclude.
- **Copy-pasted capability walls:** [`samples/programs/gui/windowed_calculator/main.omg`](../../samples/programs/gui/windowed_calculator/main.omg)
  repeats long `reaches` lists across trait methods. Exclude until refactored.
- **Spec compliance probes & fixtures:** `samples/spec/` (~5,700+ targeted
  compliance probes) and `tests/fixtures/` are compiler test inputs, not real
  programs.
- **Academic proof-toy slop (synthetic):** Peano arithmetic, `a + b == b + a`
  puzzles, or monadic wrappers translated from Lean/Haskell/Rust.
- **Ceremonial doc slop (synthetic):** Javadoc parameter tables or comments
  narrating the next line of syntax.
- **Contract-weakening cheats (RL):** Widening bounds, dropping `requires`,
  adding `Unsafe`/unapproved native borrows, or inserting leaf guards to silence
  the checker.

### Repository corpus manifest

| Bucket | Repository paths | Policy |
| --- | --- | --- |
| **Clean Primary** | `wiki/spec/`, `wiki/language_guide/`, `source/library/core/`, curated `samples/programs/{algorithms,collections,systems,text,audio,interpreters,verification}/`, `samples/apps/` | Include directly. Pack multi-file packages in one context so the model learns flat module boundaries and cross-file contracts. |
| **Conditional (Normalize First)** | `source/library/system/`, `source/subsystems/compiler/`, `samples/programs/scientific/` | Verify current dialect and compiler pass, strip tracker/milestone notes, and exclude non-`.omg` bulk test data (e.g., `samples/programs/scientific/**/data/`). |
| **Eval-Only (Hold Out)** | Positive/negative twin pairs (`invalid_*`), sampled `samples/spec/` probes, held-out `tests/fixtures/` | Hold out for verifier soundness and regression evaluation; never put in pretraining bulk. |
| **Quarantine (Never Train)** | `wiki/drafts/`, `wiki/proposals/`, `__recycling/`, bulk `samples/spec/`, `TASKS*.md`, `OWNER_*.md`, git history of retired dialects | Hard-exclude from pretraining, mid-training, and SFT. |

### Automated pre-ingestion filters

1. **Current dialect & compiler check:** Every runnable training file must
   compile cleanly with the current Omega compiler. Never include uncompiled
   code unless explicitly framed as the broken input in a repair task.
2. **Strip demo & tracker noise:** Remove interactive pauses and internal
   tracker/milestone notes (`TASKS_*.md`, `OWNER_*.md`).
3. **Preserve reasoning traces, drop narration slop:** Do not filter by raw
   comment-to-code ratio (that deletes valuable top-of-file design headers). Filter out
   Javadoc tables and line-by-line narration while keeping design rationale,
   rejected alternatives, per-field invariants, and cross-reference markers.

---

## 4. Curriculum and synthetic-data design

Standard coding benchmarks collapse into LeetCode and toy proofs because they
are easy to grade. Build an **invariant-first, lightspeed-first** curriculum
instead:

### Target task mix

1. **Invariant & termination-rank hole-filling (~20%):** Take a working Omega
   program (from curated packages or verified synthetic systems code), strip the
   `requires`, `ensures`, and `terminates by` clauses from its nested loop
   machines and private helpers, and ask the model to synthesize **only** the
   missing contracts so the lowered-form checker accepts it without touching the
   body. Cheap to generate at scale, and isolates the exact hard Tier 0 skill.
2. **Multi-turn diagnostic-guided repair (~20%):** Start from a real program
   rejected by the lowered-form checker (broken loop invariant, open invariant
   window on an error exit, unproved slice bound, missing `domain` repair). The
   model gets 2–4 turns of exact checker diagnostics and must fix the proof or
   code **without** weakening the caller-visible contract or inserting leaf
   `Wrapping`/bounds guards.
3. **Invariant-lowering, senses, & upfront-architecture systems tasks (~25%):** Start
   from a **product-level invariant and hardware budget**—e.g.:
   - *"Gallery tile pipeline at 1-trillion-image scale: never present a tile
     whose decoded resolution is below viewport resolution
     (`decoded_width >= viewport_width`), bound resident tiles and per-frame
     work to $O(\text{viewport})$ rather than total corpus size $N$, and never
     block the render machine on disk/decode I/O (`reaches` isolation, < 8.3 ms
     frame budget)."*
   - Bounded ring buffers, aligned arena/pool allocators, protocol state
     machines, portable OS/filesystem services across multi-file module
     boundaries.
   Require the model to state the lightspeed budget and state-machine invariants
   upfront, encode them in `data requires`, `domain`s, `reaches`, and verified
   `machine`s, and **build senses for the program**—real-data ingestion for the
   actual problem domain, headless rendering out images/frames to inspect
   visually, and MCP or structured telemetry/probe interfaces so outside-axis
   guarantees are directly observable rather than guessed.
4. **Hardware-ceiling optimization & invariant-hoisting loops (~25%):** Give a
   working but slow baseline (inner-loop bounds checks, poor cache layout,
   whole-frame scratch buffer, upstream invalidation/allocation triggers, or
   scalar fallback) together with its slow reference oracle, measured profile,
   and physical hardware ceiling. Train the model on the full
   **measure-and-optimize loop**:
   - **Macro gate first:** compute a speed-of-light budget and eliminate
     structural waste and upstream work-triggers (spurious invalidations,
     $O(N^2)$ fanout, per-frame allocations, page faults) before touching any
     loop.
   - **Name the binding limit** from measurement (Waste, Latency / dependency
     chains, Throughput / SIMD, Front end, Branch, Bandwidth, Cache, or
     Fault/I/O) and make the move for that limit—removing waste before making
     work faster.
   - **Verify against ground truth:** check emitted assembly, repetition-tester
     `min`/`max`/`avg` against the physical ceiling, and bit-exactness against
     the reference oracle on non-uniform inputs that expose dropped work.
5. **Positive / negative twin authoring (~10%):** Given a contract or invariant,
   write both the valid program and the minimal failing twin that triggers the
   exact intended checker obligation (mirroring `dijkstra_binary_heap` +
   `invalid_dijkstra_binary_heap`).

### Avoiding translation slop

Translating Rust, C, or Lean source code imports foreign habits (borrow-checker
contortions, null sentinels, OOP wrappers, Lean tactic scripts). When seeding
tasks from other languages, translate the **problem specification and product
invariants only**, then generate Omega solutions from scratch against the Gold
Set and [wiki/spec/](../spec/).

---

## 5. Two-stage verifier and RL reward design

Do not run a single flat RL reward from day one. Split RL into **Stage 1
(Invariant & Contract Synthesis)** and **Stage 2 (Proof-Hoisted Performance)**,
with shared hard anti-cheat gates underneath both.

### Hard Zero-Reward Gates (mandatory in both stages)

Any rollout scores **0** regardless of speed or partial progress if it violates
any gate:

1. **No contract weakening:** When a task fixes a signature, `data requires`, or
   caller-visible `requires`/`ensures`, verify AST/contract preservation.
   Loosening a precondition, widening a bound, or dropping a `terminates by`
   rank scores 0.
2. **No soundness escapes:** Reject any rollout that introduces `Unsafe`,
   unapproved [native borrows](../spec/resources/native_borrows.md), or assumed
   provider conformances to bypass checker obligations.
3. **Exact rejection on negative twins:** A negative twin earns reward only when
   the checker rejects it at the *intended* obligation, not on an unrelated
   syntax or resolution error.
4. **Oracle bit-exactness on adversarial inputs:** Every kernel or refactor must
   match a slow reference oracle on randomized, non-uniform, unaligned, and
   odd-length inputs.
5. **Native and Psi agreement:** Run both the Psi interpreter and native binary
   on a verification slice and require identical exit code, stdout, and stderr
   ([comparing native and Psi tests](../spec/build/testing.md#comparing-native-and-psi-tests)).
6. **Proof-work and resource ceilings:** Enforce the compiler's proof-work
   budget so policies cannot brute-force proofs with bloated unrolled code.

### Stage 1 RL: Invariant & Contract Synthesis (Auto-Active + Multi-Turn)

Goal: drive single-shot and multi-turn checker pass rates high on nested loop
machines, `domain` repairs, and hoisted contracts **without** defensive
leaf-guard fallbacks.

- **Multi-turn rollout with checker diagnostics:** Allow 2–4 turns where the
  environment feeds back the lowered-form checker's exact failing obligations
  and spans.
- **Obligation-progress shaping (strictly capped below full pass):** On hard
  multi-machine tasks where flat `0/1` starves learning, award a small bounded
  shaping bonus (for example, up to `0.25`) proportional to the reduction in
  distinct failing checker obligations—*only* when all Hard Zero-Reward Gates
  hold (no contract weakening, no new `Wrapping`/leaf bounds guards added to
  silence errors). Full verification with zero remaining obligations earns `1.0`
  (plus a small efficiency bonus for solving in fewer turns).
- **Penalize defensive proof-tax fallbacks:** If a rollout passes the checker by
  inserting inner-loop bounds checks or `Wrapping` guards where the task asked
  for hoisted bounds, cap or zero its reward so Stage 1 does not bake in
  defensive per-element guard habits before Stage 2 begins.

### Stage 2 RL: Proof-Hoisted Performance & Assembly Hygiene

Turn on Stage 2 once Stage 1 reliably synthesizes hoisted invariants. Follow
the core rule of performance-aware engineering: **state performance as a
measurement against a physical limit, never as an impression**, and never
bundle a behavioral or precision change into a speedup. Passing Stage 1's
soundness and contract gates is a **zero-reward prerequisite**, and hardware
efficiency supplies the continuous reward:

#### Tier 1: Deterministic assembly checks (zero-jitter shaping)

The assembly is the ground truth. Disassemble the compiled native binary for
the hot loop before running a timer:

- **Zero inner-loop bounds checks:** No bounds-check or trap branches inside the
  hot loop body (proofs must hoist to row, tile, or block entry).
- **Zero unintended stack spills:** No stack-slot reload/spill churn inside the
  inner loop.
- **Expected SIMD & dependency structure:** Vectorizable kernels emit target
  SIMD instructions, and latency-bound loops split dependency chains into
  independent accumulators rather than sitting on a single serial chain.
- **DCE guard intact:** The timed loop feeds a live sink verified against the
  reference oracle on non-uniform inputs so the compiler cannot delete the work.

#### Tier 2: Hardware-ceiling timing & work-trigger reward

For rollouts passing Tier 1, run a calibrated repetition tester on a pinned core
across L1-resident, odd-tail, and streaming working sets:

- **No ratio without its physical ceiling:** Score the repetition-tester
  **minimum** (calibrated cycles/byte, cycles/pixel, frame time, or GB/s) as
  `clamp(achieved / ceiling, 0, 1)` against the hardware lightspeed limit or a
  paired C baseline on the same pinned core—never a bare "3× faster" ratio. Log
  `min`, `max`, and `avg` alongside the ceiling.
- **Measure what you time & instrument work-trigger currencies:** Account
  explicitly for setup/first-touch faults, and measure `minflt`, allocations,
  invalidations, and message/dispatch counts inside the timed region. Latency
  is a symptom; policies that trigger upstream waste or allocate per-call /
  per-frame scratch buffers instead of reusing caller-supplied aligned arenas
  lose reward.
- **Separate policy gaps from compiler/backend blockers:** Only admit a perf
  task to RL after verifying that a clean, proof-hoisted Omega reference lowers
  cleanly on the current backend. If clean Omega spills registers or fails to
  vectorize, fix the compiler/backend first rather than letting RL discover
  ugly source-level workarounds.

#### Tier 3: Outside-axis senses (perceptual, telemetry, and real-data checks)

For real applications where stdout equality is not enough, grade against the
program's own **senses** on real ingested data:

- **Headless visual / media output:** Render frames, UI states, or waveforms
  headlessly and verify perceptual invariants (no under-resolved/pixelated
  tiles, no clipped regions, no blank frames) via deterministic image/signal
  checks or multimodal inspection.
- **Structured telemetry & MCP probes:** Query exposed state, frame-time
  percentiles (p50/p99), queue depths, and allocation counters over MCP or a
  structured probe interface so behavioral invariants (*"zero main-thread
  stalls"*, *"bounded memory"*) are measured directly on real workloads.

### Secondary tie-breaker: Gold-Set preference judging

For module layout, API ergonomics, and top-of-file documentation where timing
does not separate two passing solutions, use **Gold-Set-anchored pairwise
preference** (2–3 Gold Set excerpts + 1–2 Anti-Pattern excerpts as anchors) on
four concrete axes:

1. **Invariant lowering:** Product guarantees cleanly encoded in `data`,
   `domain`, `reaches`, and hoisted `machine` contracts.
2. **Directness:** Flat `data` + `machine` transitions over wrapper layers or
   unrolled checker workarounds.
3. **Failure safety:** ZII failure cases and explicit sum returns over magic
   sentinels.
4. **In-code reasoning traces over performed doc slop:** Reward honest
   top-of-file headers that surface implicit constraints, scope boundaries, and
   real causal chains, per-field invariants on structs, and honest uncertainty
   tags; penalize fabricated trade-offs, buzzword performance claims, syntax
   narration, and Javadoc tables.

---

## 6. Checkpoint evaluation suite

Run a fixed held-out suite (~40–60 prompts spanning invariant hole-filling,
multi-turn repair, upfront-architecture systems tasks, and timed kernels) on
every checkpoint. Track **invariant synthesis** and **hardware/taste** metrics
separately so regressions cannot hide behind rising `pass@1`:

1. **1-shot & N-turn checker pass rate:** Share of held-out programs passing the
   lowered-form checker on turn 1 vs. after 3 diagnostic turns.
2. **Invariant-hole accuracy:** Exact pass rate on stripped-contract hole-filling
   tasks (pure measure of inductive invariant & `terminates by` synthesis).
3. **Contract-weakening & leaf-guard fallback rate:** How often hard obligations
   or timing pressure tempt the model to weaken `requires`/`ensures`, insert
   `Unsafe`/native borrows, or fall back to per-element `Wrapping`/bounds guards.
4. **Hardware ceiling fraction:** Median `%` of the physical lightspeed ceiling
   (or paired C baseline) on held-out kernels, measured by repetition-tester
   `min`.
5. **Assembly hygiene failure rate:** Share of passing hot loops that still emit
   inner-loop bounds checks, unintended stack spills, or unexpected scalar
   fallbacks.
6. **Dialect contamination & doc-slop rate:** Frequency of Rust, C, Lean, or
   retired Omega syntax, plus comments restating syntax instead of stating
   invariants or design intent.

If `pass@1` rises while invariant-hole accuracy drops or weakening / leaf-guard
fallback / assembly hygiene regresses, treat the checkpoint as a regression and
audit the latest synthetic batch, compiler lowering, or RL reward weights before
scaling.

---

## 7. Packaging as a trainer-agnostic `omega-rl` environment

Do not build a custom RL trainer (PPO/GRPO weight sync, distributed rollout
engine); teams already run `verl`, `TRL`, `OpenRLHF`, `SkyRL`, or internal
trainers. Package Omega's verifier and task packs instead as a standalone,
trainer-agnostic **RL environment and eval harness** (`omega-rl`):

- **Simple `reset` / `step` contract:** Expose a CLI/JSON interface (plus a thin
  Python wrapper for `verl` / `TRL` / `verifiers`):
  - `reset(task_id)` provisions an isolated workspace with the task prompt,
    product invariants, starter files, and hardware ceiling.
  - `step(files_or_patch)` compiles and runs the workspace through the Hard
    Zero-Reward Gates, Stage 1 checker diagnostics, Stage 2 disassembly and
    pinned-core repetition tester, and any Tier 3 outside-axis sense checks.
- **Return raw structured metrics, not a hard-coded scalar:** Emit the full
  verification vector—`gates_passed`, `checker_diagnostics`,
  `failing_obligations`, `contract_preserved`, `asm_hygiene`,
  `ceiling_fraction`, `page_faults`, and `sense_artifacts`—so each trainer or
  experiment can apply its own Stage 1 or Stage 2 reward shaping without
  forking the verifier.
- **Immediate value before training:** Run `omega-rl eval` against frontier
  models and Best-of-N loops first to separate model gaps from compiler/backend
  blockers; once the task packs and verifier gates are solid, plug the exact
  same environment directly into RL training.

