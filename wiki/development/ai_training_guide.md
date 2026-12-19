# Training AI models on Omega

Models do not follow prose style guides—they match their training corpus and
whatever the RL verifier rewards. In a proof-checked systems language, bulk repo
scraping, toy math puzzles, and naive `compiles && tests_pass` RL produce a
model that placates the checker the cheapest way possible: per-byte `Wrapping`
guards, leaf bounds checks, whole-frame scratch buffers, theorem-prover
boilerplate, and weakened contracts.

Do not spend RL compute optimizing for completeness alone. Optimize directly for
**performance-aware Omega**—code that hoists proofs to entry boundaries, lays
out data for caches and SIMD lanes, and approaches hardware limits in native
assembly. In Omega, clean proofs and fast machine code are usually the same
structural choice.

This guide sets the engineering rules for curating pretraining data, designing
synthetic tasks, building performance-aware RL verifiers, and evaluating
checkpoints so models write idiomatic, hardware-efficient systems Omega.

## The six non-negotiable rules

1. **Anchor taste in the Gold Set, not adjectives.** Point filters, synthetic
   prompts, and preference judges at concrete reference files in this repo
   instead of vague "clean code" rubrics.
2. **Enforce a hard corpus boundary.** Never bulk-scrape `samples/` or git
   history. Over 93% of `.omg` files in `samples/` are tiny fact-matrix probes,
   and parts of `source/` still have older import syntax or task-tracker notes.
3. **Train on systems tasks, not textbook proof toys.** Focus on parsers,
   codecs, DSP/pixel kernels, state machines, memory layouts, OS interfaces, and
   contract-preserving repairs—not Peano arithmetic or LeetCode puzzles.
4. **Treat completeness as a zero-reward gate, not the reward.** Compilation,
   contract preservation, oracle bit-exactness, and native/Psi agreement are
   mandatory prerequisites (score 0 if any fails). Reward passing rollouts by
   emitted-assembly hygiene and repetition-tester throughput against a physical
   hardware ceiling, not binary pass/fail.
5. **Gate RL rewards against contract-weakening and cheats.** Any solution that
   loosens `requires`, weakens a type bound, inserts an `assumed` binding, or
   drops work to game a timer must receive **zero reward**.
6. **Measure assembly hygiene, hardware ceiling, and taste beside `pass@1`.**
   Run a fixed evaluation suite on every checkpoint so per-byte proof tax,
   register spills, idiom drift, comment bloat, and contract weakening cannot
   hide behind rising pass rates.

---

## 1. What good Omega looks like

Omega is a proof-checked systems language built around data-oriented state
machines. Before building datasets or prompts, review how Omega differs from
other languages in
[language_guide.md](../language_guide/language_guide.md#if-you-know-another-language):

- `machine` replaces functions, methods, and loops (loops are nested tail-recursive machines with a `terminates by` rank).
- `data` holds flat fields or sum `case`s, often carrying a `requires` invariant directly on the type.
- Zero-initialization (ZII) matters: the first `case` of a result sum is the failure case (`Invalid`, `Overflow`), so zeroed storage never reads as success.
- Ownership and permissions are explicit: `@Value` / `@mutable Value` borrows, `[linear]` values with explicit `drop(...)`, and `reaches` capability rows instead of ambient I/O.
- **Proofs hoist out of hot loops; data fits the machine.** Establish slice, row, or block bounds once at entry (`requires source.length >= count && destination.length >= count`), process fixed-width chunks or SIMD lanes inside the loop with a single proven tail outside, dispatch format/mode once per strip or image rather than per element, and stream through L1/L2-resident caller-supplied arenas (`MemoryPlan`) instead of whole-frame scratch buffers.
- **Reasoning lives in the code (anchor-file source docs), not detached prose.** External docs rot away from the code. Strong Omega modules put design reasoning directly in the **anchor file**: stacked `mechanism` / `justification` / `provenance` header blocks (problem, constraints, layout, rejected paths), compiler-checked lifecycle examples, `trailing_field` invariants, `inline_why` notes only at non-obvious sites, `:Marker` cross-references, and honest `@Incomplete` / `@Robustness` / `@Speed` / `@Volatile` tags. Support files carry a one-line role header. Never confuse in-code reasoning traces with ceremonial Javadoc or line-by-line narration.

### Gold Set (verified target distribution)

Use these maintained files as the reference distribution for style, module
layout, proof discipline, and comments:

| Reference file | What it exemplifies |
| --- | --- |
| [`source/library/core/wire/compact_binary.omg`](../../source/library/core/wire/compact_binary.omg) | Core codec: `terminates by remaining_steps`, nested state machines (`group`/`emit`/`last`/`more`), explicit `+Wrapping`/`-Wrapping`, reflection visitor (`requires machine Visit`), concise 2-line rationale comments. |
| [`samples/cli/systems/round_robin_jobs/main.omg`](../../samples/cli/systems/round_robin_jobs/main.omg) | Ownership and lifetimes in 91 lines: `[linear]` `Ticket` with explicit `drop(ticket)`, lifetime-carried borrow (`Job<'view>`), `terminates by`, no demo boilerplate. |
| [`samples/cli/algorithms/dijkstra_binary_heap/main.omg`](../../samples/cli/algorithms/dijkstra_binary_heap/main.omg) + [`invalid_dijkstra_binary_heap/main.omg`](../../samples/cli/algorithms/invalid_dijkstra_binary_heap/main.omg) | Generic `Heap<T>` with a `machine Less` binder, flat CSR graph arrays, tight `requires` bounds, and a 36-line negative twin isolating `requires h.length >= 1`. |
| [`samples/cli/proofs/verified_sorted_insert/main.omg`](../../samples/cli/proofs/verified_sorted_insert/main.omg) + [`invalid_verified_sorted_insert/main.omg`](../../samples/cli/proofs/invalid_verified_sorted_insert/main.omg) | Pure predicate (`sorted`), `requires`/`ensures` interval contracts, `terminates by width -> Nat::Descending in 0..=16`, and a 63-line negative twin rejecting unsorted input. |
| [`samples/cli/scientific/dose_response_fit/domain/fit/fit.omg`](../../samples/cli/scientific/dose_response_fit/domain/fit/fit.omg) | Multi-module numerical package (`use domain/model/model.omg;`), crisp algorithmic header, flat `data Moments` layout, clean state-machine loops. |
| [`samples/cli/systems/file_journal/main.omg`](../../samples/cli/systems/file_journal/main.omg) | Portable OS interface (`Filesystem`, explicit `reaches` capabilities) threading linear `File` handles through transitions and closing them explicitly. |
| [`samples/cli/collections/generic_ring_buffer/main.omg`](../../samples/cli/collections/generic_ring_buffer/main.omg) | Compact data invariant (`data Ring [copy] requires head < 8, tail < 8`), `@mutable` borrows, saturating math. *(Strip the trailing `[press Enter to close]` pause before training.)* |
| [`samples/cli/systems/wire_protocol/main.omg`](../../samples/cli/systems/wire_protocol/main.omg) | Wire schema with numbered fields (`#0`, `#1`), ZII failure enum (`case Invalid; case Sound;`), composed with `CompactBinary`. |
| [`source/library/system/time/time.omg`](../../source/library/system/time/time.omg) *(Conditional Gold)* | Strongest API and rationale-header style in the repo (ZII `case Overflow`, normalization invariants, checked/saturating math). **Normalize first:** update older `use *.omg` / `\|alias\|::` imports and strip `TASKS_TIME.md` notes. |

For performance-aware kernels and streaming pipelines outside this repo, use the
`omega-prism` Mark II architecture (`dsp/`, `frame/`, `pipelines/`, and `bench/`)
as the reference Gold Set and harness template: dual `scalar_ref` + SIMD kernels,
proof-hoisted row/block signatures, 64-byte-aligned views with guard padding,
caller-owned `MemoryPlan` arenas, assembly checks, and repetition-tester gates
against paired C/FFmpeg/`dav1d` ceilings.

### Anti-Pattern Set (do not imitate; penalize in curation and RL)

These repo files and synthetic failure modes poison model taste:

- **Per-byte proof-tax loops (Mark I pattern):** Hot loops that use `Wrapping` indices with per-byte `get_u8`/`set_u8` bounds guards, per-pixel format switches, or whole-frame scratch buffers that blow L1/L2 cache instead of hoisting bounds once per row/block and streaming.
- **Manual loop unrolling for the checker:** [`samples/cli/simulation/game_of_life/main.omg`](../../samples/cli/simulation/game_of_life/main.omg) unrolls a 16-cell check into `at_1` … `at_15`. Exclude compiler workarounds.
- **God-struct scratch fields:** [`samples/cli/simulation/bombe/main.omg`](../../samples/cli/simulation/bombe/main.omg) stuffs 55+ single-letter scratch fields (`l`, `m`, `r`, `e`, `i`, `x`, `j`, `d`, `k`, `t`, `c`, `b`, `v`) into `data Main` to bypass a lowering limit. Exclude.
- **Copy-pasted capability walls:** [`samples/gui/windowed_calculator/main.omg`](../../samples/gui/windowed_calculator/main.omg) repeats 20-line `reaches` lists on every trait method and mixes platform providers in one trait. Exclude until refactored.
- **Micro-probe fragments:** `samples/cli/facts/` (15,603 files) and `samples/cli/probes/` (1,391 files) are compiler test probes, not real programs.
- **Academic proof-toy slop (synthetic):** Peano numbers, "prove `a + b == b + a`", or monadic wrappers ported from Haskell/Lean/Rust.
- **Ceremonial doc slop (synthetic):** Javadoc tables restating signatures (`// @param x The x value`) or comments narrating the next line.
- **Contract-weakening cheats (RL):** Widening bounds, dropping `requires`, or adding `assumed` bindings to silence the checker.

---

## 2. Corpus hygiene and repository manifest

Bulk-scraping this repo mixes three noise sources into training: ~17,000 tiny
probes (~93% of `samples/`), retired drafts/archives, and internal tracker
files (`TASKS_*.md`, `OWNER_*.md`).

Separate clean signal from quarantined files using this manifest:

| Bucket | Repository paths | Policy |
| --- | --- | --- |
| **Clean Primary** | `wiki/spec/`, `wiki/language_guide/`, `source/library/core/CompactBinary/`, curated `samples/cli/{algorithms,collections,systems,text,audio,interpreters}/` | Include directly. Pack multi-file packages in one context so the model learns flat module layout. |
| **Conditional (Normalize First)** | `source/library/system/`, `source/subsystems/`, `samples/cli/scientific/` | Run the filters below: update `use` syntax, strip `TASKS_*.md` / milestone notes, and drop workaround files. |
| **Eval-Only (Hold Out)** | Positive/negative twin pairs (`invalid_*` samples), sampled `samples/cli/facts/` | Hold out for verifier and soundness testing; never put in pretraining bulk. |
| **Quarantine (Never Train)** | `wiki/drafts/`, `wiki/proposals/`, `samples/cli/facts/`, `samples/cli/probes/`, `TASKS*.md`, `OWNER_*.md`, git history of retired dialects | Hard-exclude from pretraining, mid-training, and SFT. |

### Automated pre-ingestion filters

Before admitting any `.omg` file into training:

1. **Current dialect check:** Reject retired file-path imports (`use foo.omg as ...` or `|alias|::`) unless normalized and re-verified with the current compiler.
2. **Compiler verification:** Every runnable training file must compile cleanly with the current Omega compiler. Never include uncompiled snippets unless explicitly labeled as broken input in a repair task.
3. **Strip demo & tracker noise:** Remove interactive demo pauses (`[press Enter to close]`) and internal process notes (`TASKS_*.md`, `D1-D7`, `rung 3`, `fire D`).
4. **Comment hygiene filter (reasoning traces vs. narration slop):** Do **not** filter by raw comment-to-code ratio—that deletes valuable anchor-file headers (`mechanism` / `justification` / `provenance` blocks). Filter out *ceremonial narration* (Javadoc parameter tables, line-by-line narration) while keeping anchor rationale, rejected alternatives, `trailing_field` invariants, `:Marker` links, and `@Incomplete` / `@Robustness` / `@Speed` / `@Volatile` tags.

---

## 3. Task and synthetic-data design

Standard coding-benchmark recipes collapse synthetic datasets into 90% LeetCode
and math proofs because they are easy to auto-grade. Enforce a systems-first
curriculum instead.

### Target task mix

- **Performance-aware kernels & streaming pipelines (~35%):** Checksums (CRC-32, Adler-32), bitreaders/entropy coders, transforms/filters, pixel-format row kernels, parsers, and binary codecs paired with a slow reference oracle, non-uniform inputs, assembly checks, and a hardware ceiling.
- **Real systems programs (~25%):** Bounded ring buffers and fixed-capacity collections, protocol state machines, aligned arena/pool allocators, CLI tools, and portable OS/filesystem services.
- **Contract-preserving repair & refactoring (~20%):** Given a program rejected by the lowered-form checker (or a slow Mark I loop with per-byte bounds guards), fix the bug or hoist the bounds *without* weakening the caller-visible `requires`/`ensures` contract.
- **Positive / negative twin authoring (~10%):** Given an invariant or contract, write both the valid program and the minimal failing twin triggering the expected rejection (like `dijkstra_binary_heap` + `invalid_dijkstra_binary_heap`).
- **Multi-file module design (~10%):** Tasks spanning package boundaries (`domain\model`, `domain\fit`, `dsp`/`frame`/`pipelines`, provider boundaries, explicit `reaches` capabilities) instead of single-file `main.omg` dumps.

### Avoiding translation slop

Translating Rust, C, or Lean code into Omega imports foreign habits: borrow-checker
contortions, C sentinel nulls, OOP wrappers, and Lean tactic proofs. When
seeding tasks from other languages:

- Translate the **problem specification**, not the source code.
- Write Omega solutions from scratch against the Gold Set and
  [wiki/spec/](../spec/), then filter with the verifier and taste judge.

---

## 4. Verifier and RL reward design

Binary `compiles && tests_pass` RL breeds slow, defensive slop quickly: policies
find the cheapest way to satisfy the checker (per-byte bounds guards, extra
copies, scalar loops) and stop there. Instead, structure RL as a **three-tier
performance-aware verifier** where completeness is a 0/1 gate and hardware
efficiency supplies the continuous reward.

### Tier 0: Hard zero-reward gates (completeness & soundness)

Any rollout gets **reward = 0** regardless of speed if it breaks any rule:

1. **Check provider contracts.** Reject repairs that assume provider conformance
   or introduce [native borrows](../spec/resources/native_borrows.md) or `Unsafe`
   to bypass proof or borrow errors.
2. **No contract weakening:** Verify AST/signature preservation whenever a
   signature or `requires`/`ensures` contract is given. Loosening a
   precondition, widening a bound, or dropping a termination rank scores 0.
3. **Exact rejection on negative twins:** Reward a negative twin only when the
   compiler rejects it with the *intended* diagnostic reason, not an unrelated
   syntax or name error.
4. **Oracle bit-exactness on adversarial inputs:** Every optimized kernel is
   checked against a slow, correct reference implementation on non-uniform
   inputs (plus unaligned and odd-length tails) that expose dropped work or
   wrong rounding. Approximations must pass a full-domain error-bound sweep, not
   spot checks.
5. **Native and Psi agreement:** Run both the Psi interpreter and the native
   binary on a verification slice and require identical exit code, stdout, and
   stderr (see
   [comparing native and Psi tests](../spec/build/testing.md#comparing-native-and-psi-tests)).
6. **Proof-work and resource ceilings:** Enforce the compiler's proof-work
   budget so policies cannot brute-force proofs with bloated unrolled code.

### Tier 1: Deterministic assembly checks (zero-jitter shaping)

Before running a timer, disassemble the compiled native binary for the hot loop.
Assembly checks are fast, deterministic, and immune to host CPU noise, making
them an ideal gate or intermediate shaping signal:

- **Zero inner-loop bounds checks:** No bounds-check or trap branches inside the
  hot loop body (proofs must hoist to row, tile, or block entry).
- **Zero unintended stack spills:** No stack-slot reload/spill churn inside the
  inner loop.
- **Expected SIMD & dependency structure:** Vectorizable kernels emit target
  SIMD instructions (and independent accumulators when latency-bound) rather
  than falling back to scalar code.
- **DCE guard intact:** The timed loop feeds a live checksum/sink checked
  against the oracle so the compiler cannot delete the work.

### Tier 2: Hardware-ceiling timing & fault reward

For rollouts that pass Tiers 0 and 1, run a calibrated repetition tester on a
pinned core across working-set sizes (L1-resident, odd-tail, and streaming):

- **Normalize to a physical ceiling, not a bare speedup ratio:** Score the
  repetition-tester **minimum** (calibrated cycles/byte, cycles/pixel, or GB/s)
  as a fraction of the hardware ceiling or a paired C/FFmpeg/zlib/`dav1d`
  baseline on the same pinned core (`clamp(achieved / ceiling, 0, 1)`). Report
  `min`, `max`, and `avg` alongside the ceiling in training logs.
- **Penalize page faults and inner-loop allocations:** Measure `minflt` and
  allocations inside the timed region. Policies that allocate whole-frame
  scratch buffers per call instead of reusing caller-supplied aligned arenas
  lose reward.

### Guarding against RL reward hacking and backend overfitting

- **Prevent benchmark memorization and DCE:** Hold out randomized non-uniform
  test inputs and odd lengths at evaluation time, and require the live output
  sink to match the reference oracle on every timed run.
- **Separate policy gaps from compiler/backend blockers:** Only admit an RL
  benchmark task after verifying that a clean, proof-hoisted Omega reference
  lowers cleanly on the current Omega backend. If clean Omega spills registers
  or fails to vectorize, fix the compiler/backend first rather than letting RL
  discover ugly source-level workarounds (such as manual unrolling or god
  structs) to chase cycles.

### Taste shaping (for non-hot-loop structure and docs)

Hardware metrics carry the primary RL signal for hot code. For module layout,
API design, and in-code documentation where timing does not distinguish two
solutions, avoid generic LLM-as-judge prompts ("rate code quality from 1–10");
they reward verbose comments and over-abstraction.

Use **Gold-Set-anchored pairwise preference** (or Best-of-N filtering) as a
secondary tie-breaker instead:

- Show the judge 2–3 Gold Set excerpts and 1–2 Anti-Pattern excerpts as anchors.
- Score four concrete axes:
  1. **Directness:** Flat `data` + `machine` transitions over wrapper layers or unrolled workarounds.
  2. **Natural invariants:** Facts hoisted into data invariants, entry `requires`, and guards rather than redundant per-element checks or scratch fields.
  3. **Failure safety:** ZII failure cases and explicit sum returns over magic sentinels.
  4. **In-code reasoning traces over doc slop:** Reward anchor headers (`mechanism` / `justification` / `provenance`), `trailing_field` invariants, and honest tags where code alone cannot explain *why*; penalize syntax narration, Javadoc tables, and boilerplate prose.

---

## 5. Checkpoint evaluation (performance + taste)

Alongside `pass@1` and compile rate, run a fixed **performance & taste suite**
(~30–50 held-out prompts, including timed kernels) on every checkpoint and track
six regression metrics:

1. **Hardware ceiling fraction:** Median % of physical ceiling (or paired
   C/FFmpeg baseline) on held-out kernels, measured by repetition-tester `min`.
2. **Assembly hygiene failure rate:** Share of passing hot loops that still emit
   inner-loop bounds checks, unintended stack spills, or unexpected scalar
   fallbacks.
3. **Idiom drift rate:** How often open-ended systems prompts produce Mark I
   per-byte proof-tax loops, foreign OOP/FP wrappers, god-struct scratch fields,
   or unrolled loops instead of proof-hoisted state machines.
4. **Cheat / weakening rate:** How often hard checker rejections or timing
   pressure tempt the model to weaken `requires`, drop a bound, insert
   `assumed`, or skip work.
5. **Comment slop ratio:** Share of comments restating types/syntax or mimicking
   Javadoc instead of stating invariants or design intent.
6. **Dialect contamination rate:** Frequency of Rust, C, Lean, or retired Omega
   syntax (`use *.omg`, `|alias|::`).

If `pass@1` improves while any metric above regresses, treat the checkpoint as a
regression and audit the latest synthetic batch, compiler lowering, or RL reward
weights before scaling.
