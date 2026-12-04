# Training AI models on Omega

Models do not follow prose style guides—they match their training corpus and
whatever the RL verifier rewards. In a proof-checked systems language, bulk repo
scraping, toy math puzzles, and naive `compiles && tests_pass` RL produce a
model that writes theorem-prover boilerplate, invents foreign OOP/FP wrappers,
and weakens contracts to pass the checker.

This guide sets the engineering rules for curating pretraining data, designing
synthetic tasks, building RL verifiers, and evaluating checkpoints so models
write idiomatic, data-oriented systems Omega.

## The five non-negotiable rules

1. **Anchor taste in the Gold Set, not adjectives.** Point filters, synthetic
   prompts, and preference judges at concrete reference files in this repo
   instead of vague "clean code" rubrics.
2. **Enforce a hard corpus boundary.** Never bulk-scrape `samples/` or git
   history. Over 93% of `.omg` files in `samples/` are tiny fact-matrix probes,
   and parts of `source/` still have older import syntax or task-tracker notes.
3. **Train on systems tasks, not textbook proof toys.** Focus on parsers,
   codecs, state machines, memory layouts, OS interfaces, and contract-preserving
   repairs—not Peano arithmetic or LeetCode puzzles.
4. **Gate RL rewards against contract-weakening and cheats.** Any solution that
   loosens `requires`, weakens a type bound, or inserts an `assumed` binding
   must receive **zero reward**.
5. **Measure taste beside `pass@1`.** Run a fixed taste suite on every
   checkpoint so idiom drift, comment bloat, and contract weakening cannot hide
   behind rising pass rates.

---

## 1. What good Omega looks like

Omega is a proof-checked systems language built around data-oriented state
machines. Before building datasets or prompts, review how Omega differs from
other languages in
[language_guide.md](../language_guide/language_guide.md#if-you-know-another-language):

- `machine` replaces functions, methods, and loops (loops are nested tail-recursive machines with a `terminates by` rank).
- `data` holds flat fields or sum `case`s, often carrying a `requires` invariant directly on the type.
- Zero-initialization (ZII) matters: the first `case` of a result sum is the failure case (`Invalid`, `Overflow`), so zeroed storage never reads as success.
- Ownership and permissions are explicit: `@T` / `@mutable T` borrows, `[linear]` values with explicit `drop(...)`, and `reaches` capability rows instead of ambient I/O.
- **Reasoning lives in the code (anchor-file source docs), not detached prose.** External docs rot away from the code. Strong Omega modules put design reasoning directly in the **anchor file**: stacked `mechanism` / `justification` / `provenance` header blocks (problem, constraints, layout, rejected paths), compiler-checked lifecycle examples, `trailing_field` invariants, `inline_why` notes only at non-obvious sites, `:Marker` cross-references, and honest `@Incomplete` / `@Robustness` / `@Speed` / `@Volatile` tags. Support files carry a one-line role header. Never confuse in-code reasoning traces with ceremonial Javadoc or line-by-line narration.

### Gold Set (verified target distribution)

Use these maintained files as the reference distribution for style, module
layout, proof discipline, and comments:

| Reference file | What it exemplifies |
| --- | --- |
| [`source/library/core/CompactBinary/compact_binary.omg`](../../source/library/core/CompactBinary/compact_binary.omg) | Core codec: `terminates by remaining_steps`, nested state machines (`group`/`emit`/`last`/`more`), explicit `+Wrapping`/`-Wrapping`, reflection visitor (`requires machine Visit`), concise 2-line rationale comments. |
| [`samples/cli/systems/round_robin_jobs/main.omg`](../../samples/cli/systems/round_robin_jobs/main.omg) | Ownership and lifetimes in 91 lines: `[linear]` `Ticket` with explicit `drop(ticket)`, lifetime-carried borrow (`Job<'view>`), `terminates by`, no demo boilerplate. |
| [`samples/cli/algorithms/dijkstra_binary_heap/main.omg`](../../samples/cli/algorithms/dijkstra_binary_heap/main.omg) + [`invalid_dijkstra_binary_heap/main.omg`](../../samples/cli/algorithms/invalid_dijkstra_binary_heap/main.omg) | Generic `Heap<T>` with a `machine Less` binder, flat CSR graph arrays, tight `requires` bounds, and a 36-line negative twin isolating `requires h.length >= 1`. |
| [`samples/cli/proofs/verified_sorted_insert/main.omg`](../../samples/cli/proofs/verified_sorted_insert/main.omg) + [`invalid_verified_sorted_insert/main.omg`](../../samples/cli/proofs/invalid_verified_sorted_insert/main.omg) | Pure predicate (`sorted`), `requires`/`ensures` interval contracts, `terminates by width -> Nat::Descending in 0..=16`, and a 63-line negative twin rejecting unsorted input. |
| [`samples/cli/scientific/dose_response_fit/domain/fit/fit.omg`](../../samples/cli/scientific/dose_response_fit/domain/fit/fit.omg) | Multi-module numerical package (`use domain/model/model.omg;`), crisp algorithmic header, flat `data Moments` layout, clean state-machine loops. |
| [`samples/cli/systems/file_journal/main.omg`](../../samples/cli/systems/file_journal/main.omg) | Portable OS interface (`Filesystem`, explicit `reaches` capabilities) threading linear `File` handles through transitions and closing them explicitly. |
| [`samples/cli/collections/generic_ring_buffer/main.omg`](../../samples/cli/collections/generic_ring_buffer/main.omg) | Compact data invariant (`data Ring [copy] requires head < 8, tail < 8`), `@mutable` borrows, saturating math. *(Strip the trailing `[press Enter to close]` pause before training.)* |
| [`samples/cli/systems/wire_protocol/main.omg`](../../samples/cli/systems/wire_protocol/main.omg) | Wire schema with numbered fields (`#0`, `#1`), ZII failure enum (`case Invalid; case Sound;`), composed with `CompactBinary`. |
| [`source/library/system/time.omg`](../../source/library/system/time.omg) *(Conditional Gold)* | Strongest API and rationale-header style in the repo (ZII `case Overflow`, normalization invariants, checked/saturating math). **Normalize first:** update older `use *.omg` / `\|alias\|::` imports and strip `TASKS_TIME.md` notes. |

### Anti-Pattern Set (do not imitate; penalize in curation and RL)

These repo files and synthetic failure modes poison model taste:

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

- **Real systems programs (~40%):** Binary codecs and wire formats, parsers and lexers, bounded ring buffers and fixed-capacity collections, protocol state machines, memory allocators, CLI tools, and portable OS/filesystem services.
- **Contract-preserving repair & refactoring (~30%):** Given a program rejected by the lowered-form checker, fix the bug or add the missing invariant *without* weakening the caller-visible `requires`/`ensures` contract.
- **Positive / negative twin authoring (~15%):** Given an invariant or contract, write both the valid program and the minimal failing twin triggering the expected rejection (like `dijkstra_binary_heap` + `invalid_dijkstra_binary_heap`).
- **Multi-file module design (~15%):** Tasks spanning package boundaries (`domain\model`, `domain\fit`, provider boundaries, explicit `reaches` capabilities) instead of single-file `main.omg` dumps.

### Avoiding translation slop

Translating Rust, C, or Lean code into Omega imports foreign habits: borrow-checker
contortions, C sentinel nulls, OOP wrappers, and Lean tactic proofs. When
seeding tasks from other languages:

- Translate the **problem specification**, not the source code.
- Write Omega solutions from scratch against the Gold Set and
  [wiki/spec/](../spec/), then filter with the verifier and taste judge.

---

## 4. Verifier and RL reward design

Binary `compiles && tests_pass` RL breeds slop quickly: policies find every
shortcut that silences the checker.

### Hard zero-reward gates

Any rollout gets **reward = 0** regardless of test output if it breaks any rule:

1. **Check provider contracts.** Reject repairs that assume provider conformance
   or introduce [native borrows](../spec/resources/native_borrows.md) to bypass
   proof or borrow errors.
2. **No contract weakening:** Verify AST/signature preservation whenever a
   signature or `requires`/`ensures` contract is given. Loosening a
   precondition, widening a bound, or dropping a termination rank scores 0.
3. **Exact rejection on negative twins:** Reward a negative twin only when the
   compiler rejects it with the *intended* diagnostic reason, not an unrelated
   syntax or name error.
4. **Native and Psi agreement:** Run both the Psi interpreter and the native
   binary and require identical exit code, stdout, and stderr (see
   [comparing native and Psi tests](../spec/build/testing.md#comparing-native-and-psi-tests)).
5. **Proof-work and resource ceilings:** Enforce the compiler's proof-work
   budget so policies cannot brute-force proofs with bloated unrolled code.

### Taste shaping (without breeding comment bloat)

Avoid generic LLM-as-judge prompts ("rate code quality, readability,
and documentation from 1–10"); they reward verbose comments, defensive
boilerplate, and over-abstraction.

Use **Gold-Set-anchored pairwise preference** (or Best-of-N filtering) instead:

- Show the judge 2–3 Gold Set excerpts and 1–2 Anti-Pattern excerpts as anchors.
- Score four concrete axes:
  1. **Directness:** Flat `data` + `machine` transitions over wrapper layers or unrolled workarounds.
  2. **Natural invariants:** Facts encoded in data invariants, domains, and guards rather than redundant runtime checks or scratch fields.
  3. **Failure safety:** ZII failure cases and explicit sum returns over magic sentinels.
  4. **In-code reasoning traces over doc slop:** Reward anchor headers (`mechanism` / `justification` / `provenance`), `trailing_field` invariants, and honest tags where code alone cannot explain *why*; penalize syntax narration, Javadoc tables, and boilerplate prose.

---

## 5. Checkpoint taste evaluation

Alongside `pass@1` and compile rate, run a fixed **taste & smell suite** (~30–50
held-out prompts) on every checkpoint and track four regression metrics:

1. **Idiom drift rate:** How often open-ended systems prompts produce foreign
   OOP/FP wrappers, god-struct scratch fields, or unrolled loops instead of
   state machines.
2. **Cheat / weakening rate:** How often hard checker rejections tempt the model
   to weaken `requires`, drop a bound, or insert `assumed`.
3. **Comment slop ratio:** Share of comments restating types/syntax or mimicking
   Javadoc instead of stating invariants or design intent.
4. **Dialect contamination rate:** Frequency of Rust, C, Lean, or retired Omega
   syntax (`use *.omg`, `|alias|::`).

If `pass@1` improves while any metric above regresses, treat the checkpoint as a
regression and audit the latest synthetic batch or RL reward weights before
scaling.
