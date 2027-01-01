# Compiler Pipeline Architecture

This document is the single-architecture reference for both the Rust compiler
([source-rust/](../../source-rust/README.md)) and the Omega-written product
compiler ([source/](../../source/README.md)). It unifies the silicon-floor
data layouts established in session `6eff0129` (`90/90` PRs) with the `100.0%`
repository coverage audit (`P1-1..P1-9`), the `AGENTS.md` single-path mandate
(`#30427`), and Path B's Stage 06 symbolic-prover cutover in session
`96cdec71`.

Both compilers enforce one numbered `NN_x-to-y` / `NN_x-to-x` stage pipeline,
one execution path per stage, additive zero-copy side-tables over frozen `Ast`,
two-lifetime streaming across lowering and checking (`SymbolicCatalog` +
per-wave `WaveCheckTables`), one unified symbolic prover in Stage 06, one
portable `PSITERM\0` Format 332 firewall, one flat interpreter loop, and one
L2-tiled native backend across all six hosted targets and WebAssembly.

> [!IMPORTANT]
> **Governing Rule:** Strictly ONE canonical implementation and ONE execution
> path per stage across both `source/` and `source-rust/`. New frontend stages
> attach disjoint, additive, `u32`-indexed side-tables to frozen `Ast` rather
> than cloning trees; replaced representations and passes are deleted outright
> in the same PR.

---

## 1. Single-Architecture Law and Banned Dual-Path Patterns

Per [AGENTS.md](../../AGENTS.md#hard-rules) (`#30427`), **backwards-compatibility
shims, retrofits, parallel decoders, and dual execution paths are strictly
banned** across both compilers. When a representation, wire format, or pass is
replaced, the superseded implementation is deleted in the same PR and all
callers and tests move directly to the replacement.

### Eliminated and Forbidden Dual-Path Classes

| Forbidden Dual-Path Class | Single-Architecture Replacement |
| --- | --- |
| Duplicate Stage 06 solvers (`flat.rs` beside `DominatorTrail`, legacy `106K+`L Omega pattern-matcher beside symbolic prover) | ONE shared SoA core + ONE unified symbolic prover (`discharge/` + `proofs/` + `control_flow/` + `storage/places/`) |
| Whole-machine checker restarts (`needs_non_deferred_join_retry`, `PassOneLoansClean`) | ONE dominator-DFS loop escalating true misses once to the unified general prover and verifying per wave |
| Dual join loops (`DeferredJoinBatch::Seeded` / `use_certificates in [true, false]` / triple `lookup_direct_with_rows`) | ONE fixed-point join wave loop with direct certificate-row resolution |
| Speculative polarity grafting (`graft_polarity_transport` / `DirectGraftContext`) and 4-way Pass-2 ledger reuse | ONE `discharge_goal` core + ONE `Recheck::None` skip + exact `ProofLedger` seal lookup |
| Private concrete-value/interval evaluator in `reports/branch_warnings.rs` | Route branch-warning witnesses through `counterexample::guided::eval` + `DominatorTrail` |
| Whole-program `2x–3x` spill-trial compilation loop (`Native spill candidate` / `ordinary` / `Comparison(Mutex)`) | Single-pass per-function spill comparison inside `02_allocate` (`frontier::choose`) before emitting `MachineRows` |
| Three-tier VM/AST fallback interpreter (`run_compiled_straight_line_loop` + `StraightLineExit::OpFallback` + `CompiledOp::Generic`) | ONE flat compiled bytecode loop dispatching cold custody/atomic/view/wide-int handlers directly |
| Process-global mutable caches (`OnceLock<Mutex<...>>`, `RwLock` ledgers, TLS feature switches, `RETAINED_*_CACHE`) | Explicit session-owned tables passed linearly through callers; thread-local worker arenas merged once after parallel phases |
| Re-encoding whole `.psi` artifacts (`self.to_bytes()`) just to re-parse Section 6, or triple `OnceLock` lazy `compact_to_wire()` cycles | Decode `ledger_bytes` directly; explicit `SemanticBody::{Loaded, WireArchive}` |
| Two-hop lowering ASTs or cloned `syntax` -> `resolved` -> `typed` trees | Frozen `Ast` + disjoint additive `u32` side-tables with a borrowed Chi handoff inside Stage 05 |
| Dead non-pipeline micro-packages (`selected-body`, abandoned unwired Stage 01–05 / interpreter / backend / Stage 06 duplicates) | Live `NN_x-to-y` / `NN_x-to-x` stage packages enforced by `xtask check-boundary`; zero unwired islands |
| Retired Mark-3 monolith shortcuts (fusing Stages 01–05 into `lower.omg` or backend Stages 01–03 into `emit.omg`, inferring unwritten helper bounds, re-parsing source spans downstream, hard `MAX_*` ceilings, call-site-only generic checking) | Strict linear stage contracts ([AGENTS.md](../../AGENTS.md#conventions-and-workflow)), universal generic checking, growable `DynamicBuffer<T>` / caller-slice storage |

---

## 2. Full-Repository Single-Architecture Map (100.0% Audited Scope)

Every pillar across `source/`, `source-rust/`, `bootstrap/`, `wiki/`, and
`tools/` has been audited (`P1-1..P1-9`, `100.0%` coverage) into one clean
ownership map:

| Repository Pillar | Canonical Paths | Ownership & Single-Path Role |
| --- | --- | --- |
| **Specification** | `wiki/spec/` ([index](../README.md)) | Sole normative contract for language semantics, proofs, Psi, build, packages, and CLI. |
| **Bundled Standard Library** | [source/library/](../../source/library/README.md) | The `system` package provides target-specific and portable OS APIs, including audio and windows. See the [bundled package catalog](../../source/library/packages.tsv). |
| **Shared & Compiler Foundations** | `source/foundation/`, `source-rust/foundation/`, [source/subsystems/compiler/foundation/](../../source/subsystems/compiler/foundation/README.md), [source-rust/subsystems/compiler/foundation/](../../source-rust/subsystems/compiler/foundation/README.md), `source/subsystems/compiler/facade/` | Flat arenas (`omega_arena`), bignum, bounded-process, diagnostics, filesystem custody, record-storage, source-text, wire/crypto, `language-core`, `semantic-records`, `worker-budget`, and shared compiler facades (including active Alpha `facade/alpha` + `facade/lowered_to_admitted_input`). |
| **CLI, Build & Package Manager** | [source/application/build.omg](../../source/application/build.omg), [project_build.omg](../../source/application/project_build/project_build.omg), `source/subsystems/compiler/build/`, [source/subsystems/package-manager/](../../source/subsystems/package-manager/README.md), [source-rust/application/](../../source-rust/README.md), [source-rust/subsystems/package-manager/](../../source-rust/subsystems/package-manager/README.md) | Single `omega <subsystem> <action>` binary, authored Build execution & product planning, hardened Git acquisition (`SHA-1DC`/`SHA-256` + `BLAKE3` Merkle), review/policy drivers, and `omega.lock`. |
| **Frontend Pipeline (`00..07`)** | [source/subsystems/compiler/source-to-psi/](../../source/subsystems/compiler/source-to-psi/README.md), [source-rust/subsystems/compiler/source-to-psi/](../../source-rust/subsystems/compiler/source-to-psi/README.md) | Target-neutral source semantics from UTF-8 bytes through the lowered-form checker to canonical published Psi. |
| **The `PSITERM\0` Firewall** | [source/subsystems/compiler/psi/artifact/wire/](../../source/subsystems/compiler/psi/artifact/wire/README.md), [source/subsystems/compiler/psi/semantics/](../../source/subsystems/compiler/psi/semantics/README.md), `source/subsystems/compiler/psi/verify/`, [encoding.md](../../source-rust/subsystems/compiler/psi/artifact/wire/encoding.md) | Portable Format 332 wire codec, Section 6 `PSIALN\0\0` rev 4 / `PSIOEVD\0` v3 proof ledgers, fail-closed untrusted-`.psi` admission, and semantic proof kernels. |
| **Psi Interpreter** | [source/subsystems/interpreter/](../../source/subsystems/interpreter/README.md), [source-rust/subsystems/interpreter/](../../source-rust/subsystems/interpreter/README.md) | Direct execution of admitted Psi (`omega run`, authored Build evaluation, pure-Psi CTI, `--compare-tests` oracle). |
| **Native & Wasm Backend (`00..04`)** | [source/subsystems/compiler/psi-to-code/](../../source/subsystems/compiler/psi-to-code/README.md), [source-rust/subsystems/compiler/psi-to-code/](../../source-rust/subsystems/compiler/psi-to-code/README.md) | Consumes published Psi; owns target ABI/calling plans, instruction selection, target optimization, register allocation/framing, and ELF/Mach-O/PE/Wasm emission + verification. |
| **Bootstrap Chain** | [bootstrap/](../../bootstrap/README.md), [MINIMIZATION.md](../../bootstrap/MINIMIZATION.md), [SUBSET.md](../../bootstrap/omega/SUBSET.md), [bootstrap logs](bootstrap/README.md) | Multi-rung trust chain (`Alpha -> Beta -> Gamma -> Delta -> Epsilon -> Stage 0 omega -> Stage 1 -> Stage 2 -> Stage 3`). Stage 0 (`bootstrap/omega`) is check-light and feature-frozen; Stage 1+ enforces full proof semantics. |
| **Repository Tooling & Gates** | [tools/xtask/build.omg](../../tools/xtask/build.omg), `tools/bench/`, `tools/ratchets/` | Pure-Omega `xtask` CLI (`10` subpackages, `22` subcommands: `check-rules`, `check-boundary`, `fmt`, `sample-gate`, `bench`, `qualify`, `vm`, `alpha-subset`, etc.), standardized benchmark runner, and mechanical ratchets. |

### Dead Duplicates Deleted vs. Real 1:1 Spec Ports Wired Live

Audit `P1-1..P1-9` strictly separated abandoned duplicate code from genuine
spec implementations awaiting integration:

- **Confirmed dead duplicates deleted (`~1.67M` lines total across Wave 0 + Path B Wave 3A/3B):**
  - Wave 0 (`~1.33M`L deleted in `source/` + `source-rust/`): abandoned duplicate frontend engines (`01_parse`, `02_resolve`, `04_prepare`, dead `05_lower` subpackages `~110K`L), abandoned `170K`L interpreter micro-package duplicate, abandoned `898K`L unwired backend duplicate + `15K`L dead `psi/codec` tables, `~8.8K`L internal Stage 06 duplicates & dead entrypoints, plus Rust frontend (`00`/`04`/`05`), `psi/semantics`, `interpreter`, Stage 06 (`R1-S06-A`), and `psi-to-code` (`R1-BE` `selected-body` + spill loop) collapses.
  - Wave 3A (`-272.3K`L): legacy `94`-file Stage 06 pattern-matcher (`invocations/`, `engine/` excl. relocated `assembly/`, `bounds/`, `proofs/bounds/`, `results/`, `borrows/`, `dataflow/`).
  - Wave 3B (`~-48K`L): superseded Stage 05 rigid proof-table lowers (`read/proofs/**`), legacy `LoweredProgram` rigid side-tables, and `P1-9` dead micro-duplicates (`compiler/foundation/hash-table/`, `dense/epoch_table.omg`, post-Wave-3A `graphs/proof_dag_waves*.omg`).
- **Real 1:1 spec ports kept and wired live (NEVER misclassified as dead):**
  - `psi/semantics/` -> `psi/verify/` (fail-closed untrusted-`.psi` admission and semantic validation).
  - `package-manager/{source-acquisition/git/**, review/**, policy/**, lockfile/**}` (hardened Git acquisition `PM-1`, `pm_review_driver` `PM-2A/2B`, `omega.lock` v4 `PM-3`).
  - `compiler/build/` `.psi` fast-load + `BA1-09` Build policy enforcement (`WIRE-3A`).
  - Section 6 imported interfaces, `Layout.plan`, and pure-Psi compile-time invocations (`CTI-1..3`).

---

## 3. Canonical Stage-by-Stage Contracts and Silicon-Floor Data Layouts

Both `source-to-psi/pipeline/` and `psi-to-code/pipeline/` enforce a uniform
two-level directory layout (`pipeline/<NN_phase>/<NN_x-to-y>/` or
`pipeline/<NN_phase>/<NN_x-to-x>/`), verified mechanically by
[linear_pipeline.omg](../../tools/xtask/boundary/linear_pipeline.omg) and
[source_pipeline.omg](../../tools/xtask/boundary/source_pipeline.omg):

- **`NN_x-to-y` (required stage):** Consumes `x` linearly (zero-copy ownership
  move for additive frontend tables) and produces `y`.
- **`NN_x-to-x` (optional optimization stage):** Input and output share the exact
  same canonical IR type. Disabling it via `--no-opt`
  ([optimizations.md](../spec/build/optimizations.md)) must yield identical
  verdict, diagnostics, stdout/stderr, and exit code.

### 3.1 Frontend Pipeline (`source-to-psi`, Stages `00..07`)

The [Chi contract](../spec/chi/chi.md) divides these responsibilities
inside Stage 05. `source-to-chi` resolves and extracts authored bodies.
External admission checks structured input from builders or artifacts.
Both feed the same `chi-to-psi` lowering, checking and publication.
The [implementation plan](chi.md) maps that boundary onto both source trees.

```mermaid
flowchart TD
    SRC["SourceFiles (FileId -> UTF-8 bytes)"]

    subgraph P00["00_ingest (Per-File Streaming Funnel)"]
        S00["00_source-files-to-tokens (SIMD pull-stream lexer)"]
        S01["01_tokens-to-syntax-trees (frozen flat Ast + headers)"]
        S02["02_syntax-trees-to-symbol-resolved-trees (ResolvedSyntaxSideTable + Sec 6)"]
        S00 --> S01 --> S02
    end

    subgraph P01["01_analyze (Additive u32 Side-Tables)"]
        S03["03_symbol-resolved-trees-to-typed-trees (TypedSyntaxSideTable + TypePool)"]
        S04["04_typed-trees-to-prepared-typed-trees (PreparedSyntaxSideTable + const_eval + CTI)"]
        S03 --> S04
    end

    subgraph P02["02_lower (Single-Hop Streaming Split)"]
        S05["05_prepared-typed-trees-to-lowered-program (SymbolicCatalog + 256-machine WaveCheckTables)"]
    end

    subgraph P03["03_check (Sole Verdict + Format 332 Seal)"]
        S06["06_lowered-program-to-checked-program (10-dir symbolic prover + EvidenceSealList)"]
        S07["07_checked-program-to-psi (psi_opt + recheck + Format 332 PSITERM0 + Sec 6)"]
        S06 --> S07
    end

    SRC --> S00
    S02 --> S03
    S04 --> S05 --> S06
```

#### Stages `00..04` — Frozen `Ast` and Disjoint Additive Side-Tables

| Stage | Ownership In | Data Added & Exact Silicon-Floor Layout | Dropped Here |
| --- | --- | --- | --- |
| `00_ingest/00_source-files-to-tokens` | `SourceFile` bytes | Pull-stream SIMD lexer (`starts & !(ws \| comments)` -> `tzcnt`/`blsr`) over per-file scratch; zero whole-file `Vec<Token>`. | Per-file lexer scratch |
| `00_ingest/01_tokens-to-syntax-trees` | Token stream | Frozen flat `Ast` (`16–24 B` fixed nodes, flat `extra: u32` child pool, interned `StringPool`), cold `(start_byte: u32, byte_length: u32)` spans, top-level export headers. Shared immutable stdlib syntax/symbol slab parsed **once** (`1x`). | Token stream |
| `00_ingest/02_syntax-trees-to-symbol-resolved-trees` | `Ast` *(zero-copy move)* | `ResolvedSyntaxSideTable`: dense `u32` sentinel `expr_syms` (`0 = NONE`), flat `type_syms` / `static_syms`, plus Section 6 imported-interface headers without re-parsing upstream bodies. | Scope stacks, import maps |
| `01_analyze/03_symbol-resolved-trees-to-typed-trees` | `Ast` + `Resolved` *(move)* | `TypedSyntaxSideTable`: canonical `TypePool`, dense `expr_types`, flat sparse `coercions`. | Inference/unification scratch |
| `01_analyze/04_typed-trees-to-prepared-typed-trees` | `Ast` + `Resolved` + `Typed` *(move)* | `PreparedSyntaxSideTable`: unified monomorphic `const_eval` (`fold_body_expression_const_in<S>`), `specs` (`(DeclId, TypeArgs)`), per-specialization `(SpecId, local_expr_idx)` dense slices (never cloning `Ast`), pure-Psi `CTI`, `Layout.plan`, and `provider_bindings`. | Specialization scratch |

#### Stage `05` (`02_lower/05_prepared-typed-trees-to-lowered-program`) — Two-Lifetime Streaming Split

The Chi handoff preserves single-pass body lowering and frontend release.
Use a borrowed view over live tables or reusable body storage. Keep syntax
and generated-input decoding upstream of common elaboration. Lower into
`LoweredProgram` with **two lifetimes**
([symbolic_tables.omg](../../source/subsystems/compiler/source-to-psi/representations/lowered-program/proofs/symbolic_tables.omg)):

1. **Cross-wave `SymbolicCatalog`** *(survives `clear_wave()`, bounded by program declaration count)*:
   - `contract_props: SymbolicPropArena`, `machine_requires`, `machine_ensures`, `machine_memberships`, `boundary_contracts`, `data_invariants`, `domain_predicates`, `machine_ranks`, `math_signature` (`MathematicalSignatureArena`), and permanent cross-wave `service_edges` / `boundary_applications`.
2. **Per-wave `WaveCheckTables`** *(reset in `clear_wave()`, NEVER retained across waves)*:
   - Waves of `256` machines (`body_props: SymbolicPropArena`, `values`, `knowledge` + `knowledge_premises` via `(premise_start: u32, premise_len: u32)` with zero `[u64; 8]` cap, `places` + `place_roots`, `obligations` `21/21`, `edges` + `edge_dispositions`, `invocations` + `actuals` + `reqs`, `collection_contracts`).
   - Recycling per-wave storage via `clear_wave()` holds self-hosted `source/application/build.omg` (`279` waves) to **`<= 2 GiB` Peak RSS**.

#### Stage `06` (`03_check/06_lowered-program-to-checked-program`) — THE ONE VERDICT

[verdict.rs](../../source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/src/verdict/verdict.rs)
(and its 1:1 Omega counterpart `verdict/` + `discharge/`) is the compiler's
**sole user-facing soundness verdict**, invariant to `--no-opt`.

- **Exact 10 Rust-parity directories:** `calls/`, `control_flow/`, `discharge/`, `effects/`, `obligations/`, `proofs/`, `publication/`, `reports/`, `storage/`, `verdict/` (with `discharge/assembly/` handling checked assembly blocks).
- **Unified `16 B` `SymbolicPropArena`** ([propositions_arena.omg](../../source/subsystems/compiler/source-to-psi/representations/lowered-program/proofs/propositions_arena.omg)): hash-consed `<= 16 B` `Copy` POD nodes covering all **27** `Proposition`, **44** `ScalarTerm`, and **9** `MathTerm` kinds, backed by flat `DynamicBuffer` cold columns (`identities`, `wide_integers`, `float_fields`, `contents`, `conversions`, `float_int_exacts`, `universals`, `subjects`, `input_values`, `input_case_subjects`).
- **Mathematical kernel (`0` TCB growth):** **`20 B` `Copy` `KernelTerm` (`TermId(u32)`)**, pre-proved Base-256 numeral terms, and `proof_evidence_abstraction` shape lemmas — eliminating recursive heap `Box` trees without enlarging the trusted checking kernel.
- **ONE DominatorDFS execution loop:**
  1. Walk dominator tree maintaining an L1d-resident `DominatorTrailState` rewound via **`64 B` `TrailWatermark`** on block exit.
  2. Discharge obligations inline against `DominatorTrail`; escalate true misses once to the unified general prover (`proofs/search/splitting`).
  3. Solve CFG joins in one fixed-point wave loop (`control_flow/joins`).
  4. Track field-exact borrows, moves, restoration windows, linear cleanup, and byte views in `storage/places/` (`root.field` / variant payload granularity).
  5. Emit pre-encoded **`EvidenceSealList`** entries directly onto `CheckedProgramVerdict`.
- **Zero compile-time ceilings:** `tools/ratchets/fixed_capacity.txt == 0`; all tables grow dynamically via `DynamicBuffer<T>` or caller-owned `@mutable [T]` slices.

#### Stage `07` (`03_check/07_checked-program-to-psi`) — Linear Streaming Publication

- Runs optional `psi_opt` followed by mandatory Stage 06 internal re-check (a post-opt refusal is an internal compiler error, never a user error).
- Consumes `SymbolicCatalog` and `verdict.evidence_seals` linearly — **never re-synthesizes proof seals** and never reaches back into `Ast` or `SyntaxTrees`.
- Streams **Format 332 `PSITERM\0`** wire bytes plus Section 6 `PSIALN\0\0` rev 4 / `PSIOEVD\0` v3 oracle bitstreams (`ColumnStream` with checkpoint/rollback on retry).

### 3.2 The `PSITERM\0` Firewall and Interpreter

- **Psi Wire & Codec (`psi/artifact/{wire,codec}`):** Single `StreamingModuleEncoder`, explicit `SemanticBody::{Loaded, WireArchive}` (zero triple-`OnceLock` re-decode loops), direct `ledger_bytes` decoding (zero `self.to_bytes()` re-serialization), exact wire schema defined in [encoding.md](../../source-rust/subsystems/compiler/psi/artifact/wire/encoding.md).
- **Untrusted `.psi` Admission (`psi/verify` + `psi/semantics`):** Dynamic `verify_arena` + single fail-closed verifier validating wire structure, `PSIDBG`, Section 6 `proof_ledger`, and semantic obligations before any saved `.psi` enters the interpreter or native backend ([product.md](../spec/terminal-psi/product.md)).
- **Interpreter (`interpreter/`):** ONE flat compiled bytecode loop over `AdmittedTerminalProgram` with a single frozen merged declaration slice and outlined cold handlers for custody, atomic, view, and wide-integer operations.

### 3.3 Backend Pipeline (`psi-to-code`, Stages `00..04`)

```mermaid
flowchart TD
    IN["PublishedPsi + admitted target providers"]

    subgraph B00["00_admit"]
        B00_00["00_admitted-native-inputs-to-abstract-operations (ABI, calling plan, layout)"]
    end

    subgraph B01["01_select"]
        B01_01["01_abstract-operations-to-selected-instructions (L2 Desk Mat slabs)"]
        B01_02["02_selected-instructions-to-selected-instructions (optional X-to-X target opt)"]
        B01_01 -->|"default"| B01_02
    end

    subgraph B02["02_allocate"]
        B02_03["03_selected-instructions-to-bound-framed-machine (single-pass spill + framing + stack closure)"]
    end

    subgraph B03["03_emit"]
        B03_04["04_bound-framed-machine-to-image (64 KiB streaming emit + LUT/SIMD native-pcc-verifier)"]
    end

    OUT["Verified ELF / Mach-O / PE / Wasm Image"]

    IN --> B00_00 --> B01_01
    B01_02 --> B02_03
    B01_01 -->|"--no-opt"| B02_03
    B02_03 --> B03_04 --> OUT
```

| Stage | Kind | Silicon-Floor Layout & Contract |
| --- | --- | --- |
| `00_admit/00_admitted-native-inputs-to-abstract-operations` | Required (`A -> B`) | Provider admission, target ABI/calling plan, layout binding across all `6` hosted targets (`linux_{x86_64,arm64}`, `macos_{arm64,x86_64}`, `windows_{x86_64,arm64}`) + Wasm (`wasm32`/`wasm64`). |
| `01_select/01_abstract-operations-to-selected-instructions` | Required (`A -> B`) | Lowers each function into a **`<= 256 KiB` L2 Desk Mat** of compact `SelOperand` / `SelInst` / `SelBlock` slabs (`selected-body` dead crate deleted); preserves `TargetOperationCorrespondence`. |
| `01_select/02_selected-instructions-to-selected-instructions` | **Optional (`X -> X`)** | Target-level instruction rewrites (`--no-opt` bypass yields identical behavior). |
| `02_allocate/03_selected-instructions-to-bound-framed-machine` | Required (`A -> B`) | Register allocation with **single-pass per-function spill selection** (`frontier::choose` + exhaustive `spill_cost::estimate_cost`), stack framing, bare-metal/UEFI whole-call-closure `X86StaticInterruptScope` stack measurement, optional machine opt preserving `FixedFrameCorrespondence`. |
| `03_emit/04_bound-framed-machine-to-image` | Required (`A -> B`) | Streaming **`64 KiB`** positional relocation emission (`ELF`/`Mach-O`/`PE`/`Wasm`), zero-page Mach-O SHA-256, `dirty`-gated unwind/line tables, and LUT/SIMD **`native-pcc-verifier`**. |

---

## 4. Three-Tier Lifetimes, Data Structures, Soundness Guards, and Live Ratchets

### 4.1 Three-Tier Memory Lifetime Model

1. **Tier 1 — Compilation Slab (Whole-Program Immutable / Append-Only):**
   - Frozen `Ast` headers/signatures, interned `StringPool`, shared immutable stdlib syntax/symbol slab (`1x` parse), `SymbolicCatalog`, permanent `service_edges`, and `(PackageId: u32, LocalId: u32)` + `u64` global offsets.
2. **Tier 2 — `<= 256 KiB` Function / Wave L2 Desk Mat (Recycled Per Wave/Function):**
   - Active machine `BodyAst`, per-wave `WaveCheckTables` (`256` machines), L1d `DominatorTrailState` + `64 B` `TrailWatermark`, backend `SelOperand`/`SelInst`/`SelBlock` slabs, and caller-owned `RegAllocPlan`.
   - Reset strictly via `clear_wave()`, `offset = 0`, or `O(dirty)` marks — zero per-function `mmap`/`VirtualAlloc` churn and zero whole-buffer zeroing.
3. **Tier 3 — Worker Scratch (Thread-Local, Lock-Free):**
   - Per-worker ingest arenas, epoch-stamped generation arrays, and temporary buffers owned by one worker and merged once after parallel phases (`00_ingest/02` funnel join, deterministic machine-order merges). Zero shared `Mutex`/`RwLock` lookup ledgers or contested `Atomic*::fetch_*` counters.

### 4.2 The 10 Green-Lit Silicon-Native Data Structures

Lock these ten primitives across both `source-rust/` and `source/` (measuring
single-core efficiency first with `RAYON_NUM_THREADS=1 OMEGA_WORKERS=1`):

1. **Dense `u32` handle-indexed flat SoA tables** — contiguous arrays indexed by dense IDs; never `HashMap`/`BTreeMap`/`HashSet` on hot paths.
2. **Disjoint additive zero-copy side-tables** over frozen `Ast` and `TerminalPsi` — never clone trees across stages.
3. **Flat CSR slices (`offsets[] + items[]`)** — pack variable-length edges, operands, children, premises, and spans contiguously with zero per-node `Vec<T>` fields.
4. **L2-tiled `offset = 0` bump scratch arenas** — size scratch to the active local machine/wave domain, never whole-program constants; reset in `O(1)` or `O(dirty)`.
5. **L1d open-addressing linear-probe tables** (`<= 50%`–`70%` load with growable rehash) or tightly packed sorted key slices for hot symbol/interner/constraint lookups.
6. **Hot/cold column splitting & `<= 64 B` cache-line packing** — cold spans, diagnostics, and rare metadata stay out of hot loops; hot rows pack into `16–64 B` `Copy` POD records.
7. **`O(1)` `u32` epoch-stamped generation arrays** — visited/active/membership flags use `mark[id] == epoch` (`epoch += 1` instant reset) instead of gratuitous bitsets; reserve bitmasks for hardware SIMD masks (`vpmovmskb`/`tzcnt`/`blsr`), narrow register masks, or bulk bitwise operations.
8. **Hardware SIMD structural bitmasks & homogeneous kind buckets** — in-register trivia masking across `00 -> 01`, plus `op_kind: [u8]` SoA columns for branchless sparse filtering.
9. **Canonical interned `PropId(u32)` Fact DAG & flat dominator trail** — `16 B` `SymbolicPropArena` (`O(1)` handle equality) + append-only `DominatorTrailState` rewound by `TrailWatermark`.
10. **Zero-copy `mmap` flat binary slabs & modular Section 6 Proof DAG** — naturally aligned pointer-free slabs (`abi_hash` + `content_sha256` + `PSIOEVD\0` v3 oracle bitstreams) enabling `O(|P|)` incremental compilation without re-checking upstream bodies.

### 4.3 Non-Negotiable Soundness Guards

No performance or refactoring PR may weaken any of these four invariants:

1. **Stage 06 Kernel Verification & Pass-2 Invalidation:** Every admitted obligation is discharged by the Stage 06 prover or verified against an exact Section 6 `ProofLedger` seal (`Recheck::None` only when inputs and seals match bit-for-bit). Unknown tags, missing facts, or resource exhaustion **always fail closed**. `Unsafe` inside bundled libraries is treated as malicious.
2. **Stage 05 `dynamic_slots` & `reads` Fidelity:** Single-hop lowering must preserve exact storage-version `dynamic_slots`, field-path `reads`, explicit affine/linear cleanup, restoration windows, crash routes, and ranking edges — never dropping a dependency or aliasing edge to fit a fast path.
3. **Native `EdgeTransfer`, `StructuralObservation`, and Exact Byte-Diff PCC:** Backend selection, rewriting, allocation, and emission preserve exact `EdgeTransfer` / `StructuralObservation` facts across control-flow edges and verify emitted machine bytes against `TargetOperationCorrespondence`, `FixedFrameCorrespondence`, and `native-pcc-verifier` (with independent native/Psi agreement checked via `omega build --compare-tests` and `xtask sample-gate`).
4. **Strict Linear Stage Boundaries:** Stage `k` reads only Stage `k-1`'s declared output representation. Missing facts are emitted by the owning upstream stage and threaded linearly — never reconstructed via shadow sidecars, string parsing, or back-edge reachbacks.

### 4.4 Live Mechanical Ratchets and Banned Containers

Enforced mechanically on every PR by `./target/release/xtask check-rules`
([ratchets.omg](../../tools/xtask/rules/ratchets.omg),
[data_layout_ratchets.omg](../../tools/xtask/rules/data_layout_ratchets.omg))
and `./target/release/xtask check-boundary`:

- **Live `tools/ratchets/` baselines (monotonic — may only stay flat or fall):**
  - [fixed_capacity.txt](../../tools/ratchets/fixed_capacity.txt): **`0` declarations** — bans `MAX_*`, `CANONICAL_MAX_*`, and `TIER_*` fixed-capacity constants in `source/**/*.omg` (use `DynamicBuffer<T>` / caller slices).
  - [fail_open_patterns.txt](../../tools/ratchets/fail_open_patterns.txt): bans `None => true`/`Ok(`, `.unwrap_or(true)`, `_ => true`/`Ok(`, and `_ -> true` in compiler/interpreter code.
  - [fail_open_silent_drops.txt](../../tools/ratchets/fail_open_silent_drops.txt): bans `.is_none_or(`, `_ -> {}`, and `_ -> *OK`/`PROVED`/`Admitted` wildcards.
  - [wildcard_defaults.txt](../../tools/ratchets/wildcard_defaults.txt): ratchets `0u8` / wildcard defaults in compiler, interpreter, and Epsilon code.
  - [performance_fallbacks.txt](../../tools/ratchets/performance_fallbacks.txt): bans silent SIMD/constant-time-to-scalar/linear fallbacks.
  - [portable_services.txt](../../tools/ratchets/portable_services.txt): exact reviewed target-family service table (`xtask check-portable-services`).
  - [contract_status_phrases.txt](../../tools/ratchets/contract_status_phrases.txt) & [dangling_task_ids.txt](../../tools/ratchets/dangling_task_ids.txt): keeps `wiki/spec/` normative and `samples/cli/facts/` clean.
  - `xtask alpha-subset`: enforces **`0` `asm machine` leaf files** in `source/application/alpha_main.omg`'s transitive closure.
- **Banned containers & patterns ([AGENTS.md](../../AGENTS.md#conventions-and-workflow), outside `foundation/arena`):**
  - No `Vec::insert` (`vec_insert`) or bare `Vec<T>` fields (`bare_vec_fields`) in AST/IR/fact/value structs.
  - No per-element or recursive `Box<T>` trees (`box_recursive_trees`).
  - No owned `String` / `PathBuf` fields in compiler/interpreter IR records (`ir_owned_strings`).
  - No `HashMap` / `BTreeMap` / `HashSet` for dense IDs, adjacency lists, or visited sets (`hash_and_btree_sets`, `dense_id_maps`).
  - No `RwLock` / `Mutex` lookup ledgers, per-node `Arc`/`Rc`, or contested `Atomic*::fetch_*` counters (`lock_and_atomic_ledgers`).
  - No fat tagged `enum`s bloating hot arrays, hot `dyn Trait` dispatch (`hot_dyn_dispatch`), or per-unit multi-MB `mmap`/`VirtualAlloc` churn.

---

## 5. Finite Convergence Checklist

### Landed on `origin/main`

- **Rust Silicon-Floor Campaign (`6eff0129`, `90/90` PRs):** Compact `Ast` + additive side-tables, `SymbolicPropArena` / `20 B` `KernelTerm` / Base-256 numerals / `DominatorTrail`, Format 332 `PSITERM\0` + `PSIOEVD\0` v3 + Section 6 rev 4, L2 Desk Mat backend + streaming emission + `native-pcc-verifier`.
- **Single-Path Law & Wave 0 Purge (`#30427`, `~1.33M`L deleted):** Removed abandoned duplicate engines across `source/` (`01_parse`, `02_resolve`, `04_prepare`, dead `05_lower`, `170K`L `interpreter`, `898K`L `psi-to-code`, `15K`L `psi/codec`, `8.8K`L internal Stage 06 duplicates) and collapsed Rust frontend (`00`/`04`/`05`), `psi/semantics`, `interpreter`, Stage 06 (`R1-S06-A` `#30503`), `psi-to-code` (`R1-BE` `#30504`), and remaining Omega scan fallbacks (`#30492`).
- **Path B Stage 06 Symbolic Prover Port (Waves 1–2, `15/15` PRs):** Unified `16 B` `SymbolicPropArena`, two-lifetime `SymbolicCatalog` + `WaveCheckTables`, symbolic Stage 05 lowering, and all 10 Rust-parity Stage 06 prover packages.
- **Package Manager Live Wiring:** Hardened Git acquisition (`PM-1` `#30507`) and standalone `pm_review_driver` (`PM-2A` `#30494`).

### Finite Remaining Items to Complete Convergence

1. **Path B Cutover & Legacy Purge (`Wave 3A` + `Wave 3B`):**
   - `Wave 3A`: Single-owner cutover of `06_lowered-program-to-checked-program/check_lowered.omg` onto the unified symbolic prover and deletion of all `94` legacy pattern-matcher files (`-272.3K`L).
   - `Wave 3B`: Migrate Stage 07 + `project_build` onto `SymbolicCatalog` + `verdict.evidence_seals`, then delete legacy Stage 05 rigid proof-table lowers, legacy `LoweredProgram` side-tables (`~-48K`L), and the `P1-9` dead micro-duplicates (`compiler/foundation/hash-table/`, `dense/epoch_table.omg`, post-Wave-3A `graphs/proof_dag_waves*.omg`).
2. **Untrusted `.psi` Verifier Cutover (`WIRE-1`: `V1..V3`):**
   - Lift remaining stack ceilings in `psi/semantics/` (`V1`) and wire `psi/semantics` directly into `psi/verify` (`V2..V3`) so untrusted `.psi` admission runs one fail-closed verifier end-to-end.
3. **Package Manager Review & Lockfile Completion (`PM-2B` + `PM-3`):**
   - Wire `pm_review_driver` live into `source/application/commands/packages/packages.omg` (`PM-2B`) and wire canonical `omega.lock` v4 (`PM-3`).
4. **Build Fast-Load, Section 6 Interfaces & Pure-Psi CTI (`WIRE-3A` + `CTI-1..3`):**
   - Wire Build `.psi` fast-load + `BA1-09` Build policy (`WIRE-3A`), Section 6 imported interface headers, `Layout.plan`, and pure-Psi compile-time invocations (`CTI-1..3`).
5. **Final Rust Single-Path & Optional Wave 7 Polish:**
   - Complete `R1-S06-B` (`flat.rs` + `branch_warnings.rs` collapse), `R1-WIRE` (`psi/artifact/{wire,codec}` + `build/{stdlib_bundle,registered_tests}` single-path cleanup), and optional Rust Wave 7 (`SelectedOperand 20B -> 12B`, `SelSlab` fusion, parallel Rust `Psi 05`).
6. **Final 3-OS Certification & Benchmark Baseline:**
   - Full Linux, macOS, and Windows Stage 2 -> Stage 3 bootstrap (`STAGE3_EXIT=0`), `11/11 tools/xtask` suites, full `2,086`-sample matrix (`0` `FAIL_FALSE_ACCEPT`, native/Psi agreement), and refreshed per-host scorecards under [wiki/benchmarks/](../benchmarks/README.md).
