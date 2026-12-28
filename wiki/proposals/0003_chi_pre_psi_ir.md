# 0003: Chi structured pre-Psi IR for proof-checked code generation

Draft proposal — architectural direction narrowed to structured compiler input,
not ratified specification, frozen wire format, or an implementation
prerequisite. Ratification and implementation are deferred until product
self-hosting lands, Stage 05/06 lowering settles, and stage-by-stage compile
timings confirm the frontend bottleneck. All API sketches and option tables
below are candidates for owner review, not ratified contracts.

Affected spec sections:
[Psi product](../spec/terminal-psi/product.md),
[embedding and interpreted components](../spec/build/embedding.md),
[native products and component publication](../spec/build/component_publication.md),
[admitted executable installation](../spec/build/executable_installation.md),
[standalone compiler request](../spec/build/compiler_request.md),
[compiler storage](../spec/build/compiler_storage.md),
[build execution and generated source](../spec/build/execution.md), and
[command-line tools](../spec/build/command_line.md).

## Problem

Omega already enables proof-checked, high-throughput native code generation for
domain-specific lifters and compilers without abandoning memory safety,
termination proofs, or capability isolation. Real Omega workloads that lift
guest bytecode or domain IRs into executable native code include:

- **Hardware emulators**: `CathedralOS/Starlet` (GameCube/Wii),
  `CathedralOS/Atlantis` (Game Boy Advance), and `CathedralOS/Silicon`
  (ARM and PowerPC instruction lifters).
- **Hardware circuit simulators**: `CathedralOS/Fabrica`.
- **Future domain compilers**: shader translators, query planners, and regular
  expression engines.

Empirical results from `CathedralOS/Silicon` (PR `#18` and PR `#24`) show that
compiling lifted PowerPC superblocks through Omega's native pipeline delivers
**1,767–2,171 MIPS** on ALU loops and **177–360 MIPS** (**32×–47×** over the
interpreter) on retail GameCube memory, FPU, and Paired-Singles loops — while
keeping every generated block 100% `reaches none`, with zero `SIGSEGV` fastmem
traps, zero raw pointer casts, and zero unsafe C JIT code.

Those MIPS numbers prove the **quality of generated native code**, not the cost
of generating it. Today, every code-generating workload must cross a
text-serialization round-trip:

1. Lift guest instructions into an internal structured IR (for example,
   `MicroOpBlock` in `CathedralOS/Silicon`).
2. Format that already-structured, already-typed IR into roughly 1,500 lines of
   Omega source text (`source_writer.omg`).
3. Stage `.omg` files (on disk or via
   [memory-backed generated source](../spec/build/execution.md#generated-source-boundary))
   and invoke the compiler.
4. Pay the source frontend to lex (Stage 00), parse (Stage 01), resolve names
   (Stage 02), type-check (Stage 03), and prepare (Stage 04) text that a
   program just emitted from structured records.

Before implementing a new structured ingress, the performance premise must be
measured rather than assumed. A stage-by-stage timing breakdown on real
`CathedralOS/Silicon` superblocks is required to separate:

1. Source text generation and staging (comparing disk staging against
   [memory-backed generated source](../spec/build/execution.md#generated-source-boundary)
   as an intermediate baseline).
2. Lexing, parsing, resolution, typing, and preparation (Stages 00–04).
3. Stage 05 lowering and Stage 06 proof checking.
4. `psi-to-code` native realization and executable installation.

If Stage 06 proof checking or `psi-to-code` dominates end-to-end latency, Chi
alone will not deliver interactive tier-up speeds — though eliminating fragile
text formatting remains an independent ergonomics win.

## Core architectural principle: compiler-owned obligation derivation

The tempting shortcut — letting emulators or lifters emit Psi (`PSITERM\0`)
directly — is **unsound and incompatible with Omega's architecture**:

- Under [publication and separate consumption](../spec/terminal-psi/product.md#publication-and-separate-consumption),
  Psi is the *already-checked* portable IR. Its admission contract explicitly
  refuses native lowering of untrusted Psi (`Untrusted artifact, native ->
  Refuse. This contract provides no guarded native lowering route`).
- The [lowered-form checker](../../source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/README.md)
  (Stage 06) is the compiler's sole soundness verdict. Bypassing it would either
  compromise safety or force duplicating the proof checker inside native
  admission.

However, **merely entering before Stage 06 does not by itself guarantee
soundness.** Stage 05's handoff
([`PreparedCompilation`](../../source-rust/subsystems/compiler/source-to-psi/representations/lowered-program/lowered_program.rs))
carries far more than lowered instructions: it constructs the proof obligations,
storage relationships, affine cleanup edges, restoration windows, historical
operation inventories for behavior exclusions, `arrivals`, generic `forms`,
conformance `witnesses`, `selection_witnesses`, and `mathematics` that Stage 06
checks. If a buggy or malicious Chi producer could synthesize Stage 05 output
directly, it could omit an obligation altogether and Stage 06 would never see
the missing check.

**Chi therefore describes operations and contracts only, and enters through
shared Stage 05 construction machinery** where the compiler derives every
obligation, storage relationship, cleanup edge, and witness itself:

```text
Text source (.omg)
  -> Stages 00–04 (lex, parse, resolve, type, prepare) ──┐
                                                         ├──> Shared Stage 05 construction
Lifter / generator                                       │      (compiler derives obligations,
  -> Chi (structured, concrete operations + contracts) ──┘       cleanup, witnesses, history)
                                                              -> Stage 06 (sole soundness checker)
                                                              -> Psi (checked portable IR)
                                                              -> psi-to-code (native artifact)
```

Routing Chi through shared Stage 05 construction preserves every Omega
guarantee without creating a second checker or a second obligation producer:

- **Untrusted input by default**: A Chi module carries no more trust than raw
  `.omg` source text. Producer identity never waives checking or obligation
  generation.
- **Compiler-owned obligations and 100% proof checking**: Shared Stage 05
  machinery derives every obligation from the Chi operations and contracts, and
  Stage 06 checks `reaches` purity, totality, slice/array bounds, overflow and
  shift safety, ownership and borrow-loan tracking, and explicit
  `terminates by` ranking proofs. Invalid or unproved Chi modules are refused
  at the exact responsible obligation.
- **No implicit compiler disk cache**: Chi obeys
  [compiler storage](../spec/build/compiler_storage.md#the-rule); working state
  stays in memory for the compilation invocation, with no hidden on-disk object
  or proof caches.
- **Linear pipeline discipline**: Chi lowers through the same Stage 05/06
  boundary as authored source, so downstream Psi passes, the Psi interpreter,
  and `psi-to-code` native backends see one uniform representation and require
  no Chi-specific special cases.

## Separation of responsibilities

Chi is strictly **structured compiler input**. It does not invent or bundle
compiler hosting, executable installation, or concurrent hot replacement —
those are independent Omega mechanisms that already have spec owners and are
valuable even if Chi never ships:

| Mechanism | Responsibility | Spec / implementation status |
| --- | --- | --- |
| **Chi** | Construct structured, typed compiler input (operations, contracts, nominal type references). | This proposal (draft, unaccepted). |
| **Compiler** | Derive obligations/witnesses through shared Stage 05 machinery, check in Stage 06, emit Psi and native artifacts. | Existing `source-to-psi` and `psi-to-code` pipelines. |
| **`Build::export_provider`** | Establish the exported operation contract and canonical type/signature commitments. | Specified in [component publication](../spec/build/component_publication.md#selection-and-component-closure). |
| **`CodePlacement`** | Establish W^X executable storage (`Writable -> Materialized -> Frozen -> Validated -> Installed -> Retired`). | Specified in [executable installation](../spec/build/executable_installation.md#placement-lifecycle); [Rust state model](../../source-rust/subsystems/compiler/psi/access/validated-placements/executable_installation.rs) verifies `InstallationProviderReport` and does not yet execute OS mapping calls itself. |
| **`Provider<Requirement>`** | Own affine callable access to installed code (`Provider::get`) with borrow-checked sequential replacement. | Specified in [component publication](../spec/build/component_publication.md#owned-runtime-providers); remaining gaps noted below. |
| **Application** | Decide when to compile, install, share across instances, replace, or retire code. | Consumer policy (e.g., emulator dispatch table + interpreter fallback). |

### Existing provider and installation gaps (orthogonal to Chi)

Connecting dynamically compiled native code to a running Omega host depends on
finishing three orthogonal pieces outside Chi:

1. **Recoverable provider loading**:
   [`ProviderLoader::load_provider`](../../source/library/core/types/provider.omg)
   currently returns `Provider<R>` with `crashes? Trap`. Supporting graceful
   fallback to an interpreter when runtime admission fails requires a
   recoverable result (for example, `ProviderLoadResult<R>`), while keeping
   every constructed `Provider<R>` guaranteed-callable.
2. **Admitting freshly compiled unknown images**: The interpreter's current
   [`owned_provider_boundary.omg`](../../source/subsystems/interpreter/engine/owned_provider_boundary.omg)
   matches incoming image/description digests against a pre-registered
   candidate table. Admitting a newly compiled block at runtime requires live
   verification, OS-backed `CodePlacement` installation, and callable
   establishment. Note that [`{system}/loader::symbol`](../../source/library/system/loader/loader.omg)
   explicitly returns a numeric `u64` address — not an authorized callable — so
   safe runtime invocation belongs on `Provider<Requirement>`, not raw loader
   addresses.
3. **Concurrent hot replacement**: `Provider<Requirement>` covers sequential
   replacement once borrows end. Multi-instance concurrent replacement and
   guest `icbi` invalidation rely on the existing era-entry and quiescence
   retirement contracts in
   [component publication](../spec/build/component_publication.md#replacement-and-coexistence)
   and [executable installation](../spec/build/executable_installation.md#visibility-and-retirement).

## Proposed Chi surface and data model

Code sketches below are illustrative candidates only, not accepted library API
or frozen wire layouts.

### In-memory builder first, wire encoding once earned

The recommended starting surface is an **in-memory pure Omega builder API**
(`ChiModuleBuilder`, `reaches none`, writing into caller-provided buffers)
exposed through the ordinary compiler library interface with a thin CLI
consumer for batch AOT builds:

- **Defer a binary wire format (`CHI\0`) until earned**: Freezing a public
  binary pre-Psi wire format while Stage 05/06 lowering is still evolving would
  create unnecessary migration churn. If cross-process decoupling or
  deterministic standalone vectors later justify a canonical binary encoding,
  it can follow the flat, dense-handle, postorder, fail-closed framing
  discipline of [OCREQ v1](../spec/build/compiler_request.md#ocreq-v1-framing)
  and [Psi canonical encoding](../../source-rust/subsystems/compiler/psi/artifact/wire/encoding.md#canonical-form).
- **No new top-level CLI verb required**: A thin consumer over the ordinary
  compiler library avoids expanding top-level CLI surface area unnecessarily.

```text
// Candidate builder shape only — not accepted library API.
mutable builder: ChiModuleBuilder = ChiModuleBuilder::new(@mutable scratch_buffer);
let guest_state_type: ChiTypeId = builder.import_nominal_type(host_guest_state_identity);
let state_param: ChiParamId = builder.add_param("state", ChiType::MutRef(guest_state_type));
let ram_param: ChiParamId = builder.add_param("ram", ChiType::MutSlice(ChiScalar::U8));
let budget_param: ChiParamId = builder.add_param("cycles", ChiType::Scalar(ChiScalar::U32));
let parameters: [ChiParamId; 3] = [state_param, ram_param, budget_param];

let block: ChiMachineId = builder.begin_machine(
    "ppc_superblock_80003100",
    @parameters[..],
    ChiType::Scalar(ChiScalar::U32),
    ChiReach::None,
    ChiRanking::Param(budget_param), // explicit `terminates by` measure
);
```

### Host nominal-type identity binding

A Chi module operating on host data (such as `@mutable GuestState`) must not
reconstruct host struct layouts by hand. While `Build::export_provider`
verifies contract compatibility at the output boundary, Chi also needs an
input-side mechanism to reference existing compiled nominal declaration
identities (or sealed `TypeSchema` identities) so field offsets, alignment,
domain invariants, and copy/linear multiplicities stay ABI-locked to the host
declaration with zero manual duplication.

### Scoped semantic subset

Chi targets the concrete, post-monomorphization subset that generated code
actually needs rather than mirroring the full authoring language:

| Area | Included in Chi | Explicitly excluded |
| --- | --- | --- |
| **Types** | Primitive scalars (`u8`–`u64`, `i8`–`i64`, `f32`, `f64`, `bool8`), fixed arrays `[Element; Count]`, shared/mutable slices (`@[Element]`, `@mutable [Element]`), imported host nominal records/sums and module-local nominal records/closed sums with explicit copy/linear multiplicity. | Uninstantiated generics, type inference, trait search, anonymous closures, ad-hoc macro expansion, hand-duplicated host struct layouts. |
| **Machines & contracts** | Explicit parameter types and borrow modes, return type, `requires`/`ensures` propositions, explicit `reaches` set (default `reaches none`), explicit `crashes?` routes, and explicit `terminates by` ranking terms on every cycle. | Implicit reach inference, unchecked loops without ranking terms, ambient global mutable state. |
| **Control flow** | Nested machines (matching Omega's current machine model — never resurrected `state` blocks), local `match` expressions that rejoin, and terminal `transition` dispatches with one exit per arm. | Resurrected `state` syntax, arbitrary unstructured jumps, hidden exception unwinding. |
| **Memory & slices** | Explicit bounds-checked indexing (`ram[offset]`) and subslice windows (`ram[start..end]`) whose compiler-generated obligations are discharged by Stage 06 (for example, masked addresses `guest_address & 0x01FF_FFFFu32` over a fixed-size guest RAM slice). | Raw pointer arithmetic, unchecked casts, `SIGSEGV` fastmem handlers, ambient `borrow_at` / `borrow_mutable_at`. |
| **Authority & imports** | Zero ambient host capabilities. External calls only through explicitly named, closed requirement slots admitted by Build or the receiving host. | Implicit filesystem, network, loader, or `Unsafe` access. |

Because masked-index bounds proofs (`(guest_address & ram_mask) < ram.length`)
are discharged statically by Stage 06, lifted memory loads and stores compile
to straight-line native loads/stores with zero runtime bounds traps while
staying 100% proved safe.

## Bootstrap independence

Chi must never delay or complicate product self-hosting. The
[bootstrap construction contract](../../bootstrap/CONTRACT.md#source-subjects)
freezes Omega-in-Epsilon's language subset, and
[`OCREQ v1`](../spec/build/compiler_request.md#ocreq-v1-framing) is shared
between the bootstrap and product compilers. Accordingly, this proposal adopts
six explicit non-interference rules:

1. **Not a bootstrap rung**: Chi is an optional product-compiler frontend
   ingress, never part of the Alpha → Beta → Gamma → Delta → Epsilon → Omega
   bootstrap chain.
2. **Omega-in-Epsilon never consumes Chi**: `bootstrap/omega` remains frozen on
   authored Omega source and never parses or lowers Chi.
3. **Not required to build Omega itself**: Omega's own compiler and standard
   library sources never depend on Chi to compile.
4. **Outside the Alpha bootstrap closure**: Chi implementation modules stay
   outside `source/application/alpha_main.omg` so the bootstrap compiler never
   pays compile-time or memory cost for Chi.
5. **No `OCREQ v1` changes required**: Initial Chi requires zero changes to the
   shared standalone compiler request wire encoding.
6. **Self-hosting comes first**: Both product compilers (`source/` and
   `source-rust/`) will ultimately support Chi, but Chi parity is not a
   prerequisite for establishing self-hosting. A compiler written in Omega can
   support Chi as an additional frontend once self-hosting is green and shared
   Stage 05 lowering matures.

## Security model and non-goals

### Security model

- **No weakened soundness**: Shared Stage 05 construction derives every
  obligation, and Stage 06 checks every obligation on every Chi machine. A
  buggy lifter or hostile guest ROM cannot omit an obligation or smuggle an
  out-of-bounds memory access, non-terminating cycle, data race, or
  unauthorized capability past Stage 06.
- **Strict W^X (via existing installation contracts)**: No `RWX` mappings, no
  runtime self-modifying host code, and no raw byte-slice or `u64`-to-callable
  casts.
- **Bounded compilation work**: Explicit size, node-count, and proof-work
  budgets bound CPU and memory spent compiling untrusted guest patterns; budget
  exhaustion refuses the candidate cleanly and leaves interpreter fallback
  intact.
- **Capability containment**: Generated blocks default to `reaches none` and
  cannot mint `Unsafe`, raw-address borrows, filesystem handles, or foreign
  calls unless the host Build explicitly admits a closed requirement slot.

### Non-goals

- Not a second human-authored source language or syntax dialect.
- Not an unchecked JIT, raw machine-code emitter, or fast path around Stage 05
  obligation generation, Stage 06 checking, or Psi admission.
- Not a replacement for `CodePlacement`, `Provider<Requirement>`, or era-based
  component replacement.
- Not a persistent disk cache for compiled blocks or proofs (any AOT block
  library remains an explicit Build product or explicitly published artifact).
- Not a polymorphic/generic template system; generators instantiate concrete
  types before emitting Chi.
- Not a relaxation of Omega's termination, ownership, or `reaches` rules.

## Alternatives considered

| Option | Summary | Trade-off |
| --- | --- | --- |
| **A. Status quo (emit `.omg` text to disk or memory)** | Generators write Omega source files (disk or [memory-backed generated source](../spec/build/execution.md#generated-source-boundary)) and invoke the existing compiler. | Zero new compiler surface area and works today for offline AOT compilation. Memory-backed staging removes disk I/O and provides the required benchmark baseline, while still paying text formatting and Stages 00–04. |
| **B. Emit Psi (`PSITERM\0`) directly** | Lifters synthesize portable Psi modules directly and pass them to `psi-to-code`. | **Rejected on soundness grounds.** Psi is post-check; allowing native lowering of untrusted Psi violates [product.md](../spec/terminal-psi/product.md#publication-and-separate-consumption) and undermines Omega's single Stage 06 verdict. |
| **C. Synthesize Stage 05 `PreparedCompilation` directly** | Lifters construct lowered IR and obligation tables directly for Stage 06. | **Rejected on soundness grounds.** Letting untrusted producers supply their own obligation tables allows silent omission of bounds, borrow, or termination checks. |
| **D. Build-time procedural macros / AST reflection** | Generate structured ASTs during `build.omg` execution. | Helps static AOT metaprogramming when inputs are known at build time, but cannot compile dynamically discovered guest code or runtime queries after the host binary ships. |
| **E. Chi structured pre-lowering ingress (this proposal)** | Narrow, concrete, typed operations + contracts entering shared Stage 05 construction, checked by Stage 06, lowered through Psi and `psi-to-code`. | Preserves compiler-owned obligation derivation, the single Stage 06 proof verdict, and existing `CodePlacement` / `Provider<Requirement>` contracts while eliminating text-frontend overhead once proven worthwhile by timings. |

## Open owner decisions

Owner review has converged on recommended directions for the six architectural
boundaries below; none are ratified into `wiki/spec/` until post-self-hosting
ratification and timing verification:

| # | Decision | Recommended direction | Notes / alternatives |
| --- | --- | --- | --- |
| 1 | **Primary input surface** | In-memory `ChiModuleBuilder` first; canonical binary wire format only once earned. | Avoids freezing a binary pre-Psi wire format while Stage 05/06 lowering is still evolving; wire format remains optional for cross-process decoupling later. |
| 2 | **Invocation boundary** | Ordinary compiler library interface with a thin CLI consumer. | Avoids inventing a separate `omega chi` top-level subsystem; runtime compiler hosting stays an orthogonal library/capability boundary. |
| 3 | **Hot-swap ABI** | Reuse existing `Build::export_provider` and `Provider<Requirement>` / era-replacement contracts (separate decision). | Keeps Chi independent of runtime replacement policy; sequential replacement uses `Provider<Requirement>`, concurrent hot-swap uses era/quiescence contracts. |
| 4 | **W^X artifact lifecycle** | Reuse existing `Artifact::AdmittedExecutable` + `CodePlacement` contracts (separate decision). | Drops `{system}/loader::symbol` (`u64`) as a callable bridge; finishing recoverable `ProviderLoadResult<R>` and OS-backed `CodePlacement` is independently valuable. |
| 5 | **Pipeline entry stage** | Shared Stage 05 construction machinery with compiler-owned validation and obligation/witness generation. | Prevents untrusted producers from omitting proof obligations, affine cleanup edges, or historical operation records. |
| 6 | **Host nominal-type identity** | Reference existing compiled nominal declaration / `TypeSchema` identities directly. | Prevents ABI/layout drift when Chi blocks borrow host structs such as `@mutable GuestState`; exact handle/import representation to be finalized at ratification. |

## Acceptance criteria

No implementation should begin until self-hosting lands, the stage-by-stage
timing breakdown is recorded, and owners ratify the finalized spec contract. If
accepted, Chi earns inclusion only when all of the following hold:

1. **Measured bottleneck justification**: A stage-by-stage `--timings`
   breakdown on real `CathedralOS/Silicon` superblocks (comparing disk `.omg`,
   memory-backed `.omg`, and Chi) separates text generation, Stages 00–04,
   Stages 05–06, and `psi-to-code`, confirming a material end-to-end compile
   latency win under bounded memory and proof-work budgets.
2. **Compiler-owned obligation soundness**: A negative test suite confirms that
   every malformed or unproved Chi module — missing slice bounds proof,
   unranked loop, unadmitted `reaches` demand, invalid borrow/move, host-type
   mismatch, or invalid nested-machine transition — triggers compiler-generated
   obligations and is rejected at shared Stage 05 validation or Stage 06 with
   exact obligation diagnostics, never reaching Psi publication or
   `psi-to-code`.
3. **Differential parity**: A real lifted benchmark corpus (starting with
   `CathedralOS/Silicon` PowerPC ALU, memory, FPU, and Paired-Singles
   superblocks) produces identical observable results across Chi-compiled
   native code, `.omg`-compiled native code, and the Psi interpreter
   (`--compare-tests` equivalence), preserving the native throughput envelope
   while remaining 100% `reaches none`.
4. **Bootstrap non-interference**: All six Bootstrap Independence rules hold —
   `bootstrap/omega`, `source/application/alpha_main.omg`, and `OCREQ v1`
   remain unaffected by Chi.
