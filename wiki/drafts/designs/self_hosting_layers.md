# Self-hosting layer plan: D and C to alpha_bootstrap

This working plan sequences the layers of the Omega-written compiler C and the
Epsilon-written compiler D on the selected bootstrap chain, one layer at a time,
using the spec for semantics and Rust as a reference comparator. It is not a
contract; all status notes and measurements below reflect their stated dates and
have not been re-run. Delete this plan once the layers and their gates exist, or
if an owner ruling changes the chain.

Governing contracts: [bootstrap contract](../../../bootstrap/CONTRACT.md),
[minimization](../../../bootstrap/MINIMIZATION.md),
[compiler request](../../spec/build/compiler_request.md),
[Terminal Psi product](../../spec/terminal-psi/product.md), and
[pipeline ownership](../../../omega-rust/pipeline.md). Track progress in
[TASKS.md](../../../TASKS.md) (`OMEGA-PRODUCT-COMPILER-SOURCE`) and
[TASKS_BOOTSTRAP.md](../../../TASKS_BOOTSTRAP.md) (`OMEGA-D`, `OMEGA-C`).

## Where things stand (2026-10-20, `4bd2529e755`)

| Piece | State | Evidence |
| --- | --- | --- |
| Rust reference | Structurally complete, behaviorally open: 0 of 12 release rows closed as of 2026-09-24. Emitted binaries ran correctly; most failures were refusals to build them. | [distance_to_completion](https://github.com/CathedralOS/Omega/blob/3b24dc9383e37416021ff19b350869a147c57432/wiki/drafts/measurements/distance_to_completion.md), [compiler_progress](https://github.com/CathedralOS/Omega/blob/3b24dc9383e37416021ff19b350869a147c57432/wiki/drafts/measurements/compiler_progress.md) — a month old; remeasure before relying on numbers |
| C, Psi half (`source/psi/`) | Lexer, parser, multi-package resolver, typing, checking (difference-bound zones, arrivals, contracts, crash routes, termination, domains), ownership. 2,223,369 source bytes. No Terminal Psi output. | [source/psi/README.md](../../../source/psi/README.md) |
| C, Omega half (`source/omega/`) | Request phases 0, 1, 2, 6 and the OCOUT encoder. 50,534 bytes. No realization or backend. | [source/omega/README.md](../../../source/omega/README.md) |
| D (`bootstrap/omega/compiler/`) | Parser covering current C roots, scalar `u8` compile slice, Alpha encoder with labels/fixups, request phases 0/1/2/6. 569,920 bytes. | [bootstrap/omega/compiler/README.md](../../../bootstrap/omega/compiler/README.md) |
| alpha_bootstrap backend in Rust | Not required and absent; Rust may report it unimplemented ([contract](../../../bootstrap/CONTRACT.md#selected-execution-chain)). | — |

Rust serves as a comparator up to Terminal Psi. After Terminal Psi, C targets
only `alpha_bootstrap`, which Rust does not emit, so we compare execution
instead: Rust's Terminal Psi interpreter against the Alpha tape via
`TerminalTraceV1`.

## The binding constraint is D, not C

D runs under three stacked interpreters (Epsilon on Gamma on Alpha). Recorded
costs on macOS arm64:

- Checking D's own 509 KB closure: 3,305 s and 3.85 M pairs
  ([d-composition](../../../tests/epsilon/d-composition/README.md)).
- Compiling `machine answer() -> u8 { 42 }` with D: ~400 s and 1.81 M extra
  pairs.
- Twelve small parser runs: 2,951 s total, mostly Epsilon checking D itself
  ([omega-parser](../../../tests/bootstrap/omega-parser/README.md)).
- The Epsilon edge accepts at most 4,194,252 bytes of source plus stdin
  ([evaluator entry](../../../bootstrap/epsilon/interpreter/EVALUATOR_ENTRY.md)).
  D is already 570 KB and must grow into a full compiler; C's Psi half alone is
  2.2 MB before Terminal Psi output, the backend, and imported libraries. We can
  raise that private capacity cap, so time and pair cost per input byte are the
  real constraints.
- The pair arena holds 3.42 billion cumulative pairs with no reclamation.
- Only 34 nested non-tail Epsilon calls fit on the stack, so D must stay
  worklist-driven.

We have no measurement yet of D's cost per byte on real C source, so we cannot
tell whether this plan fits within those limits. Layer 0 measures that first.

If layer 0 shows `D -> omega0` is impractical even after routine cleanup and
capacity bumps, that triggers the first
[owner-escalation trigger](../../../bootstrap/MINIMIZATION.md#owner-escalation)
in `OWNER_QUESTIONS.md`. The obvious fallback is already named: a
"smaller bootstrap coverage profile" that reports unsupported valid Omega as
`Incomplete` ([compiler_request.md](../../spec/build/compiler_request.md), line
600). It is not currently authorized —
[CONTRACT.md](../../../bootstrap/CONTRACT.md) line 46 requires D and C to
compile the same full language. Do not file that question until we have actual
numbers.

## Layer 0: measure D on real C source

Run D's parser on unmodified C files of increasing size (one ~20 KB file, one
~100 KB file, then a full `source/psi/` subtree) through the omega-parser chain.
Record wall time, pair count, and receipt-reconstruction time separately from
Epsilon checking D.

Compute seconds per source byte and pairs per source byte for parsing alone, and
project to C's full closure at current size and at 2x. Parsing is the cheapest
layer; if parsing alone outruns the pair arena or takes days, every later layer
will too.

Done once the measurements (with revision and host) are logged in the
omega-parser or d-composition README and the projection is added here.

## The layers

C and D share one straight pipeline: each layer has one input, one output, a
Rust comparator, and a gate. Start by pushing one tiny program end-to-end
through all layers, then widen row by row (the
[fact loop](../../../AGENTS.md#the-sample-loop)) — never finish one layer
completely before the next exists.

| # | Layer | Input → output | Rust comparison | Notes |
| --- | --- | --- | --- | --- |
| 1 | Request | OCREQ bytes → package graph, source snapshot, admissions | Same OCREQ vectors, same OCOUT refusals (`tests/product/request/`) | Phases 3, 4, 5, 7, 8 missing in C and D; phase 3 lineage encoding unspecified. |
| 2 | Lex | bytes → tokens | Rust stage 00 token stream | Done in C and D. |
| 3 | Parse | tokens → syntax tables | Rust stage 01 syntax | C covers grammar except items on `OMEGA-PRODUCT-COMPILER-SOURCE`; D covers C's roots. |
| 4 | Resolve | syntax → symbol-resolved | Rust stage 02 | Handle-first symbols; module namespaces wait on `MODULE-NAMESPACE-RESOLUTION`. |
| 5 | Type | resolved → typed | Rust stages 03, 04 | Generics by unification exist in C; trait requirement calls, conformance static arguments, and `Id` for data identity remain. |
| 6 | Check and prove | typed → checked + obligations discharged | Rust stage 06 (`terminal-psi-to-terminal-psi`) diagnostics (Rust lowers first in stage 05 and checks the lowered form) | Largest layer: zones, ownership, loans, termination, domains, and the proof kernel (predicative sMLTT with Id, W, quotients). D needs the same kernel. |
| 7 | Lower | checked → Terminal Psi (`PSITERM`) | Compare decoded modules and execution; compare bytes when identity, lowering, and optimization profiles match | The single portable boundary. Canonical encoding fixes one module's bytes, though independent frontends may emit different valid modules. |
| 8 | Realize for alpha_bootstrap | Terminal Psi + Build companion rows → Alpha operations | None in Rust; compare execution | Provider selection, layout, and calling plan for one target with no host ABI. |
| 9 | Emit | Alpha operations → raw tape, OCOUT | Run tape on Alpha VM; compare `TerminalTraceV1` against Rust's Terminal Psi interpreter on the same PSITERM | 22 opcodes, 256 64-bit registers, flat 128 GiB memory, tape ≤ 16,777,212 bytes. Reuse D's existing encoder with labels and fixups. |

### Why layers 8 and 9 are small

Alpha has no host ABI or object format and provides 256 registers, though
[`call` and `ret`](../../../bootstrap/alpha/SEMANTICS.md#5-transition-rules)
use an explicit downward return-address stack. The compiler still needs a
calling plan for arguments and returns, activation-relative memory slots,
preservation of values live across calls, and bounded disjoint activation frames
separate from tape, data, and the return stack. A first backend can assign fixed
frame offsets, load into registers per operation, and store back — skipping a
general register allocator and branch relaxation while still handling frame
layout and call preservation. That may yield a slow `omega0`, which is fine
initially: D runs through three interpreters, while C compiling itself
(`omega0 -> omega`) runs directly on Alpha. Add register homes later only if
measured self-compile time demands it.

### Why layer 7 is the checkpoint

Everything through Terminal Psi has a Rust reference; nothing after it does.
When identity allocation, lowering, and Psi optimization profiles match,
byte-identical PSITERM is a fast differential check. The
[encoding contract](../../../source-rust/subsystems/compiler/psi/artifact/wire/encoding.md#canonical-form)
canonicalizes a single module without requiring independent frontends to build
the exact same module, and
[selected optimization](../../spec/terminal-psi/product.md#optimization-ordering)
can also change it. When bytes differ, diff the decoded modules and compare
execution under the same observation profile. Verify D at this checkpoint before
debugging its Alpha backend. Differential agreement is a debugging aid, not a
substitute for bootstrap
[refinement obligations](../../../bootstrap/CONTRACT.md#non-lockstep-refinement).

D must therefore emit PSITERM internally even though its final output is an
Alpha tape. That reuses C's layer boundary rather than adding a new stage, and
it is what makes D comparable against Rust.

## Order of work

1. Run layer 0 measurement to check feasibility.
2. Build a vertical slice in C: push `machine answer() -> u8 { 42 }` through
   layers 1–9 in `source/` to emit an Alpha tape exiting 42. Compare its PSITERM
   with Rust's and its trace with Rust's interpreter.
3. Build the same slice in D using its existing encoder, replacing D's ad-hoc
   scalar path with the real layer 7→9 route instead of maintaining both.
4. Widen row by row: add each construct across all layers in C, then D, with a
   negative twin. Prioritize constructs used in C's own source, since `OMEGA-D`
   finishes when D compiles C.
5. Once D compiles C, run `D -> omega0`, then `omega0 -> omega`, and confirm
   `omega` recompiles C deterministically (`OMEGA-C`).

Rust compiler work proceeds independently; comparisons only need Rust to handle
the constructs under test, not to have closed all release gates.

## Open design questions (engineering, not owner)

These are delegated engineering choices under
[OWNER_QUESTIONS.md](../../../OWNER_QUESTIONS.md) and
[pipeline ownership](../../../omega-rust/pipeline.md), good candidates to hand
to a stronger model for trade-off analysis:

- **D's data layout.** Epsilon provides only fixed arrays, `i32` indices, no
  heap, and no recursive types, so every C table needs a fixed-capacity D
  counterpart. Which C layouts port directly, and which need redesign for D's
  cost model (each array update allocates O(log E) permanent pairs)?
- **The proof kernel in D.** Layer 6 includes a dependent type theory with
  W-types and quotients whose cost under three interpreters is unknown. Measure
  it on the proofs C's source actually contains, not the whole language.
- **Terminal Psi writer size.** Roughly 126 operation tags and 37 module tables.
  Both C and D need a writer; self-hosting needs only the tags C uses, whereas
  the same-language rule requires the full set.
- **Fixed homes versus register homes** on Alpha (layer 8), decided by measured
  `omega0 -> omega` time.
- **Library closure.** C imports only part of `source/library` (1.28 MB total).
  Measure C plus its actual imported modules before projecting D's input size.

## Owner question kept ready, not filed

If layer 0 shows `D -> omega0` is prohibitive, ask the owner whether to adopt
the smaller bootstrap coverage profile from
[compiler_request.md](../../spec/build/compiler_request.md) (D compiles the
subset C uses and returns `Incomplete` for the rest) or alter the bootstrap
chain. Cite the layer 0 numbers, CONTRACT.md line 46 (full language required),
MINIMIZATION.md's escalation triggers, and the cleanup and capacity increases
already attempted.
