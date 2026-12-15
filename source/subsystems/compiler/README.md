# Omega-Written Compiler (`source/subsystems/compiler/`)

This subsystem is the Omega-written product compiler, converging onto the same
numbered `NN_x-to-y` / `NN_x-to-x` pipeline architecture and additive
side-table contracts as [source-rust/subsystems/compiler/](../../../source-rust/subsystems/compiler/README.md).
See [compiler_pipeline_architecture.md](../../../wiki/drafts/designs/compiler_pipeline_architecture.md)
for the full stage contracts, invariants, and execution plan.

## Governing Rules

1. **Additive zero-copy side-tables:** Allocate only two full-program frontend
   representations (`Ast` and `TerminalPsi`). Every intermediate stage moves
   prior immutable tables by ownership (zero copy) and appends only its new
   disjoint side-table (including per-specialization slices for monomorphized
   generic bodies). Drop frontend tables right after lowering to `TerminalPsi`.
2. **Strict `NN_x-to-y` / `NN_x-to-x` stage boundaries:** Keep numbered
   `x-to-y` representation stages and decoupled `x-to-x` optimization stages
   (bypassable via `--no-opt`, with `Check` running before `psi_opt` and
   re-checking post-opt output as an internal self-check). Split large single
   files (`index.omg`, `lower.omg`, `check.omg`, `emit.omg`) into these bounded
   stage packages enforced by `mbx xtask check-boundary`.
3. **1:1 differential parity and measured backports:** Use `source-rust/` as
   the differential oracle (`LoweredPsi`, `PublishedPsi`, native/Psi agreement)
   and keep self-hosting green on every PR. Any design or data-layout
   improvement proven by measurement here — including flat arenas, ZII handles,
   cutting `Box`/`Rc`/`BTreeMap`/`Vec` churn, or ideas drawn from
   [wiki/drafts/designs/mark3/](../../../wiki/drafts/designs/mark3/README.md) —
   must fit inside this pipeline and be backported to `source-rust/` when it
   pays back (with large Rust-side structural rewrites gated by owner approval).
4. **Compact data layout and early `--stats`:** Keep `Ast` nodes fixed-size
   (~16–24 bytes, no `Vec`/`String`/`Box` inside nodes; variable children in
   flat `extra: Vec<u32>`, identifiers in `StringPool`), store `(start_byte,
   len)` spans in a cold parallel array, prefer dense `u32` sentinel arrays
   (`0 = NONE`) over `HashMap`/`BTreeMap`, use thread-local ingest arenas with
   pre-sizing and per-machine scratch reuse, and track per-stage work-trigger
   currencies via `--stats`.

## Current Layout

| Directory | Current role | Target migration |
| --- | --- | --- |
| [foundation](foundation) | Shared arenas, handles, and foundation primitives (`compiler_foundation`). | Canonical dense handles (`FileId`, `DeclId`, `ExprId`, `StmtId`, `TypeSyntaxId`, `SymbolId`, `TypeId`, `SpecId`) and additive table definitions. |
| [psi](psi) | Portable Psi `TerminalMachine` IR (`psi.omg`), domain resolution (`types/domains.omg`), constant byte observation (`semantics/constant_bytes.omg`), and 1:1 Psi tables (`compiler_psi`). | Mirror `source-rust/subsystems/compiler/psi/` directly as the shared Psi/Omega firewall boundary. |
| [source-to-psi](source-to-psi) | Driver, indexer, monomorphizer, lowerer, lowered-form checker, and `psi_opt` (`compiler_source_to_psi`). | Split into four uniform phase buckets (`00_ingest`, `01_analyze`, `02_lower`, `03_check`) containing nested `NN_x-to-y` / `NN_x-to-x` stage packages. |
| [psi-to-alpha](psi-to-alpha) | Emit raw Alpha tapes from checked scalar Psi for `alpha_bootstrap`. | Extend program and runtime coverage for the [hosted compiler](../../../bootstrap/omega/README.md). |
| [psi-to-native](psi-to-native) | Native driver, register allocator, x86-64/ARM64 emitters, container writers, and object verifier (`compiler_psi_to_native`). | Organize into four uniform phase buckets (`00_admit`, `01_select`, `02_allocate`, `03_emit`) containing nested `NN_x-to-y` / `NN_x-to-x` stage packages. |
| [math-kernel](math-kernel) | Predicative sMLTT proof kernel (`whnf`, `typing`, `inductive`, `proof_evidence`). | Invoked by `03_check/06_lowered-program-to-checked-program` alongside structural ownership and interval/zone checking. |

## Synchronization at publication

A successful check of a body can leave a wait, release or guard transfer
for its caller to justify. The checker records the first such instruction
in `CheckState.open_sync_inst`. Executable publication, native admission
and emission, and conversion to interpreter Psi require
[`publishable`](psi/progress_evidence.omg). It checks the
[closed verdict](foundation/check_state.omg) and the identity of any
private replay used by the checker before erasing synchronization facts.

Calls, callable selections, callbacks, task and activation operations,
atomic operations, locks, signals and interrupt markers also need
protection when a local proof suffices. The checker
stores the declaration, instructions, flags, control flow, argument
rows and selected place types in `CheckState.local_progress`. The
comparison shares the product replay's row checks. Resetting the owner
invalidates the old rows. With no local record, publication scans the
actual body for these operations, including erased rows, independently
of lowering hints. Inserting a wait into a plain body therefore requires
another check. The extra arrays reserve about 72 KiB per checker state.
They are outside the per-block state. A changed optimization result can
require a new verdict. The comparison presumes stable external tables
and does not establish equivalence of arbitrary changes to other operations.

A private replay and a provider-aware body check each store a
[`ProgressProviders`](foundation/program_ops.omg) record. It includes the
entry, target, unbound-slot policy, task plan, authority domain, stack
limits and all live provider rows. Each row names the slot, argument
key, target, kind and implementation. The checker compares the full
selection before reusing a replay. Publication compares the replay
and body records again, and provider-aware sealing checks the current
table. A changed or reordered table requires a new check, even for an
unused slot. Resetting a record makes the previous rows inaccessible.
Each record reserves roughly 3 KiB. The table-free replay check alone
cannot authorize reuse.

The first checked body fixes the replay entry for a Psi module, a
hosted native buffer or a Wasm function table. Zero means the bodies
were checked independently of an entry. A second body cannot change
modes or supply a different entry. Selection can happen after assembly,
so encoding, interpreter startup, native linking and Wasm export also
check that the selected declaration is present and matches any required
entry. A Wasm helper cannot stand in for a missing replay entry. The
assembly record is transient and reset with its container.

A saved Psi module can be decoded for inspection independently of execution.
The [interpreter](../interpreter/psi_wire_progress.omg) checks the selected
entry for a finite bound on atomic observations before starting it. This
conservative check follows both branches and adds the costs of direct
calls and task workers. A task start pays for the worker even if the
parent does not join it. A pure compute loop adds no observations.
The interpreter validates machine and block ranges before scanning for
reads. Encoding uses the same range check so it cannot copy stale rows
from a prior module. The wire format lacks source proofs for counted
retries and the precise targets of indirect calls and activation crossings,
so the check can refuse safe programs. Its scope is atomic retries.
Other protocol obligations still belong to the
[language checker](../../../wiki/spec/language/concurrency.md#default-admission-obligation).

### Lock order at publication

For lock IDs 1 through 15 the checker records an edge from each held
class to each different class requested by a blocking acquisition.
A successful try adds a hold. A failed try adds none. A try whose result
is ignored can still leave a hold. The checker tracks possible ownership
and possible absence separately at control-flow joins.

A shared worker number on a cycle can leave an open obligation for a
library. That label alone does not exclude overlapping activations.
Closed checking and publication require [strict descent](psi/progress_evidence.omg)
on the original edges. The checker uses each transitive reachability
row as an unsigned rank. In an acyclic graph each successor can reach
only a strict subset of the locks its predecessor can reach. The small
rank check works with any proposed ranks and rejects equality on an edge.
The checked body retains the required edges, handler requests and
possible interrupt exposures in `CheckState.order_evidence`. The final
graph may grow and ranks may be recomputed. Removing an edge or exposure
invalidates the verdict even if the smaller graph is still acyclic.
The order check is separate from the existing proof for strictly ranked
instances of a single class. A cycle that can only occur across disjoint
activations may need further serialization evidence to be admitted.

### Interrupts during a critical section

A thread can acquire a lock with interrupts disabled and re-enable them
before releasing it. The checker records all possible holds when a live
instruction enables interrupts or restores a saved mask. This is
conservative when the saved state also disabled interrupts. A guard
across a halt, an opaque call or potentially blocking I/O needs progress
evidence. The interrupt handler scan stops at the same operations before
crediting a return or a guaranteed wake.

Restoring a saved mask may expose a lock, but cannot establish that
an interrupt can wake a loop. The saved state might already have disabled
interrupts. The [interrupt extractor](source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/sync_extract.omg)
requires a live enable to establish that fact.

The `irq_masked` operand of a lock or try instruction is a claim. It
does not identify a mask provider, CPU placement or excluded sources.
The checker records claims separately so an observed conflict can be
reported directly. It builds the publication order over the union of
the observed and claimed exposures. A program that depends on an
unverified mask cannot be sealed, even when the handler is declared
later. A product whose lock order is safe with interrupts enabled can
still pass. See [mask provider obligations](../../../wiki/spec/build/interrupt_obligations.md#mask-providers-and-initial-authority).

For each possibly exposed lock, [the order check](psi/progress_evidence.omg)
includes all locks requested by interrupt handlers. If an interrupted
thread holds A and the handler requests B, the graph includes A to B.
An ordinary path from B back to A can then reveal a cycle even if the
masks are disjoint. The checker validates interrupt lock IDs and roles,
and publication checks both the current masks and the combined order.
The product currently combines possible handlers conservatively across
contexts, so a proof that a particular handler cannot preempt a thread
may be needed to admit additional programs.

### Conditional holds at a join

The [lock transfer helpers](psi/semantics/lock-order-transfer/lock_order_transfer.omg)
use the pair of resource and blocking condition as the key for a possible
hold. Two paths can hold the same cell while testing different values.
A later store can release one hold and leave the other in place. Adding
a new condition changes the join even if the resource was already present.

The linear merge takes two sets sorted by resource and then condition.
The insertion path also accepts incoming items in arbitrary order.
Callers must check `SetOpOut.overflow` before treating an output as complete
or using `changed` to decide that analysis can stop. The bounded helpers
are separate from the 16-bit class graph used by the lowered checker.

### Private atomic retries

The lowered checker reads the live opcodes. A declaration can opt out of
termination, and a termination annotation alone establishes no wake.
A body with an atomic read and a possible back edge or reentrant call
needs product evidence. An open check can leave the instruction pending.
A forward-only leaf can discharge this particular obligation locally.
The forward check inspects every instruction in each block, including
jumps before the recorded terminator. Every jump and both arms of every
branch must target a later block in the same body. A task start, control
operation, park or activation operation can run or resume other code.
These operations prevent both the local leaf verdict and an inference of
private termination based only on forward control flow. This can leave
safe programs pending until the worker effects can be checked.

The private execution check records a declaration only after it executes
an atomic load, swap, compare-exchange or read-modify-write. A driver
preparing an entry can reuse that result for recorded declarations in
the current product. Replaying a different entry replaces the set.
A failed replay disables reuse.

The checker also retains the lowered instructions of callers and producers
because changing one of their constants can invalidate the reader's proof.
Checking and publication both compare the current body with this record.
They compare instruction operands, flags, selected place types, block
boundaries, call arguments and the body header. They also check the entry
and declaration associated with the verdict. The fixed arrays in
[`ProgressImage`](foundation/program_ops.omg) share the private execution
limits of 2047 instructions and 1023 arguments across the product.

An optimization that changes a compared field can require a fresh replay
or a return to the original body. The comparison assumes stable program
tables, provider bodies and the meaning of slot keys. The comparison
does not verify generated machine code.
