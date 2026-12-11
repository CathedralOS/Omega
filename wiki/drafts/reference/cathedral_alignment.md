# Cathedral alignment

Temporary cross-repository map for Omega's first OS customer, Cathedral
(`../Cathedral`). Keep it during Cathedral bring-up and delete it once the
owning tasks and Cathedral design docs capture these dependencies. This is
neither a language spec nor a status log: [TASKS.md](../../../TASKS.md) tracks
Omega work and Cathedral's `wiki/design/gap_register.md` tracks Cathedral work.

## Ownership boundary

Psi owns parsing and target-neutral semantics through canonical Terminal Psi.
Omega consumes verified Terminal Psi and owns provider installation,
optimization, ABI and storage lowering, native codegen, and runtime execution.
Cathedral owns OS data structures, protocols, policies, resource choices, and
lifecycle.

The compiler therefore provides general mechanisms: extents, layouts, access
plans, calling plans, artifact verification, and target contracts. Page tables,
descriptor tables, schedulers, process tables, timer queues, drivers,
allocators, and live-update policy stay in Cathedral or ordinary packages.

## Dependency ladder

### 1. Authority and content

Cathedral needs exact entry roots for program startup, image and runtime
storage, physical memory, devices, and inbound calls. Every content-tracking
root must trace back to either a statically enumerable installed root position
verified locally or one selected provider issuance. Splits, transfers, cleanup,
ownership exits, and merges must conserve the same root identity and interval
account. Omega computes each installed instance's resource totals per lifecycle
epoch; Cathedral computes peaks across all live components and overlapping
replacement eras. Omega exposes exact per-epoch snapshots checked against the
live era roster, keeping symbolic capacities and content algebras instead of
flattening everything to one scalar.

Cathedral never treats matching byte counts, opaque handles, or provider claims
as authority. A provider may report ownership, while the compiler derives
interval and remainder arithmetic.

### 2. Layout, placement, and access

RAM, MMIO, shared pages, firmware tables, DMA buffers, and executable code all
build on `Extent` plus layout and access plans, differing in read/write/atomic
operations, transfer widths, alignment, volatility/observation rules, and
provider matching.

Cathedral uses `Placed<Place, Value>` and ordinary access-plan operations rather than
asking the compiler for UART, page-table, or DMA types. Untrusted shared memory
requires copy-and-validate or checked revocation/remapping; a writable peer can
never be treated as an exclusive borrow.

### 3. Terminal Psi, proof, and resource bounds

Both the interpreter and native backend read the same Terminal Psi artifact. Psi
owns everything up to that IR; Omega never rebuilds Psi from Omega trees.
Receivers check structural, contract, and authority rules and rely on Psi's
source judgments; lowering and optimization remain trusted under
[verification placement](../../../source-rust/subsystems/compiler/README.md#verification-placement).

Cathedral's trust and resource bounds rest on verified producer provenance,
installation and authority checks, crash contracts, and work/stack accounting —
never diagnostic JSON or producer-internal checked trees.

### 4. Calling, final footprints, and callbacks

Firmware, interrupt, exception, and foreign callback entries are named machines
matching target requirements. `CallPlan` and `StatePlan` stay authoritative
through lowering. Final validation accounts for every emitted byte and exact
register/stack footprint; callbacks hold registration and code/component leases
rather than raw addresses.

Cathedral owns installation policy, vector tables, controller setup, and
lifecycle; Omega provides the bridge, validation, and native emission.

### 5. Cathedral bring-up

Once the pieces above work in source, Cathedral writes its bump allocator, page
tables, exception entries, and first timer in Omega. The bump allocator runs
over a qualified `Extent` (release retires exact sub-extents; reset waits for
full recombination) as an acceptance canary, not a compiler-built `Arena`.

The first timer path installs Cathedral entries and stacks, acknowledges the
hardware controller, records time, posts a coalesced wakeup, and returns; wider
fan-out runs in an ordinary task.

## Cross-cutting rules

- Versioned external data uses plain immutable schemas, explicit format
  metadata, and checked converters; pre-release compiler IR keeps no backward
  compatibility ladder.
- Live replacement is Cathedral's job over verified artifacts, requirement
  bindings, liveness pins, resource budgets, and explicit drain, coexist,
  migrate, cancel, or transfer steps.
- Omega's replacement support stops at exact service-slot identity, `Binding<R>`
  call authority, verified candidate capsules, deployment acceptance rules, era
  entry/leave tracking, and linear install transitions. Cathedral owns update
  journals, crash recovery, cohort selection, scheduler/device quiescence,
  mixed-era and rollback policy, mappings, retention, and the stable update
  core.
- Quiescence follows the real call, ownership, callback, session, scheduler, and
  device graph rather than package layout. A leaf can move to a new era while a
  caller stays on its stable slot; existing sessions and callbacks stay on their
  origin era until Cathedral drains, migrates, redirects, or keeps them.
- Allocators are ordinary packages over storage authority: new backing comes
  from a selected provider, while already-owned backing does not.
- Atomics keep real memory-ordering events in Terminal Psi. Portable concurrency
  proofs wait on the final event model and target refinements; target-specific
  checked ops may land sooner.
- Suspension, blocking, cancellation, crash, migration, and preemption stay
  separate axes. A crash frontier shows what failed, not that surviving state is
  safe.
- System-wide deadlock, starvation, latency, placement, and capacity depend on
  Cathedral's deployment. Omega checks the composition facts it receives and
  never invents scheduler policy.

## Deferred customer asks

Serialized/revocable capability protocols, purpose and secrecy labels,
constant-time guarantees, remote attestation, partition-tolerant leases, and
distributed merges stay deferred until a concrete Cathedral milestone supplies
exact semantics and acceptance tests for `TASKS.md`.

Update this map and the owning task or design doc whenever either repo shifts
the boundary; do not turn this file into a milestone changelog.

Current specs live in [Terminal Psi](../../spec/terminal-psi/product.md),
[content custody](../../spec/resources/content_custody.md),
[placed access](../../spec/resources/access.md), and
[component publication](../../spec/build/component_publication.md); this map
does not replace them.
