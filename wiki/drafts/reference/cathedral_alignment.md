# Cathedral alignment

Temporary cross-repository planning map for Omega's first operating-system
customer. Keep it while coordinating Cathedral bring-up; delete it when the
dependency map is captured by the owning tasks and Cathedral design documents.
This is not a language specification or a claim of implemented support.

Cathedral (`../Cathedral`) is Omega's first operating-system customer. This page
records the cross-repository ownership and dependency map. It is not an
implementation-status log: [TASKS.md](../../../TASKS.md) owns Omega's current
queue, while Cathedral's `wiki/design/gap_register.md` owns Cathedral work.

## Ownership boundary

Psi owns parsing and all target-neutral meaning through canonical terminal Psi.
Omega consumes verified terminal Psi and owns provider installation,
optimization, ABI/storage realization, native emission, and execution
machinery. Cathedral owns OS data structures, protocols, policies, resource
selection, and lifecycle.

Consequently the compiler may supply general facilities such as extents,
layouts, access plans, calling plans, artifact verification, and target
requirements. Page tables, descriptor tables, schedulers, process tables,
timer queues, drivers, allocation strategies, and replacement policy remain
Cathedral or ordinary package code.

## Dependency ladder

### 1. Authority and content

Cathedral needs exact admitted roots for program entry, image/runtime storage,
physical memory, devices, and inbound execution. Each content-capable root must
trace to a verifier-reconstructed program-local introduction at one statically
enumerable installed root position or to one selected provider issuance. Split,
transfer, cleanup, custody exit, and recomposition conserve the same root
identity and algebra account. Omega derives each installed artifact-instance
aggregate per lifecycle epoch; Cathedral composes the peak across all live
components and coexisting replacement eras. Omega exposes that boundary as
exact epoch-attributed aggregate snapshots checked against the authoritative
live-era roster; the snapshots preserve symbolic capacities and content
algebras rather than pretending every demand has one scalar unit.

Cathedral must not treat matching byte counts, inert handles,
or provider assertions as authority. A provider may attest custody, but interval
and residual arithmetic remain compiler-derived.

### 2. Layout, placement, and access

Ordinary RAM, MMIO, shared pages, firmware tables, DMA buffers, and executable
materialization use the same `Extent` plus selected layout/access-plan
foundation. Their profiles differ in readable/writable/atomic operations,
transfer widths, alignment, observation polarity, and provider correspondence.

Cathedral consumes `Placed<P, T>` and source-visible plan
operations; it does not ask the compiler for UART-, page-table-, or DMA-shaped
semantic types. Hostile shared memory requires copy-and-validate or checked
revocation/remapping; a writable peer cannot be wished into an exclusive
borrow.

### 3. Terminal Psi, proof, and resource bounds

The reference interpreter and Omega lowering consume the same Terminal Psi
artifact. Psi owns source through this IR; Omega never reconstructs Psi from
an Omega tree. Receivers check structural, contract and authority relationships
and rely on Psi's source judgments. The compiler's lowering and optimization
remain trusted under [verification placement](../../../source-rust/subsystems/compiler/README.md#verification-placement).

Cathedral's executable trust and hard-root accounting depend on accepted
producer provenance, installation and authority checks, crash contracts, and
logical-work/stack accounting. Diagnostic JSON and producer-owned checked trees
are not installation authority.

### 4. Calling, final footprints, and callbacks

Inbound firmware, interrupt, exception, and foreign callback entries are named
machines satisfying target-declared requirements. `CallPlan` and `StatePlan`
remain authoritative through lowering. Final validation enumerates every
executable byte and proves the exact machine-state footprint; callbacks retain
registration and code/component leases rather than exposing raw addresses.

Cathedral supplies installation policy, tables, controller
configuration, and lifecycle. Omega supplies the general bridge, validation,
and native encoding.

### 5. Cathedral bring-up

Once the preceding substrate is source-usable, Cathedral implements the
package-level bump allocator, page-table hierarchy, exception roots, and first
timer in Omega source. The bump strategy operates over a qualified `Extent`;
release retires exact content and reset waits for complete recomposition. It is
an acceptance canary, not a compiler-owned `Arena` primitive.

The first timer path installs Cathedral-owned entries and stacks, acknowledges
the controller, records time, publishes a coalesced wake, and returns. General
fan-out runs as an ordinary task.

## Cross-cutting rules

- Historical external data uses ordinary immutable schemas, explicit format
  metadata, and checked conversions. Pre-release compiler IR does not retain a
  compatibility ladder.
- Live replacement is Cathedral orchestration over verified artifacts,
  requirement bindings, liveness pins, resource demands, and explicit
  drain/coexist/migrate/cancel/transfer dispositions.
- Omega's reusable replacement substrate stops at exact service-slot identity,
  `Binding<R>` call authority, verified candidate capsules, deployment-local
  acceptance envelopes, era entry/leave accounting, linear installation
  transitions. Cathedral owns deployment journals and restart recovery, including
  their fact vocabularies and roster reconstruction. It also chooses update
  cohorts, scheduler and device quiescence, mixed-era policy, continuity and
  rollback strategy, mappings, retention, and the stable update nucleus.
- Quiescence is evaluated over the actual call, custody, callback, session,
  scheduler, and device graph rather than package or source hierarchy. A leaf
  may publish a new era while a live parent continues through its stable slot;
  old sessions and callbacks retain their origin era until Cathedral drains,
  migrates, redirects, or deliberately retains them.
- Allocation strategies are ordinary packages over storage authority. Fresh
  backing reaches a selected provider; already-owned backing does not.
- Atomics retain actual ordering events in terminal Psi. Portable protocol
  verification remains blocked until the event model and target refinements are
  settled; target-specific checked operations may land earlier.
- Suspension, blocking, cancellation, crash, migration, and preemption are
  distinct axes. A crash frontier is audit evidence, not proof that survivors
  are safe.
- Whole-system deadlock, starvation, response time, placement, and resource
  provisioning depend on Cathedral's selected deployment. Omega checks the
  general composition facts it is given; it does not invent scheduler policy.

## Deferred customer asks

Serialized/revocable capability protocols, purpose and secrecy labels,
constant-time discipline, remote attestation, partition-tolerant leases, and
distributed merge obligations remain customer-driven work. They should enter
`TASKS.md` only when a concrete Cathedral slice supplies semantics and
acceptance tests.

When cryptography enters this boundary, keep signing and attestation envelopes
algorithm-tagged, variable-length, and hybrid-capable across distinct
mathematical foundations (per CIRG Statement 1 on Anthropic's November 2026
structured-lattice results). Constant-time and secrecy checking gain urgency
once Cathedral runs swappable software PQC providers (such as hash-based or
unstructured-lattice schemes) outside fixed hardware elements. Independent
minimal-kernel replay of Terminal Psi checks (analogous to `nanoda` replaying
Lean proofs) remains a worthwhile future hardening step for Cathedral's TCB.

When either repository changes the boundary, update this ownership/dependency
map and the owning task or design page. Do not append milestone history here.

Current public contracts live in [Terminal Psi](../../spec/terminal-psi/product.md),
[content custody](../../spec/resources/content_custody.md),
[placed access](../../spec/resources/access.md), and
[component publication](../../spec/build/component_publication.md).
This customer map does not replace those contracts.
