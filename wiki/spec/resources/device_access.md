# Device custody and ordering

[Core memory](memory.md) supplies backing authority; [access policies](access.md)
define primitive observation. Device protocols, DMA queues, and IPC ownership
stay in consumer and provider code, not as new boundary clauses or additions to
service reach.

## External loans

DMA is an external borrow modeled by a linear proxy for the device:

| Direction | CPU exclusion while lent |
| --- | --- |
| Device reads | Shared loan; CPU mutation excluded. |
| Device writes | Exclusive loan; CPU reads and writes excluded. |
| Bidirectional sharing | Explicit atomic/coherence protocol required. |

The grant binds borrower, direction, space, provenance, required rights, and
completion obligations, including target fence and cache facts. Every transfer
also requires an exact confinement receipt proving the borrower contract or
hardware isolation confines the loan and direction to the actual range, space,
mapping era, lineage, and attenuated rights. Numeric coincidence never grants
control-storage access. Missing, stale, or overbroad reach rejects before
transfer.

Completion binds the live loan, confinement receipt, borrower/device,
direction, range, mapping, rights, provenance, and lineage, restoring CPU
custody only after proving borrower release and all ordering/coherence
obligations. Device status is independent: failure can accompany proven
release, while success without release never restores Stable access. Failed
start returns the borrow; failed completion or acquisition returns the live
pending token and completion candidate for recovery. Parked requests must keep
exact backing, address, and access restrictions through the provider's
completion and acquisition protocol. Requesting cancellation alone never lets
the owner release or reuse the range. A result container's multiplicity never
erases its active payload's linear debt.

## Ordering roles

Publication, cache maintenance, notification, completion, and acquisition are
separate roles whose discriminant enters canonical identity—equal payloads for
different roles are never interchangeable. Each event binds exact ranges,
mappings, stable device instance, and runtime queue/session scope to admitted
coverage. Roles may relate different data, descriptor, doorbell, read-back,
request, or completion coordinates; there is no public uniform one-range ABI.

Build selection admits a provider and scope-capability schema, not runtime
scope occurrences. Installed providers issue opaque occurrences that source
code carries without constructing, inspecting, or comparing their identity.
Complete mapping and schema/device evidence stays available; compact IDs cannot
replace it.

Publication names the place and write state; any intersecting write invalidates
it before notification consumes it. Because erased evidence alone cannot
constrain emitted instructions, publication emits a scoped Terminal Psi
ordering event preserved through cache maintenance, barriers, OS operations, or
a coherent no-instruction realization.

Acquisition consumes completion tied to the same request, external loan,
device, and runtime scope; only proven release restores a Stable CPU view. A
resource profile states backing potential while the active loan tracks current
ownership phase, so profiles need no mutable phase flag.

One External write never proves a device observed a posted write. Fences,
read-back-to-flush, and device completion have separate checked contracts; a
CPU barrier cannot guarantee completion across every fabric or device.

An admitted DMA service boundary may keep register, cache, and queue steps
private behind its contract, though admission does not prove those internal
steps. Checked driver composition still requires a concrete driver and admitted
role-specific signatures. Provisional structural row constructors establish no
event, Stable view, completion, or lowering authority. Missing, extra,
duplicate, or drifted provider coverage rejects without consuming retry
custody.

## Shared-memory IPC

Shared-memory IPC and MMIO share external mutability, not identical observation
rules. Proved or mutually trusted peers may use an atomic protocol returning a
linear lease with Stable payload access until explicit release. A hostile
writable peer's cooperation proves nothing: copy then validate, or require a
provider to revoke/remap its write permission and finish cross-core
invalidation before zero-copy validation. Translation and protocol policies
stay OS-owned.
