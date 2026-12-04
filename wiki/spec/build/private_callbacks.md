# Private callback realization

A callback binder selects a nominal machine satisfying one exact requirement;
matching signatures alone never select it. The callback ABI address and its
private destination are realization results, not source projections of the
callback slot. Explicit
[machine address exposure](../language/counts_and_addresses.md#address-exposure)
is a separate inert observation—it neither exposes the slot, supplies a callback
requirement, nor replaces its ABI adapter and registration contract.

## Authored selection

A registrar's static callable parameter has type
`const Selected: CallbackRequirement::call`. That signature-free path must name
one exact overload at the parameter declaration; signature coincidence or a
single visible machine cannot resolve it later. Adding an overload that makes
the path ambiguous is a breaking change, diagnosed at both the trait and
affected uses. No callback-specific expanded-signature or `as Name`
overload-selector syntax exists.

Direct destinations are written `native callback name from Selected` at their
native argument position, with no source runtime argument. Nested destinations
use an explicitly cited `PrivateCallbackSlot<Record, Layout, Requirement>`
implementation, where `Layout` selects the fixed-layout policy for `Record`. The
[calling plan](calling_plans.md) places declared demands without inventing
hidden trailing parameters.

The binder takes its signature, contracts, operational ceilings, and entry plan
from the requirement. Per-instance state uses the protocol's context pointer, a
checked generational handle recovered from callback arguments, or package-owned
stable state—function pointers carry no implicit closure environment. Raw
addresses and pointers stay inert tokens, not readable or writable views.

## Required identities

| Record | Binds |
| --- | --- |
| Callback use | Owning machine and registration call/operation, static-machine argument ordinal, selected machine and satisfaction row, exact canonical requirement overload, and target entry recipe. |
| Registrar materialization | Exact binder slot and one declared native parameter or private layout-field destination, independent of later callback selection. |
| Callback root | Exact canonical entry, activation-local flow/dispatch/storage/frame identities, validated inbound entry plan, and internal argument/result bridge. |

Record the requirement's published envelope separately from the selected
machine's actual envelope and the checked refinement judgment; the actual
envelope is never an ambient caller fact. Registration provenance records
selected identity and lease disposition without granting a lease.

Terminal Psi stays target-neutral. Target-specific recipes and placement
evidence travel alongside it as build/native realization inputs joined to its
exact boundary operation. A source-free artifact cannot reconstruct an authored
callback selection from that operation alone.

## Declared native destinations

A direct callback destination is an interleaved native-only parameter on the
registrar requirement, adding no semantic formal, Terminal operand, or address
value. One ordered native telescope holds both these entries and entries from
semantic formals. Each entry carries a compiler-issued nominal ID; callback
entries also record their exact binder/requirement source and target-closed
function-pointer shape.

`NativePlace::Parameter` and the root parameter of `NativePlace::Field` share
that ID space. Calling policies place declared entries; they cannot create,
reorder, retarget, or infer trailing callback arguments.

Nested private field destinations come from an explicitly selected named
`PrivateCallbackSlot<Record, Layout, Requirement>` implementation cited by the
`Layout` policy's plan—no other policy may place it, and uncited declarations do
nothing. Record conformance-owned slot ID, target-neutral requirement overload,
target-closed placement, and complete layout-plan ID (compact fingerprints do
not suffice). Authored byte offsets are placement data, neither slot IDs nor
calling-plan coordinates. Private slots are not source-visible fields or
addresses: they support no source projection, read/write, serialization, or
runtime topology. The cited conformance binds the layout owner regardless of
visible conformances or layout ownership. Every private demand must be filled
exactly once before layout completes, including for an `Access` view. Physical
offsets belong to layout, not bindings or calling plans.

## Plan and occurrence validation

[Calling-plan identity](calling_plans.md#identity-and-selection) separates the
reusable physical recipe from its nominal boundary application. Callback
materializations belong to the nominal application, so matching register layouts
cannot hide a reordered telescope.

Keep the callback's inbound plan separate from the registrar's outbound plan.
Join each binder, requirement, and destination to one private function and
callback-root schedule in order. Destination replay checks target/layout, slot
and data-symbol ID, offset, pointer extent, alignment, and containing storage.
Missing, duplicate, reordered, overlapping, shape-incompatible, unresolved, or
substituted materializations reject.

Materialization runs only on a validated outbound plan. A private function's
artifact-local machine ID stays nested in its source artifact and cannot
impersonate a machine in the enclosing program. Object construction and image
emission must bind the private symbol, relocation, executable region, and
patched address to the same function and native destination. When a shared
library exports an immutable `LayoutStorage` record carrying
`PrivateCallbackSlot` demands via
[`Build::export_native`](foreign_bindings.md#foreign-shared-library-exports),
image emission patches those slots with target base relocations and pins every
bound callback as a process-lifetime external root instead of waiting for a
runtime registrar call.

Independent receiving validation requires both authenticated plan-application
identity and replayable authored-use-to-Terminal-operation correspondence; a
producer digest or placement index alone establishes neither.

## Registration and lifetime

Emission and image replay establish code and placement, not foreign
registration, invocation permission, installed-address lifetime, capacity,
external-root ownership, or component publication. Those depend on the runtime
registrar outcome and separate root/lease protocol. Registration capacity counts
live registrations, not emitted thunks; unregistration and required quiescence
must finish before releasing code or component leases.

The registrar is an ordinary runtime boundary call. Build chooses its
realization and resource profile, not successful registration. Success creates
the admitted future root and moves exact live-registration capacity into the
linear registration. Failure creates no root and preserves that authority;
successful teardown returns the same capacity occurrence. Call-scoped borrows
never create durable registrations. Consumable lifetime budgets are separate.

Materialization records binder and destination without duplicating lifetime
fields; the native parameter's custody contract decides whether storage is
call-scoped or retained. Foreign internal tables are provider state, while
retained caller storage follows the
[general foreign-retention contract](foreign_storage.md).

`invokes` declares possible synchronous entry before the registrar returns,
separate from creating a future root. Bodyful machines infer direct invocations;
bodyless requirements declare them. Omitting `invokes` on a bodyless requirement
claims no synchronous entry, saying nothing about the provider's
[outgoing service calls](../language/effects.md#direct-synchronous-invocation).
The handler's service and operational envelope add to current-invocation reach.
The direct synchronous invocation graph must be acyclic: adding another
synchronous trait does not break a cycle, while a new-activation boundary does.
Packages can answer restricted synchronous queries and queue application events
without inferring an opaque provider's internal call graph.

Opaque native re-entry is trust-relative. A binding may enforce an active or
depth limit for one call chain only when its protocol has a valid unavailable
result; otherwise finite mixed-chain admission requires a checked provider
contract or structural isolation. A native declaration alone never proves
non-re-entry.

Registration keeps the selected concrete envelope without importing it into the
caller's proof context; APIs exposing those facts must forward them explicitly.
[Installed roots](external_roots.md) and
[entry stacks](../resources/entry_stacks.md) govern later entry and resource
admission.

Compact provider-execution coordinates are reports only. Admission retains
selected provider authority, strong closure identity, and exact requirement;
equal compact coordinates never authorize substituting a requirement.

See [component publication](component_publication.md) for runtime custody.
Unsupported callback forms reject; carrying an opaque companion intact neither
interprets nor admits it.
