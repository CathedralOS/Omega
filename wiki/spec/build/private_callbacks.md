# Private callback realization

A callback binder selects a nominal machine satisfying one exact requirement.
Structural signature coincidence does not select it. The callback ABI address
and its private destination are realization results, not source projections of
the callback slot. Explicit [machine address exposure](../language/counts_and_addresses.md#address-exposure)
is a separate inert observation: it does not expose the slot, supply a callback
requirement, or replace its selected ABI adapter and registration contract.

## Authored selection

A registrar's static callable parameter is typed
`const Selected: CallbackRequirement::call`. That
signature-free path must select one exact overload at the parameter declaration;
signature coincidence or a uniquely visible machine cannot choose it later.
Adding an overload that makes such a reference ambiguous is a compatibility
break, diagnosed at the declaring trait and affected uses. No callback-specific
expanded-signature or `as Name` overload-selector form exists.

A direct destination is written `native callback name from Selected` at its
actual native argument position. It has no source runtime argument. A nested
destination uses the explicitly cited `PrivateCallbackSlot<Record, Layout, Requirement>`
implementation. Its `Layout` argument selects the fixed-layout policy for `Record`. The
[calling plan](calling_plans.md) places these declared demands; it does not
invent hidden trailing parameters.

The binder receives its signature, contracts, operational ceilings, and entry
plan from the requirement. Per-instance state uses the protocol's context
parameter, a checked generational handle recoverable from callback arguments,
or package-owned stable state. No implicit closure environment rides on a
function pointer. Raw addresses and pointers remain inert representation tokens,
not readable/writable views.

## Required identities

| Record | Binds |
| --- | --- |
| Callback use | Owning machine and its registration call/operation, static-machine argument ordinal, selected machine and satisfaction row, exact canonical requirement overload, and target entry recipe. |
| Registrar materialization | Exact binder slot and one declared native parameter or private layout-field destination, independently of the later callback selection. |
| Callback root | Exact canonical entry, activation-local flow/dispatch/storage/frame identities, validated inbound entry plan, and internal argument/result bridge. |

Retain the requirement's published envelope separately from the selected
machine's actual envelope and the checked actual-refines-published judgment.
The actual envelope is not an ambient caller fact. Registration provenance
retains selected identity and lease disposition without itself granting a lease.

Terminal Psi remains target-neutral. Target-specific recipes and placement
evidence travel beside it as build/native realization inputs, joined to its
exact boundary operation. A source-free artifact cannot reconstruct an authored
callback selection merely from that operation.

## Declared native destinations

A direct callback destination is an interleaved native-only parameter on the
registrar requirement. It contributes no semantic runtime formal, Terminal
operand, or address value. One ordered native telescope contains both these
entries and entries originating in ordinary semantic formals. Each entry has a
compiler-issued nominal identity; a callback entry also retains its exact
binder/requirement source and target-closed function-pointer shape.

`NativePlace::Parameter` and the root parameter of `NativePlace::Field` use
that same identity space. Calling policy places declared entries; it cannot
create, reorder, retarget, or infer a trailing callback argument.

A nested private field destination originates in an explicitly selected named
`PrivateCallbackSlot<Record, Layout, Requirement>` implementation cited by the plan of
its `Layout` policy; another policy cannot place it. An uncited declaration is
inert. Retain conformance-owned slot identity, exact
target-neutral requirement overload, target-closed placement, and the complete
layout-plan identity. A compact fingerprint alone is not that identity.
An authored byte offset is placement data, neither
slot identity nor a calling-plan coordinate. Private slots are not ordinary
source-visible fields or addresses: they have no source projection, read/write,
serialization, or runtime topology. The cited conformance binds the layout owner;
visible conformance enumeration and layout ownership do not grant an exception.
Every private demand must be supplied exactly once before layout is complete,
including for an `Access` view. Physical offset ownership remains in layout, not
the binding or calling plan.

## Plan and occurrence validation

[Calling-plan identity](calling_plans.md#identity-and-selection) distinguishes
the reusable physical recipe from its nominal boundary application. Callback
materializations participate in the latter; equal register layouts cannot hide
a reordered telescope.

Keep the callback's inbound plan separate from the registrar's outbound plan.
Join each binder/requirement/destination to exactly one private function and
callback-root schedule, preserving order. Destination replay checks selected
target/layout, slot and data-symbol identity, offset, pointer extent, alignment,
and containing storage. Missing, duplicate, reordered, overlapping,
shape-incompatible, unresolved, or substituted materializations reject.

Materialization uses only a fully validated outbound plan. The private function's
artifact-local machine identity stays nested in its source artifact; it cannot
impersonate a machine in the enclosing program. Object construction and image
emission must bind the private symbol, relocation, executable region and patched
address to the same function and native argument destination. When an immutable
`LayoutStorage` record carrying `PrivateCallbackSlot` demands is exported by a
shared library through
[`Build::export_native`](foreign_bindings.md#foreign-shared-library-exports),
image emission fills those slots directly with target base relocations and pins
each bound callback as a process-lifetime external root instead of waiting for
a runtime registrar call.

Independent receiving validation needs both authenticated plan-application
identity and replayable authored-use-to-Terminal-operation correspondence.
A retained producer digest or placement index alone does not establish either.

## Registration and lifetime

Emission and image replay establish code and placement, not successful foreign
registration, invocation permission, installed-address lifetime, capacity,
external-root ownership, or component publication. Those require the actual
registrar outcome and the separate root/lease protocol. Registration capacity
counts live registrations, not emitted thunks; unregister and required quiescence
precede release of code/component leases.

The registrar is an ordinary runtime boundary operation. Build selects its
realization and resource profile, not successful registration. Success creates
the admitted future root and moves the exact live-registration capacity into
the linear registration. Failure creates no root and preserves that authority;
successful teardown returns the same capacity occurrence. Call-scoped borrows
create no durable registration. A consumable lifetime budget is a different
resource.

Materialization retains binder and destination, not a duplicate lifetime field.
The native parameter's ordinary custody contract determines whether its storage
is call-scoped or retained. Foreign internal tables are provider state; retained
caller storage needs the [general foreign-retention contract](foreign_storage.md).

`invokes` describes possible synchronous entry before the registrar returns;
it is separate from creating a future root. Bodyful machines infer direct
invocations; bodyless requirements declare them. Omitted `invokes` on a bodyless
requirement means no synchronous entry; it says nothing about the provider's
[outgoing service calls](../language/effects.md#direct-synchronous-invocation). The handler's service and
selected operational envelope contribute to current-invocation reach. The direct
synchronous invocation graph must be acyclic; inserting another synchronous
trait does not break a cycle. A genuine new-activation boundary does. A package
may handle restricted synchronous queries and queue ordinary application events
without inferring an opaque provider's internal call graph.

Opaque native re-entry remains trust-relative. A binding may enforce an active
or depth limit for one call chain only when its protocol supplies a valid
unavailable result. Otherwise finite mixed-chain admission requires a checked
provider contract or structural isolation. A native declaration alone does not
prove non-re-entry.

The registration retains the selected concrete envelope but does not import it
automatically into the caller's proof context. An API exposing those facts must
forward them in its contract. [Installed roots](external_roots.md) and
[entry stacks](../resources/entry_stacks.md) govern later entry and resource
admission.

Compact provider-execution coordinates remain reports. Admission retains the
selected provider authority, strong closure identity, and exact requirement;
equal compact coordinates cannot authorize requirement substitution.

See [component publication](component_publication.md) for runtime custody.
Unsupported callback forms reject; carrying an opaque companion intact is not
interpreting or admitting it.
