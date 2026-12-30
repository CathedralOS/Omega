# Foreign storage and lifetime

Safe parameter and result contracts govern foreign access and custody.
[Calling plans](calling_plans.md) describe representation, not permission or
lifetime. [Content conservation](../resources/measure.md#call-conservation)
and [structural access](../terminal-psi/structural_access.md) apply across
native boundaries without exception. Native support is separate from these
contracts; unsupported backing and lifetime routes reject.

## Inert addresses and marshaling

`address` is raw numerical address data. `Ptr<Value>` is a sealed, inert ABI carrier
whose type parameter describes representation and pointee shape. Neither grants
authority: ordinary code cannot dereference, index, or construct a reference
from them. A binding materializes a pointer only from established storage claims
after validating marshaling and calling policies. Inbound pointers become
checked views only through an authorized establishment route.

Policies explicitly pair native pointers with counts or descriptor graphs to
define semantic extents—the compiler never guesses. A policy defining a native
slice ABI derives the ordinary reference case; separate native arguments are not
equivalent to a record containing them (see
[boundary shapes](boundary_shapes.md)). Raw data validation and encoding follow
[format codecs](../layouts/codecs.md), never stronger facts invented by casts.

## Outbound custody

| Disposition | Required contract |
| --- | --- |
| Call-scoped | `@Value`, `@[Value]`, `@write Value`, `@write [Value]`, `@mutable Value`, or `@mutable [Value]` grants only its exact access until return. |
| Retained after return | A linear protocol result owns stable backing, a lifetime-parameterized result keeps a checked loan, or a permitted semantic snapshot uses private stable backing. |
| Process-lifetime | Authority moves into an existing static/process-lifetime root. There is no general permanent-custodian spelling. |

A retained claim owns keepalive and reclamation authority, not necessarily
inline bytes. It may lend lexical views only over rights the foreign side does
not hold. Read-only foreign use can preserve semantic facts and permit Omega
read views; foreign writes invalidate facts across the exact writable extent,
and terminal completion establishes promised output facts. Partial release
splits an exact separated subextent from the remainder still in flight.

Published results and ordinary conservation decide whether use outlives return.
Consuming `Buffer` into `PendingWrite` transfers its content;
`submit(@buffer) -> PendingWrite` cannot create owned retention. An explicit
`PendingWrite<'buffer>` may instead hold a compatible checked loan for `'buffer`. The
compiler infers unambiguous consumed-input-to-result mappings; ambiguous
mappings need an ordinary postcondition naming the exact correspondence, and
unsupported mappings reject. Qualified content uses its owner-unique
`Measure<Owner, Algebra>` projection rather than a foreign-only extent algebra or
annotation.

Every retained native pointer slot needs exact stable-root, range, access,
lifetime, and revision/lease provenance; unknown provenance rejects unless an
admitted provider route establishes it. Embedded layouts have finite structural
closure. Recursive or dynamically sized pointer graphs retain one arena or
extent root covering the graph—the compiler never walks runtime pointers to
discover custody.

Private snapshots require an explicit contract allowing independent copying,
with no identity preservation or unchecked write-back, and without changing the
separately compiled public result type. Requirements publish unavoidable caller
lifetimes and custody; realizations validate concrete backing recipes.
Concurrent native and Omega access uses External placed backing. Exclusive
foreign mutation may instead move storage into the protocol and return it with
preserved, invalidated, or outcome-dependent qualifications.

Snapshot bytes count as persistent demand per live occurrence. Bounding total
demand also requires finite live-occurrence capacity: success transfers that
capacity into the registration, rejection returns it unchanged, and successful
unregister returns the same occurrence. Consumable lifetime budgets are
separate. Static thunk storage scales with distinct admitted callback
identities, not live registrations.
[Callback registration](private_callbacks.md#registration-and-lifetime) owns the
code and component lease separately.

## Provider-owned views and completion

Admitting a complete, applied safe boundary contract is the trust point for
provider-established references. When that contract promises a reference result
or writes a reference into an output slot, the promised outcome establishes
valid backing, declared access, and stability for the permitted lifetime. The
referent may live in provider-owned storage outside any input object; crossing a
foreign boundary requires no extra provider-root annotation or validity token.

The compiler records the exact admitted invocation and resulting referent's
provenance, access, and lifetime, then checks later uses, replacement, and
invalidation against that contract. It neither proves opaque provider compliance
nor infers spatial containment from an input's lifetime. Admitting a locator or
ABI alone is insufficient—inert addresses stay inert, and checked code must
still establish its references.

A view whose invalidators all require exclusive access to one receiver is an
ordinary borrow of that receiver. Finer protocols use a linear validity claim
consumed by every invalidating operation. Global, thread-local, or
asynchronously invalidated storage must be copied, mediated by such a claim, or
accepted under an admitted stability promise. Claims cannot stop an opaque
provider from invalidating storage through an unmodeled route.

For example, an admitted firmware call may write a view of loaded-image metadata
stored outside its services table; the table anchors the validity interval
without containing those bytes. Replacing a view ends loans on the old view and
installs the new view's provenance—matching lifetime names preserve neither the
old pointer nor its input link. Independently held views keep their own loans.
The stability promise must cover the permitted use interval, including firmware
invalidation. This establishes only the declared view—not image ownership or
authority over ranges named in metadata fields.

Completion matches one event to one live claim via a unique nonreused ID, a
generation-checked ID, or an exclusively ordered channel. Progress releases
nothing unless it returns a separated subclaim; cancellation releases nothing
until terminal acknowledgement. Tokens need generations whenever stale foreign
copies can survive reuse.

[Boundary completion receipts](../terminal-psi/ownership.md#claim-paths) bind
exact operation, boundary, argument position, and complete consumed claim set.
Interpretation and native realization join them to admitted provider execution.
Rejected completion commits neither a receipt nor custody transfer, though it
does not undo effects already performed by native code.

A provider-created handle or pending operation pins the era whose state gives it
meaning; replaceable provider slots name installed routes without pinning eras.
Pins block reclamation, not teardown: the old era stays callable while
discharging its roots, then waits for application claims, quiescence, and
unload. Static custodians discharge outlives edges at build time without runtime
ledgers. See [component publication](component_publication.md).

<a id="freestanding-table-views"></a>

## Freestanding table views

Freestanding programs such as `uefi_x86_64::PhysicalEntry` images arrive with
borrowed firmware tables whose embedded pointer fields (`boot_services`,
`console_out`, `runtime_services`, `configuration_table`, or ACPI and PCI table
pointers) are inert `address` or `Ptr<Value>` values. Hosted foreign boundaries
(such as COM vtables or dynamically loaded plugin data tables) face the same
projection from foreign pointer fields into checked `@Value` views. Omega does
not add a `PointerFieldBinding` native locator, target-specific compiler
builtins for table pointer fields, or `Unsafe` in `system` to turn those fields
into checked views (ratified 2026-12-03).

Instead, projecting an embedded foreign data-pointer field into a checked `@Value`
view routes through Omega's existing storage-view path:

1. An explicitly admitted, domain-gated establishment route issues
   [`Backed`](../resources/memory.md) for the validated pointer field under the
   owning table's domain, live phase proof (such as `@EfiBootSession in Active`),
   and field preconditions (such as nonzero and header checks). The owning
   domain seals issuance with `Issuance::Only` in its `AccessPlan`, so ordinary
   code cannot manufacture backing authority from raw address bits.
2. Checked code passes that qualified backing to `|access|::view_backing` with a
   Build-selected `ResourceProfileSupply<Role>` whose policy checks size,
   alignment, and representation compatibility for that exact range, producing
   the checked `@Value` view while retaining the storage loan and issuer provenance.

`BackedRange<Mode>` retains the exact mode of its active virtual region.
The shared view accepts `Access::ReadOnly` and `Access::ReadWrite` and
rejects `Access::Unmapped` before requesting a profile. The mutable view
requires exclusive custody of `BackedRange<Access::ReadWrite>`. The
selected profile and field policies may further restrict either loan.
Neither operation issues vacancy or consumes the backing.

When that `@Value` view supplies the table formal of a
[function-table binding](foreign_bindings.md#function-table-bindings), native
binding verification traces the view through `|access|::view_backing` back to the
admitted `Backed` supplier and its phase or entry provenance. An unrelated
range, a raw address, or an ordinary record with matching address bits still
rejects.

## Write-only foreign access

Ordinary
[write-only rules](../terminal-psi/structural_access.md#write-only-authority)
govern `@write Value`: an existing valid referent, no reading or access widening,
discardable displaced content, validity after replacement, and exact write
frames. Checked providers enforce these across their call closure; opaque
providers need admitted evidence unless hardware isolation enforces them.

Byte-producing outcomes name their modified prefix or footprint so facts on the
untouched complement survive. A returned count cannot prove a value existed at
entry. Write-only access grants no durable custody; identity-only retention is a
keepalive claim lending no view. Constructing typed values into storage with no
live `Value` is a separate feature, not another meaning of `@write`.

No compiler-side runtime ledger substitutes for the selected provider's actual
retention and completion contract for borrowed, moved, or snapshot dispositions.
