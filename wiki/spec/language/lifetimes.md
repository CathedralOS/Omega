# Lifetimes and carried borrows

A lifetime ties a borrowed result or stored view to storage that stays valid
while used. It creates no loan, widens no access, and identifies no referent on
its own. [Loan resources](../terminal-psi/loans.md) track the captured place,
lineage, formation, and restoration evidence separately.

A `some` binder hides a type choice, not a lifetime. Packages use ordinary
lifetime parameters or allowed elision, so their fields and returned borrows
stay tied to the same origins. Opening or repacking cannot extend those
lifetimes. See [some packages](some_packages.md).

## Binders and source applications

Write lifetime binders with a leading tick in a declaration's `<>` list beside
type, const, and static-machine parameters. Put a reference's lifetime before
its access modifier: `@'buffer Value`, `@'buffer mutable Value`, or `@'buffer write Value`.
Borrow-carrying data declares the lifetimes of its views:

```omega
data Message<'buffer> {
    body: @'buffer [u8];
}
```

Named data applications pass lifetime arguments before type, const, and machine
arguments. They must match the declaration's lifetime arity and name binders in
the enclosing lexical scope; duplicate binders and undeclared tags reject.
Lifetime arguments are erased regions separate from runtime generic arity,
layout, and monomorphization, though erasure leaves semantic lifetime relations
and loan obligations intact.
[Conformance telescopes](conformances.md#declaration-and-selection) set their
own normalized public mappings and application-elision rules.

Static callable requirements can also bind fresh per-invocation lifetimes under
[generic family matching](generics.md#invocation-lifetime-families), distinct
from captured-environment lifetimes. This allows repeated reborrowing and
requires universal refinement without adding general authored outlives bounds or
higher-ranked whole-conformance arguments.

## Returned views

A result lifetime carried by an input ties the result's reference leaves to that
input lifetime. One carried by no input is
[chosen by the caller](#caller-chosen-result-lifetimes). The source must support
the result's access and stay live while the result is used. Matching lifetime
spellings never authorize returning unrelated storage.

An admitted foreign boundary may produce a provider-owned reference under its
complete safe contract, including via an output slot. Its backing need not sit
inside the lifetime-related input object: authority comes from
[provider admission](../build/foreign_storage.md#provider-owned-views-and-completion),
not the lifetime spelling. Checked machines must still prove their result's
backing and access.

An elided result lifetime takes its relation from one unambiguous reference
input. Qualified machine names, parameter names, and first-argument position
grant no priority, and multiple unnamed references inside one parameter count as
separate candidates. Ambiguous elision rejects—write the relation explicitly.
With no eligible reference input, the elided lifetime is one
[caller-chosen](#caller-chosen-result-lifetimes) lifetime. References inside
input aggregates count as inputs, and an input with an unresolved reference
frontier (such as a generic type parameter) is not reference-free: elision there
needs an explicit relation.

Returned carriers preserve their structural lifetime frontier through nested
records, active sum payloads, fixed arrays, qualifications, and concrete generic
arguments. Each output field keeps its source paths and access; input and output
field names need not match. Within a selected input, every reference leaf with
that lifetime stays a possible source unless exact correspondence narrows it,
and every possible source must support the returned access. Returning a direct
reference from an owned borrow-carrying input follows the same rule without an
enclosing output path: the result borrows the original backing, not the caller's
carrier storage.

Generic returned views need the full instantiated frontier and result-to-input
relation. A template-dependent frontier is never empty, and discarding the
result never skips call admission. Single-source elision adds neither general
outlives syntax nor multi-source result relations. Unresolved loans cannot be
dropped.

### Caller-chosen result lifetimes

Each caller independently instantiates any lifetime that a machine binds and no
input carries from how the result is used—just as a quoted literal takes
whatever lifetime its use needs. The body must prove every returned view's
backing, access, and retention for all admissible choices. It cannot assume the
choice matches an input lifetime, and the checker never shortens it to fit a
local or input borrow. Instantiating a lifetime creates neither backing nor
retention authority. For a
[native borrow from an address](../resources/native_borrows.md#forming-a-borrow),
the unsafe caller vouches for both across the chosen lifetime.

```omega
machine package_name() -> @[u8] { "my_library" }

machine kind_name<'name>(value: @Value) -> @'name [u8] { "record" }

machine leak<'name>(text: @[u8]) -> @'name [u8] { text }   // Rejected.
```

`package_name` has no reference input, so the caller chooses its elided result
lifetime. `kind_name` binds one explicitly, so its result does not borrow
`value`. `leak` rejects because `text` is valid only for its input lifetime.
Eligibility depends on the backing a view points to, not the return expression's
form: literals, subslices of literals, branches between them, and views
projected from another caller-chosen result all qualify. Views of local storage
never qualify, even when empty.

A [quoted literal](data_and_literals.md#quoted-bytes) satisfies every choice
because its image storage outlives every accepted use. When that image can be
reclaimed independently of the caller,
[era custody rules](../build/component_publication.md#returned-values-and-custody)
decide retention: a view backed only while a loaded image is held must instead
tie itself to an input retaining that image via an ordinary lifetime parameter.
Omega has no `'static`, image, or component lifetime constant.

Published signatures record whether each result lifetime is input-related or
caller-chosen; forwarding, generic matching, requirement refinement, and
callable construction preserve that split. A callable already instantiated at
one lifetime cannot become one returning at any later caller-chosen lifetime;
this adds no runtime lifetime-polymorphic callables beyond
[invocation-lifetime families](generics.md#invocation-lifetime-families). A
bodyless requirement or admitted boundary promising a caller-chosen result must
establish backing for every choice under its contract.

### Call-site shared-view lifetime intersection

When a call infers one lifetime binder from multiple independent read-only
(covariant) shared views—across separate arguments or nested inside one
argument, such as an outer shared slice view and shared views inside its
elements—the call chooses their common shorter lifetime (the overlap in which
every contributing input stays live). Every original loan remains active, and
any returned view at that binder is bounded by every contributing input:
returning or storing that result under one input's lifetime `'source` still rejects
unless every other contributing input is proved to outlive `'source`.

Shortening applies only to covariant read-only positions. A lifetime that
appears behind a writable referent (`@mutable` or `@write`), in a contravariant
callback-parameter position, or pinned by an explicit static lifetime argument
(`::<'source>`) requires an exact match and never shortens to an intersection.

## Carried-loan transport

Moving a borrow-carrying value transfers its exact loan paths and access.
Placing it in a field or array element prefixes those paths without merging
siblings. All leaves constructed together are live at once and obey call-operand
compatibility: an exclusive or write-only leaf cannot overlap another leaf of
that value. Field projection keeps that field's loans; fixed indexing keeps that
element's loans; unresolved dynamic indexing conservatively keeps all possible
sources.

Assignment evaluates the replacement while old loans stay active, ends the
overwritten field's carried loans, and installs the replacement's loans. If an
owned move already emptied the field during a
[borrowed-storage invariant window](ownership.md#borrowed-storage-invariant-windows),
its loans moved with that value, so refilling the hole does not end them twice.
The store installs the replacement's loans and closes that place's restoration
obligation without ending the enclosing exclusive loan early. Replacing one
field neither keeps its former source nor releases a sibling's loans.
Domain-only casts—including stripping non-owning qualifications—preserve source
places and access. [Representation recasts](../layouts/recasts.md) require the
complete validated footprint and overlap check.

A `mutable` local whose view lifetime is elided (such as `mutable cursor: @[u8]`)
takes the common intersection of every input lifetime assigned to it, outliving
the body. Reassigning it to a view from another input lifetime ends the prior
loan and installs the replacement's loan; reading, passing, and reborrowing the
local inside the body stay valid on that common lifetime. Returning it or
storing it under a specific lifetime `'source` still rejects unless every reaching
assignment carries `'source`. A `mutable` local annotated with an explicit lifetime
(`mutable cursor: @'source [u8]`) remains pinned to `'source`.

Transitions carry references only while their storage outlives the target path.
Persistent fields keep field, case, and index provenance across control-flow
edges only under valid source correspondence; matching names or runtime indices
never supply it. Copied references still point to live storage, unlike integer
snapshots. [Live-fact invalidation](state_contracts.md#mutation-and-subject-identity)
and loan authority are checked separately.
