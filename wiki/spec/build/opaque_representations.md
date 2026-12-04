# Opaque representation selection

`Build::select_representation::<Opaque, Conformance>(builder)` selects one named
implementation of compiler-owned `OpaqueRepresentation<Opaque, Representation>`,
such as `TokenRepresentation satisfies OpaqueRepresentation<Token, TokenBytes> { }`.
Both types are ordinary trait arguments; the implementation has no data subject.
Declarations do nothing until selected. The compiler derives descriptors from
the concrete `Representation` carrier; Build code cannot author sizes,
alignment, ABI classes, offsets, movement rules, or numeric representation IDs.
Compiler-owned families like `Ptr<T>` derive directly from pinned
TargetSemantics without authored selection.

The namespace has no receiver. `builder` is an explicit mutable borrow of the
current Build activation; an ordinary same-named machine selects no
representation. Receiver-style selection is retired.

## Demand and uniqueness

Reference-only pointees and proof-erased values may stay `Unbound`. Runtime
by-value uses must settle demand before calling-policy evaluation, and all
producers and consumers in that compilation must use the exact same application.
The compiler rejects missing, conflicting, lookalike-trait, foreign-target, and
shape-invalid choices with demand and selection provenance.

An activation may select at most one application per opaque declaration. Unused
selections occupy that slot without creating a by-value demand row, but invalid
explicit selections still reject at their source site; only absence is
demand-driven. The consumer's authoritative build selects for the combined
compilation—it neither inherits a dependency's historical root-build choice nor
reruns that build. Historical review choices do not conflict just because they
share a source closure.

## Lifecycle and movement

Declarations must explicitly select lifecycle role `Inert`; omitted fields or
provider assertions never establish it. Admission proves that no field, array
element, or sum payload anywhere in the closed carrier graph—including inactive
cases—has an independently invoked cleanup or disposable obligation. Copyable
opaques also require a structurally copyable inert carrier. Affine and linear
values keep one semantic occurrence even when lowering copies bytes for
placement. Only a checked semantic copy of a copyable opaque creates another
occurrence; a physical copy instruction never does.

Cleanup-owning carriers require a separate versioned lifecycle relationship with
total disposition rules; empty representation traits never inherit ordinary drop
behavior implicitly.

## Evidence and composition

| Fact | Meaning |
| --- | --- |
| Producer availability | Exact opaque declaration and public named-conformance/carrier surface; no consumer acceptance. |
| Consumer demand | One runtime by-value requirement application for a target and selected carrier. |

Consumer evidence records opaque declaration, conformance or TargetSemantics
source, concrete carrier, derived shape, physical movement, lifecycle role,
evidence origin, closed-conformance commitment, and complete boundary-plan
commitment. In combined source compilations, the compiler checks visibility and
the selected conformance directly against retained dependency source; review
projections are never compiler inputs. Independently compiled artifacts rejoin
exact producer rows and immutable source instances. Compact fingerprints are
report coordinates, not identity.

The selecting machine and source site are audit provenance, not application
identity, so moving an unchanged selection preserves ABI agreement. Independent
artifacts compare strong application commitments at actual by-value composition
edges; unrelated artifacts and historical reviews are not globally unified.

The [review implementation](../../../source-rust/subsystems/package-manager/review/evidence/README.md#encoding)
records exact carrier occurrences and checked placement. Runtime representation
agreement is separate from [package acceptance](../packages/acceptance.md).
