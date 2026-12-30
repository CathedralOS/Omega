# Loan resources and compatibility

[Some packages](../language/some_packages.md) keep ordinary loans on their explicit reference fields. Openings bind to canonical subject, version, and captured-index evidence, so separate projections share a witness only through one valid stable opening. Moves, copies, and joins preserve that correlation; reassignment, relocation, and overlapping writes cannot keep stale openings alive or extend loan lifetimes. The [lowered-form checker](../../drafts/designs/check_on_lowered_form.md) checks every opening and reborrow on the lowered program, without any pre-checked plan from lowering.

Borrow admission joins resource authority with relational evidence; neither replaces the other.

| Judgment input | Required content |
| --- | --- |
| Loan resource | Exact occurrence, owner lineage, captured place, access, parent lifetime, and restoration obligation. |
| Compatibility | Formation event, captured loan and place identities, access kinds, and ordering premises available at that use. |

A live exclusive loan does not prove two projections disjoint. Conversely, proving non-interference never creates a loan, repairs missing custody, extends a lifetime, or widens access. Any circular justification between the two rejects before authorizing execution.

The lowered-form checker folds [domain access policy](../language/domains.md#domain-owned-read-and-write-authority) into the permission judgment: exact subject and normalized domain, requested read/write axis, authorized machine or requirement call, and any delegated loan's origin and scope. This is not a predicate fact a join can forget. Projection, calls, casts, state transfers, and restoration preserve these limits across their governing lifetimes, and a bare reference type never mints an unrestricted grant. Helpers receive only checked delegated access. Nothing here requires replaying successful checks between trusted stages or adding runtime permission storage.

This split is a principle, not a closed obligation list. Disjointness, containment, and non-interference are relations over existing versioned subjects and can be proved; loan descent, access attenuation, temporal containment, and restoration are resource judgments. Logical facts cannot create, widen, transfer, extend, return, consume, or duplicate authority. Proof enters ordinary admission from the start — automatic checks derive the same compatibility judgment rather than acting as a separate fallback — and failures stay ordinary borrow diagnostics unless the source uses proof syntax explicitly. No public `footprint(...)` surface is defined here; abstract footprints for opaque modular APIs are outside this contract.

## Captured places and available premises

Forming a loan captures a place, not a live selector expression, preserving dynamic-selector coordinates and their checked interpretation at formation. Compatibility compares those captured places against loan facts, access, and the formation event. The compiler checks path availability, value and place versions, and validity scopes when using a premise; a premise may expire after formation without retargeting an already-captured loan.

These are source-language checks, not a requirement to serialize and replay successful comparisons inside one compile. The lowered-form checker verifies them once on Terminal Psi using authored math and refinement reasoning.

Logical place footprints, semantic `Measure<Owner, Algebra>` projections, and physical effect footprints are distinct subjects; linking them takes an explicit checked bridge, never structural resemblance.

## Reborrow lineage and access

A direct reborrow names its immediate parent resource, exact formation event, and projection; multihop chains cannot skip intermediate parents. Availability right before formation is separate from continued parent activity and from completed restoration.

Mutually exclusive recurring view-reborrow sites handing off the same recursive carrier close the previous dynamic activation at whichever sibling site executes next, preserving the same external lender across iterations. Each participating site must prove the exact immediate lender, sole final consumption of the old carrier (no competing live copies or post-formation exclusive uses of the old carrier), and no escape; mixing distinct external lenders, chaining nested child loans without naming the intermediate parent, or keeping a second live view remains rejected.

In the access table below, `Read` means shared access:

| Parent | Shared child | Mutable child | Write-only child |
| --- | --- | --- | --- |
| Read | Releases child; no exclusive authority restored. | Reject. | Reject. |
| Mutable | Freezes mutation until the whole shared cohort ends; restores once. | Suspends that branch; restores original access. | Suspends that branch; restores original access. |
| Write-only | Reject. | Reject. | Suspends that branch; restores original access. |
| Owned | Freezes mutation in the loaned subtree until the whole shared cohort ends; restores owned access once. | Suspends that subtree; restores owned access. | Suspends that subtree; restores owned access. |

Compatibility, exclusivity, and lifetime rules still govern every allowed cell. Attenuation never alters the parent's original access. Close exclusive lineages deepest-first and release shared cohorts together; an omitted cohort member cannot authorize early restoration.

Lifecycle order follows semantic boundaries rather than arena indices: statement expiry precedes entry, local reassignment ends the old carrier after evaluating its right-hand side, and state exit comes last. A parent retiring before, with, or after a child does not by itself prove authority returned.

## Restoration and publication

Policy introduced solely on a [temporary qualified view](../language/domains.md#temporary-qualified-views) retires with its complete loan cohort and descendants. Restore the lender's prior access only after that closure, keeping preexisting owner/field policies and all surviving restrictions intact. Neither a cast nor a function return closes the view while a derived view stays live, and policy retirement never waives custody or invariant-window restoration duties.

Suspension and freeze containment bind exact child and parent resources, accesses, activation, parent-entry formation, weakening boundaries, captured places, and projection remainder. Shared-to-shared release needs no exclusive containment row. Resource construction keeps the full lineage and cohort before committing changes; logical ordering facts cannot supply missing members.

Same-boundary lineage closure and state-exit direct-root handoff are distinct outcomes: the first proves the final carrier ends at the child's exact boundary, while the second requires state exit and an exact direct-root lifetime. Neither label alone proves restored use, cleanup, transfer, or linear discharge.

State-exit closure is a checked resource disposition, not a serialized Terminal root-handoff proof evidence, and has no executable consumer. The lowered-form checker still closes exclusive lineages and shared cohorts; lowering must not shrink accepted loans into a second exclusive-only publication vocabulary.

A dynamic place segment names an opaque selector-formation occurrence scoped to the handoff's state invocation. Parent segments keep their original capture identities when a child projects further, and only the new suffix belongs to the child. These identities track lineage correspondence, not scalar equality, disjointness, bounds, or wildcard storage authority. Executable indexed projections still carry their own evaluated selectors and bounds obligations separately.

The lowered-form checker judges all lifetime and restoration relationships on the lowered program without pre-checked plans from lowering. [Structural access](structural_access.md) separately defines permitted operations and original-referent preservation.
