// Borrowed storage backings, byte/element views, provenance algebra, and derived view writes.
//
// Once a place crosses a reference or view descriptor, its syntactic `Lineage`
// no longer names one fixed address: a descriptor can alias a branch join, a
// runtime-indexed array element, a narrowed subslice window, or a native
// pointer. We split view and backing reasoning across seven support modules:
// - `backing` pairs a logical `Lineage` with its sorted family of
//   `CapturedRegion`s so overlap and containment stay sound across joins and
//   loop reentry without conflating independent captures.
// - `origin_algebra` normalizes provenance into sorted, deduplicated
//   `OriginSet`s closed under `project`, `join`, and `call_transfer`, and
//   decides inductive reborrow coverage.
// - `byte_views` checks view formation, `WholeRepresentation` tiling,
//   subslices, fixed-array conversions, extent equations, and rank stability.
// - `byte_predicates` checks primitive byte-domain establishments, evaluates
//   literal/shared/saved byte predicates, and emits subslice predicate premises.
// - `view_cells` resolves constant-index view accesses to their underlying
//   inline array cell or canonical incoming view cell.
// - `view_payloads` classifies descriptor origins as `Inline` vs `IncomingView`
//   so element writes invalidate payload facts without clobbering extents.
// - `view_writes` appends derived payload writes to the storage log, propagating
//   escaping aliases over a forward CSR of the descriptor flow graph.
//
// `view_refusal_tests` holds positive and negative twins covering indirect
// reference backing, runtime-indexed view arrays, and byte-predicate refusals.

// This submodule intentionally stops at backing resolution, view-operation
// checking, and derived payload-write logging. Whole-machine loan-lifetime
// enforcement and general reaching-definition walks live in sibling `loans`
// and `reads` modules under `storage/places/`.

pub(super) mod backing;
pub(super) mod byte_predicates;
pub(super) mod byte_views;
pub(super) mod origin_algebra;
pub(super) mod view_cells;
pub(super) mod view_payloads;
#[cfg(test)]
mod view_refusal_tests;
pub(super) mod view_writes;

pub(super) use backing::Backing;
pub(super) use origin_algebra::{
    OriginAtom, OriginPermission, OriginSet, backing_covered_by_owners, backing_owner_covers_any,
    projection_extends_window,
};

use super::Storage;
use terminal_check_tables::{Construct, RefusalReason};

impl Storage<'_> {
    pub(super) fn violation(
        &self,
        concerns: Construct,
        detail: &str,
    ) -> terminal_check_tables::Refusal {
        crate::refusal(RefusalReason::Violation, self.machine, concerns, detail)
    }
}

/// Leading static storage path of a projection, keeping `Referent` crossings
/// so indirect origins can be resolved through `Storage::backing` or
/// `Storage::storage_access`.
pub(super) fn static_storage_prefix(
    projection: &terminal_semantics::borrowed_storage::Projection,
) -> Vec<terminal_psi::StructuralPathSegment> {
    use terminal_psi::StructuralPathSegment;
    let mut length = projection
        .path
        .iter()
        .take_while(|segment| {
            matches!(
                segment,
                StructuralPathSegment::Field(_)
                    | StructuralPathSegment::Case(_)
                    | StructuralPathSegment::FixedIndex(_)
                    | StructuralPathSegment::Referent
            )
        })
        .count();
    // Drop trailing `Case` segments because a sum-case namespace is not a
    // physical storage projection on its own.
    while length > 0 && matches!(projection.path[length - 1], StructuralPathSegment::Case(_)) {
        length -= 1;
    }
    projection.path[..length].to_vec()
}
