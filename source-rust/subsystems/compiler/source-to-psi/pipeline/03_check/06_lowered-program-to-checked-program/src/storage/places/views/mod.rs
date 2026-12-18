//! Byte views, collection windows, view writes, and borrowed backing tracking.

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
    while length > 0 && matches!(projection.path[length - 1], StructuralPathSegment::Case(_)) {
        length -= 1;
    }
    projection.path[..length].to_vec()
}
