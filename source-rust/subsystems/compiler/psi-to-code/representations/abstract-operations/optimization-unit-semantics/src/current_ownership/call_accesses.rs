// Checks whether a structural call argument's storage is closed against retaining loans across an unknown callee.

use super::storage_regions::{EstablishedLoanFreedom, storage_cannot_retain_loan};
use crate::StructuralTypes;
use crate::unit_validation::structural_catalog::resolve_structural_path;
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{StructuralAccess, StructuralPathSegment, StructuralTypeShape};

pub(crate) fn argument_storage_is_closed(
    types: &(impl StructuralTypes + ?Sized),
    source: StructuralTypeId,
    path: &[StructuralPathSegment],
    access: StructuralAccess,
    established: &mut EstablishedLoanFreedom,
) -> bool {
    let Some(selected) = resolve_structural_path(types, source, path) else {
        return false;
    };
    // A borrowed whole-place byte sequence holds raw bytes, and an element view
    // exposes only its element storage; neither can retain an arbitrary loan
    // outside what the element type itself allows, even though the view wrapper
    // is itself a borrowed carrier.
    if path.is_empty() && access != StructuralAccess::Owned {
        match types
            .declaration(selected)
            .map(|declaration| &declaration.shape)
        {
            Some(StructuralTypeShape::ByteSequence(carrier)) if carrier.is_borrowed() => {
                return true;
            }
            Some(StructuralTypeShape::ElementView { element, .. }) => {
                return storage_cannot_retain_loan(types, *element, established);
            }
            Some(
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::Reference { .. }
                | StructuralTypeShape::PrimitiveScalar(..)
                | StructuralTypeShape::ByteSequence(..)
                | StructuralTypeShape::Record { .. }
                | StructuralTypeShape::FixedArray { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::AtomicCell(..)
                | StructuralTypeShape::TypeParameter,
            )
            | None => {}
        }
    }
    storage_cannot_retain_loan(types, selected, established)
}
