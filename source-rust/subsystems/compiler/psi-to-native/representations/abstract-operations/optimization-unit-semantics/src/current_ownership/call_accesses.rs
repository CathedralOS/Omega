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
            _ => {}
        }
    }
    storage_cannot_retain_loan(types, selected, established)
}
