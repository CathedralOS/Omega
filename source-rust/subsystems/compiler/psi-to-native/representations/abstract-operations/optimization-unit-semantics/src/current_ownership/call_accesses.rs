use super::storage_regions::storage_cannot_retain_loan;

use crate::unit_validation::structural_catalog::resolve_structural_path;

use semantic_vocabulary::StructuralTypeId;
use std::collections::BTreeMap;
use terminal_psi::{
    StructuralAccess, StructuralPathSegment, StructuralTypeDeclaration, StructuralTypeShape,
};

pub(crate) fn argument_storage_is_closed(
    types: &BTreeMap<StructuralTypeId, &StructuralTypeDeclaration>,
    source: StructuralTypeId,
    path: &[StructuralPathSegment],
    access: StructuralAccess,
    established: &mut BTreeMap<StructuralTypeId, bool>,
) -> bool {
    let Some(selected) = resolve_structural_path(types, source, path) else {
        return false;
    };
    if path.is_empty() && access != StructuralAccess::Owned {
        match types.get(&selected).map(|declaration| &declaration.shape) {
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
