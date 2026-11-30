use crate::StructuralTypes;
use semantic_vocabulary::StructuralTypeId;
use std::collections::BTreeMap;

use terminal_psi::StructuralFieldType;
use terminal_psi::StructuralPathSegment;
use terminal_psi::StructuralTypeDeclaration;

pub(crate) fn resolve_structural_path(
    types: &(impl StructuralTypes + ?Sized),
    structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<StructuralTypeId> {
    resolve_path(
        types.declarations(),
        |identity| types.declaration(identity),
        structural_type,
        path,
        StructuralFieldType::canonical_leaf_type,
    )
}

use structural_storage_queries::storage_projection::resolve_path;

impl StructuralTypes for BTreeMap<StructuralTypeId, &StructuralTypeDeclaration> {
    fn declaration(&self, id: StructuralTypeId) -> Option<&StructuralTypeDeclaration> {
        self.get(&id).copied()
    }

    fn declarations(&self) -> impl Iterator<Item = &StructuralTypeDeclaration> + Clone {
        self.values().copied()
    }
}
