// Resolves a `StructuralPathSegment` sequence against `StructuralTypes` into its canonical leaf `StructuralTypeId`.

use crate::StructuralTypes;
use semantic_vocabulary::StructuralTypeId;

use terminal_psi::StructuralFieldType;
use terminal_psi::StructuralPathSegment;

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
