// Thin lookup wrappers fetching a structural type declaration or its shape from a
// `StructuralDeclarations` table.

use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{StructuralTypeDeclaration, StructuralTypeShape};

pub(crate) fn structural_declaration<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    id: StructuralTypeId,
) -> Option<&'types StructuralTypeDeclaration> {
    types.find_declaration(id)
}

pub(crate) fn structural_shape<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    id: StructuralTypeId,
) -> Option<&'types StructuralTypeShape> {
    Some(&types.find_declaration(id)?.shape)
}
