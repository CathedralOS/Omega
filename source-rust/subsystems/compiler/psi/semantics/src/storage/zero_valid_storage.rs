// Support module for `storage`: checks whether a `PrimitiveScalar` structural
// type declaration admits zero under its optional scalar restriction.

use terminal_psi::{StructuralTypeDeclaration, StructuralTypeShape};

pub(crate) fn scalar_declaration_accepts_zero(declaration: &StructuralTypeDeclaration) -> bool {
    let StructuralTypeShape::PrimitiveScalar(scalar) = declaration.shape else {
        return false;
    };
    !matches!(scalar, semantic_vocabulary::ScalarType::Callable(_))
        && !declaration
            .scalar_restriction
            .as_ref()
            .is_some_and(|restriction| !crate::scalar_field_accepts_zero(restriction))
}
