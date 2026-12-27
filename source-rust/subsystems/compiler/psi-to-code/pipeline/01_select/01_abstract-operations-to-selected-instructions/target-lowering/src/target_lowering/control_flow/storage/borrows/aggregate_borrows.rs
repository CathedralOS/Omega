// Classifies aggregate formals that borrow a caller storage address.

use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use terminal_psi::{StructuralAccess, StructuralMultiplicity, StructuralTypeShape};

pub(crate) fn is_reference(
    parameter: &terminal_psi::StructuralParameterDeclaration,
    types: &StructuralTypeLookup<'_>,
) -> bool {
    matches!(
        parameter.access,
        StructuralAccess::SharedBorrow
            | StructuralAccess::MutableBorrow
            | StructuralAccess::WriteOnlyBorrow
    ) && parameter.multiplicity == StructuralMultiplicity::Unrestricted
        && matches!(
            types
                .get(parameter.structural_type)
                .map(|declaration| &declaration.shape),
            Some(
                StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
            )
        )
}
