use super::{RegisterInstructionConstraint, ScalarType};
use crate::allocation::{FixedViewCopy, FixedViewCopyError};

pub(crate) fn apply_copy(
    function_index: usize,
    function: &mut selected_instructions::SelectedFunction,
    copy: &FixedViewCopy,
    row: &RegisterInstructionConstraint,
) -> Result<(), FixedViewCopyError> {
    super::super::work::apply_fixed_view_copy(function_index, function, copy, row, false)
}

pub(crate) fn is_i64(scalar: ScalarType) -> bool {
    matches!(
        scalar,
        ScalarType::Integer(integer) if integer.bits() == Some(64)
    )
}
