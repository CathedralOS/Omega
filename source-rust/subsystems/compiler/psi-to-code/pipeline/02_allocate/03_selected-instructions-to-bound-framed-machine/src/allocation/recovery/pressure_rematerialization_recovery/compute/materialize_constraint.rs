// Selects and validates the target's `MaterializeI64` constraint row for pressure rematerialization.

use register_model::{
    PreparedRegisterConstraintCatalog, RegisterInstructionConstraint, RegisterOperandAccess,
    TargetRegisterEnvironmentConstraintKeys,
};

use crate::allocation::PressureRematerializationError;

pub(crate) fn select<'a>(
    constraints: &'a PreparedRegisterConstraintCatalog,
    keys: &TargetRegisterEnvironmentConstraintKeys,
) -> Result<&'a RegisterInstructionConstraint, PressureRematerializationError> {
    let row = register_model::find_register_constraint(
        &constraints.catalog().constraints,
        keys.materialize_i64,
    )
    .ok_or(PressureRematerializationError::MaterializeConstraintMismatch)?;
    let [result] = row.operands.as_slice() else {
        return Err(PressureRematerializationError::MaterializeConstraintMismatch);
    };
    // A rematerialized immediate must be a pure single-`Def` instruction with no
    // fixed view, tie, early clobber, or implicit unit effects so inserting it
    // before a future use cannot clobber live physical units.
    if result.operand != 0
        || result.access != RegisterOperandAccess::Def
        || result.fixed_view.is_some()
        || result.tied_to.is_some()
        || result.early_clobber
        || !row.implicit_uses.is_empty()
        || !row.implicit_defs.is_empty()
        || !row.clobbers.is_empty()
    {
        return Err(PressureRematerializationError::MaterializeConstraintMismatch);
    }
    Ok(row)
}
