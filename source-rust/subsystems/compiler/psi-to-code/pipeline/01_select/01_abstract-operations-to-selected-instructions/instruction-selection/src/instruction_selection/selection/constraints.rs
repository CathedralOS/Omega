// Builds `SelectedInstruction` records from target register-constraint catalog
// rows and validates baseline constraint keys and store scratch operands.

use crate::instruction_selection::selection::model::SelectedInstructionError;
use register_model::{
    PreparedRegisterConstraintCatalog, RegisterConstraintKey, RegisterInstructionConstraint,
};
use selected_instructions::{
    SelectedConstraintKeys, SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionProvenance, VirtualRegisterId,
};

pub(crate) fn instruction(
    id: SelectedInstructionId,
    kind: SelectedInstructionKind,
    key: RegisterConstraintKey,
    registers: &[VirtualRegisterId],
    provenance: SelectedInstructionProvenance,
    catalog: &PreparedRegisterConstraintCatalog,
) -> Result<SelectedInstruction, SelectedInstructionError> {
    let (constraint_row, units) = row_with_units(catalog, key)?;
    instruction_from_row_with_units(id, kind, registers, provenance, constraint_row, units)
}

pub(crate) fn instruction_from_row(
    id: SelectedInstructionId,
    kind: SelectedInstructionKind,
    registers: &[VirtualRegisterId],
    provenance: SelectedInstructionProvenance,
    row: &RegisterInstructionConstraint,
) -> Result<SelectedInstruction, SelectedInstructionError> {
    let units = register_model::ConstraintUnitLists {
        implicit_uses: selected_instructions::RegisterUnitList::from_slice(&row.implicit_uses),
        implicit_defs: selected_instructions::RegisterUnitList::from_slice(&row.implicit_defs),
        clobbers: selected_instructions::RegisterUnitList::from_slice(&row.clobbers),
    };
    instruction_from_row_with_units(id, kind, registers, provenance, row, units)
}

pub(crate) fn instruction_from_row_with_units(
    id: SelectedInstructionId,
    kind: SelectedInstructionKind,
    registers: &[VirtualRegisterId],
    provenance: SelectedInstructionProvenance,
    row: &RegisterInstructionConstraint,
    units: register_model::ConstraintUnitLists,
) -> Result<SelectedInstruction, SelectedInstructionError> {
    let key = row.key;
    if row.operands.len() != registers.len() {
        return Err(SelectedInstructionError::MissingConstraint(key));
    }
    Ok(SelectedInstruction {
        id,
        kind,
        constraint: key,
        operands: selected_instructions::SelectedOperands::from_row_and_registers(
            &row.operands,
            registers,
        ),
        implicit_uses: units.implicit_uses,
        implicit_defs: units.implicit_defs,
        clobbers: units.clobbers,
        provenance,
    })
}

pub(crate) fn require_key_rows(
    keys: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
) -> Result<(), SelectedInstructionError> {
    for key in [
        keys.materialize_i64,
        keys.copy_i64,
        keys.add_i64,
        keys.add_i64_immediate,
        keys.compare_i64_zero,
        keys.compare_i64,
        keys.conditional_branch,
        keys.jump,
        keys.return_i64,
        keys.return_unit,
    ] {
        row(catalog, key)?;
    }
    Ok(())
}

pub(crate) fn row(
    catalog: &PreparedRegisterConstraintCatalog,
    key: RegisterConstraintKey,
) -> Result<&RegisterInstructionConstraint, SelectedInstructionError> {
    catalog
        .constraint(key)
        .ok_or(SelectedInstructionError::MissingConstraint(key))
}

pub(crate) fn row_with_units(
    catalog: &PreparedRegisterConstraintCatalog,
    key: RegisterConstraintKey,
) -> Result<
    (
        &RegisterInstructionConstraint,
        register_model::ConstraintUnitLists,
    ),
    SelectedInstructionError,
> {
    catalog
        .constraint_with_units(key)
        .ok_or(SelectedInstructionError::MissingConstraint(key))
}

#[derive(Clone, Copy)]
pub(crate) struct InlineStoreOperands {
    items: [VirtualRegisterId; 2],
    len: u8,
}

impl InlineStoreOperands {
    #[inline]
    pub(crate) fn as_slice(&self) -> &[VirtualRegisterId] {
        &self.items[..self.len as usize]
    }
}

pub(crate) fn store_registers(
    instruction: SelectedInstructionId,
    inputs: &[VirtualRegisterId],
    row: &RegisterInstructionConstraint,
    registers: &mut Vec<selected_instructions::VirtualRegister>,
) -> Result<InlineStoreOperands, SelectedInstructionError> {
    use register_model::RegisterOperandAccess;
    let reject = || SelectedInstructionError::MissingConstraint(row.key);
    let [value] = inputs else {
        return Err(reject());
    };
    if !matches!(row.operands.len(), 1 | 2)
        || row.operands[0].operand != 0
        || row.operands[0].access != RegisterOperandAccess::Use
    {
        return Err(reject());
    }
    let mut items = [*value, *value];
    let mut len = 1u8;
    // Some targets require an unpinned early-clobber scratch register on
    // stack-frame stores (for example, to materialize a large displacement).
    if let Some(scratch) = row.operands.get(1) {
        if scratch.operand != 1
            || scratch.access != RegisterOperandAccess::Def
            || !scratch.early_clobber
            || scratch.tied_to.is_some()
            || scratch.fixed_view.is_some()
        {
            return Err(reject());
        }
        let id = crate::instruction_selection::selection::construction::scalar_graph::push_scratch(
            registers,
            scratch.class,
            semantic_vocabulary::IntegerSign::Unsigned,
            instruction,
            scratch.operand,
        )
        .ok_or_else(reject)?;
        items[1] = id;
        len = 2;
    }
    Ok(InlineStoreOperands { items, len })
}
