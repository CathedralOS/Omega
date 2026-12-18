// Builds `SelectedInstruction` records from target register-constraint catalog
// rows and validates baseline constraint keys and store scratch operands.

use crate::instruction_selection::selection::model::SelectedInstructionError;
use register_model::{
    PreparedRegisterConstraintCatalog, RegisterConstraintKey, RegisterInstructionConstraint,
};
use selected_instructions::{
    SelectedConstraintKeys, SelectedFixedInputConstraint, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind, SelectedInstructionProvenance, SelectedOperand,
    VirtualRegisterId,
};

pub(crate) fn instruction(
    id: SelectedInstructionId,
    kind: SelectedInstructionKind,
    key: RegisterConstraintKey,
    registers: &[VirtualRegisterId],
    provenance: SelectedInstructionProvenance,
    catalog: &PreparedRegisterConstraintCatalog,
) -> Result<SelectedInstruction, SelectedInstructionError> {
    let row = row(catalog, key)?;
    instruction_from_row(id, kind, registers, provenance, row)
}

pub(crate) fn instruction_from_row(
    id: SelectedInstructionId,
    kind: SelectedInstructionKind,
    registers: &[VirtualRegisterId],
    provenance: SelectedInstructionProvenance,
    row: &RegisterInstructionConstraint,
) -> Result<SelectedInstruction, SelectedInstructionError> {
    let key = row.key;
    if row.operands.len() != registers.len() {
        return Err(SelectedInstructionError::MissingConstraint(key));
    }
    Ok(SelectedInstruction {
        id,
        kind,
        constraint: key,
        operands: row
            .operands
            .iter()
            .zip(registers)
            .map(|(constraint, register)| SelectedOperand {
                operand: constraint.operand,
                virtual_register: *register,
                access: constraint.access,
                class: constraint.class,
                fixed_view: constraint.fixed_view,
                tied_to: constraint.tied_to,
                early_clobber: constraint.early_clobber,
            })
            .collect(),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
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

pub(crate) fn fixed_input_constraint(
    machine: semantic_vocabulary::MachineId,
    source_value: semantic_vocabulary::ValueId,
    parameter_index: usize,
    register: target_vocabulary::MachineRegister,
    inputs: &[SelectedFixedInputConstraint],
) -> Option<&SelectedFixedInputConstraint> {
    let mut matches = inputs.iter().filter(|input| {
        input.machine == machine
            && input.source_value == source_value
            && input.parameter_index == parameter_index
            && input.register == register
    });
    // Require a unique match; duplicate fixed-input constraints would make
    // incoming parameter register binding ambiguous.
    let first = matches.next()?;
    matches.next().is_none().then_some(first)
}

pub(crate) fn store_registers(
    instruction: SelectedInstructionId,
    inputs: &[VirtualRegisterId],
    row: &RegisterInstructionConstraint,
    registers: &mut Vec<selected_instructions::VirtualRegister>,
) -> Result<Vec<VirtualRegisterId>, SelectedInstructionError> {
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
    let mut operands = Vec::with_capacity(row.operands.len());
    operands.push(*value);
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
        operands.push(id);
    }
    Ok(operands)
}
