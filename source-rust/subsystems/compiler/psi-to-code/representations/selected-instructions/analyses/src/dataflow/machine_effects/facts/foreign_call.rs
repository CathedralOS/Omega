// Instantiates per-call-site register constraints and machine-effect declarations for tail calls, indirect calls, suspension crossings, and normalized foreign calls.

use std::borrow::Cow;

use register_model::{
    PreparedRegisterConstraintCatalog, RegisterInstructionConstraint,
    ValidatedPhysicalRegisterModel,
};
use selected_instructions::{
    MachineEffectDeclaration, SelectedFunction, SelectedInstruction, SelectedInstructionKind,
};

use super::MachineEffectError;

pub(super) fn constraint<'catalog>(
    function: &SelectedFunction,
    instruction: &SelectedInstruction,
    record: Option<&selected_instructions::SelectedCallContract>,
    foreign_record: Option<&selected_instructions::SelectedNormalizedForeignCall>,
    physical: &ValidatedPhysicalRegisterModel,
    catalog: &'catalog PreparedRegisterConstraintCatalog,
) -> Result<Cow<'catalog, RegisterInstructionConstraint>, MachineEffectError> {
    let invalid = || MachineEffectError::ConstraintEffectMismatch {
        instruction: instruction.id,
    };
    let base = register_model::find_register_constraint(
        &catalog.catalog().constraints,
        instruction.constraint,
    )
    .ok_or_else(invalid)?;
    if let Some(target) = instruction.kind.call_target() {
        use selected_instructions::calls::{dynamic, private_inputs, tail_call};
        let row = if matches!(instruction.kind, SelectedInstructionKind::TailCall { .. }) {
            record.ok_or_else(invalid)?;
            Cow::Owned(tail_call::instantiate_constraint(base, physical).ok_or_else(invalid)?)
        } else if target.indirect_code_offset().is_some() {
            record.ok_or_else(invalid)?;
            Cow::Owned(dynamic::instantiate_constraint(base, physical).ok_or_else(invalid)?)
        } else {
            Cow::Borrowed(base)
        };
        return if record.is_some_and(|record| record.call.suspension_crossing.is_some()) {
            // A suspension-crossing call appends the private `ActivationOwner`
            // register right after the ordinary `Use` operands; we verify that
            // it still carries the target's fixed owner view and pointer type
            // before augmenting the constraint row.
            let owner = private_inputs::execution_owner(physical).ok_or_else(invalid)?;
            let position = row
                .operands
                .iter()
                .take_while(|operand| operand.access == register_model::RegisterOperandAccess::Use)
                .count();
            let operand = instruction.operands.get(position).ok_or_else(invalid)?;
            let register = function
                .virtual_registers
                .get(operand.virtual_register.0 as usize)
                .ok_or_else(invalid)?;
            if register.id != operand.virtual_register
                || Some(register.scalar_type) != private_inputs::owner_pointer_type(owner)
                || register.definition_site.is_some()
                || register.origin != selected_instructions::VirtualRegisterOrigin::ActivationOwner
                || register.entry_fixed_view != Some(owner.id)
            {
                return Err(invalid());
            }
            Ok(Cow::Owned(
                private_inputs::add(&row, owner, physical).ok_or_else(invalid)?,
            ))
        } else {
            Ok(row)
        };
    }
    if !matches!(
        instruction.kind,
        SelectedInstructionKind::NormalizedForeignCall { .. }
    ) {
        return Ok(Cow::Borrowed(base));
    }
    let record = foreign_record.ok_or_else(invalid)?;
    let row = selected_instructions::calls::constraints::instantiate_foreign_call_constraint(
        &record.call,
        base,
        physical,
        |register| register_environment::fixed_register_view(physical, register),
    )
    .ok_or_else(invalid)?;
    Ok(Cow::Owned(row))
}

pub(super) fn declaration<'catalog>(
    instruction: &SelectedInstruction,
    record: Option<&selected_instructions::SelectedCallContract>,
    foreign_record: Option<&selected_instructions::SelectedNormalizedForeignCall>,
    physical: &ValidatedPhysicalRegisterModel,
    constraint: &RegisterInstructionConstraint,
    base: &'catalog MachineEffectDeclaration,
) -> Result<Cow<'catalog, MachineEffectDeclaration>, MachineEffectError> {
    let invalid = || MachineEffectError::ConstraintEffectMismatch {
        instruction: instruction.id,
    };
    if let Some(target) = instruction.kind.call_target() {
        use selected_instructions::calls::{dynamic, private_inputs, tail_call};
        let mut declaration =
            if matches!(instruction.kind, SelectedInstructionKind::TailCall { .. }) {
                record.ok_or_else(invalid)?;
                Cow::Owned(
                    tail_call::instantiate_declaration(base, constraint, physical)
                        .ok_or_else(invalid)?,
                )
            } else if target.indirect_code_offset().is_some() {
                record.ok_or_else(invalid)?;
                Cow::Owned(
                    dynamic::instantiate_declaration(base, constraint, physical)
                        .ok_or_else(invalid)?,
                )
            } else {
                Cow::Borrowed(base)
            };
        if record.is_some_and(|record| record.call.suspension_crossing.is_some()) {
            declaration.to_mut().map_alternatives(|alternative| {
                alternative.encoded =
                    private_inputs::with_owner_effects(&alternative.encoded).ok_or_else(invalid)?;
                Ok(())
            })?;
        }
        return Ok(declaration);
    }
    if !matches!(
        instruction.kind,
        SelectedInstructionKind::NormalizedForeignCall { .. }
    ) {
        return Ok(Cow::Borrowed(base));
    }
    let record = foreign_record.ok_or_else(invalid)?;
    let declaration = match physical.model().architecture {
        target::Architecture::Aarch64 => {
            target_aarch64::aarch64_normalized_foreign_call_declaration(record, constraint)
        }
        target::Architecture::X86_64 => {
            target_x86_64::x86_64_normalized_foreign_call_declaration(record, constraint)
        }
        target::Architecture::Riscv64
        | target::Architecture::Alpha
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => None,
    }
    .ok_or_else(invalid)?;
    if declaration.semantic != base.semantic || declaration.constraint != base.constraint {
        return Err(invalid());
    }
    Ok(Cow::Owned(declaration))
}
