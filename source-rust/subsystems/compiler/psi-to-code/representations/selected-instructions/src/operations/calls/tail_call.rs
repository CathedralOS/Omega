// Constraint and machine-effect instantiation for sibling tail calls from unit-call catalog rows.

use crate::{
    MachineAlternativeFamily, MachineAlternativeKey, MachineEffectDeclaration,
    MachineEncodedControlEffect, MachineEncodedMemoryEffect, MachineEncodedStackEffect,
    MachineEncodedTrapBehavior, MachineSizeKnowledge,
};
use register_model::{
    RegisterInstructionConstraint, RegisterOperandAccess, ValidatedPhysicalRegisterModel,
};

/// Instantiate the physical register constraint for a sibling tail call from a
/// unit-call catalog row.
///
/// A sibling tail call transfers control directly to the callee (`b` on AArch64,
/// `jmp` on x86-64) after tearing down the caller's frame, so it consumes only
/// the callee's ABI argument registers and never writes the AArch64 link
/// register (`x30`).
pub fn instantiate_constraint(
    base: &RegisterInstructionConstraint,
    physical: &ValidatedPhysicalRegisterModel,
) -> Option<RegisterInstructionConstraint> {
    if base
        .operands
        .iter()
        .any(|operand| operand.access != RegisterOperandAccess::Use || operand.fixed_view.is_none())
    {
        return None;
    }
    let mut constraint = base.clone();
    if physical.model().architecture == target::Architecture::Aarch64 {
        let link_units = &physical.model().view_named("x30")?.units;
        constraint
            .implicit_defs
            .retain(|unit| !link_units.contains(unit));
        constraint
            .clobbers
            .retain(|unit| !link_units.contains(unit));
    }
    Some(constraint)
}

/// Instantiate the per-instruction machine-effect declaration for a sibling
/// tail call from its catalog declaration and stripped register constraint.
pub fn instantiate_declaration(
    base: &MachineEffectDeclaration,
    constraint: &RegisterInstructionConstraint,
    physical: &ValidatedPhysicalRegisterModel,
) -> Option<MachineEffectDeclaration> {
    let mut declaration = base.clone();
    let byte_count = match physical.model().architecture {
        target::Architecture::Aarch64 => 4, // Single `b <rel26>` instruction.
        target::Architecture::X86_64 => 5,  // Single `jmp <rel32>` instruction.
        target::Architecture::Riscv64
        | target::Architecture::Alpha
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => return None,
    };
    declaration
        .map_alternatives(|alternative| {
            alternative.key = MachineAlternativeKey {
                family: MachineAlternativeFamily::TailCall,
                variant: 0,
            };
            alternative.size = MachineSizeKnowledge::ExactBytes(byte_count);
            alternative.encoded.external_operand_reads = constraint.operand_reads();
            alternative.encoded.external_operand_writes = constraint.operand_writes();
            alternative.encoded.implicit_unit_uses = constraint.implicit_uses.clone();
            alternative.encoded.implicit_unit_defs = constraint.implicit_defs.clone();
            alternative.encoded.implicit_unit_clobbers = constraint.clobbers.clone();
            alternative.encoded.memory = MachineEncodedMemoryEffect::NoneV1;
            alternative.encoded.stack = MachineEncodedStackEffect::UnchangedV1;
            alternative.encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
            alternative.encoded.control = MachineEncodedControlEffect::DirectRelativeTailCallV1;
            Ok::<(), ()>(())
        })
        .ok()?;
    Some(declaration)
}
