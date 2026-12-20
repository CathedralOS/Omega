// Dynamic callable-dispatch helpers: selector register choice, constraint patching, and encoded table-call effects.

use crate::{
    MachineEffectDeclaration, MachineEncodedControlEffect, MachineEncodedMemoryEffect,
    MachineEncodedTrapBehavior, MachineMemoryEffect, MachineSizeKnowledge, MachineTrapBehavior,
    SelectedCallTarget, SelectedFunction, SelectedInstruction,
};
use register_model::{
    RegisterInstructionConstraint, RegisterOperandAccess, ValidatedPhysicalRegisterModel,
};

pub fn call_record<'function>(
    function: &'function SelectedFunction,
    instruction: &SelectedInstruction,
) -> Option<&'function crate::SelectedCallContract> {
    let target = instruction.kind.call_target()?;
    let mut records = function
        .calls
        .iter()
        .filter(|record| record.instruction == instruction.id);
    let record = records.next()?;
    (records.next().is_none() && SelectedCallTarget::from_native(record.call.target) == target)
        .then_some(record)
}

// Pick the architecture's intra-procedure scratch register to carry the
// descriptor pointer into the indirect table-call sequence without clobbering
// ABI argument registers.
pub fn selector(
    physical: &ValidatedPhysicalRegisterModel,
) -> Option<&register_model::RegisterView> {
    let name = match physical.model().architecture {
        target::Architecture::Aarch64 => "x16",
        target::Architecture::X86_64 => "r11",
        target::Architecture::Riscv64
        | target::Architecture::Alpha
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => return None,
    };
    physical.model().view_named(name)
}

pub fn instantiate_constraint(
    base: &RegisterInstructionConstraint,
    physical: &ValidatedPhysicalRegisterModel,
) -> Option<RegisterInstructionConstraint> {
    // The x86-64 dispatch sequence uses r10 for the code offset before
    // loading the target into r11. Adding the selector already checks r11.
    if physical.model().architecture == target::Architecture::X86_64 {
        let offset = physical.model().view_named("r10")?;
        for operand in &base.operands {
            if physical
                .model()
                .view(operand.fixed_view?)?
                .footprints_overlap(offset)
            {
                return None;
            }
        }
    }
    super::private_inputs::add(base, selector(physical)?, physical)
}

pub fn instantiate_declaration(
    base: &MachineEffectDeclaration,
    constraint: &RegisterInstructionConstraint,
    physical: &ValidatedPhysicalRegisterModel,
) -> Option<MachineEffectDeclaration> {
    let mut declaration = base.clone();
    let inputs = constraint
        .operands
        .iter()
        .take_while(|operand| operand.access == RegisterOperandAccess::Use)
        .count();
    inputs.checked_sub(1)?;
    declaration.memory = MachineMemoryEffect::ReadPointerV1;
    declaration.trap = MachineTrapBehavior::MayArchitecturalFaultV1;
    declaration
        .map_alternatives(|alternative| {
            // Variant 1 distinguishes dynamic indirect dispatch from direct call variant 0.
            alternative.key.variant = 1;
            alternative.size =
                MachineSizeKnowledge::ExactBytes(match physical.model().architecture {
                    // Exact emitted byte lengths of the indirect table-call/trap sequences.
                    target::Architecture::Aarch64 => 36,
                    target::Architecture::X86_64 => 24,
                    target::Architecture::Riscv64
                    | target::Architecture::Alpha
                    | target::Architecture::Wasm32
                    | target::Architecture::Wasm64 => return Err(()),
                });
            alternative.encoded =
                encoded_effects(&alternative.encoded, physical.model().architecture).ok_or(())?;
            Ok::<(), ()>(())
        })
        .ok()?;
    Some(declaration)
}

pub fn encoded_effects(
    base: &crate::MachineEncodedEffects,
    architecture: target::Architecture,
) -> Option<crate::MachineEncodedEffects> {
    // Inserting the selector at the end of the read prefix shifts every output operand index by 1.
    let position = u16::try_from(base.external_operand_reads.len()).ok()?;
    let mut effects = base.clone();
    effects.external_operand_reads.push(position);
    for output in &mut effects.external_operand_writes {
        *output = output.checked_add(1)?;
    }
    effects.memory = MachineEncodedMemoryEffect::ReadPointerV1 {
        pointer_operand: position,
        byte_count: 8, // One 64-bit code pointer loaded from descriptor offset 0.
    };
    effects.control = MachineEncodedControlEffect::IndirectTableCallOrTrapV1;
    effects.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
    let _ = architecture;
    Some(effects)
}
