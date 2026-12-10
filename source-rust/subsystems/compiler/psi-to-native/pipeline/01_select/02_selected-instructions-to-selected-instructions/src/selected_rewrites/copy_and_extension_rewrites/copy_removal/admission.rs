use optimization_core::OptimizationWorkBudget;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::RegisterOperandAccess;
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedBlock, SelectedBlockId,
    SelectedCasePayloadTransport, SelectedFunction, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind, SelectedMemoryAccessRole, SelectedStructuralTransport,
    SelectedSuccessor, SelectedTerminator, SelectedValueTransport, VirtualRegisterId,
    VirtualRegisterOrigin, terminator_instruction_mut,
};

use super::CopyRemovalError;
use crate::selected_rewrites::ValidatedSelectedAnalysis;
use crate::selected_rewrites::rewrites::block_edges::{
    block_instructions, local_slot_mentions, member_position, successor_mentions,
    terminator_successors,
};

pub(crate) struct Admission<'source> {
    pub function: &'source SelectedFunction,
    pub block_index: usize,
    pub block: SelectedBlockId,
    pub copy_index: usize,
    pub input: VirtualRegisterId,
    pub register_index: usize,
    pub uses: Vec<CopyUse>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct CopyUse {
    pub position: usize,
    pub operand: usize,
}

fn block_instruction_mut(
    block: &mut SelectedBlock,
    position: usize,
) -> Option<&mut SelectedInstruction> {
    if position == block.instructions.len() {
        Some(terminator_instruction_mut(&mut block.terminator))
    } else {
        block.instructions.get_mut(position)
    }
}

fn frame_slot_mentions(slot: FrameStorageSlotId, register: VirtualRegisterId) -> bool {
    match slot {
        FrameStorageSlotId::Local(slot) => local_slot_mentions(slot, register),
        FrameStorageSlotId::ActivationBase
        | FrameStorageSlotId::Incoming { .. }
        | FrameStorageSlotId::Outgoing(_) => false,
    }
}

fn instruction_slot_mentions(
    instruction: &SelectedInstruction,
    register: VirtualRegisterId,
) -> bool {
    match instruction.kind.slot_ref() {
        Some(selected_instructions::InstructionSlotRef::Frame(access)) => {
            frame_slot_mentions(access.slot, register)
        }
        Some(selected_instructions::InstructionSlotRef::DedicatedLocal { slot, .. }) => {
            local_slot_mentions(slot, register)
        }
        None => false,
    }
}

fn origin_mentions(
    origin: VirtualRegisterOrigin,
    instruction: SelectedInstructionId,
    register: VirtualRegisterId,
) -> bool {
    use VirtualRegisterOrigin::*;
    match origin {
        InstructionScratch {
            instruction: id, ..
        }
        | StructuralObservation {
            instruction: id, ..
        }
        | ScalarAbiAddress {
            instruction: id, ..
        }
        | AbiTransport {
            instruction: id, ..
        }
        | InstructionResult {
            instruction: id, ..
        } => id == instruction,
        SpillAddress {
            instruction: id,
            register: subject,
        } => id == instruction || subject == register,
        ActivationOwner
        | StructuralParameter { .. }
        | EntryParameter { .. }
        | BlockParameter { .. } => false,
    }
}

pub(crate) fn admit<'source>(
    source: &'source impl ValidatedSelectedAnalysis,
    function_index: usize,
    copy: SelectedInstructionId,
    environment: &'source ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
) -> Result<Admission<'source>, CopyRemovalError> {
    let (plan, function) = crate::selected_rewrites::rewrites::plan_function(
        source,
        function_index,
        environment,
        || CopyRemovalError::SourceMismatch,
    )?;
    let (block_index, copy_index) =
        member_position(function, copy).ok_or(CopyRemovalError::SourceMismatch)?;
    let block = &function.blocks[block_index];
    let copy_instruction = &block.instructions[copy_index];
    if copy_instruction.kind != SelectedInstructionKind::CopyI64 {
        return Err(CopyRemovalError::UnsupportedInstruction);
    }
    let Some((input_operand, output_operand)) = crate::selected_rewrites::rewrites::carrier_pair(
        copy_instruction,
        RegisterOperandAccess::Def,
    ) else {
        return Err(CopyRemovalError::UnsupportedInstruction);
    };
    let input = input_operand.virtual_register;
    let output = output_operand.virtual_register;
    if input == output {
        return Err(CopyRemovalError::UnsupportedRegister);
    }
    let register_index = function
        .virtual_registers
        .iter()
        .position(|register| register.id == output)
        .ok_or(CopyRemovalError::UnsupportedRegister)?;
    let output_register = &function.virtual_registers[register_index];
    let input_register = function
        .virtual_register(input)
        .ok_or(CopyRemovalError::UnsupportedRegister)?;
    let copy_defined = match output_register.origin {
        VirtualRegisterOrigin::InstructionResult { instruction, .. } => instruction == copy,
        VirtualRegisterOrigin::InstructionScratch {
            instruction,
            operand,
        } => instruction == copy && operand == 1,
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::EntryParameter { .. }
        | VirtualRegisterOrigin::StructuralParameter { .. }
        | VirtualRegisterOrigin::BlockParameter { .. }
        | VirtualRegisterOrigin::StructuralObservation { .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { .. }
        | VirtualRegisterOrigin::SpillAddress { .. }
        | VirtualRegisterOrigin::AbiTransport { .. } => false,
    };
    if !copy_defined
        || output_register.entry_fixed_view.is_some()
        || output_register.scalar_type != input_register.scalar_type
        || output_register.class != input_register.class
    {
        return Err(CopyRemovalError::UnsupportedRegister);
    }
    let row = environment
        .constraint(copy_instruction.constraint)
        .ok_or(CopyRemovalError::ConstraintMismatch)?;
    if !crate::selected_rewrites::rewrites::declares_pair(
        row,
        RegisterOperandAccess::Use,
        RegisterOperandAccess::Def,
    ) || row.operands[0].class != input_register.class
        || row.operands[1].class != output_register.class
    {
        return Err(CopyRemovalError::ConstraintMismatch);
    }
    if function.call(copy).is_some()
        || function.memory_access(copy).is_some()
        || crate::selected_rewrites::rewrites::belongs_to_normalized_foreign_call(
            function,
            copy_instruction,
        )
    {
        return Err(CopyRemovalError::UnsupportedInstruction);
    }
    if function
        .local_storage_slots
        .iter()
        .any(|slot| local_slot_mentions(slot.id, output))
        || function
            .memory_accesses
            .iter()
            .any(|access| match access.role {
                SelectedMemoryAccessRole::ReadLocal { slot }
                | SelectedMemoryAccessRole::WriteLocal { slot }
                | SelectedMemoryAccessRole::AddressLocal { slot } => {
                    local_slot_mentions(slot, output)
                }
                SelectedMemoryAccessRole::ReadReturnedView { .. }
                | SelectedMemoryAccessRole::ReadByteSpan { .. }
                | SelectedMemoryAccessRole::WriteByteSpan { .. }
                | SelectedMemoryAccessRole::WriteByteSequence { .. }
                | SelectedMemoryAccessRole::ReadByteSequence { .. }
                | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
                | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
                | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
                | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
                | SelectedMemoryAccessRole::ReadElementView { .. }
                | SelectedMemoryAccessRole::WriteElementView { .. }
                | SelectedMemoryAccessRole::ReadPlace
                | SelectedMemoryAccessRole::WritePlace
                | SelectedMemoryAccessRole::ReadBacking
                | SelectedMemoryAccessRole::WriteBacking
                | SelectedMemoryAccessRole::ReadBackingSpan
                | SelectedMemoryAccessRole::WriteBackingSpan
                | SelectedMemoryAccessRole::WriteOutgoing { .. }
                | SelectedMemoryAccessRole::AddressOutgoing { .. } => false,
            })
        || function
            .virtual_registers
            .iter()
            .enumerate()
            .any(|(index, register)| {
                index != register_index && origin_mentions(register.origin, copy, output)
            })
    {
        return Err(CopyRemovalError::UnsupportedUse);
    }
    let mut uses = Vec::new();
    for (current_index, current) in function.blocks.iter().enumerate() {
        for (position, instruction) in block_instructions(current).enumerate() {
            if instruction_slot_mentions(instruction, output) {
                return Err(CopyRemovalError::UnsupportedUse);
            }
            for (operand_index, operand) in instruction.operands.iter().enumerate() {
                if operand.virtual_register != output {
                    continue;
                }
                if instruction.id == copy {
                    continue;
                }
                if current_index != block_index
                    || position <= copy_index
                    || operand.access != RegisterOperandAccess::Use
                    || operand.fixed_view.is_some()
                    || operand.tied_to.is_some()
                    || operand.early_clobber
                    || operand.class != input_register.class
                {
                    return Err(CopyRemovalError::UnsupportedUse);
                }
                uses.push(CopyUse {
                    position,
                    operand: operand_index,
                });
            }
        }
        if terminator_successors(&current.terminator)
            .into_iter()
            .any(|successor| successor_mentions(successor, output))
        {
            return Err(CopyRemovalError::UnsupportedUse);
        }
    }
    if uses.is_empty() {
        return Err(CopyRemovalError::UnsupportedUse);
    }
    let last = uses.last().map(|site| site.position).unwrap_or(0);
    for instruction in &block.instructions[copy_index + 1..last] {
        if instruction.operands.iter().any(|operand| {
            operand.access != RegisterOperandAccess::Use && operand.virtual_register == input
        }) {
            return Err(CopyRemovalError::UnsupportedUse);
        }
    }
    let steps = super::copy_scan(plan, function).ok_or(CopyRemovalError::IdentityOverflow)?;
    crate::selected_rewrites::rewrites::charge_steps(
        steps,
        budget,
        || CopyRemovalError::IdentityOverflow,
        || CopyRemovalError::WorkBudgetExceeded,
    )?;
    Ok(Admission {
        function,
        block_index,
        block: block.id,
        copy_index,
        input,
        register_index,
        uses,
    })
}

pub(crate) fn apply(
    admitted: &Admission<'_>,
    function: &mut SelectedFunction,
) -> Result<(), CopyRemovalError> {
    let contracts = std::sync::Arc::make_mut(&mut function.contracts);
    let block = function
        .blocks
        .get_mut(admitted.block_index)
        .ok_or(CopyRemovalError::SourceMismatch)?;
    if block.id != admitted.block {
        return Err(CopyRemovalError::SourceMismatch);
    }
    let removed_register = contracts
        .virtual_registers
        .get(admitted.register_index)
        .map(|register| register.id)
        .ok_or(CopyRemovalError::SourceMismatch)?;
    for site in &admitted.uses {
        block_instruction_mut(block, site.position)
            .and_then(|instruction| instruction.operands.get_mut(site.operand))
            .ok_or(CopyRemovalError::SourceMismatch)?
            .virtual_register = admitted.input;
    }
    contracts.boundary_settlements = super::super::shifted_boundary_settlements(
        admitted.function,
        admitted.block,
        admitted.copy_index,
        || CopyRemovalError::SourceMismatch,
        || CopyRemovalError::IdentityOverflow,
    )?;
    block.instructions.remove(admitted.copy_index);
    contracts.virtual_registers.remove(admitted.register_index);
    redensify(function, removed_register)
}

fn redensify(
    function: &mut SelectedFunction,
    removed_register: VirtualRegisterId,
) -> Result<(), CopyRemovalError> {
    for access in &mut function.memory_accesses {
        match &mut access.role {
            SelectedMemoryAccessRole::ReadLocal { slot }
            | SelectedMemoryAccessRole::WriteLocal { slot }
            | SelectedMemoryAccessRole::AddressLocal { slot } => {
                lower_local_slot(slot, removed_register)?;
            }
            SelectedMemoryAccessRole::ReadReturnedView { .. }
            | SelectedMemoryAccessRole::ReadByteSpan { .. }
            | SelectedMemoryAccessRole::WriteByteSpan { .. }
            | SelectedMemoryAccessRole::WriteByteSequence { .. }
            | SelectedMemoryAccessRole::ReadByteSequence { .. }
            | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
            | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
            | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::ReadElementView { .. }
            | SelectedMemoryAccessRole::WriteElementView { .. }
            | SelectedMemoryAccessRole::ReadPlace
            | SelectedMemoryAccessRole::WritePlace
            | SelectedMemoryAccessRole::ReadBacking
            | SelectedMemoryAccessRole::WriteBacking
            | SelectedMemoryAccessRole::ReadBackingSpan
            | SelectedMemoryAccessRole::WriteBackingSpan
            | SelectedMemoryAccessRole::WriteOutgoing { .. }
            | SelectedMemoryAccessRole::AddressOutgoing { .. } => {}
        }
    }
    for slot in &mut function.local_storage_slots {
        lower_local_slot(&mut slot.id, removed_register)?;
    }
    for register in &mut function.virtual_registers {
        register.id = lower_register(register.id, removed_register)?;
        if let VirtualRegisterOrigin::SpillAddress {
            register: subject, ..
        } = &mut register.origin
        {
            *subject = lower_register(*subject, removed_register)?;
        }
    }
    for block in &mut function.blocks {
        for instruction in block_instructions_mut(block) {
            lower_selected_instruction(instruction, removed_register)?;
        }
        try_for_each_successor_mut(&mut block.terminator, |successor| {
            lower_successor(successor, removed_register)
        })?;
    }
    Ok(())
}

fn block_instructions_mut(
    block: &mut SelectedBlock,
) -> impl Iterator<Item = &mut SelectedInstruction> {
    block
        .instructions
        .iter_mut()
        .chain(std::iter::once(terminator_instruction_mut(
            &mut block.terminator,
        )))
}

fn try_for_each_successor_mut(
    terminator: &mut SelectedTerminator,
    mut visit: impl FnMut(&mut SelectedSuccessor) -> Result<(), CopyRemovalError>,
) -> Result<(), CopyRemovalError> {
    match terminator {
        SelectedTerminator::Jump { successor, .. } => visit(successor),
        SelectedTerminator::ConditionalBranch {
            when_nonzero,
            when_zero,
            ..
        } => {
            visit(when_nonzero)?;
            visit(when_zero)
        }
        SelectedTerminator::ConditionalBranchZero {
            when_zero,
            when_nonzero,
            ..
        } => {
            visit(when_zero)?;
            visit(when_nonzero)
        }
        selected_instructions::conditional_branch_less_pair_pattern!(
            when_less,
            when_not_less,
            ..
        ) => {
            visit(when_less)?;
            visit(when_not_less)
        }
        selected_instructions::conditional_branch_greater_or_equal_pair_pattern!(
            when_not_less,
            when_less,
            ..
        ) => {
            visit(when_not_less)?;
            visit(when_less)
        }
        SelectedTerminator::ConditionalBranchU64LessOrEqual {
            when_less_or_equal,
            when_greater,
            ..
        } => {
            visit(when_less_or_equal)?;
            visit(when_greater)
        }
        SelectedTerminator::ConditionalBranchU64GreaterThan {
            when_greater,
            when_less_or_equal,
            ..
        } => {
            visit(when_greater)?;
            visit(when_less_or_equal)
        }
        selected_instructions::terminator_no_successor_pattern!(..) => Ok(()),
    }
}

fn lower_selected_instruction(
    instruction: &mut SelectedInstruction,
    removed_register: VirtualRegisterId,
) -> Result<(), CopyRemovalError> {
    for operand in &mut instruction.operands {
        operand.virtual_register = lower_register(operand.virtual_register, removed_register)?;
    }
    instruction.kind.try_visit_slots_mut(
        |slot, _, _| lower_frame_slot(slot, removed_register),
        |slot, _| lower_local_slot(slot, removed_register),
    )
}

fn lower_successor(
    successor: &mut SelectedSuccessor,
    removed_register: VirtualRegisterId,
) -> Result<(), CopyRemovalError> {
    for binding in &mut successor.bindings {
        if let SelectedValueTransport::Registers {
            argument,
            parameter,
        } = &mut binding.transport
        {
            *argument = lower_register(*argument, removed_register)?;
            *parameter = lower_register(*parameter, removed_register)?;
        }
    }
    for binding in &mut successor.structural_bindings {
        match &mut binding.transport {
            SelectedStructuralTransport::WholeValue {
                argument,
                destination,
                ..
            } => {
                *argument = lower_register(*argument, removed_register)?;
                lower_local_slot(destination, removed_register)?;
            }
            SelectedStructuralTransport::ScalarReference {
                base, destination, ..
            }
            | SelectedStructuralTransport::Address {
                base, destination, ..
            } => {
                match base {
                    selected_instructions::SelectedAddressBase::Register(argument) => {
                        *argument = lower_register(*argument, removed_register)?;
                    }
                    selected_instructions::SelectedAddressBase::Local(slot) => {
                        lower_local_slot(slot, removed_register)?;
                    }
                }
                lower_local_slot(destination, removed_register)?;
            }
            SelectedStructuralTransport::Unused => {}
        }
    }
    if let Some(case) = &mut successor.structural_case {
        match &mut case.source {
            selected_instructions::SelectedCaseDispatchSource::Local { slot } => {
                lower_local_slot(slot, removed_register)?;
            }
            selected_instructions::SelectedCaseDispatchSource::Borrowed { .. } => {}
        }
        for payload in &mut case.payloads {
            match &mut payload.transport {
                SelectedCasePayloadTransport::Unmaterialized { parameter } => {
                    *parameter = lower_register(*parameter, removed_register)?;
                }
                SelectedCasePayloadTransport::Registers {
                    argument,
                    parameter,
                } => {
                    *argument = lower_register(*argument, removed_register)?;
                    *parameter = lower_register(*parameter, removed_register)?;
                }
                SelectedCasePayloadTransport::Unused => {}
            }
        }
    }
    Ok(())
}

fn lower_local_slot(
    slot: &mut LocalStorageSlotId,
    removed_register: VirtualRegisterId,
) -> Result<(), CopyRemovalError> {
    if let LocalStorageSlotId::Spill { register } = slot {
        *register = lower_register(*register, removed_register)?;
    }
    Ok(())
}

fn lower_frame_slot(
    slot: &mut FrameStorageSlotId,
    removed_register: VirtualRegisterId,
) -> Result<(), CopyRemovalError> {
    if let FrameStorageSlotId::Local(slot) = slot {
        lower_local_slot(slot, removed_register)?;
    }
    Ok(())
}

fn lower_register(
    id: VirtualRegisterId,
    removed: VirtualRegisterId,
) -> Result<VirtualRegisterId, CopyRemovalError> {
    if id == removed {
        return Err(CopyRemovalError::SourceMismatch);
    }
    Ok(VirtualRegisterId(if id.0 > removed.0 {
        id.0.checked_sub(1)
            .ok_or(CopyRemovalError::IdentityOverflow)?
    } else {
        id.0
    }))
}
