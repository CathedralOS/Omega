// Support module for `copy_removal`: validates same-block `CopyI64` removal
// (including same-home interference across tied operands and edge bindings)
// and rewrites the function in place, redensifying virtual register IDs.

use crate::selected_rewrites::successors::terminator_successors;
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
};

pub(crate) struct Admission<'source> {
    pub function: &'source SelectedFunction,
    pub block_index: usize, // Block containing the copy and all of its admitted uses.
    pub block: SelectedBlockId,
    pub copy_index: usize, // Instruction index of the `CopyI64` to remove.
    pub input: VirtualRegisterId, // Source register substituted into every admitted use.
    pub register_index: usize, // Index of the dead copy-output vreg in `virtual_registers`.
    pub uses: Vec<CopyUse>, // Sorted in-block uses after `copy_index` (may include the terminator).
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct CopyUse {
    pub position: usize, // Instruction index within `block`, or `block.instructions.len()` for the terminator.
    pub operand: usize,  // Operand index within that instruction.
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

fn home_root(parents: &mut [usize], register: VirtualRegisterId) -> usize {
    let mut root = register.0 as usize;
    while parents[root] != root {
        parents[root] = parents[parents[root]];
        root = parents[root];
    }
    root
}

fn share_home(parents: &mut [usize], left: VirtualRegisterId, right: VirtualRegisterId) {
    let left = home_root(parents, left);
    let right = home_root(parents, right);
    parents[right] = left;
}

// Transport bindings and tied operands constrain distinct virtual registers to
// the same home. Include every binding here, even if later liveness drops it.
fn same_home_parents(function: &SelectedFunction) -> Vec<usize> {
    let mut parents: Vec<_> = (0..function.virtual_registers.len()).collect();
    for block in &function.blocks {
        for successor in terminator_successors(&block.terminator) {
            for binding in &successor.bindings {
                if let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                {
                    share_home(&mut parents, argument, parameter);
                }
            }
            if let Some(case) = &successor.structural_case {
                for payload in &case.payloads {
                    if let SelectedCasePayloadTransport::Registers {
                        argument,
                        parameter,
                    } = payload.transport
                    {
                        share_home(&mut parents, argument, parameter);
                    }
                }
            }
        }
        for instruction in block_instructions(block) {
            for operand in &instruction.operands {
                if let Some(tied) = operand.tied_to {
                    share_home(
                        &mut parents,
                        operand.virtual_register,
                        instruction.operands[usize::from(tied)].virtual_register,
                    );
                }
            }
        }
    }
    parents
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
        || copy_instruction.provenance.has_any_obligations()
        || !copy_instruction.provenance.edges.is_empty()
        || copy_instruction.provenance.work.iter().any(|settlement| {
            matches!(
                settlement.site,
                operation_evidence::provenance::PsiProvenance::Edge(_)
            )
        })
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
    let source_value_of = |origin: VirtualRegisterOrigin| match origin {
        VirtualRegisterOrigin::EntryParameter { source_value, .. }
        | VirtualRegisterOrigin::BlockParameter { source_value, .. }
        | VirtualRegisterOrigin::InstructionResult { source_value, .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { source_value, .. } => Some(source_value),
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::InstructionScratch { .. }
        | VirtualRegisterOrigin::StructuralObservation { .. }
        | VirtualRegisterOrigin::SpillAddress { .. }
        | VirtualRegisterOrigin::StructuralParameter { .. }
        | VirtualRegisterOrigin::AbiTransport { .. } => None,
    };
    let output_source_value = source_value_of(function.virtual_registers[register_index].origin);
    let input_source_value = source_value_of(input_register.origin);
    let preserves_exact_source_value =
        output_source_value.is_none() || output_source_value == input_source_value;
    let mut uses = Vec::new();
    for (current_index, current) in function.blocks.iter().enumerate() {
        for (position, instruction) in block_instructions(current).enumerate() {
            if instruction_slot_mentions(instruction, output) {
                return Err(CopyRemovalError::UnsupportedUse);
            }
            let is_exact_arithmetic = matches!(
                instruction.kind,
                SelectedInstructionKind::ExactAddI64 { .. }
                    | SelectedInstructionKind::ExactSubtractI64 { .. }
                    | SelectedInstructionKind::ExactMultiplyI64 { .. }
                    | SelectedInstructionKind::ExactAddI64Immediate { .. }
                    | SelectedInstructionKind::ExactSubtractI64Immediate { .. }
                    | SelectedInstructionKind::ExactMultiplyI64Immediate { .. }
                    | SelectedInstructionKind::ExactDivideU64 { .. }
                    | SelectedInstructionKind::ExactDivideI64 { .. }
                    | SelectedInstructionKind::ExactRemainderU64 { .. }
                    | SelectedInstructionKind::ExactRemainderI64 { .. }
                    | SelectedInstructionKind::ExactShiftLeftI64 { .. }
                    | SelectedInstructionKind::ExactShiftRightI64 { .. }
                    | SelectedInstructionKind::ExactShiftRightU64 { .. }
            );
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
                    || (is_exact_arithmetic && !preserves_exact_source_value)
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
    let mut intervening_definitions = block.instructions[copy_index + 1..last]
        .iter()
        .flat_map(|instruction| &instruction.operands)
        .filter(|operand| operand.access.writes())
        .map(|operand| operand.virtual_register)
        .peekable();
    if intervening_definitions.peek().is_some() {
        let mut parents = same_home_parents(function);
        let input_home = home_root(&mut parents, input);
        if intervening_definitions
            .any(|definition| home_root(&mut parents, definition) == input_home)
        {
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
            selected_instructions::SelectedCaseDispatchSource::Borrowed { pointer, .. } => {
                *pointer = lower_register(*pointer, removed_register)?;
            }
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::selected_rewrites::test_support::caller_and_callee;
    use operation_operands::values::ValueBinding;
    use register_environment::baseline_target_register_environment;
    use selected_instruction_analyses::rewriting::instruction;
    use selected_instructions::{
        SelectedBlockOrigin, SelectedProgram, SelectedSuccessorRole, SelectedValueBinding,
    };
    use semantic_vocabulary::ValueId;
    use std::sync::Arc;

    fn swapping_edge(environment: &ValidatedTargetRegisterEnvironment) -> SelectedFunction {
        let copy_row = environment
            .constraint(environment.selected_keys().copy_i64)
            .unwrap();
        let mut function = caller_and_callee(environment).caller;
        function.calls.clear();

        let header = function.blocks[1].id;
        let value = |index| ValueId::new(index + 1).unwrap();
        for (index, register) in function.virtual_registers.iter_mut().enumerate() {
            register.entry_fixed_view = None;
            register.origin = VirtualRegisterOrigin::BlockParameter {
                block: header,
                parameter_index: index,
                source_value: value(index as u64),
            };
        }
        let copies = [(0, 2), (1, 3), (2, 4), (3, 5)];
        for (index, &(_, output)) in copies.iter().enumerate() {
            let mut register = function.virtual_registers[0].clone();
            register.id = VirtualRegisterId(output);
            register.origin = VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(index as u32),
                source_value: value(u64::from(output)),
            };
            function.virtual_registers.push(register);
        }
        function.blocks[0].instructions = copies
            .into_iter()
            .enumerate()
            .map(|(index, (input, output))| {
                instruction(
                    SelectedInstructionId(index as u32),
                    SelectedInstructionKind::CopyI64,
                    copy_row,
                    &[VirtualRegisterId(input), VirtualRegisterId(output)],
                )
            })
            .collect();

        let scalar_type = function.virtual_registers[0].scalar_type;
        let block = &mut function.blocks[0];
        let SelectedTerminator::Jump {
            instruction,
            successor,
        } = &mut block.terminator
        else {
            panic!("expected the fixture's jump");
        };
        instruction.id = SelectedInstructionId(4);
        successor.role = SelectedSuccessorRole::EdgeTransferContinuation;
        block.origin = SelectedBlockOrigin::EdgeTransfer {
            edge: successor.psi_edge.unwrap(),
            target: successor.source_target,
        };
        successor.bindings = [(5, 0), (4, 1)]
            .into_iter()
            .map(|(argument, parameter)| SelectedValueBinding {
                semantic: ValueBinding {
                    argument: value(u64::from(argument)),
                    parameter: value(u64::from(parameter)),
                    scalar_type,
                },
                transport: SelectedValueTransport::Registers {
                    argument: VirtualRegisterId(argument),
                    parameter: VirtualRegisterId(parameter),
                },
            })
            .collect();
        terminator_instruction_mut(&mut function.blocks[1].terminator).id =
            SelectedInstructionId(5);
        function
    }

    #[test]
    fn retains_a_snapshot_across_a_write_to_its_loop_parameter_home() {
        let environment =
            baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
        let function = swapping_edge(&environment);
        let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
        plan.target = environment.target();
        plan.entry = function.machine;
        plan.functions = vec![function].into();
        let program = SelectedProgram {
            work_schedule: plan.work_schedule,
            plan: Arc::new(plan),
            optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([1; 32]),
        };
        let budget = OptimizationWorkBudget::new(1, 1, 1000, 1, 1).unwrap();
        let remove = |copy| {
            super::super::remove_selected_copy(
                &program,
                0,
                SelectedInstructionId(copy),
                &environment,
                budget,
            )
        };
        assert!(remove(0).is_ok());
        assert!(matches!(remove(1), Err(CopyRemovalError::UnsupportedUse)));
    }

    #[test]
    fn aegraph_consumes_loop_parameter_values_before_writing_their_homes() {
        let environment =
            baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
        let mut function = swapping_edge(&environment);
        let gpr = function.virtual_registers[0].class;
        crate::aegraph::optimize_function_aegraph(
            &mut function,
            &environment,
            &environment.selected_keys(),
            gpr,
            None,
        );
        let block = &function.blocks[0];
        let SelectedTerminator::Jump { successor, .. } = &block.terminator else {
            panic!("expected the loop-transfer jump");
        };
        for binding in &successor.bindings {
            let SelectedValueTransport::Registers {
                argument,
                parameter,
            } = binding.transport
            else {
                panic!("expected a loop-carried register");
            };
            let read = block.instructions.iter().rposition(|inst| {
                inst.operands
                    .iter()
                    .any(|operand| operand.access.reads() && operand.virtual_register == parameter)
            });
            let write = block.instructions.iter().position(|inst| {
                inst.operands
                    .iter()
                    .any(|operand| operand.access.writes() && operand.virtual_register == argument)
            });
            assert!(read.unwrap() < write.unwrap());
        }
    }

    #[test]
    fn copy_removal_protects_and_renumbers_borrowed_case_dispatch_pointer() {
        let environment =
            baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
        let copy_row = environment
            .constraint(environment.selected_keys().copy_i64)
            .unwrap();
        let mut function = swapping_edge(&environment);
        let value = |index| ValueId::new(index + 1).unwrap();

        // Add v6 = copy(v0) (inst 4) and v7 = copy(v6) (inst 5), and attach
        // Borrowed { pointer: v6 } on the jump successor.
        // Without Borrowed-pointer tracking, removing inst 4 would succeed
        // because v6 has an in-block use at inst 5.
        for (instruction_id, out_id) in [(4u32, 6u32), (5u32, 7u32)] {
            let mut register = function.virtual_registers[0].clone();
            register.id = VirtualRegisterId(out_id);
            register.entry_fixed_view = None;
            register.origin = VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(instruction_id),
                source_value: value(u64::from(out_id) + 20),
            };
            function.virtual_registers.push(register);
        }
        function.blocks[0].instructions.push(instruction(
            SelectedInstructionId(4),
            SelectedInstructionKind::CopyI64,
            copy_row,
            &[VirtualRegisterId(0), VirtualRegisterId(6)],
        ));
        function.blocks[0].instructions.push(instruction(
            SelectedInstructionId(5),
            SelectedInstructionKind::CopyI64,
            copy_row,
            &[VirtualRegisterId(6), VirtualRegisterId(7)],
        ));
        let SelectedTerminator::Jump {
            instruction: jump_inst,
            successor,
        } = &mut function.blocks[0].terminator
        else {
            panic!("expected jump terminator");
        };
        jump_inst.id = SelectedInstructionId(6);
        successor.structural_case = Some(selected_instructions::SelectedStructuralCaseEdge {
            source: selected_instructions::SelectedCaseDispatchSource::Borrowed {
                place: semantic_vocabulary::PlaceId::new(1).unwrap(),
                pointer: VirtualRegisterId(6),
                byte_size: 16,
            },
            case: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
            case_tag: 0,
            payloads: Vec::new(),
            cleanup_actions: Vec::new(),
        });
        terminator_instruction_mut(&mut function.blocks[1].terminator).id =
            SelectedInstructionId(7);

        let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
        plan.target = environment.target();
        plan.entry = function.machine;
        plan.functions = vec![function].into();
        let program = SelectedProgram {
            work_schedule: plan.work_schedule,
            plan: Arc::new(plan),
            optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([2; 32]),
        };
        let budget = OptimizationWorkBudget::new(1, 1, 1000, 1, 1).unwrap();

        // Inst 4 defines v6 which is used by inst 5 AND by Borrowed { pointer: v6 } -> must be refused.
        assert!(matches!(
            super::super::remove_selected_copy(
                &program,
                0,
                SelectedInstructionId(4),
                &environment,
                budget,
            ),
            Err(CopyRemovalError::UnsupportedUse)
        ));

        // Inst 0 defines v2 -> removing v2 must succeed and shift Borrowed { pointer: v6 } to v5.
        let rewritten = super::super::remove_selected_copy(
            &program,
            0,
            SelectedInstructionId(0),
            &environment,
            budget,
        )
        .expect("removing copy 0 should succeed and renumber Borrowed case pointer");
        let SelectedTerminator::Jump { successor, .. } =
            &rewritten.transformed.functions[0].blocks[0].terminator
        else {
            panic!("expected jump terminator");
        };
        assert_eq!(
            successor.structural_case.as_ref().map(|c| c.source),
            Some(
                selected_instructions::SelectedCaseDispatchSource::Borrowed {
                    place: semantic_vocabulary::PlaceId::new(1).unwrap(),
                    pointer: VirtualRegisterId(5),
                    byte_size: 16,
                }
            )
        );
    }

    #[test]
    fn copy_removal_refuses_work_obligations_and_edge_provenance() {
        use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
        use selected_instructions::{
            SelectedInstructionProvenance, SelectedInstructionProvenanceData,
        };
        use semantic_vocabulary::{EdgeId, MachineId, ObligationId, OperationId};

        let environment =
            baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
        let base_fn = swapping_edge(&environment);
        let budget = OptimizationWorkBudget::new(1, 1, 1000, 1, 1).unwrap();
        let run = |provenance: SelectedInstructionProvenance| {
            let mut function = base_fn.clone();
            function.blocks[0].instructions[0].provenance = provenance;
            let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
            plan.target = environment.target();
            plan.entry = function.machine;
            plan.functions = vec![function].into();
            let program = SelectedProgram {
                work_schedule: plan.work_schedule,
                plan: Arc::new(plan),
                optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([3; 32]),
            };
            super::super::remove_selected_copy(
                &program,
                0,
                SelectedInstructionId(0),
                &environment,
                budget,
            )
        };

        // Positive twin: clean copy (including operation-only work) removes cleanly.
        let operation_id = OperationId::new(1).unwrap();
        let with_op_work =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                operations: vec![operation_id],
                work: vec![WorkSettlement {
                    site: PsiProvenance::Operation(operation_id),
                    units: 1,
                }],
                ..Default::default()
            });
        assert!(run(with_op_work).is_ok());

        // Negative 1: edge work settlement on copy must not be dropped.
        let with_edge_work =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                work: vec![WorkSettlement {
                    site: PsiProvenance::Edge(EdgeId::new(4).unwrap()),
                    units: 1,
                }],
                ..Default::default()
            });
        assert!(matches!(
            run(with_edge_work),
            Err(CopyRemovalError::UnsupportedInstruction)
        ));

        // Negative 2: direct obligation on copy must not be dropped.
        let with_obl =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                obligations: vec![ObligationId::new(1).unwrap()],
                ..Default::default()
            });
        assert!(matches!(
            run(with_obl),
            Err(CopyRemovalError::UnsupportedInstruction)
        ));

        // Negative 3: inlined obligation on copy must not be dropped.
        let mut with_inlined_obl = SelectedInstructionProvenance::default();
        with_inlined_obl
            .push_inlined_obligation(MachineId::new(7).unwrap(), ObligationId::new(2).unwrap());
        assert!(matches!(
            run(with_inlined_obl),
            Err(CopyRemovalError::UnsupportedInstruction)
        ));

        // Negative 4: edge provenance on copy must not be dropped.
        let with_edge =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                edges: vec![EdgeId::new(4).unwrap()],
                ..Default::default()
            });
        assert!(matches!(
            run(with_edge),
            Err(CopyRemovalError::UnsupportedInstruction)
        ));
    }
}
