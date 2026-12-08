use operation_evidence::provenance::ValueDefinitionSite;
use optimization_core::OptimizationWorkBudget;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterInstructionConstraint, RegisterOperandAccess};
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedCasePayloadTransport, SelectedFunction,
    SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionProvenance, SelectedMemoryAccessOrigin, SelectedMemoryAccessRole,
    SelectedStructuralTransport, SelectedValueTransport, VirtualRegister, VirtualRegisterId,
    VirtualRegisterOrigin,
};
use semantic_vocabulary::{PlaceId, ScalarType, ValueId};

use super::RuntimeRematerializationError;
use crate::allocation::ValidatedSelectedAnalysis;
use crate::allocation::rewrites::runtime_spill::{
    BlockDominance, control, next_instruction_id, next_register_id, require_dominated_uses,
    resident_whole_value, slot::BlockUsePositions, unit_effects,
};
use crate::allocation::rewrites::selected_operands::selected_operand;

/// What each regenerated register restates. A `MaterializeI64` result
/// names the Psi value it carries; a `FrameAddress` result may instead be
/// selection scratch that names only its defining instruction.
#[derive(Clone, Copy)]
pub(crate) enum Lineage {
    Value(ValueId),
    Scratch,
    AbiTransport { place: PlaceId, byte_offset: u32 },
}

pub(crate) struct Admission<'source> {
    pub function: &'source SelectedFunction,
    /// Ascending, one entry per block that uses the victim.
    pub use_blocks: Vec<usize>,
    pub uses: usize,
    pub initializer: Option<SelectedInstructionId>,
    pub victim: &'source VirtualRegister,
    pub lineage: Lineage,
    /// The definition each use regenerates: `MaterializeI64` or `FrameAddress`.
    pub kind: SelectedInstructionKind,
    pub provenance: SelectedInstructionProvenance,
    pub first_instruction: u32,
    pub first_register: u32,
    pub row: &'source RegisterInstructionConstraint,
}

pub(crate) fn admit<'source>(
    source: &'source impl ValidatedSelectedAnalysis,
    function_index: usize,
    register: VirtualRegisterId,
    environment: &'source ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
    dominance: &BlockDominance,
    batch_uses: Option<&mut [BlockUsePositions]>,
) -> Result<Admission<'source>, RuntimeRematerializationError> {
    let local_batch = batch_uses.is_some();
    let (plan, function) =
        crate::allocation::rewrites::plan_function(source, function_index, environment, || {
            RuntimeRematerializationError::SourceMismatch
        })?;
    let victim = function
        .virtual_register(register)
        .ok_or(RuntimeRematerializationError::UnsupportedValue)?;
    let (definition, lineage) = match victim.origin {
        VirtualRegisterOrigin::InstructionResult {
            instruction,
            source_value,
        } => (instruction, Lineage::Value(source_value)),
        VirtualRegisterOrigin::InstructionScratch { instruction, .. } => {
            (instruction, Lineage::Scratch)
        }
        VirtualRegisterOrigin::AbiTransport {
            instruction,
            place,
            byte_offset,
        } => (instruction, Lineage::AbiTransport { place, byte_offset }),
        _ => return Err(RuntimeRematerializationError::UnsupportedValue),
    };
    if victim.entry_fixed_view.is_some() {
        return Err(RuntimeRematerializationError::UnsupportedValue);
    }
    let block_index = function
        .blocks
        .instruction_block(definition)
        .ok_or(RuntimeRematerializationError::UnsupportedValue)?;
    let defined_instruction = function
        .blocks
        .instruction_index_in_block(block_index, definition)
        .and_then(|idx| function.blocks[block_index].instructions.get(idx))
        .ok_or(RuntimeRematerializationError::UnsupportedValue)?;
    let keys = environment.selected_keys();
    let mut initializer = None;
    let row_key = match defined_instruction.kind {
        SelectedInstructionKind::MaterializeI64 { .. } => {
            let scalar_payload = match victim.scalar_type {
                ScalarType::Callable(_) | ScalarType::Boolean | ScalarType::IeeeFloat(_) => true,
                ScalarType::Integer(integer) => {
                    !integer.is_address() && matches!(integer.bits(), Some(1..=64))
                }
            };
            let valid_lineage = match lineage {
                Lineage::Value(_) => matches!(
                    victim.definition_site,
                    Some(ValueDefinitionSite::FunctionParameter(_))
                        | Some(ValueDefinitionSite::BlockParameter { .. })
                        | Some(ValueDefinitionSite::Node { .. })
                ),
                Lineage::AbiTransport { .. } | Lineage::Scratch => victim.definition_site.is_none(),
            };
            if !valid_lineage
                || !scalar_payload
                || !function.blocks.has_materialize_definition(register)
                || function
                    .memory_accesses
                    .iter()
                    .any(|access| access.instruction == definition)
            {
                return Err(RuntimeRematerializationError::UnsupportedValue);
            }
            keys.materialize_i64
        }
        SelectedInstructionKind::FrameAddress {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset,
        } if !matches!(slot, LocalStorageSlotId::Spill { .. }) => {
            // A frame address is the frame base plus a constant, and the
            // frame is fixed for the whole body: encoding admission resolves
            // every `FrameAddress` of a slot to one displacement, wherever
            // it sits (`frame_address::resolve`). Keep the original block
            // address and its unique evidence row. Copies at uses compute
            // the same address without creating another establishment.
            if !matches!(victim.scalar_type, ScalarType::Integer(integer) if integer.bits() == Some(64))
            {
                return Err(RuntimeRematerializationError::UnsupportedValue);
            }
            for access in function
                .memory_accesses
                .iter()
                .filter(|access| access.instruction == definition)
            {
                if !matches!((lineage, access.role),
                    (Lineage::AbiTransport { place, byte_offset: offset }, SelectedMemoryAccessRole::AddressLocal { slot: established })
                    if place == access.place && offset == access.byte_offset && offset == byte_offset && established == slot)
                {
                    return Err(RuntimeRematerializationError::UnsupportedValue);
                }
                match access.origin {
                    SelectedMemoryAccessOrigin::Block(_) => {}
                    SelectedMemoryAccessOrigin::Operation(operation)
                        if local_batch
                            && initializer.is_none()
                            && byte_offset == 0
                            && slot
                                == (LocalStorageSlotId::Structural {
                                    operation,
                                    place: access.place,
                                }) =>
                    {
                        let mut writes = function.memory_accesses.iter().filter(|write| {
                            write.origin == access.origin
                                && write.role == SelectedMemoryAccessRole::WritePlace
                                && write.place == access.place
                        });
                        let write = writes
                            .next()
                            .ok_or(RuntimeRematerializationError::UnsupportedValue)?;
                        if writes.next().is_some()
                            || write.byte_offset != 0
                            || write.byte_count != access.byte_count
                        {
                            return Err(RuntimeRematerializationError::UnsupportedValue);
                        }
                        let position = function
                            .blocks
                            .instruction_index_in_block(block_index, write.instruction)
                            .ok_or(RuntimeRematerializationError::UnsupportedValue)?;
                        let store = &function.blocks[block_index].instructions[position];
                        if !matches!(store.kind, SelectedInstructionKind::Store { byte_offset: 0, byte_size } if u32::from(byte_size) == write.byte_count)
                            || !store.operands.first().is_some_and(|op| {
                                op.operand == 0
                                    && op.virtual_register == register
                                    && op.access == RegisterOperandAccess::Use
                            })
                        {
                            return Err(RuntimeRematerializationError::UnsupportedValue);
                        }
                        initializer = Some(write.instruction);
                    }
                    _ => return Err(RuntimeRematerializationError::UnsupportedValue),
                }
            }
            keys.frame_address
                .ok_or(RuntimeRematerializationError::ConstraintMismatch)?
        }
        _ => return Err(RuntimeRematerializationError::UnsupportedValue),
    };
    if local_batch && initializer.is_none() {
        return Err(RuntimeRematerializationError::UnsupportedValue);
    }
    let row = environment
        .constraint(row_key)
        .ok_or(RuntimeRematerializationError::ConstraintMismatch)?;
    let [row_operand] = row.operands.as_slice() else {
        return Err(RuntimeRematerializationError::ConstraintMismatch);
    };
    // No allocated value may live in a unit the definition reads, so every
    // copy reads what the original read (the stack pointer).
    let physical = environment.physical().model();
    let reads_only_fixed_units = row.implicit_uses.iter().all(|unit| {
        !physical.views.iter().any(|view| {
            view.allocatable && (view.units.contains(unit) || view.write_units.contains(unit))
        })
    });
    if !row.implicit_defs.is_empty()
        || !reads_only_fixed_units
        || (local_batch && row.implicit_uses.iter().any(|u| row.clobbers.contains(u)))
        || (row_key == keys.materialize_i64
            && (!row.implicit_uses.is_empty() || !row.clobbers.is_empty()))
        || row_operand.access != RegisterOperandAccess::Def
        || row_operand.class != victim.class
        || row_operand.fixed_view.is_some()
        || row_operand.tied_to.is_some()
        || row_operand.early_clobber
    {
        return Err(RuntimeRematerializationError::ConstraintMismatch);
    }
    if defined_instruction.constraint != row.key
        || defined_instruction.operands.len() != 1
        || defined_instruction.implicit_uses != row.implicit_uses
        || defined_instruction.implicit_defs != row.implicit_defs
        || defined_instruction.clobbers != row.clobbers
    {
        return Err(RuntimeRematerializationError::UnsupportedValue);
    }
    let def_operand = &defined_instruction.operands[0];
    if def_operand.virtual_register != register
        || def_operand.operand != row_operand.operand
        || def_operand.access != RegisterOperandAccess::Def
        || def_operand.class != victim.class
        || def_operand.fixed_view.is_some()
        || def_operand.tied_to.is_some()
        || def_operand.early_clobber
        || matches!(victim.origin, VirtualRegisterOrigin::InstructionScratch { operand, .. }
            if operand != def_operand.operand)
    {
        return Err(RuntimeRematerializationError::UnsupportedValue);
    }
    let mut defined = false;
    let mut uses = 0usize;
    let mut use_blocks = Vec::new();
    // Where copies go, for the clobber check: before each using
    // instruction and before a using terminator.
    let track_positions = !row.clobbers.is_empty();
    let mut use_positions: Vec<BlockUsePositions> = Vec::new();
    if track_positions {
        use_positions.resize_with(function.blocks.len(), BlockUsePositions::default);
    }
    for (current_block_index, block) in function.blocks.iter().enumerate() {
        if !function
            .blocks
            .block_references_register(current_block_index, register)
        {
            continue;
        }
        let previous_uses = uses;
        let (terminal, successors) = control(&block.terminator);
        for operand in &terminal.operands {
            if operand.virtual_register != register {
                continue;
            }
            if local_batch {
                return Err(RuntimeRematerializationError::UnsupportedUse);
            }
            match operand.access {
                RegisterOperandAccess::Use
                    if operand.tied_to.is_none()
                        && !operand.early_clobber
                        && operand.class == victim.class =>
                {
                    if terminal
                        .operands
                        .iter()
                        .any(|other| other.tied_to == Some(operand.operand))
                    {
                        return Err(RuntimeRematerializationError::UnsupportedUse);
                    }
                    if track_positions {
                        use_positions[current_block_index].end_of_block = true;
                    }
                    uses = uses
                        .checked_add(1)
                        .ok_or(RuntimeRematerializationError::IdentityOverflow)?;
                }
                _ => return Err(RuntimeRematerializationError::UnsupportedUse),
            }
        }
        let mut retains_edge_address = false;
        for successor in successors.into_iter().flatten() {
            for binding in &successor.bindings {
                let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                else {
                    continue;
                };
                if parameter == register {
                    return Err(RuntimeRematerializationError::UnsupportedUse);
                }
                if argument != register {
                    continue;
                }
                if local_batch
                    || !matches!(lineage, Lineage::Value(source_value) if source_value == binding.semantic.argument)
                    || binding.semantic.scalar_type != victim.scalar_type
                {
                    return Err(RuntimeRematerializationError::UnsupportedUse);
                }
                if track_positions {
                    use_positions[current_block_index].end_of_block = true;
                }
                uses = uses
                    .checked_add(1)
                    .ok_or(RuntimeRematerializationError::IdentityOverflow)?;
            }
            if successor.structural_bindings.iter().any(|binding| {
                // Selection elides the descriptor copy on a self-transfer.
                // The edge still records its source pointer. Leave that evidence
                // on its original definition and shorten only executable uses.
                if let SelectedStructuralTransport::WholeValue { argument, .. } = binding.transport
                    && argument == register
                    && successor.role
                        == selected_instructions::SelectedSuccessorRole::EdgeTransferContinuation
                    && resident_whole_value(defined_instruction.kind, binding.transport)
                {
                    retains_edge_address = true;
                    return false;
                }
                matches!(binding.transport,
                SelectedStructuralTransport::WholeValue { argument, .. }
                | SelectedStructuralTransport::ScalarReference {
                    base: selected_instructions::SelectedAddressBase::Register(argument),
                    ..
                }
                | SelectedStructuralTransport::Address {
                    base: selected_instructions::SelectedAddressBase::Register(argument),
                    ..
                } if argument == register)
            }) {
                return Err(RuntimeRematerializationError::UnsupportedUse);
            }
            if let Some(case) = &successor.structural_case {
                for payload in &case.payloads {
                    match payload.transport {
                        SelectedCasePayloadTransport::Registers {
                            argument,
                            parameter,
                        } => {
                            if parameter == register {
                                return Err(RuntimeRematerializationError::UnsupportedUse);
                            }
                            if argument != register {
                                continue;
                            }
                            if local_batch
                                || payload.semantic.parameter.scalar_type.as_checking()
                                    != victim.scalar_type
                            {
                                return Err(RuntimeRematerializationError::UnsupportedUse);
                            }
                            if track_positions {
                                use_positions[current_block_index].end_of_block = true;
                            }
                            uses = uses
                                .checked_add(1)
                                .ok_or(RuntimeRematerializationError::IdentityOverflow)?;
                        }
                        SelectedCasePayloadTransport::Unmaterialized { parameter }
                            if parameter == register =>
                        {
                            return Err(RuntimeRematerializationError::UnsupportedUse);
                        }
                        _ => {}
                    }
                }
            }
        }
        if let Some((start_idx, end_idx)) = function
            .blocks
            .block_register_instruction_span(current_block_index, register)
        {
            for (offset, instruction) in block.instructions[start_idx..=end_idx].iter().enumerate()
            {
                for operand in &instruction.operands {
                    if operand.virtual_register != register {
                        continue;
                    }
                    if retains_edge_address {
                        return Err(RuntimeRematerializationError::UnsupportedUse);
                    }
                    match operand.access {
                        RegisterOperandAccess::Def
                            if !defined
                                && current_block_index == block_index
                                && instruction.id == definition =>
                        {
                            defined = true;
                        }
                        RegisterOperandAccess::Use
                            if (defined || current_block_index != block_index)
                                && instruction.id != definition
                                && operand.tied_to.is_none()
                                && !operand.early_clobber
                                && operand.class == victim.class =>
                        {
                            if instruction
                                .operands
                                .iter()
                                .any(|other| other.tied_to == Some(operand.operand))
                            {
                                return Err(RuntimeRematerializationError::UnsupportedUse);
                            }
                            if Some(instruction.id) == initializer {
                                if operand.operand != 0 {
                                    return Err(RuntimeRematerializationError::UnsupportedUse);
                                }
                                continue;
                            }
                            if local_batch && operand.fixed_view.is_some() {
                                return Err(RuntimeRematerializationError::UnsupportedUse);
                            }
                            if track_positions {
                                let recorded = if operand.fixed_view.is_some() {
                                    &mut use_positions[current_block_index].pinned
                                } else {
                                    &mut use_positions[current_block_index].unpinned
                                };
                                if recorded.last() != Some(&(start_idx + offset)) {
                                    recorded.push(start_idx + offset);
                                }
                            }
                            uses = uses
                                .checked_add(1)
                                .ok_or(RuntimeRematerializationError::IdentityOverflow)?;
                        }
                        _ => return Err(RuntimeRematerializationError::UnsupportedUse),
                    }
                }
            }
        }
        if uses != previous_uses {
            use_blocks.push(current_block_index);
        }
    }
    if !defined || uses == 0 {
        return Err(RuntimeRematerializationError::UnsupportedValue);
    }
    let steps = crate::allocation::rewrites::rewrite_scan(plan, function)
        .and_then(|total| total.checked_add(uses.checked_mul(2)?))
        .and_then(|total| total.checked_add(function.blocks.len().checked_mul(2)?))
        .ok_or(RuntimeRematerializationError::IdentityOverflow)?;
    crate::allocation::rewrites::charge_steps(
        steps,
        crate::allocation::rewrites::required_rewrite_budget(plan, function, budget)
            .ok_or(RuntimeRematerializationError::IdentityOverflow)?,
        || RuntimeRematerializationError::IdentityOverflow,
        || RuntimeRematerializationError::WorkBudgetExceeded,
    )?;
    let spill_error = |error| match error {
        crate::allocation::RuntimeSpillError::SourceMismatch => {
            RuntimeRematerializationError::SourceMismatch
        }
        _ => RuntimeRematerializationError::UnsupportedUse,
    };
    require_dominated_uses(
        dominance,
        function_index,
        function,
        block_index,
        &use_blocks,
    )
    .map_err(spill_error)?;
    if let Some(batch) = batch_uses {
        for (block, positions) in batch.iter_mut().zip(use_positions) {
            block.unpinned.extend(positions.unpinned);
        }
    } else if track_positions {
        // x86-64 `FrameAddress` clobbers the condition flags, so no copy
        // may land where a flag value is still live.
        unit_effects::preserve_live_units(
            function_index,
            function,
            &[],
            &use_positions,
            &row.clobbers,
            &[],
        )
        .map_err(spill_error)?;
    }
    let first_instruction =
        next_instruction_id(function).ok_or(RuntimeRematerializationError::IdentityOverflow)?;
    let first_register =
        next_register_id(function).ok_or(RuntimeRematerializationError::IdentityOverflow)?;
    Ok(Admission {
        function,
        use_blocks,
        initializer,
        uses,
        victim,
        lineage,
        kind: defined_instruction.kind,
        provenance: match lineage {
            Lineage::Value(source_value) if row_key == keys.materialize_i64 => {
                SelectedInstructionProvenance::from_data(
                    selected_instructions::SelectedInstructionProvenanceData {
                        values: vec![source_value],
                        ..Default::default()
                    },
                )
            }
            _ if initializer.is_some() => {
                SelectedInstructionProvenance::from_data(Default::default())
            }
            _ => defined_instruction.provenance.clone(),
        },
        first_instruction,
        first_register,
        row,
    })
}

pub(crate) fn fresh(next: &mut u32) -> Result<u32, RuntimeRematerializationError> {
    let result = *next;
    *next = next
        .checked_add(1)
        .ok_or(RuntimeRematerializationError::IdentityOverflow)?;
    Ok(result)
}

pub(crate) struct Materialization {
    pub register: VirtualRegister,
    pub instruction: SelectedInstruction,
}

pub(crate) fn materialization(
    admitted: &Admission<'_>,
    next_instruction: &mut u32,
    next_register: &mut u32,
) -> Result<Materialization, RuntimeRematerializationError> {
    let instruction = SelectedInstructionId(fresh(next_instruction)?);
    let register = VirtualRegisterId(fresh(next_register)?);
    let row_operand = &admitted.row.operands[0];
    Ok(Materialization {
        register: VirtualRegister {
            id: register,
            scalar_type: admitted.victim.scalar_type,
            class: admitted.victim.class,
            origin: match admitted.lineage {
                Lineage::Value(source_value) => VirtualRegisterOrigin::InstructionResult {
                    instruction,
                    source_value,
                },
                Lineage::AbiTransport { place, byte_offset } => {
                    VirtualRegisterOrigin::AbiTransport {
                        instruction,
                        place,
                        byte_offset,
                    }
                }
                Lineage::Scratch => VirtualRegisterOrigin::InstructionScratch {
                    instruction,
                    operand: row_operand.operand,
                },
            },
            definition_site: admitted.victim.definition_site,
            entry_fixed_view: None,
        },
        instruction: SelectedInstruction {
            id: instruction,
            kind: admitted.kind,
            constraint: admitted.row.key,
            operands: vec![selected_operand(row_operand, register)],
            implicit_uses: admitted.row.implicit_uses.clone(),
            implicit_defs: admitted.row.implicit_defs.clone(),
            clobbers: admitted.row.clobbers.clone(),
            provenance: admitted.provenance.clone(),
        },
    })
}
