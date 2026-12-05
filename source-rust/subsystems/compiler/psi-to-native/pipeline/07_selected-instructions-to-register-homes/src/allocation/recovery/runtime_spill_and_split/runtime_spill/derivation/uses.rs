//! Victim lineage validation, definition discovery, and block/instruction use scanning.

use super::super::{
    RuntimeSpillError, SpillWidth, StorageDefinition, StoragePosition, StructuralArgumentUse,
    VictimLineage, case_payload_address, control, resident_whole_value, slot,
    stored_transport_size,
};
use operation_evidence::provenance::ValueDefinitionSite;
use register_model::RegisterOperandAccess;
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedBlockOrigin, SelectedCasePayloadTransport,
    SelectedFunction, SelectedInstructionId, SelectedInstructionKind, SelectedMemoryAccessOrigin,
    SelectedMemoryAccessRole, SelectedStructuralTransport, SelectedSuccessorRole,
    SelectedTerminator, SelectedValueTransport, VirtualRegister, VirtualRegisterId,
    VirtualRegisterOrigin,
};
use semantic_vocabulary::{EdgeId, OperationId, PlaceId, ScalarType, ValueId};
use std::collections::BTreeSet;

pub(super) struct VictimUses<'source> {
    pub victim: &'source VirtualRegister,
    pub lineage: VictimLineage,
    pub width: SpillWidth,
    pub block_index: usize,
    pub definitions: Vec<StorageDefinition>,
    pub redefinitions: Vec<BTreeSet<usize>>,
    pub dedicated_tie_uses: Vec<BTreeSet<(usize, u16)>>,
    pub uses: usize,
    pub use_blocks: Vec<usize>,
    pub flexible_uses: Vec<bool>,
    pub use_positions: Vec<slot::BlockUsePositions>,
    pub structural_uses: Vec<StructuralArgumentUse>,
    pub resident_bindings: BTreeSet<(EdgeId, usize)>,
    pub retained_uses: BTreeSet<(SelectedInstructionId, u16)>,
}

/// Returns whether `register` belongs to the pre-normalization return-transport
/// sequence of a `NormalizedForeignCall`. Spilling such a register inserts spill
/// stores or reloads inside the `NormalizedForeignCall -> [CopyI64*] ->
/// [RestoreFloatingControl] -> [CopyI64*] -> normalization` window that Stage 09
/// `return_transport::resolve` requires verbatim. The normalized result defined
/// at `normalization_position` lies outside that window and remains spillable.
pub(crate) fn is_foreign_call_return_transport(
    function: &SelectedFunction,
    register: &VirtualRegister,
) -> bool {
    if function.normalized_foreign_calls.is_empty() {
        return false;
    }
    match register.origin {
        VirtualRegisterOrigin::AbiTransport { place, .. } => {
            function.normalized_foreign_calls.iter().any(|call| {
                call.call
                    .result
                    .structural_home()
                    .is_some_and(|home| home.place() == place)
            })
        }
        VirtualRegisterOrigin::InstructionResult {
            instruction,
            source_value,
        }
        | VirtualRegisterOrigin::ScalarAbiAddress {
            instruction,
            source_value,
        } => function.normalized_foreign_calls.iter().any(|call| {
            let Some(home) = call.call.result.scalar_home() else {
                return false;
            };
            if home.source_value != source_value {
                return false;
            }
            if instruction == call.instruction {
                return true;
            }
            let Some(block_index) = function.blocks.instruction_block(call.instruction) else {
                return true;
            };
            let block = &function.blocks[block_index];
            let Some(transport) =
                selected_instructions::calls::normalized_foreign::return_transport::resolve(
                    function, block, call,
                )
            else {
                return true;
            };
            block.instructions[transport.call_position..transport.normalization_position]
                .iter()
                .any(|inst| inst.id == instruction)
        }),
        _ => false,
    }
}

pub(super) fn collect_victim_uses<'source>(
    function: &'source SelectedFunction,
    register: VirtualRegisterId,
) -> Result<VictimUses<'source>, RuntimeSpillError> {
    use slot::entry_definitions;
    let victim = function
        .virtual_register(register)
        .ok_or(RuntimeSpillError::UnsupportedValue)?;
    if is_foreign_call_return_transport(function, victim) {
        return Err(RuntimeSpillError::UnsupportedValue);
    }
    let entry_boundary = function.is_entry_register(victim);
    let (lineage, definition, block_index) = match victim.origin {
        VirtualRegisterOrigin::InstructionResult {
            instruction,
            source_value,
        } => {
            let block_index = slot::instruction_block(function, instruction)
                .ok_or(RuntimeSpillError::UnsupportedValue)?;
            (
                VictimLineage::Scalar(source_value),
                Some(instruction),
                block_index,
            )
        }
        VirtualRegisterOrigin::BlockParameter {
            source_value,
            block,
            parameter_index,
        } => {
            let block_index = function
                .block_index(block)
                .ok_or(RuntimeSpillError::UnsupportedValue)?;
            if block == function.entry_block
                || !matches!(victim.definition_site,
                Some(ValueDefinitionSite::BlockParameter { block: semantic_block, position })
                    if semantic_block == function.blocks[block_index].source_block()
                        && position as usize == parameter_index)
            {
                return Err(RuntimeSpillError::UnsupportedValue);
            }
            (VictimLineage::Scalar(source_value), None, block_index)
        }
        VirtualRegisterOrigin::EntryParameter {
            source_value,
            parameter_index,
        } => {
            let block_index = function
                .block_index(function.entry_block)
                .ok_or(RuntimeSpillError::SourceMismatch)?;
            if !matches!(victim.definition_site,
                Some(ValueDefinitionSite::FunctionParameter(position))
                    if position as usize == parameter_index)
            {
                return Err(RuntimeSpillError::UnsupportedValue);
            }
            (VictimLineage::Scalar(source_value), None, block_index)
        }
        VirtualRegisterOrigin::StructuralParameter {
            place,
            parameter_index,
        } => {
            let block_index = function
                .block_index(function.entry_block)
                .ok_or(RuntimeSpillError::SourceMismatch)?;
            if victim.definition_site.is_some()
                || !function
                    .structural
                    .as_ref()
                    .and_then(|contract| contract.parameters.get(parameter_index))
                    .is_some_and(|parameter| {
                        parameter.semantic.place == place && parameter.target.place == place
                    })
            {
                return Err(RuntimeSpillError::UnsupportedValue);
            }
            (
                VictimLineage::Structural {
                    place,
                    byte_offset: 0,
                },
                None,
                block_index,
            )
        }
        VirtualRegisterOrigin::AbiTransport { place, .. } if entry_boundary => {
            let block_index = function
                .block_index(function.entry_block)
                .ok_or(RuntimeSpillError::SourceMismatch)?;
            (
                VictimLineage::Structural {
                    place,
                    byte_offset: 0,
                },
                None,
                block_index,
            )
        }
        VirtualRegisterOrigin::StructuralObservation {
            instruction,
            place,
            byte_offset,
        }
        | VirtualRegisterOrigin::AbiTransport {
            instruction,
            place,
            byte_offset,
        } => {
            let block_index = slot::instruction_block(function, instruction)
                .ok_or(RuntimeSpillError::UnsupportedValue)?;
            (
                VictimLineage::Structural { place, byte_offset },
                Some(instruction),
                block_index,
            )
        }
        VirtualRegisterOrigin::InstructionScratch { instruction, .. } => {
            let block_index = slot::instruction_block(function, instruction)
                .ok_or(RuntimeSpillError::UnsupportedValue)?;
            (VictimLineage::Scratch, Some(instruction), block_index)
        }
        _ => return Err(RuntimeSpillError::UnsupportedValue),
    };
    // The spill width comes from the value's scalar type, never from its
    // register class: an `f64` in a vector register spills 8 bytes, a 128-bit
    // packed vector spills all 16. Scratch is admitted either as a whole
    // 128-bit packed vector or as a word-sized integer (which `constraints`
    // further requires to inhabit the general-purpose carrier class so a
    // vector register typed as a word can never spill half its width).
    let width = match victim.scalar_type {
        ScalarType::Callable(_) | ScalarType::Boolean | ScalarType::IeeeFloat(_) => {
            Some(SpillWidth::Word)
        }
        ScalarType::Integer(integer) => match integer.bits() {
            Some(1..=64) => Some(SpillWidth::Word),
            Some(128) => Some(SpillWidth::Packed128),
            Some(256) => Some(SpillWidth::Packed256),
            _ => None,
        },
    };
    let Some(width) = width else {
        return Err(RuntimeSpillError::UnsupportedValue);
    };
    let packed = width.is_packed();
    let integer_word_scratch = !packed && victim.scalar_type.as_integer().is_some();
    if (lineage == VictimLineage::Scratch && !packed && !integer_word_scratch)
        || (victim.entry_fixed_view.is_some() && !entry_boundary)
        || !(matches!(
            victim.definition_site,
            Some(ValueDefinitionSite::FunctionParameter(_))
                | Some(ValueDefinitionSite::BlockParameter { .. })
                | Some(ValueDefinitionSite::Node { .. })
        ) || (victim.definition_site.is_none()
            && matches!(
                victim.origin,
                VirtualRegisterOrigin::StructuralParameter { .. }
                    | VirtualRegisterOrigin::AbiTransport { .. }
                    | VirtualRegisterOrigin::StructuralObservation { .. }
                    | VirtualRegisterOrigin::InstructionScratch { .. }
            )))
    {
        return Err(RuntimeSpillError::UnsupportedValue);
    }
    let private_slot = LocalStorageSlotId::Spill { register };
    if function
        .local_storage_slots
        .iter()
        .any(|storage| storage.id == private_slot)
    {
        return Err(RuntimeSpillError::UnsupportedUse);
    }
    let mut definitions = if let Some(instruction) = definition {
        vec![StorageDefinition {
            block_index,
            position: StoragePosition::AfterInstruction(instruction),
            register,
        }]
    } else if entry_boundary {
        entry_definitions(block_index, victim)
    } else {
        let VictimLineage::Scalar(source_value) = lineage else {
            return Err(RuntimeSpillError::UnsupportedValue);
        };
        parameter_definitions(function, block_index, victim, source_value)?
    };
    let mut redefinitions: Vec<BTreeSet<usize>> =
        function.blocks.iter().map(|_| BTreeSet::new()).collect();
    let mut usedef_writes: Vec<BTreeSet<usize>> =
        function.blocks.iter().map(|_| BTreeSet::new()).collect();
    let mut dedicated_tie_uses: Vec<BTreeSet<(usize, u16)>> =
        function.blocks.iter().map(|_| BTreeSet::new()).collect();
    let mut defined = definition.is_none();
    let mut uses = 0usize;
    let mut use_blocks = Vec::new();
    let mut flexible_uses = vec![false; function.blocks.len()];
    let mut use_positions: Vec<slot::BlockUsePositions> = function
        .blocks
        .iter()
        .map(|_| slot::BlockUsePositions::default())
        .collect();
    let mut structural_uses: Vec<StructuralArgumentUse> = Vec::new();
    let mut resident_bindings = BTreeSet::new();
    let definition_kind = definition.and_then(|def_id| {
        function
            .blocks
            .instruction_index_in_block(block_index, def_id)
            .and_then(|idx| function.blocks[block_index].instructions.get(idx))
            .map(|inst| inst.kind)
    });
    let block_parameter_address = definition_kind.filter(|kind| {
        matches!(
            kind,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(
                    LocalStorageSlotId::StructuralBlockParameter { .. }
                ),
                ..
            }
        )
    });
    let frame_address = matches!(
        definition_kind,
        Some(SelectedInstructionKind::FrameAddress { .. })
    );
    let establishing: BTreeSet<(OperationId, PlaceId)> = if frame_address {
        definition
            .into_iter()
            .flat_map(|definition| {
                function.memory_accesses.iter().filter_map(move |access| {
                    match (access.origin, access.role) {
                        (
                            SelectedMemoryAccessOrigin::Operation(operation),
                            SelectedMemoryAccessRole::AddressLocal { .. },
                        ) if access.instruction == definition => Some((operation, access.place)),
                        _ => None,
                    }
                })
            })
            .collect()
    } else {
        BTreeSet::new()
    };
    let established_stores: BTreeSet<SelectedInstructionId> = if establishing.is_empty() {
        BTreeSet::new()
    } else {
        function
            .memory_accesses
            .iter()
            .filter_map(|access| match (access.origin, access.role) {
                (
                    SelectedMemoryAccessOrigin::Operation(operation),
                    SelectedMemoryAccessRole::WritePlace,
                ) if establishing.contains(&(operation, access.place)) => Some(access.instruction),
                _ => None,
            })
            .collect()
    };
    let mut retained_uses = BTreeSet::new();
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
                        return Err(RuntimeSpillError::UnsupportedUse);
                    }
                    if operand.fixed_view.is_none() {
                        flexible_uses[current_block_index] = true;
                    }
                    use_positions[current_block_index].end_of_block = true;
                    uses = uses
                        .checked_add(1)
                        .ok_or(RuntimeSpillError::IdentityOverflow)?;
                }
                _ => return Err(RuntimeSpillError::UnsupportedUse),
            }
        }
        for successor in successors.into_iter().flatten() {
            if packed
                && crate::allocation::rewrites::runtime_split::admission::names_structurally(
                    successor, register,
                )
            {
                return Err(RuntimeSpillError::UnsupportedUse);
            }
            for binding in &successor.bindings {
                let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                else {
                    continue;
                };
                if parameter == register
                    && (definition.is_some() || successor.block != function.blocks[block_index].id)
                {
                    return Err(RuntimeSpillError::UnsupportedUse);
                }
                if argument != register {
                    continue;
                }
                if lineage != VictimLineage::Scalar(binding.semantic.argument)
                    || binding.semantic.scalar_type != victim.scalar_type
                {
                    return Err(RuntimeSpillError::UnsupportedUse);
                }
                flexible_uses[current_block_index] = true;
                use_positions[current_block_index].end_of_block = true;
                uses = uses
                    .checked_add(1)
                    .ok_or(RuntimeSpillError::IdentityOverflow)?;
            }
            for (binding_index, binding) in successor.structural_bindings.iter().enumerate() {
                if matches!(binding.transport,
                    SelectedStructuralTransport::ScalarReference {
                        base: selected_instructions::SelectedAddressBase::Register(argument),
                        ..
                    }
                    | SelectedStructuralTransport::Address {
                        base: selected_instructions::SelectedAddressBase::Register(argument),
                        ..
                    } if argument == register)
                {
                    flexible_uses[current_block_index] = true;
                    use_positions[current_block_index].end_of_block = true;
                    uses = uses
                        .checked_add(1)
                        .ok_or(RuntimeSpillError::IdentityOverflow)?;
                    continue;
                }
                let Some(byte_size) = stored_transport_size(binding.transport) else {
                    continue;
                };
                let SelectedStructuralTransport::WholeValue {
                    argument,
                    source_byte_offset,
                    ..
                } = binding.transport
                else {
                    continue;
                };
                if argument != register {
                    continue;
                }
                if successor.role != SelectedSuccessorRole::EdgeTransferContinuation
                    || !matches!(block.origin, SelectedBlockOrigin::EdgeTransfer { edge, target }
                        if Some(edge) == successor.psi_edge && target == successor.source_target)
                {
                    return Err(RuntimeSpillError::UnsupportedControlFlow);
                }
                if definition.is_none()
                    && !entry_boundary
                    && successor.block == function.blocks[block_index].id
                {
                    return Err(RuntimeSpillError::UnsupportedUse);
                }
                let edge = successor
                    .psi_edge
                    .ok_or(RuntimeSpillError::UnsupportedControlFlow)?;
                // A back edge can retain an unchanged descriptor even while a
                // different edge copies it. This binding records the resident
                // bytes and has no physical address operands to reload.
                if matches!(block.terminator, SelectedTerminator::Jump { .. })
                    && binding.source_indices.is_empty()
                    && block_parameter_address
                        .is_some_and(|kind| resident_whole_value(kind, binding.transport))
                    && block
                        .instructions
                        .iter()
                        .chain(std::iter::once(terminal))
                        .flat_map(|instruction| &instruction.operands)
                        .all(|operand| operand.virtual_register != register)
                {
                    resident_bindings.insert((edge, binding_index));
                    continue;
                }
                structural_uses.push(StructuralArgumentUse {
                    block: current_block_index,
                    edge,
                    place: binding.semantic.argument.place,
                    source_byte_offset,
                    byte_size,
                    source_read_roles: binding.source_read_roles().collect(),
                    loads: Vec::new(),
                    dedicated_reload: false,
                });
            }
            if let Some(case) = &successor.structural_case {
                for payload in &case.payloads {
                    match payload.transport {
                        SelectedCasePayloadTransport::Registers {
                            argument,
                            parameter,
                        } => {
                            if parameter == register
                                && (definition.is_some()
                                    || successor.block != function.blocks[block_index].id)
                            {
                                return Err(RuntimeSpillError::UnsupportedUse);
                            }
                            if argument != register {
                                continue;
                            }
                            if packed
                                || payload.semantic.parameter.scalar_type.as_checking()
                                    != victim.scalar_type
                            {
                                return Err(RuntimeSpillError::UnsupportedUse);
                            }
                            if let VictimLineage::Structural { place, byte_offset } = lineage
                                && (case.source.place() != Some(place)
                                    || byte_offset != payload.semantic.field_byte_offset)
                            {
                                return Err(RuntimeSpillError::UnsupportedUse);
                            }
                            flexible_uses[current_block_index] = true;
                            use_positions[current_block_index].end_of_block = true;
                            uses = uses
                                .checked_add(1)
                                .ok_or(RuntimeSpillError::IdentityOverflow)?;
                        }
                        SelectedCasePayloadTransport::Unmaterialized { parameter }
                            if parameter == register =>
                        {
                            return Err(RuntimeSpillError::UnsupportedUse);
                        }
                        _ => {}
                    }
                }
            }
        }
        if let Some((start_idx, end_idx, has_interior)) = function
            .blocks
            .block_register_instruction_span_detail(current_block_index, register)
        {
            let mut visit_instruction =
                |instruction_index: usize,
                 instruction: &selected_instructions::SelectedInstruction|
                 -> Result<(), RuntimeSpillError> {
                    for operand in &instruction.operands {
                        if operand.virtual_register != register {
                            continue;
                        }
                        match operand.access {
                            RegisterOperandAccess::Def
                                if !defined
                                    && current_block_index == block_index
                                    && Some(instruction.id) == definition =>
                            {
                                defined = true;
                            }
                            RegisterOperandAccess::Def
                                if (defined || current_block_index != block_index)
                                    && Some(instruction.id) != definition
                                    && operand.class == victim.class =>
                            {
                                if redefinitions[current_block_index].insert(instruction_index) {
                                    definitions.push(StorageDefinition {
                                        block_index: current_block_index,
                                        position: StoragePosition::AfterInstruction(instruction.id),
                                        register,
                                    });
                                } else if usedef_writes[current_block_index]
                                    .contains(&instruction_index)
                                {
                                    return Err(RuntimeSpillError::UnsupportedUse);
                                }
                            }
                            RegisterOperandAccess::Use
                                if (defined || current_block_index != block_index)
                                    && Some(instruction.id) != definition
                                    && operand.tied_to.is_none()
                                    && !operand.early_clobber
                                    && operand.class == victim.class =>
                            {
                                if established_stores.contains(&instruction.id) {
                                    if operand.operand != 0
                                        || !matches!(
                                            instruction.kind,
                                            SelectedInstructionKind::Store { .. }
                                                | SelectedInstructionKind::ZeroBytes
                                                | SelectedInstructionKind::PackedStore256 { .. }
                                                | SelectedInstructionKind::PackedStore128 { .. }
                                                | SelectedInstructionKind::PackedStore64 { .. }
                                                | SelectedInstructionKind::PackedStore32 { .. }
                                        )
                                    {
                                        return Err(RuntimeSpillError::UnsupportedUse);
                                    }
                                    retained_uses.insert((instruction.id, operand.operand));
                                    continue;
                                }
                                let mut tied_writes = instruction
                                    .operands
                                    .iter()
                                    .filter(|other| other.tied_to == Some(operand.operand));
                                let tied = tied_writes.next();
                                if let Some(other) = tied
                                    && (other.access != RegisterOperandAccess::Def
                                        || other.virtual_register != register
                                        || tied_writes.next().is_some())
                                {
                                    return Err(RuntimeSpillError::UnsupportedUse);
                                }
                                if let Some(other) = tied
                                    && other.early_clobber
                                    && operand.fixed_view.is_none()
                                    && instruction.operands.iter().any(|co| {
                                        co.operand != operand.operand
                                            && co.virtual_register == register
                                            && matches!(
                                                co.access,
                                                RegisterOperandAccess::Use
                                                    | RegisterOperandAccess::UseDef
                                            )
                                            && co.fixed_view.is_none()
                                    })
                                {
                                    dedicated_tie_uses[current_block_index]
                                        .insert((instruction_index, operand.operand));
                                    let dedicated =
                                        &mut use_positions[current_block_index].dedicated;
                                    if dedicated.last() != Some(&instruction_index) {
                                        dedicated.push(instruction_index);
                                    }
                                }
                                use_positions[current_block_index].record_use(
                                    instruction_index,
                                    operand.fixed_view.is_some(),
                                    &mut flexible_uses[current_block_index],
                                );
                                uses = uses
                                    .checked_add(1)
                                    .ok_or(RuntimeSpillError::IdentityOverflow)?;
                            }
                            RegisterOperandAccess::UseDef
                                if (defined || current_block_index != block_index)
                                    && Some(instruction.id) != definition
                                    && operand.tied_to.is_none()
                                    && !operand.early_clobber
                                    && operand.class == victim.class =>
                            {
                                if established_stores.contains(&instruction.id)
                                    || instruction
                                        .operands
                                        .iter()
                                        .any(|other| other.tied_to == Some(operand.operand))
                                    || !redefinitions[current_block_index].insert(instruction_index)
                                {
                                    return Err(RuntimeSpillError::UnsupportedUse);
                                }
                                usedef_writes[current_block_index].insert(instruction_index);
                                definitions.push(StorageDefinition {
                                    block_index: current_block_index,
                                    position: StoragePosition::AfterUseDef {
                                        instruction: instruction.id,
                                        operand: operand.operand,
                                    },
                                    register,
                                });
                                use_positions[current_block_index].record_use(
                                    instruction_index,
                                    operand.fixed_view.is_some(),
                                    &mut flexible_uses[current_block_index],
                                );
                                uses = uses
                                    .checked_add(1)
                                    .ok_or(RuntimeSpillError::IdentityOverflow)?;
                            }
                            _ => return Err(RuntimeSpillError::UnsupportedUse),
                        }
                    }
                    Ok(())
                };
            if !has_interior {
                visit_instruction(start_idx, &block.instructions[start_idx])?;
                if end_idx > start_idx {
                    visit_instruction(end_idx, &block.instructions[end_idx])?;
                }
            } else {
                for (offset, instruction) in
                    block.instructions[start_idx..=end_idx].iter().enumerate()
                {
                    visit_instruction(start_idx + offset, instruction)?;
                }
            }
        }
        if uses != previous_uses {
            use_blocks.push(current_block_index);
        }
    }
    if !defined || uses == 0 {
        return Err(RuntimeSpillError::UnsupportedValue);
    }
    Ok(VictimUses {
        victim,
        lineage,
        width,
        block_index,
        definitions,
        redefinitions,
        dedicated_tie_uses,
        uses,
        use_blocks,
        flexible_uses,
        use_positions,
        structural_uses,
        resident_bindings,
        retained_uses,
    })
}

fn parameter_definitions(
    function: &SelectedFunction,
    destination: usize,
    victim: &VirtualRegister,
    source_value: ValueId,
) -> Result<Vec<StorageDefinition>, RuntimeSpillError> {
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        SelectedBlockOrigin, SelectedCasePayloadTransport, SelectedSuccessorRole,
        SelectedTerminator, SelectedValueTransport, VirtualRegisterOrigin,
    };
    use slot::physical_definition;
    let mut definitions = Vec::new();
    for (block_index, block) in function.blocks.iter().enumerate() {
        for successor in control(&block.terminator).1.into_iter().flatten() {
            if successor.block != function.blocks[destination].id {
                continue;
            }
            if successor.role != SelectedSuccessorRole::EdgeTransferContinuation
                || !matches!(block.terminator, SelectedTerminator::Jump { .. })
                || !matches!(block.origin, SelectedBlockOrigin::EdgeTransfer { edge, target }
                    if Some(edge) == successor.psi_edge && target == successor.source_target)
            {
                return Err(RuntimeSpillError::UnsupportedControlFlow);
            }
            if let Some(case) = &successor.structural_case {
                let mut payloads = case
                    .payloads
                    .iter()
                    .filter(|payload| payload.semantic.parameter.value == source_value);
                if let Some(payload) = payloads.next() {
                    if payloads.next().is_some()
                        || successor
                            .bindings
                            .iter()
                            .any(|binding| binding.semantic.parameter == source_value)
                        || payload.semantic.parameter.scalar_type.as_checking()
                            != victim.scalar_type
                        || Some(payload.semantic.parameter.definition_site)
                            != victim.definition_site
                    {
                        return Err(RuntimeSpillError::UnsupportedUse);
                    }
                    let SelectedCasePayloadTransport::Registers {
                        argument,
                        parameter,
                        ..
                    } = payload.transport
                    else {
                        return Err(RuntimeSpillError::UnsupportedUse);
                    };
                    if parameter != victim.id {
                        return Err(RuntimeSpillError::UnsupportedUse);
                    }
                    let value = function
                        .virtual_register(argument)
                        .ok_or(RuntimeSpillError::UnsupportedValue)?;
                    if value.scalar_type != victim.scalar_type
                        || value.class != victim.class
                        || value.definition_site.is_some()
                    {
                        return Err(RuntimeSpillError::UnsupportedValue);
                    }
                    let VirtualRegisterOrigin::StructuralObservation {
                        instruction,
                        place,
                        byte_offset,
                    } = value.origin
                    else {
                        return Err(RuntimeSpillError::UnsupportedValue);
                    };
                    if case.source.place() != Some(place)
                        || byte_offset != payload.semantic.field_byte_offset
                    {
                        return Err(RuntimeSpillError::UnsupportedValue);
                    }
                    let (owner, load) = physical_definition(function, argument)?;
                    let (byte_count, displacement) = match (
                        payload.semantic.parameter.scalar_type.as_checking(),
                        load.kind,
                    ) {
                        (
                            ScalarType::Integer(integer),
                            SelectedInstructionKind::Load32 { byte_offset },
                        ) if integer.bits() == Some(32) => (4, byte_offset),
                        (
                            ScalarType::Integer(integer),
                            SelectedInstructionKind::Load64 { byte_offset },
                        ) if integer.bits() == Some(64) => (8, byte_offset),
                        _ => return Err(RuntimeSpillError::UnsupportedValue),
                    };
                    if owner != block_index
                        || load.id != instruction
                        || !case_payload_address::case_payload_address_corresponds(
                            function,
                            block_index,
                            load,
                            case.source,
                            successor
                                .psi_edge
                                .ok_or(RuntimeSpillError::UnsupportedControlFlow)?,
                            byte_offset,
                            byte_count,
                            displacement,
                        )
                        || !load.operands.iter().any(|operand| {
                            operand.virtual_register == argument
                                && operand.access == RegisterOperandAccess::Def
                        })
                    {
                        return Err(RuntimeSpillError::UnsupportedUse);
                    }
                    definitions.push(StorageDefinition {
                        block_index,
                        position: StoragePosition::AfterInstruction(instruction),
                        register: argument,
                    });
                    continue;
                }
            }
            let mut bindings = successor.bindings.iter().filter(|binding| {
                matches!(binding.transport,
                SelectedValueTransport::Registers { parameter, .. } if parameter == victim.id)
            });
            let binding = bindings.next().ok_or(RuntimeSpillError::UnsupportedUse)?;
            if bindings.next().is_some()
                || binding.semantic.parameter != source_value
                || binding.semantic.scalar_type != victim.scalar_type
            {
                return Err(RuntimeSpillError::UnsupportedUse);
            }
            let SelectedValueTransport::Registers { argument, .. } = binding.transport else {
                return Err(RuntimeSpillError::UnsupportedUse);
            };
            let value = function
                .virtual_register(argument)
                .ok_or(RuntimeSpillError::UnsupportedValue)?;
            if value.scalar_type != victim.scalar_type || value.class != victim.class {
                return Err(RuntimeSpillError::UnsupportedValue);
            }
            let VirtualRegisterOrigin::InstructionResult {
                instruction,
                source_value: argument_value,
            } = value.origin
            else {
                return Err(RuntimeSpillError::UnsupportedValue);
            };
            if argument_value != binding.semantic.argument {
                return Err(RuntimeSpillError::UnsupportedValue);
            }
            let (owner, definition) = physical_definition(function, argument)?;
            if owner != block_index
                || definition.id != instruction
                || !definition.operands.iter().any(|operand| {
                    operand.virtual_register == argument
                        && operand.access == RegisterOperandAccess::Def
                })
            {
                return Err(RuntimeSpillError::UnsupportedUse);
            }
            definitions.push(StorageDefinition {
                block_index,
                position: StoragePosition::AfterInstruction(instruction),
                register: argument,
            });
        }
    }
    if definitions.is_empty() {
        return Err(RuntimeSpillError::UnsupportedUse);
    }
    Ok(definitions)
}
