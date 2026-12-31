// Victim lineage validation, definition discovery, and block/instruction use
// scanning for runtime spill derivation, rejecting foreign-call return-transport
// windows and collecting all definition, use, and self-pass back-edge sites.

use super::super::{
    BlockDominance, RuntimeSpillError, SelfPassBackEdge, SpillWidth, StorageDefinition,
    StoragePosition, StructuralArgumentUse, VictimLineage, case_payload_address, control,
    resident_whole_value, slot, stored_transport_size,
};
use super::{RegisterInstructionSpan, SparseBlockLists};
use operation_evidence::provenance::ValueDefinitionSite;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::RegisterOperandAccess;
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedBlockOrigin, SelectedCasePayloadTransport,
    SelectedFunction, SelectedInstructionId, SelectedInstructionKind, SelectedMemoryAccessOrigin,
    SelectedMemoryAccessRole, SelectedStructuralTransport, SelectedSuccessorRole,
    SelectedTerminator, SelectedValueTransport, VirtualRegister, VirtualRegisterId,
    VirtualRegisterOrigin,
};
use semantic_vocabulary::{EdgeId, OperationId, PlaceId, ScalarType, ValueId};

pub(super) struct VictimUses<'source> {
    pub victim: &'source VirtualRegister,
    pub lineage: VictimLineage,
    pub width: SpillWidth, // derived from `victim.scalar_type`, never from register class
    pub scalar_float_scratch_def: bool,
    pub block_index: usize, // defining block for instruction results, or parameter/entry block
    pub has_pre_origin_use_in_def_block: bool, // true if `victim` is read in `block_index` before its origin def
    pub definitions: Vec<StorageDefinition>,
    pub self_pass_edges: Vec<SelfPassBackEdge>, // dominated back-edges that pass `victim` back unchanged
    pub redefinitions: SparseBlockLists<usize>,
    pub dedicated_tie_uses: SparseBlockLists<(usize, u16)>, // `(inst_idx, operand)` requiring a dedicated reload register for an early-clobber tie
    pub uses: usize,
    pub use_blocks: Vec<usize>,
    pub use_positions: Vec<slot::BlockUsePositions>,
    pub structural_uses: Vec<StructuralArgumentUse>,
    pub resident_bindings: Vec<(EdgeId, usize)>, // unchanged descriptor back-edges with no physical address operands to reload
    pub retained_uses: Vec<(SelectedInstructionId, u16)>, // establishing store operands that must stay bound to the original register
    pub register_instruction_spans: Vec<RegisterInstructionSpan>,
}

/// Keep the call result and any inserted copies live until the selected
/// normalization consumes them. Its output remains spillable.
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
            let Some(&normalization) = call.transport.result_capture.last() else {
                return true;
            };
            let (Some(start), Some(end), Some(position)) = (
                function
                    .blocks
                    .instruction_index_in_block(block_index, call.instruction),
                function
                    .blocks
                    .instruction_index_in_block(block_index, normalization),
                function
                    .blocks
                    .instruction_index_in_block(block_index, instruction),
            ) else {
                return true;
            };
            (start..end).contains(&position)
        }),
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::InstructionScratch { .. }
        | VirtualRegisterOrigin::StructuralObservation { .. }
        | VirtualRegisterOrigin::SpillAddress { .. }
        | VirtualRegisterOrigin::StructuralParameter { .. }
        | VirtualRegisterOrigin::EntryParameter { .. }
        | VirtualRegisterOrigin::BlockParameter { .. } => false,
    }
}

pub(super) fn collect_victim_uses<'source>(
    function: &'source SelectedFunction,
    register: VirtualRegisterId,
    environment: &ValidatedTargetRegisterEnvironment,
    dominance: &BlockDominance,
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
                Some(ValueDefinitionSite::BlockParameter { block: semantic_block, position } | ValueDefinitionSite::TransportParameter { block: semantic_block, position })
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
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::ScalarAbiAddress { .. }
        | VirtualRegisterOrigin::SpillAddress { .. } => {
            return Err(RuntimeSpillError::UnsupportedValue);
        }
    };
    // The spill width comes from the value's scalar type, never from its
    // register class: an `f64` in a vector register spills 8 bytes, a 128-bit
    // packed vector spills all 16. Scratch is admitted either as a whole
    // 128-bit packed vector or as a word-sized integer (which `constraints`
    // further requires to inhabit the general-purpose carrier class so a
    // vector register typed as a word can never spill half its width).
    let width = match victim.scalar_type {
        ScalarType::Callable(_)
        | ScalarType::UnsizedBoolean
        | ScalarType::BooleanBits(_)
        | ScalarType::IeeeFloat(_) => Some(SpillWidth::Word),
        ScalarType::Integer(integer) => match integer.bits() {
            Some(1..=64) => Some(SpillWidth::Word),
            Some(128) => Some(SpillWidth::Packed128),
            Some(256) => Some(SpillWidth::Packed256),
            Some(512) => Some(SpillWidth::Packed512),
            _ => None,
        },
    };
    let Some(width) = width else {
        return Err(RuntimeSpillError::UnsupportedValue);
    };
    let packed = width.is_packed();
    let definition_instruction = definition.and_then(|def_id| {
        function
            .blocks
            .instruction_index_in_block(block_index, def_id)
            .and_then(|inst_index| function.blocks[block_index].instructions.get(inst_index))
    });
    let definition_kind = definition_instruction.map(|inst| inst.kind);
    let scalar_float_scratch_def = definition_instruction
        .is_some_and(|inst| super::super::is_scalar_float_scratch_def(function, inst));
    let integer_word_scratch = !packed && victim.scalar_type.as_integer().is_some();
    let scalar_float_word_scratch = !packed
        && matches!(victim.scalar_type, ScalarType::IeeeFloat(_))
        && (super::super::class_fits_word(environment, victim.class) || scalar_float_scratch_def);
    if (lineage == VictimLineage::Scratch
        && !packed
        && !integer_word_scratch
        && !scalar_float_word_scratch)
        || (victim.entry_fixed_view.is_some() && !entry_boundary)
        || !(matches!(
            victim.definition_site,
            Some(ValueDefinitionSite::FunctionParameter(_))
                | Some(ValueDefinitionSite::BlockParameter { .. })
                | Some(ValueDefinitionSite::TransportParameter { .. })
                | Some(ValueDefinitionSite::Node { .. })
        ) || (victim.definition_site.is_none()
            && matches!(
                victim.origin,
                VirtualRegisterOrigin::InstructionResult { .. }
                    | VirtualRegisterOrigin::StructuralParameter { .. }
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
    let mut predecessor_store_count = 0;
    let (mut definitions, self_pass_edges) = if let Some(instruction) = definition {
        (
            vec![StorageDefinition {
                block_index,
                position: StoragePosition::AfterInstruction(instruction),
                register,
                anchor: super::NO_DEFINITION_ANCHOR,
            }],
            Vec::new(),
        )
    } else if entry_boundary {
        (entry_definitions(block_index, victim), Vec::new())
    } else {
        let VictimLineage::Scalar(source_value) = lineage else {
            return Err(RuntimeSpillError::UnsupportedValue);
        };
        match parameter_definitions(
            function,
            environment,
            block_index,
            victim,
            source_value,
            dominance,
        )? {
            ParameterStores::BlockEntry => (entry_definitions(block_index, victim), Vec::new()),
            ParameterStores::Predecessors {
                definitions,
                self_pass_edges,
            } => {
                predecessor_store_count = definitions.len();
                (definitions, self_pass_edges)
            }
        }
    };
    let mut redefinitions: SparseBlockLists<usize> = SparseBlockLists::empty();
    let mut dedicated_tie_uses: SparseBlockLists<(usize, u16)> = SparseBlockLists::empty();
    let mut defined = definition.is_none();
    let mut has_pre_origin_use_in_def_block = false;
    let mut uses = 0usize;
    let mut use_blocks = Vec::new();
    let mut register_instruction_spans = vec![RegisterInstructionSpan::NONE; function.blocks.len()];
    let mut use_positions: Vec<slot::BlockUsePositions> = function
        .blocks
        .iter()
        .map(|_| slot::BlockUsePositions::default())
        .collect();
    let mut structural_uses: Vec<StructuralArgumentUse> = Vec::new();
    let mut resident_bindings: Vec<(EdgeId, usize)> = Vec::new();
    let block_parameter_address = definition_kind.filter(|kind| {
        matches!(
            kind,
            SelectedInstructionKind::FrameAddress {
                slot,
                ..
            } if matches!(slot.expand(),FrameStorageSlotId::Local(LocalStorageSlotId::StructuralBlockParameter { .. }))
        )
    });
    let frame_address = matches!(
        definition_kind,
        Some(SelectedInstructionKind::FrameAddress { .. })
    );
    let mut establishing: Vec<(OperationId, PlaceId)> = if frame_address {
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
        Vec::new()
    };
    if establishing.len() > 1 {
        establishing.sort_unstable();
        establishing.dedup();
    }
    let mut established_stores: Vec<SelectedInstructionId> = if establishing.is_empty() {
        Vec::new()
    } else {
        function
            .memory_accesses
            .iter()
            .filter_map(|access| match (access.origin, access.role) {
                (
                    SelectedMemoryAccessOrigin::Operation(operation),
                    SelectedMemoryAccessRole::WritePlace,
                ) if establishing
                    .binary_search(&(operation, access.place))
                    .is_ok() =>
                {
                    Some(access.instruction)
                }
                _ => None,
            })
            .collect()
    };
    if established_stores.len() > 1 {
        if !established_stores.is_sorted() {
            established_stores.sort_unstable();
        }
        established_stores.dedup();
    }
    let mut retained_uses: Vec<(SelectedInstructionId, u16)> = Vec::new();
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
                        use_positions[current_block_index].flexible = true;
                    }
                    use_positions[current_block_index].end_of_block = true;
                    uses = uses
                        .checked_add(1)
                        .ok_or(RuntimeSpillError::IdentityOverflow)?;
                }
                RegisterOperandAccess::Use
                | RegisterOperandAccess::Def
                | RegisterOperandAccess::UseDef => return Err(RuntimeSpillError::UnsupportedUse),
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
                if parameter == register
                    && self_pass_edges
                        .iter()
                        .any(|edge| edge.block_index == current_block_index)
                {
                    continue;
                }
                if lineage != VictimLineage::Scalar(binding.semantic.argument)
                    || binding.semantic.scalar_type != victim.scalar_type
                {
                    return Err(RuntimeSpillError::UnsupportedUse);
                }
                use_positions[current_block_index].flexible = true;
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
                    use_positions[current_block_index].flexible = true;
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
                    resident_bindings.push((edge, binding_index));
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
                if matches!(
                    case.source,
                    selected_instructions::SelectedCaseDispatchSource::Borrowed { pointer, .. }
                        if pointer == register
                ) {
                    if definition.is_none()
                        && !entry_boundary
                        && successor.block == function.blocks[block_index].id
                    {
                        return Err(RuntimeSpillError::UnsupportedUse);
                    }
                    use_positions[current_block_index].flexible = true;
                    use_positions[current_block_index].end_of_block = true;
                    uses = uses
                        .checked_add(1)
                        .ok_or(RuntimeSpillError::IdentityOverflow)?;
                }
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
                            use_positions[current_block_index].flexible = true;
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
                        SelectedCasePayloadTransport::Unmaterialized { .. }
                        | SelectedCasePayloadTransport::Unused => {}
                    }
                }
            }
        }
        let span_detail = function
            .blocks
            .scan_register_instruction_span_detail(current_block_index, register);
        register_instruction_spans[current_block_index] =
            RegisterInstructionSpan::from_detail(span_detail)?;
        if let Some((start_idx, end_idx, has_interior)) = span_detail {
            let redef_block_start = redefinitions.begin_block();
            let tie_block_start = dedicated_tie_uses.begin_block();
            let block_removed = if self_pass_edges.is_empty() {
                &[][..]
            } else {
                self_pass_edges
                    .iter()
                    .find(|edge| edge.block_index == current_block_index)
                    .map(|edge| edge.removed_instructions.as_slice())
                    .unwrap_or(&[])
            };
            let mut visit_instruction =
                |instruction_index: usize,
                 instruction: &selected_instructions::SelectedInstruction|
                 -> Result<(), RuntimeSpillError> {
                    if !block_removed.is_empty() && block_removed.contains(&instruction.id) {
                        return Ok(());
                    }
                    let mut instruction_has_usedef = false;
                    let mut saw_origin_def = false;
                    for operand in &instruction.operands {
                        if operand.virtual_register != register {
                            continue;
                        }
                        match operand.access {
                            RegisterOperandAccess::Def
                                if !defined
                                    && current_block_index == block_index
                                    && Some(instruction.id) == definition
                                    && operand.class == victim.class =>
                            {
                                defined = true;
                                saw_origin_def = true;
                            }
                            RegisterOperandAccess::Def
                                if Some(instruction.id) != definition
                                    && operand.class == victim.class =>
                            {
                                if redefinitions.current_block_last(redef_block_start)
                                    != Some(&instruction_index)
                                {
                                    redefinitions.push_item(instruction_index);
                                    definitions.push(StorageDefinition {
                                        block_index: current_block_index,
                                        position: StoragePosition::AfterInstruction(instruction.id),
                                        register,
                                        anchor: super::NO_DEFINITION_ANCHOR,
                                    });
                                } else if instruction_has_usedef {
                                    return Err(RuntimeSpillError::UnsupportedUse);
                                }
                            }
                            RegisterOperandAccess::Use
                                if operand.tied_to.is_none()
                                    && !operand.early_clobber
                                    && operand.class == victim.class =>
                            {
                                if current_block_index == block_index
                                    && (!defined || Some(instruction.id) == definition)
                                {
                                    has_pre_origin_use_in_def_block = true;
                                }
                                if !established_stores.is_empty()
                                    && established_stores.binary_search(&instruction.id).is_ok()
                                {
                                    // Keep the operand that establishes the place.
                                    #[allow(
                                        clippy::wildcard_enum_match_arm,
                                        reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
                                    )]
                                    let destination = match instruction.kind {
                                        kind if super::is_byte_copy(kind) => 1,
                                        SelectedInstructionKind::Store { .. }
                                        | SelectedInstructionKind::ZeroBytes
                                        | SelectedInstructionKind::VectorZeroBytes
                                        | SelectedInstructionKind::PackedStore256 { .. }
                                        | SelectedInstructionKind::PackedStore512 { .. }
                                        | SelectedInstructionKind::PackedStore128 { .. }
                                        | SelectedInstructionKind::PackedStore128Pair { .. }
                                        | SelectedInstructionKind::PackedStore64 { .. }
                                        | SelectedInstructionKind::PackedStore32 { .. }
                                        | SelectedInstructionKind::PackedStore32Indexed
                                        | SelectedInstructionKind::PackedStore128Indexed {
                                            ..
                                        }
                                        | SelectedInstructionKind::PackedStore256Indexed {
                                            ..
                                        }
                                        | SelectedInstructionKind::PackedStore64Indexed {
                                            ..
                                        } => 0,
                                        _ => return Err(RuntimeSpillError::UnsupportedUse),
                                    };
                                    if operand.operand != destination {
                                        return Err(RuntimeSpillError::UnsupportedUse);
                                    }
                                    retained_uses.push((instruction.id, operand.operand));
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
                                    dedicated_tie_uses
                                        .push_item((instruction_index, operand.operand));
                                    let dedicated =
                                        &mut use_positions[current_block_index].dedicated;
                                    if dedicated.last() != Some(&instruction_index) {
                                        dedicated.push(instruction_index);
                                    }
                                }
                                use_positions[current_block_index]
                                    .record_use(instruction_index, operand.fixed_view.is_some());
                                uses = uses
                                    .checked_add(1)
                                    .ok_or(RuntimeSpillError::IdentityOverflow)?;
                            }
                            RegisterOperandAccess::UseDef
                                if Some(instruction.id) != definition
                                    && operand.tied_to.is_none()
                                    && !operand.early_clobber
                                    && operand.class == victim.class =>
                            {
                                if current_block_index == block_index && !defined {
                                    has_pre_origin_use_in_def_block = true;
                                }
                                if (!established_stores.is_empty()
                                    && established_stores.binary_search(&instruction.id).is_ok())
                                    || instruction
                                        .operands
                                        .iter()
                                        .any(|other| other.tied_to == Some(operand.operand))
                                    || redefinitions.current_block_last(redef_block_start)
                                        == Some(&instruction_index)
                                {
                                    return Err(RuntimeSpillError::UnsupportedUse);
                                }
                                redefinitions.push_item(instruction_index);
                                instruction_has_usedef = true;
                                definitions.push(StorageDefinition {
                                    block_index: current_block_index,
                                    position: StoragePosition::AfterUseDef {
                                        instruction: instruction.id,
                                        operand: operand.operand,
                                    },
                                    register,
                                    anchor: super::NO_DEFINITION_ANCHOR,
                                });
                                use_positions[current_block_index]
                                    .record_use(instruction_index, operand.fixed_view.is_some());
                                uses = uses
                                    .checked_add(1)
                                    .ok_or(RuntimeSpillError::IdentityOverflow)?;
                            }
                            RegisterOperandAccess::Use
                            | RegisterOperandAccess::Def
                            | RegisterOperandAccess::UseDef => {
                                return Err(RuntimeSpillError::UnsupportedUse);
                            }
                        }
                    }
                    if saw_origin_def
                        && (uses != previous_uses
                            || redefinitions
                                .current_block_last(redef_block_start)
                                .is_some())
                    {
                        redefinitions.push_item(instruction_index);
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
            drop(visit_instruction);
            redefinitions.finish_block(current_block_index, redef_block_start);
            dedicated_tie_uses.finish_block_sorted_dedup(current_block_index, tie_block_start);
        }
        if uses != previous_uses {
            use_blocks.push(current_block_index);
        }
    }
    if !defined || (uses == 0 && self_pass_edges.is_empty()) {
        return Err(RuntimeSpillError::UnsupportedValue);
    }
    if resident_bindings.len() > 1 {
        resident_bindings.sort_unstable();
        resident_bindings.dedup();
    }
    if retained_uses.len() > 1 {
        retained_uses.sort_unstable();
        retained_uses.dedup();
    }
    // Predecessor stores for a `BlockParameter` victim write the *next*
    // iteration's value into `victim`'s spill slot. They must never execute
    // before a remaining use of the current `victim` value in the same
    // predecessor block (including parallel edge bindings reloaded at
    // end-of-block).
    for parameter_definition in &mut definitions[..predecessor_store_count] {
        let pred_block = parameter_definition.block_index;
        if use_positions[pred_block].end_of_block
            || structural_uses
                .iter()
                .any(|pending| pending.block == pred_block)
        {
            return Err(RuntimeSpillError::UnsupportedUse);
        }
        let store_after_index = match parameter_definition.position {
            StoragePosition::BlockStart => None,
            StoragePosition::AfterInstruction(instruction_id)
            | StoragePosition::AfterUseDef {
                instruction: instruction_id,
                ..
            } => Some(
                function
                    .blocks
                    .instruction_index_in_block(pred_block, instruction_id)
                    .ok_or(RuntimeSpillError::SourceMismatch)?,
            ),
        };
        let earliest_after = store_after_index.map_or(0, |index| index + 1);
        let min_redef_conflict = store_after_index.unwrap_or(0);
        if redefinitions
            .block_slice(pred_block)
            .iter()
            .any(|&redef_index| redef_index >= min_redef_conflict)
        {
            return Err(RuntimeSpillError::UnsupportedUse);
        }
        let positions = &use_positions[pred_block];
        let has_use_at_or_after = positions
            .unpinned
            .iter()
            .chain(&positions.pinned)
            .chain(&positions.dedicated)
            .any(|&use_index| use_index >= earliest_after)
            || retained_uses.iter().any(|&(instruction_id, _)| {
                function
                    .blocks
                    .instruction_index_in_block(pred_block, instruction_id)
                    .is_some_and(|use_index| use_index >= earliest_after)
            });
        if has_use_at_or_after {
            let pred_instructions = &function.blocks[pred_block].instructions;
            let Some(last_instruction) = pred_instructions.last() else {
                return Err(RuntimeSpillError::UnsupportedUse);
            };
            let argument_redefined_after = pred_instructions[earliest_after..].iter().any(|inst| {
                inst.operands.iter().any(|operand| {
                    operand.virtual_register == parameter_definition.register
                        && operand.access != RegisterOperandAccess::Use
                })
            });
            let last_removed_by_self_pass = self_pass_edges.iter().any(|edge| {
                edge.block_index == pred_block
                    && edge.removed_instructions.contains(&last_instruction.id)
            });
            if argument_redefined_after || last_removed_by_self_pass {
                return Err(RuntimeSpillError::UnsupportedUse);
            }
            parameter_definition.position = StoragePosition::AfterInstruction(last_instruction.id);
        }
    }
    Ok(VictimUses {
        victim,
        lineage,
        width,
        scalar_float_scratch_def,
        block_index,
        has_pre_origin_use_in_def_block,
        definitions,
        self_pass_edges,
        redefinitions,
        dedicated_tie_uses,
        uses,
        use_blocks,
        use_positions,
        structural_uses,
        resident_bindings,
        retained_uses,
        register_instruction_spans,
    })
}

enum ParameterStores {
    BlockEntry,
    Predecessors {
        definitions: Vec<StorageDefinition>,
        self_pass_edges: Vec<SelfPassBackEdge>,
    },
}

fn parameter_definitions(
    function: &SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    destination: usize,
    victim: &VirtualRegister,
    source_value: ValueId,
    dominance: &BlockDominance,
) -> Result<ParameterStores, RuntimeSpillError> {
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        SelectedBlockOrigin, SelectedCasePayloadTransport, SelectedSuccessorRole,
        SelectedTerminator, SelectedValueTransport, VirtualRegisterOrigin,
    };
    use slot::physical_definition;
    let mut definitions = Vec::new();
    let mut self_pass_edges = Vec::new();
    let mut store_at_entry = false;
    for (block_index, block) in function.blocks.iter().enumerate() {
        for successor in control(&block.terminator).1.into_iter().flatten() {
            if successor.block != function.blocks[destination].id {
                continue;
            }
            let is_edge_transfer = successor.role
                == SelectedSuccessorRole::EdgeTransferContinuation
                && matches!(block.origin, SelectedBlockOrigin::EdgeTransfer { edge, target }
                    if Some(edge) == successor.psi_edge && target == successor.source_target);
            let is_direct_transfer = successor.role == SelectedSuccessorRole::Semantic
                && successor.structural_case.is_none()
                && successor.structural_bindings.iter().all(|binding| {
                    matches!(binding.transport, SelectedStructuralTransport::Unused)
                });
            if matches!(block.terminator, SelectedTerminator::Jump { .. }) {
                if !is_edge_transfer && !is_direct_transfer {
                    return Err(RuntimeSpillError::UnsupportedControlFlow);
                }
            } else if is_direct_transfer
                && successor.psi_edge.is_some()
                && successor.source_target == function.blocks[destination].source_block()
            {
                // A predecessor store would also execute on the other arm.
                // Validate every incoming value, then store the selected parameter
                // once on entry. All transfers, including self copies, must survive.
                store_at_entry = true;
            } else {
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
                    let argument_value = function
                        .virtual_register(argument)
                        .ok_or(RuntimeSpillError::UnsupportedValue)?;
                    if argument_value.scalar_type != victim.scalar_type
                        || argument_value.class != victim.class
                        || argument_value.definition_site.is_some()
                    {
                        return Err(RuntimeSpillError::UnsupportedValue);
                    }
                    let (argument_owner, argument_def) = physical_definition(function, argument)?;
                    if argument_owner != block_index
                        || !argument_def.operands.iter().any(|operand| {
                            operand.virtual_register == argument
                                && operand.access == RegisterOperandAccess::Def
                        })
                    {
                        return Err(RuntimeSpillError::UnsupportedUse);
                    }
                    let definition_instruction = argument_def.id;
                    let edge = successor
                        .psi_edge
                        .ok_or(RuntimeSpillError::UnsupportedControlFlow)?;
                    let verified_register =
                        unwrap_local_spill_reload(function, environment, block_index, argument);
                    let value = function
                        .virtual_register(verified_register)
                        .ok_or(RuntimeSpillError::UnsupportedValue)?;
                    if value.scalar_type != victim.scalar_type
                        || value.class != victim.class
                        || value.definition_site.is_some()
                    {
                        return Err(RuntimeSpillError::UnsupportedValue);
                    }
                    let closed_scalar = payload.semantic.parameter.scalar_type;
                    let (load_register, load_instruction, place, byte_offset) =
                        if let Some(extension) =
                            SelectedInstructionKind::case_payload_extension(closed_scalar)
                        {
                            let VirtualRegisterOrigin::AbiTransport {
                                instruction: norm_instruction,
                                place,
                                byte_offset,
                            } = value.origin
                            else {
                                return Err(RuntimeSpillError::UnsupportedValue);
                            };
                            let (norm_owner, norm) =
                                physical_definition(function, verified_register)?;
                            let [input, output] = norm.operands.as_slice() else {
                                return Err(RuntimeSpillError::UnsupportedUse);
                            };
                            let expected_key = if matches!(
                                extension,
                                SelectedInstructionKind::ExtendIntegerWord(_)
                            ) {
                                environment.selected_keys_ref().extend_integer_word
                            } else {
                                environment.selected_keys_ref().copy_i64
                            };
                            let constraint = environment
                                .constraint(expected_key)
                                .ok_or(RuntimeSpillError::UnsupportedUse)?;
                            if norm_owner != block_index
                                || norm.id != norm_instruction
                                || norm.kind != extension
                                || norm.constraint != expected_key
                                || norm.provenance.edges_slice() != [edge]
                                || norm.implicit_uses != constraint.implicit_uses
                                || norm.implicit_defs != constraint.implicit_defs
                                || norm.clobbers != constraint.clobbers
                                || input.operand != 0
                                || input.access != RegisterOperandAccess::Use
                                || output.operand != 1
                                || output.access != RegisterOperandAccess::Def
                                || output.virtual_register != verified_register
                            {
                                return Err(RuntimeSpillError::UnsupportedUse);
                            }
                            let loaded_value = function
                                .virtual_register(input.virtual_register)
                                .ok_or(RuntimeSpillError::UnsupportedValue)?;
                            if loaded_value.scalar_type != victim.scalar_type
                                || loaded_value.class != victim.class
                                || loaded_value.definition_site.is_some()
                            {
                                return Err(RuntimeSpillError::UnsupportedValue);
                            }
                            let VirtualRegisterOrigin::StructuralObservation {
                                instruction: load_instruction,
                                place: load_place,
                                byte_offset: load_offset,
                            } = loaded_value.origin
                            else {
                                return Err(RuntimeSpillError::UnsupportedValue);
                            };
                            if load_place != place || load_offset != byte_offset {
                                return Err(RuntimeSpillError::UnsupportedValue);
                            }
                            (input.virtual_register, load_instruction, place, byte_offset)
                        } else {
                            let VirtualRegisterOrigin::StructuralObservation {
                                instruction,
                                place,
                                byte_offset,
                            } = value.origin
                            else {
                                return Err(RuntimeSpillError::UnsupportedValue);
                            };
                            (verified_register, instruction, place, byte_offset)
                        };
                    if case.source.place() != Some(place)
                        || byte_offset != payload.semantic.field_byte_offset
                    {
                        return Err(RuntimeSpillError::UnsupportedValue);
                    }
                    let (owner, load) = physical_definition(function, load_register)?;
                    let Some((byte_count, displacement)) =
                        case_payload_load_width(closed_scalar, load.kind)
                    else {
                        return Err(RuntimeSpillError::UnsupportedValue);
                    };
                    if owner != block_index
                        || load.id != load_instruction
                        || !case_payload_address::case_payload_address_corresponds(
                            function,
                            environment,
                            block_index,
                            load,
                            case.source,
                            edge,
                            byte_offset,
                            byte_count,
                            displacement,
                        )
                        || !load.operands.iter().any(|operand| {
                            operand.virtual_register == load_register
                                && operand.access == RegisterOperandAccess::Def
                        })
                    {
                        return Err(RuntimeSpillError::UnsupportedUse);
                    }
                    definitions.push(StorageDefinition {
                        block_index,
                        position: StoragePosition::AfterInstruction(definition_instruction),
                        register: argument,
                        anchor: super::NO_DEFINITION_ANCHOR,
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
            // On a dominated loop back-edge that passes `victim` back to itself
            // unchanged (`p -> p` directly or through pure edge-transfer copies),
            // the spill slot already holds `victim`'s current value on entry to
            // this edge. Skip emitting a reload+store self-move on the back-edge.
            if dominance.dominates(destination, block_index)
                && binding.semantic.argument == source_value
                && !function
                    .boundary_settlements
                    .iter()
                    .any(|settlement| settlement.block == block.id)
            {
                if argument == victim.id {
                    self_pass_edges.push(SelfPassBackEdge {
                        block_index,
                        removed_instructions: Vec::new(),
                    });
                    continue;
                }
                if let Some(removed_instructions) =
                    pure_self_copy_chain(function, block_index, argument, victim.id)
                {
                    self_pass_edges.push(SelfPassBackEdge {
                        block_index,
                        removed_instructions,
                    });
                    continue;
                }
            }
            let value = function
                .virtual_register(argument)
                .ok_or(RuntimeSpillError::UnsupportedValue)?;
            if value.scalar_type != victim.scalar_type || value.class != victim.class {
                return Err(RuntimeSpillError::UnsupportedValue);
            }
            let position = match value.origin {
                VirtualRegisterOrigin::InstructionResult {
                    instruction,
                    source_value: argument_value,
                } => {
                    if argument_value != binding.semantic.argument {
                        return Err(RuntimeSpillError::UnsupportedValue);
                    }
                    let (owner, definition) = physical_definition(function, argument)?;
                    if definition.id != instruction
                        || !definition.operands.iter().any(|operand| {
                            operand.virtual_register == argument
                                && operand.access == RegisterOperandAccess::Def
                        })
                    {
                        return Err(RuntimeSpillError::UnsupportedUse);
                    }
                    if owner == block_index {
                        StoragePosition::AfterInstruction(instruction)
                    } else if dominance.dominates(owner, block_index) {
                        block
                            .instructions
                            .last()
                            .map_or(StoragePosition::BlockStart, |last| {
                                StoragePosition::AfterInstruction(last.id)
                            })
                    } else {
                        return Err(RuntimeSpillError::UnsupportedUse);
                    }
                }
                VirtualRegisterOrigin::BlockParameter {
                    source_value: argument_value,
                    block: param_block,
                    ..
                } => {
                    if argument_value != binding.semantic.argument {
                        return Err(RuntimeSpillError::UnsupportedValue);
                    }
                    let owner = function
                        .block_index(param_block)
                        .ok_or(RuntimeSpillError::UnsupportedValue)?;
                    if !dominance.dominates(owner, block_index) {
                        return Err(RuntimeSpillError::UnsupportedUse);
                    }
                    block
                        .instructions
                        .last()
                        .map_or(StoragePosition::BlockStart, |last| {
                            StoragePosition::AfterInstruction(last.id)
                        })
                }
                VirtualRegisterOrigin::EntryParameter {
                    source_value: argument_value,
                    ..
                } => {
                    if argument_value != binding.semantic.argument {
                        return Err(RuntimeSpillError::UnsupportedValue);
                    }
                    let owner = function
                        .block_index(function.entry_block)
                        .ok_or(RuntimeSpillError::SourceMismatch)?;
                    if !dominance.dominates(owner, block_index) {
                        return Err(RuntimeSpillError::UnsupportedUse);
                    }
                    block
                        .instructions
                        .last()
                        .map_or(StoragePosition::BlockStart, |last| {
                            StoragePosition::AfterInstruction(last.id)
                        })
                }
                VirtualRegisterOrigin::ActivationOwner
                | VirtualRegisterOrigin::InstructionScratch { .. }
                | VirtualRegisterOrigin::StructuralObservation { .. }
                | VirtualRegisterOrigin::ScalarAbiAddress { .. }
                | VirtualRegisterOrigin::SpillAddress { .. }
                | VirtualRegisterOrigin::StructuralParameter { .. }
                | VirtualRegisterOrigin::AbiTransport { .. } => {
                    return Err(RuntimeSpillError::UnsupportedValue);
                }
            };
            definitions.push(StorageDefinition {
                block_index,
                position,
                register: argument,
                anchor: super::NO_DEFINITION_ANCHOR,
            });
        }
    }
    if definitions.is_empty() {
        return Err(RuntimeSpillError::UnsupportedUse);
    }
    if store_at_entry {
        Ok(ParameterStores::BlockEntry)
    } else {
        Ok(ParameterStores::Predecessors {
            definitions,
            self_pass_edges,
        })
    }
}

/// Checks whether `argument` in `EdgeTransfer` block `block_index` is produced
/// solely by a 1- or 2-step chain of pure register copies from `victim_id`
/// (`v_copy = Copy(victim_id)` or `v_snap = Copy(victim_id); v_copy = Copy(v_snap)`)
/// whose intermediate and final registers have no other uses anywhere in the
/// function. Returns the copy instruction IDs to elide when safe.
fn pure_self_copy_chain(
    function: &SelectedFunction,
    block_index: usize,
    argument: VirtualRegisterId,
    victim_id: VirtualRegisterId,
) -> Option<Vec<SelectedInstructionId>> {
    use slot::physical_definition;
    let block = &function.blocks[block_index];
    let (terminal, successors) = control(&block.terminator);
    let mut removed = Vec::with_capacity(2);
    let mut current = argument;
    let mut consumer_instruction: Option<SelectedInstructionId> = None;
    let mut consumer_pos: Option<usize> = None;

    for _step in 0..2 {
        let (owner, def_instruction) = physical_definition(function, current).ok()?;
        if owner != block_index {
            return None;
        }
        let def_pos = function
            .blocks
            .instruction_index_in_block(block_index, def_instruction.id)?;
        if let Some(c_pos) = consumer_pos
            && def_pos >= c_pos
        {
            return None;
        }
        if !matches!(
            def_instruction.kind,
            SelectedInstructionKind::CopyI64
                | SelectedInstructionKind::CopyFloat64
                | SelectedInstructionKind::PackedCopy128Reg
                | SelectedInstructionKind::PackedCopy256Reg
                | SelectedInstructionKind::PackedCopy512Reg
        ) || !def_instruction.implicit_uses.is_empty()
            || !def_instruction.implicit_defs.is_empty()
            || !def_instruction.clobbers.is_empty()
            || !def_instruction.provenance.work_slice().is_empty()
            || def_instruction.provenance.has_any_obligations()
            || !def_instruction.provenance.edges_slice().is_empty()
            || function
                .memory_accesses
                .iter()
                .any(|access| access.instruction == def_instruction.id)
            || function
                .calls
                .iter()
                .any(|call| call.instruction == def_instruction.id)
        {
            return None;
        }
        let [src_op, dst_op] = def_instruction.operands.as_slice() else {
            return None;
        };
        if src_op.access != RegisterOperandAccess::Use
            || dst_op.access != RegisterOperandAccess::Def
            || dst_op.virtual_register != current
            || src_op.virtual_register == current
            || src_op.class != dst_op.class
            || src_op.fixed_view.is_some()
            || dst_op.fixed_view.is_some()
            || src_op.tied_to.is_some()
            || dst_op.tied_to.is_some()
            || src_op.early_clobber
            || dst_op.early_clobber
        {
            return None;
        }
        // `current` must not be referenced in any other block.
        for other_block in 0..function.blocks.len() {
            if other_block != block_index
                && function
                    .blocks
                    .block_references_register(other_block, current)
            {
                return None;
            }
        }
        // In `block_index`, `current` may only appear in `def_inst` and its sole
        // expected consumer (`consumer_inst` on step 1, or the single `victim_id`
        // edge binding on step 0).
        for instruction in &block.instructions {
            if instruction.id == def_instruction.id || Some(instruction.id) == consumer_instruction
            {
                continue;
            }
            if instruction
                .operands
                .iter()
                .any(|operand| operand.virtual_register == current)
            {
                return None;
            }
        }
        if terminal
            .operands
            .iter()
            .any(|operand| operand.virtual_register == current)
        {
            return None;
        }
        for succ in successors.into_iter().flatten() {
            for binding in &succ.bindings {
                if let SelectedValueTransport::Registers {
                    argument: arg,
                    parameter,
                } = binding.transport
                    && (arg == current || parameter == current)
                    && (consumer_instruction.is_some()
                        || !(arg == current && parameter == victim_id))
                {
                    return None;
                }
            }
            for sb in &succ.structural_bindings {
                match sb.transport {
                    SelectedStructuralTransport::WholeValue { argument: arg, .. }
                        if arg == current =>
                    {
                        return None;
                    }
                    SelectedStructuralTransport::ScalarReference {
                        base: selected_instructions::SelectedAddressBase::Register(arg),
                        ..
                    }
                    | SelectedStructuralTransport::Address {
                        base: selected_instructions::SelectedAddressBase::Register(arg),
                        ..
                    } if arg == current => return None,
                    SelectedStructuralTransport::Unused
                    | SelectedStructuralTransport::ScalarReference { .. }
                    | SelectedStructuralTransport::WholeValue { .. }
                    | SelectedStructuralTransport::Address { .. } => {}
                }
            }
            if let Some(case) = &succ.structural_case {
                if matches!(
                    case.source,
                    selected_instructions::SelectedCaseDispatchSource::Borrowed { pointer, .. }
                        if pointer == current
                ) {
                    return None;
                }
                for payload in &case.payloads {
                    match payload.transport {
                        SelectedCasePayloadTransport::Registers {
                            argument: arg,
                            parameter,
                        } if arg == current || parameter == current => return None,
                        SelectedCasePayloadTransport::Unmaterialized { parameter }
                            if parameter == current =>
                        {
                            return None;
                        }
                        SelectedCasePayloadTransport::Registers { .. }
                        | SelectedCasePayloadTransport::Unmaterialized { .. }
                        | SelectedCasePayloadTransport::Unused => {}
                    }
                }
            }
        }
        // Ensure no other surviving virtual register anchors its origin to `def_inst`.
        let has_other_live_origin = function.virtual_registers.iter().any(|reg| {
            reg.id != current
                && reg.origin.origin_instruction() == Some(def_instruction.id)
                && ((0..function.blocks.len())
                    .any(|block_idx| function.blocks.block_references_register(block_idx, reg.id))
                    || function.virtual_registers.iter().any(|spill_reg| {
                        matches!(
                            spill_reg.origin,
                            VirtualRegisterOrigin::SpillAddress {
                                register: target, ..
                            } if target == reg.id
                        ) && (0..function.blocks.len()).any(|block_idx| {
                            function
                                .blocks
                                .block_references_register(block_idx, spill_reg.id)
                        })
                    }))
        });
        if has_other_live_origin {
            return None;
        }
        removed.push(def_instruction.id);
        if src_op.virtual_register == victim_id {
            let victim_redefined_after =
                block.instructions[def_pos + 1..].iter().any(|instruction| {
                    instruction.operands.iter().any(|operand| {
                        operand.virtual_register == victim_id
                            && operand.access != RegisterOperandAccess::Use
                    })
                });
            if victim_redefined_after {
                return None;
            }
            return Some(removed);
        }
        consumer_instruction = Some(def_instruction.id);
        consumer_pos = Some(def_pos);
        current = src_op.virtual_register;
    }
    None
}

/// If `register` is a local spill reload emitted inside `block_index` by an
/// earlier runtime spill (`FrameAddress(Local(Spill))` + `Load64(0)`), traces
/// it back to the stored register in `block_index` when no intervening
/// instruction can modify that spill slot.
fn unwrap_local_spill_reload(
    function: &SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    block_index: usize,
    mut register: VirtualRegisterId,
) -> VirtualRegisterId {
    use crate::allocation::rewrites::operand_probes::last_definition_before;
    let keys = environment.selected_keys_ref();
    let Some(frame_address) = keys
        .frame_address
        .and_then(|key| environment.constraint(key))
    else {
        return register;
    };
    let load64_key = keys.load64;
    let load64_frame = keys
        .load64_frame
        .and_then(|key| environment.constraint(key));
    let load_float64_frame = keys
        .load_float64_frame
        .and_then(|key| environment.constraint(key));
    if load64_key.is_none()
        && load64_frame.is_none()
        && load_float64_frame.is_none()
        && keys.packed_load_128_frame.is_none()
        && keys.packed_load_256_frame.is_none()
        && keys.packed_load_512_frame.is_none()
    {
        return register;
    }
    let instructions = &function.blocks[block_index].instructions;
    let mut upper_bound = instructions.len();
    loop {
        let Some(load_pos) = last_definition_before(instructions, upper_bound, register) else {
            return register;
        };
        let load = &instructions[load_pos];
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
        )]
        let (addr_pos, spill_slot, expected_store_kind) = match load.kind {
            SelectedInstructionKind::Load64Frame {
                slot: packed_slot,
                byte_offset: 0,
            } if let FrameStorageSlotId::Local(spill_slot @ LocalStorageSlotId::Spill { .. }) =
                packed_slot.expand() =>
            {
                let Some(load64_frame) = load64_frame else {
                    return register;
                };
                let [def_op] = load.operands.as_slice() else {
                    return register;
                };
                if load.constraint != load64_frame.key
                    || !load.provenance.edges_slice().is_empty()
                    || load.implicit_uses != load64_frame.implicit_uses
                    || load.implicit_defs != load64_frame.implicit_defs
                    || load.clobbers != load64_frame.clobbers
                    || !load64_frame.implicit_defs.is_empty()
                    || def_op.operand != 0
                    || def_op.access != RegisterOperandAccess::Def
                    || def_op.virtual_register != register
                    || function
                        .memory_accesses
                        .iter()
                        .any(|row| row.instruction == load.id)
                {
                    return register;
                }
                (
                    load_pos,
                    spill_slot,
                    SelectedInstructionKind::Store64 {
                        slot: FrameStorageSlotId::Local(spill_slot).into(),
                        byte_offset: 0,
                    },
                )
            }
            SelectedInstructionKind::LoadFloat64Frame {
                slot: packed_slot,
                byte_offset: 0,
            } if let FrameStorageSlotId::Local(spill_slot @ LocalStorageSlotId::Spill { .. }) =
                packed_slot.expand() =>
            {
                let Some(row) = load_float64_frame else {
                    return register;
                };
                let Some(def_op) = load.operands.first() else {
                    return register;
                };
                if load.constraint != row.key
                    || !load.provenance.edges_slice().is_empty()
                    || load.implicit_uses != row.implicit_uses
                    || load.implicit_defs != row.implicit_defs
                    || load.clobbers != row.clobbers
                    || !row.implicit_defs.is_empty()
                    || load.operands.len() != row.operands.len()
                    || def_op.operand != 0
                    || def_op.access != RegisterOperandAccess::Def
                    || def_op.virtual_register != register
                    || function
                        .memory_accesses
                        .iter()
                        .any(|row| row.instruction == load.id)
                {
                    return register;
                }
                (
                    load_pos,
                    spill_slot,
                    SelectedInstructionKind::StoreFloat64Frame {
                        slot: FrameStorageSlotId::Local(spill_slot).into(),
                        byte_offset: 0,
                    },
                )
            }
            SelectedInstructionKind::PackedLoad128Frame {
                slot: packed_slot,
                byte_offset: 0,
            }
            | SelectedInstructionKind::PackedLoad256Frame {
                slot: packed_slot,
                byte_offset: 0,
            }
            | SelectedInstructionKind::PackedLoad512Frame {
                slot: packed_slot,
                byte_offset: 0,
            } if let FrameStorageSlotId::Local(spill_slot @ LocalStorageSlotId::Spill { .. }) =
                packed_slot.expand() =>
            {
                let (key, width) = match load.kind {
                    SelectedInstructionKind::PackedLoad128Frame { .. } => {
                        (keys.packed_load_128_frame, SpillWidth::Packed128)
                    }
                    SelectedInstructionKind::PackedLoad256Frame { .. } => {
                        (keys.packed_load_256_frame, SpillWidth::Packed256)
                    }
                    SelectedInstructionKind::PackedLoad512Frame { .. } => {
                        (keys.packed_load_512_frame, SpillWidth::Packed512)
                    }
                    _ => return register,
                };
                let Some(row) = key.and_then(|key| environment.constraint(key)) else {
                    return register;
                };
                let Some(def_op) = load.operands.first() else {
                    return register;
                };
                if load.constraint != row.key
                    || !load.provenance.edges_slice().is_empty()
                    || load.implicit_uses != row.implicit_uses
                    || load.implicit_defs != row.implicit_defs
                    || load.clobbers != row.clobbers
                    || !row.implicit_defs.is_empty()
                    || load.operands.len() != row.operands.len()
                    || def_op.operand != 0
                    || def_op.access != RegisterOperandAccess::Def
                    || def_op.virtual_register != register
                    || function
                        .memory_accesses
                        .iter()
                        .any(|row| row.instruction == load.id)
                {
                    return register;
                }
                (
                    load_pos,
                    spill_slot,
                    width.frame_store(FrameStorageSlotId::Local(spill_slot)),
                )
            }
            _ => {
                let [ptr_op, def_op] = load.operands.as_slice() else {
                    return register;
                };
                if load.kind != (SelectedInstructionKind::Load64 { byte_offset: 0 })
                    || load64_key != Some(load.constraint)
                    || !load.provenance.edges_slice().is_empty()
                    || !load.implicit_uses.is_empty()
                    || !load.implicit_defs.is_empty()
                    || !load.clobbers.is_empty()
                    || ptr_op.operand != 0
                    || ptr_op.access != RegisterOperandAccess::Use
                    || def_op.operand != 1
                    || def_op.access != RegisterOperandAccess::Def
                    || def_op.virtual_register != register
                    || function
                        .memory_accesses
                        .iter()
                        .any(|row| row.instruction == load.id)
                {
                    return register;
                }
                let Some(addr_pos) =
                    last_definition_before(instructions, load_pos, ptr_op.virtual_register)
                else {
                    return register;
                };
                let address = &instructions[addr_pos];
                let SelectedInstructionKind::FrameAddress {
                    slot: packed_slot,
                    byte_offset: 0,
                } = address.kind
                else {
                    return register;
                };
                let FrameStorageSlotId::Local(spill_slot @ LocalStorageSlotId::Spill { .. }) =
                    packed_slot.expand()
                else {
                    return register;
                };
                let [addr_res] = address.operands.as_slice() else {
                    return register;
                };
                if !address.provenance.edges_slice().is_empty()
                    || address.constraint != frame_address.key
                    || address.implicit_uses != frame_address.implicit_uses
                    || address.implicit_defs != frame_address.implicit_defs
                    || address.clobbers != frame_address.clobbers
                    || !frame_address.implicit_defs.is_empty()
                    || addr_res.operand != 0
                    || addr_res.access != RegisterOperandAccess::Def
                    || addr_res.virtual_register != ptr_op.virtual_register
                {
                    return register;
                }
                (
                    addr_pos,
                    spill_slot,
                    SelectedInstructionKind::Store64 {
                        slot: FrameStorageSlotId::Local(spill_slot).into(),
                        byte_offset: 0,
                    },
                )
            }
        };
        let preserves_spill_slot = |candidate: &selected_instructions::SelectedInstruction| {
            matches!(
                candidate.kind,
                SelectedInstructionKind::Load8 { .. }
                    | SelectedInstructionKind::Load16 { .. }
                    | SelectedInstructionKind::Load32 { .. }
                    | SelectedInstructionKind::Load64 { .. }
                    | SelectedInstructionKind::Load8Frame { .. }
                    | SelectedInstructionKind::Load16Frame { .. }
                    | SelectedInstructionKind::Load32Frame { .. }
                    | SelectedInstructionKind::Load64Frame { .. }
                    | SelectedInstructionKind::LoadFloat64Frame { .. }
                    | SelectedInstructionKind::PackedLoad128Frame { .. }
                    | SelectedInstructionKind::PackedLoad256Frame { .. }
                    | SelectedInstructionKind::PackedLoad512Frame { .. }
                    | SelectedInstructionKind::PackedLoad128FramePair { .. }
                    | SelectedInstructionKind::AddressOffset { .. }
                    | SelectedInstructionKind::CopyI64
                    | SelectedInstructionKind::CopyFloat64
                    | SelectedInstructionKind::PackedCopy128Reg
                    | SelectedInstructionKind::PackedCopy256Reg
                    | SelectedInstructionKind::PackedCopy512Reg
                    | SelectedInstructionKind::SignExtendI8
                    | SelectedInstructionKind::SignExtendI16
                    | SelectedInstructionKind::SignExtendI32
            ) || matches!(
                candidate.kind,
                SelectedInstructionKind::FrameAddress {
                    slot: packed,
                    ..
                } | SelectedInstructionKind::Store64 {
                    slot: packed,
                    ..
                } | SelectedInstructionKind::Store8Frame {
                    slot: packed,
                    ..
                } | SelectedInstructionKind::Store16Frame {
                    slot: packed,
                    ..
                } | SelectedInstructionKind::Store32Frame {
                    slot: packed,
                    ..
                } | SelectedInstructionKind::StoreFloat64Frame {
                    slot: packed,
                    ..
                } | SelectedInstructionKind::PackedStore128Frame {
                    slot: packed,
                    ..
                } | SelectedInstructionKind::PackedStore256Frame {
                    slot: packed,
                    ..
                } | SelectedInstructionKind::PackedStore512Frame {
                    slot: packed,
                    ..
                } | SelectedInstructionKind::PackedStore128FramePair {
                    slot: packed,
                    ..
                } if matches!(packed.expand(), FrameStorageSlotId::Local(other) if other != spill_slot)
            )
        };
        if addr_pos < load_pos
            && !instructions[addr_pos + 1..load_pos]
                .iter()
                .all(preserves_spill_slot)
        {
            return register;
        }
        let mut unwrapped = None;
        for candidate_pos in (0..addr_pos).rev() {
            let candidate = &instructions[candidate_pos];
            if candidate.kind == expected_store_kind {
                if candidate.provenance.edges_slice().is_empty()
                    && let Some(stored) = candidate.operands.first()
                    && stored.operand == 0
                    && stored.access == RegisterOperandAccess::Use
                {
                    unwrapped = Some((candidate_pos, stored.virtual_register));
                }
                break;
            }
            if !preserves_spill_slot(candidate) {
                break;
            }
        }
        let Some((store_pos, stored_register)) = unwrapped else {
            return register;
        };
        register = stored_register;
        upper_bound = store_pos;
    }
}

fn case_payload_load_width(
    scalar_type: semantic_vocabulary::ClosedScalarType,
    kind: SelectedInstructionKind,
) -> Option<(u32, u32)> {
    use semantic_vocabulary::{ClosedScalarType, IeeeFloatFormat};
    let expected_bytes = match scalar_type {
        ClosedScalarType::UnsizedBoolean => return None,
        ClosedScalarType::BooleanBits(width) => u32::from(width.bytes()),
        ClosedScalarType::Callable(_) => 8,
        ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => 4,
        ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => 8,
        ClosedScalarType::Integer(integer) => u32::from(integer.bits().div_ceil(8)),
    };
    match (expected_bytes, kind) {
        (1, SelectedInstructionKind::Load8 { byte_offset }) => Some((1, byte_offset)),
        (2, SelectedInstructionKind::Load16 { byte_offset }) => Some((2, byte_offset)),
        (4, SelectedInstructionKind::Load32 { byte_offset }) => Some((4, byte_offset)),
        (8, SelectedInstructionKind::Load64 { byte_offset }) => Some((8, byte_offset)),
        (bytes, SelectedInstructionKind::LoadPacked { byte_offset, width })
            if u32::from(width.byte_size()) == bytes =>
        {
            Some((bytes, byte_offset))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use register_model::{RegisterClassId, RegisterConstraintKey};
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlocks, SelectedFunctionContracts,
        SelectedInstruction, SelectedOperand, SelectedSuccessor, SelectedValueBinding,
    };
    use semantic_vocabulary::{BlockId, IntegerSign, IntegerType, MachineId};

    #[test]
    fn case_payload_storage_and_extension_preserve_the_declared_width() {
        use selected_instructions::PackedByteWidth;
        use semantic_vocabulary::{ClosedIntegerType, ClosedScalarType};

        for sign in [IntegerSign::Unsigned, IntegerSign::Signed] {
            for bits in 1..64 {
                let integer = ClosedIntegerType::new(sign, bits).unwrap();
                let scalar = ClosedScalarType::Integer(integer);
                if !matches!(bits, 8 | 16 | 32) {
                    let Some(SelectedInstructionKind::ExtendIntegerWord(extension)) =
                        SelectedInstructionKind::case_payload_extension(scalar)
                    else {
                        panic!("missing normalization for {integer:?}");
                    };
                    assert_eq!(u16::from(extension.bits()), bits);
                    assert_eq!(extension.is_signed(), sign == IntegerSign::Signed);
                }
                for width in [
                    PackedByteWidth::Three,
                    PackedByteWidth::Five,
                    PackedByteWidth::Six,
                    PackedByteWidth::Seven,
                ] {
                    let load = SelectedInstructionKind::LoadPacked {
                        byte_offset: 16,
                        width,
                    };
                    let bytes = u32::from(bits.div_ceil(8));
                    assert_eq!(
                        case_payload_load_width(scalar, load),
                        (bytes == u32::from(width.byte_size())).then_some((bytes, 16))
                    );
                }
            }
        }
    }
    use std::sync::Arc;
    use target_vocabulary::ValueBinding;

    #[test]
    fn parameter_definition_ordering_defers_past_same_block_uses_and_rejects_parallel_end_of_block()
    {
        let environment = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_x64(),
        )
        .unwrap();
        let i64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
        let gpr_class = RegisterClassId(0);
        let b0_src = BlockId::new(1).unwrap();
        let b1_src = BlockId::new(2).unwrap();
        let v_init = ValueId::new(1).unwrap();
        let v_param = ValueId::new(2).unwrap();
        let v_next = ValueId::new(3).unwrap();
        let v_side = ValueId::new(4).unwrap();
        let v_prev = ValueId::new(5).unwrap();

        let make_operand =
            |operand: u16, reg: u32, access: RegisterOperandAccess| SelectedOperand {
                operand,
                virtual_register: VirtualRegisterId(reg),
                class: gpr_class,
                access,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            };
        let mk_inst = |id: u32, kind: SelectedInstructionKind, operands: Vec<SelectedOperand>| {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: environment.selected_keys_ref().copy_i64,
                operands: operands.into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: selected_instructions::SelectedInstructionProvenance::default(),
            }
        };

        // r0 = entry param (v_init)
        // r1 = block param in B1 (v_param) -- victim
        // r2 = next value computed at inst 10 in B1 (v_next)
        // r3 = later consumer of r1 at inst 11 in B1 (v_side)
        // r4 = second block param in B1 (v_prev)
        let virtual_registers = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                class: gpr_class,
                scalar_type: i64_ty,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: v_init,
                    parameter_index: 0,
                },
                entry_fixed_view: None,
                definition_site: Some(ValueDefinitionSite::FunctionParameter(0)),
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                class: gpr_class,
                scalar_type: i64_ty,
                origin: VirtualRegisterOrigin::BlockParameter {
                    source_value: v_param,
                    block: SelectedBlockId(1),
                    parameter_index: 0,
                },
                entry_fixed_view: None,
                definition_site: Some(ValueDefinitionSite::BlockParameter {
                    block: b1_src,
                    position: 0,
                }),
            },
            VirtualRegister {
                id: VirtualRegisterId(2),
                class: gpr_class,
                scalar_type: i64_ty,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(10),
                    source_value: v_next,
                },
                entry_fixed_view: None,
                definition_site: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(3),
                class: gpr_class,
                scalar_type: i64_ty,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(11),
                    source_value: v_side,
                },
                entry_fixed_view: None,
                definition_site: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(4),
                class: gpr_class,
                scalar_type: i64_ty,
                origin: VirtualRegisterOrigin::BlockParameter {
                    source_value: v_prev,
                    block: SelectedBlockId(1),
                    parameter_index: 1,
                },
                entry_fixed_view: None,
                definition_site: Some(ValueDefinitionSite::BlockParameter {
                    block: b1_src,
                    position: 1,
                }),
            },
        ];

        let mk_binding = |arg_val: ValueId, param_val: ValueId, arg_reg: u32, param_reg: u32| {
            SelectedValueBinding {
                semantic: ValueBinding {
                    argument: arg_val,
                    parameter: param_val,
                    scalar_type: i64_ty,
                },
                transport: SelectedValueTransport::Registers {
                    argument: VirtualRegisterId(arg_reg),
                    parameter: VirtualRegisterId(param_reg),
                },
            }
        };

        let make_fn = |back_bindings: Vec<SelectedValueBinding>| SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: virtual_registers.clone(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(b0_src),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Jump {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(1),
                            kind: SelectedInstructionKind::Jump,
                            constraint: RegisterConstraintKey::instruction(0),
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance:
                                selected_instructions::SelectedInstructionProvenance::default(),
                        },
                        successor: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(EdgeId::new(1).unwrap()),
                            source_target: b1_src,
                            block: SelectedBlockId(1),
                            work: Vec::new(),
                            bindings: vec![mk_binding(v_init, v_param, 0, 1)],
                            structural_bindings: Vec::new(),
                            structural_case: None,
                        },
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(b1_src),
                    instructions: vec![
                        // Defines r2 (v_next) BEFORE r1 (v_param) is used at inst 11.
                        mk_inst(
                            10,
                            SelectedInstructionKind::CopyI64,
                            vec![
                                make_operand(0, 0, RegisterOperandAccess::Use),
                                make_operand(1, 2, RegisterOperandAccess::Def),
                            ],
                        ),
                        // Reads current iteration's r1 (v_param) AFTER inst 10.
                        mk_inst(
                            11,
                            SelectedInstructionKind::CopyI64,
                            vec![
                                make_operand(0, 1, RegisterOperandAccess::Use),
                                make_operand(1, 3, RegisterOperandAccess::Def),
                            ],
                        ),
                    ],
                    terminator: SelectedTerminator::Jump {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(12),
                            kind: SelectedInstructionKind::Jump,
                            constraint: RegisterConstraintKey::instruction(0),
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance:
                                selected_instructions::SelectedInstructionProvenance::default(),
                        },
                        successor: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(EdgeId::new(2).unwrap()),
                            source_target: b1_src,
                            block: SelectedBlockId(1),
                            work: Vec::new(),
                            bindings: back_bindings,
                            structural_bindings: Vec::new(),
                            structural_case: None,
                        },
                    },
                },
            ]),
        };

        // Case 1: `v_next` (r2) is defined at inst 10 before `v_param` (r1) is read at inst 11.
        // The back-edge store for `v_param <- v_next` must be deferred to after inst 11.
        let function_later_use = make_fn(vec![mk_binding(v_next, v_param, 2, 1)]);
        let dom = BlockDominance::of_function(0, &function_later_use).unwrap();
        let scanned = collect_victim_uses(
            &function_later_use,
            VirtualRegisterId(1),
            &environment,
            &dom,
        )
        .expect("should defer back-edge parameter store past later same-block victim use");
        let back_edge_def = scanned
            .definitions
            .iter()
            .find(|def| def.block_index == 1)
            .expect("back-edge definition present");
        assert_eq!(
            back_edge_def.position,
            StoragePosition::AfterInstruction(SelectedInstructionId(11))
        );

        // Case 2: Parallel phi binding `v_prev <- v_param` reloads `v_param` at end-of-block.
        // Storing `v_next` into `v_param`'s slot before end-of-block would clobber it; must reject.
        let function_parallel_phi = make_fn(vec![
            mk_binding(v_next, v_param, 2, 1),
            mk_binding(v_param, v_prev, 1, 4),
        ]);
        let dom2 = BlockDominance::of_function(0, &function_parallel_phi).unwrap();
        let error = collect_victim_uses(
            &function_parallel_phi,
            VirtualRegisterId(1),
            &environment,
            &dom2,
        )
        .err()
        .expect("parallel end-of-block victim use must be rejected");
        assert_eq!(error, RuntimeSpillError::UnsupportedUse);

        // Case 3: `pure_self_copy_chain` must reject when `victim_id` is redefined after the copy.
        let function_self_copy_redef = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: virtual_registers.clone(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(b0_src),
                instructions: vec![
                    mk_inst(
                        20,
                        SelectedInstructionKind::CopyI64,
                        vec![
                            make_operand(0, 1, RegisterOperandAccess::Use),
                            make_operand(1, 2, RegisterOperandAccess::Def),
                        ],
                    ),
                    mk_inst(
                        21,
                        SelectedInstructionKind::CopyI64,
                        vec![
                            make_operand(0, 0, RegisterOperandAccess::Use),
                            make_operand(1, 1, RegisterOperandAccess::Def),
                        ],
                    ),
                ],
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(22),
                        kind: SelectedInstructionKind::Jump,
                        constraint: RegisterConstraintKey::instruction(0),
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: selected_instructions::SelectedInstructionProvenance::default(),
                    },
                    successor: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(3).unwrap()),
                        source_target: b0_src,
                        block: SelectedBlockId(0),
                        work: Vec::new(),
                        bindings: vec![mk_binding(v_param, v_param, 2, 1)],
                        structural_bindings: Vec::new(),
                        structural_case: None,
                    },
                },
            }]),
        };
        assert!(
            pure_self_copy_chain(
                &function_self_copy_redef,
                0,
                VirtualRegisterId(2),
                VirtualRegisterId(1),
            )
            .is_none(),
            "self-copy chain must not elide when victim is redefined after the copy"
        );
    }
}
