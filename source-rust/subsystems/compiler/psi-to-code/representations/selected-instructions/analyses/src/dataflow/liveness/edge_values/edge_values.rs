// Edge-value transport validation and incoming-argument resolution for
// selected-CFG liveness (`validate_transports`, `incoming_argument`,
// `has_edge_use`, `FunctionIndex`).
//
// When a selected block transfers control to a successor, block-parameter
// registers at the destination are fed either by ordinary `edge.bindings` or
// by `edge.structural_case.payloads` (which must trace back to a
// `StructuralObservation` through `case_payload`). Before backward liveness
// propagates registers across an edge, we validate that every operation block,
// trap/invoke terminator, successor role, destination origin, binding, and
// structural case payload agrees with the function's provenance and register
// table.

// Scope boundary: this module validates edge-transport shape and resolves a
// destination block parameter to its incoming argument register on one edge.
// Fixed-point liveness iteration and instruction-level def/use transfer live
// in `dataflow::liveness::compute`.

// Provenance: unit tests for operation-block lineage, traps, and borrowed
// structural-case pointers live in `edge_values/tests.rs`.

use super::LivenessError;

#[cfg(test)]
mod tests;
use selected_instructions::{
    SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunction, SelectedSuccessor,
    SelectedSuccessorRole, SelectedTerminator, SelectedValueTransport, VirtualRegister,
    VirtualRegisterId, VirtualRegisterOrigin, terminator_successors,
};
mod case_payload;

pub(crate) struct FunctionIndex<'function> {
    function: &'function SelectedFunction,
    ids_are_positions: bool, // Gates O(1) direct indexing into `virtual_registers` and `blocks`; false forces None so non-dense functions fail closed.
    parameters: Vec<(SelectedBlockId, usize)>, // Sorted by `(block, register_position)` for binary-searched per-block parameter lookup.
    instructions:
        std::sync::OnceLock<Vec<(selected_instructions::SelectedInstructionId, usize, usize)>>, // Built lazily because only structural-case payload observation checks need instruction-ID lookup.
}

impl<'function> FunctionIndex<'function> {
    pub fn new(function: &'function SelectedFunction) -> Self {
        let mut parameters = Vec::new();
        Self::new_reusing(function, &mut parameters)
    }

    pub fn new_reusing(
        function: &'function SelectedFunction,
        parameters_buf: &mut Vec<(SelectedBlockId, usize)>,
    ) -> Self {
        parameters_buf.clear();
        parameters_buf.extend(function.virtual_registers.iter().enumerate().filter_map(
            |(position, register)| match register.origin {
                VirtualRegisterOrigin::BlockParameter { block, .. } => Some((block, position)),
                VirtualRegisterOrigin::ActivationOwner
                | VirtualRegisterOrigin::InstructionScratch { .. }
                | VirtualRegisterOrigin::StructuralObservation { .. }
                | VirtualRegisterOrigin::ScalarAbiAddress { .. }
                | VirtualRegisterOrigin::SpillAddress { .. }
                | VirtualRegisterOrigin::StructuralParameter { .. }
                | VirtualRegisterOrigin::AbiTransport { .. }
                | VirtualRegisterOrigin::EntryParameter { .. }
                | VirtualRegisterOrigin::InstructionResult { .. } => None,
            },
        ));
        if parameters_buf.len() > 1 {
            parameters_buf.sort_unstable();
        }
        Self {
            function,
            ids_are_positions: function.ids_are_positions(),
            parameters: std::mem::take(parameters_buf),
            instructions: std::sync::OnceLock::new(),
        }
    }

    pub fn into_parameters_buf(self) -> Vec<(SelectedBlockId, usize)> {
        self.parameters
    }

    fn unique_instruction(
        &self,
        id: selected_instructions::SelectedInstructionId,
    ) -> Option<(
        &'function SelectedBlock,
        &'function selected_instructions::SelectedInstruction,
        usize,
    )> {
        let instructions = self.instructions.get_or_init(|| {
            let mut list = self
                .function
                .blocks
                .iter()
                .enumerate()
                .flat_map(|(block, row)| {
                    row.instructions
                        .iter()
                        .enumerate()
                        .map(move |(position, instruction)| (instruction.id, block, position))
                })
                .collect::<Vec<_>>();
            if list.len() > 1 {
                list.sort_unstable();
            }
            list
        });
        let start = instructions.partition_point(|(other, _, _)| *other < id);
        let [(first, block, position), rest @ ..] = instructions.get(start..)? else {
            return None;
        };
        if *first != id || rest.first().is_some_and(|(next, _, _)| *next == id) {
            return None;
        }
        let block = self.function.blocks.get(*block)?;
        Some((block, block.instructions.get(*position)?, *position))
    }

    pub(crate) fn unique_register(
        &self,
        id: VirtualRegisterId,
    ) -> Option<&'function VirtualRegister> {
        self.ids_are_positions
            .then(|| self.function.virtual_register(id))
            .flatten()
    }

    pub(crate) fn parameters_slice(&self, block: SelectedBlockId) -> &[(SelectedBlockId, usize)] {
        let start = self.parameters.partition_point(|(other, _)| *other < block);
        let len = self.parameters[start..]
            .iter()
            .take_while(|(other, _)| *other == block)
            .count();
        &self.parameters[start..start + len]
    }

    pub(crate) fn parameters_of(
        &self,
        block: SelectedBlockId,
    ) -> impl Iterator<Item = &'function VirtualRegister> + '_ {
        self.parameters_slice(block)
            .iter()
            .filter_map(|(_, position)| self.function.virtual_registers.get(*position))
    }

    pub(crate) fn block_index(&self, id: SelectedBlockId) -> Option<usize> {
        self.ids_are_positions
            .then(|| self.function.block_index(id))
            .flatten()
    }

    pub(crate) fn block(&self, id: SelectedBlockId) -> Option<&'function SelectedBlock> {
        self.block_index(id)
            .map(|index| &self.function.blocks[index])
    }
}

pub(crate) fn has_edge_use(function: &SelectedFunction, register: VirtualRegisterId) -> bool {
    function.blocks.iter().any(|block| {
        terminator_successors(&block.terminator).iter().any(|edge| {
            edge.structural_bindings.iter().any(|binding| {
                matches!(
                    binding.transport,
                    selected_instructions::SelectedStructuralTransport::WholeValue {
                        argument,
                        ..
                    } | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        base: selected_instructions::SelectedAddressBase::Register(argument),
                        ..
                    } | selected_instructions::SelectedStructuralTransport::Address {
                        base: selected_instructions::SelectedAddressBase::Register(argument),
                        ..
                    } if argument == register
                )
            }) || edge.structural_case.as_ref().is_some_and(|case| {
                matches!(
                    case.source,
                    selected_instructions::SelectedCaseDispatchSource::Borrowed { pointer, .. }
                        if pointer == register
                ) || case.payloads.iter().any(|payload| {
                    matches!(
                        payload.transport,
                        selected_instructions::SelectedCasePayloadTransport::Registers {
                            argument,
                            ..
                        } if argument == register
                    )
                })
            }) || edge.bindings.iter().any(|binding| {
                matches!(
                    binding.transport,
                    SelectedValueTransport::Registers { argument, .. } if argument == register
                )
            })
        })
    })
}

pub(crate) fn validate_transports(
    function_index: usize,
    function: &SelectedFunction,
) -> Result<(), LivenessError> {
    let mut parameters_buf = Vec::new();
    let mut operations_buf = Vec::new();
    let mut calls_buf = Vec::new();
    validate_transports_reusing(
        function_index,
        function,
        &mut parameters_buf,
        &mut operations_buf,
        &mut calls_buf,
    )
}

pub(crate) fn validate_transports_reusing(
    function_index: usize,
    function: &SelectedFunction,
    parameters_buf: &mut Vec<(SelectedBlockId, usize)>,
    operations_buf: &mut Vec<semantic_vocabulary::OperationId>,
    calls_buf: &mut Vec<(selected_instructions::SelectedInstructionId, usize)>,
) -> Result<(), LivenessError> {
    let mismatch = || LivenessError::FunctionMismatch {
        function: function_index,
    };
    if !function.blocks.iter().any(|block| {
        matches!(block.origin, SelectedBlockOrigin::Operation { .. })
            || matches!(block.terminator, SelectedTerminator::OperationTrap { .. })
            || matches!(
                block.terminator,
                SelectedTerminator::OperationInvokeNoNormal { .. }
            )
            || !terminator_successors(&block.terminator).is_empty()
    }) {
        return Ok(());
    }
    let index = FunctionIndex::new_reusing(function, parameters_buf);
    // Operation blocks and invoke terminators each look up one function-wide
    // row; we sort copies once on first use instead of rescanning per block,
    // leaving `function.provenance.operations` in Terminal Psi order.
    let mut provenance_ops_ready = false;
    let mut calls_ready = false;
    let result = (|| -> Result<(), LivenessError> {
        for block in &function.blocks {
            if let SelectedBlockOrigin::Operation { operation, .. } = block.origin {
                if !provenance_ops_ready {
                    operations_buf.clear();
                    operations_buf.extend_from_slice(&function.provenance.operations);
                    if operations_buf.len() > 1 {
                        operations_buf.sort_unstable();
                    }
                    provenance_ops_ready = true;
                }
                if operations_buf.binary_search(&operation).is_err()
                    || block.id == function.entry_block
                {
                    return Err(mismatch());
                }
            }
            if let SelectedTerminator::OperationInvokeNoNormal {
                instruction,
                operation,
            } = &block.terminator
            {
                if !calls_ready {
                    calls_buf.clear();
                    calls_buf.extend(
                        function
                            .calls
                            .iter()
                            .enumerate()
                            .map(|(call_position, row)| (row.instruction, call_position)),
                    );
                    if calls_buf.len() > 1 {
                        calls_buf.sort_unstable_by_key(|&(inst_id, _)| inst_id);
                    }
                    calls_ready = true;
                }
                let start = calls_buf.partition_point(|&(other, _)| other < instruction.id);
                let (Some(&(first, call_pos)), next) =
                    (calls_buf.get(start), calls_buf.get(start + 1))
                else {
                    return Err(mismatch());
                };
                if first != instruction.id || next.is_some_and(|&(other, _)| other == first) {
                    return Err(mismatch());
                }
                let call = &function.calls[call_pos];
                if !matches!(block.origin, SelectedBlockOrigin::Operation { operation: owner, .. } if owner == *operation)
                    || !matches!(
                        instruction.kind,
                        selected_instructions::SelectedInstructionKind::InvokeNoNormal { .. }
                    )
                    || instruction.kind.call_target()
                        != Some(selected_instructions::SelectedCallTarget::from_native(
                            call.call.target,
                        ))
                    || call.owner
                        != (target_vocabulary::CallSiteOwner::Installation {
                            operation: *operation,
                            role: target_vocabulary::InstallationCallRole::Work,
                        })
                    || instruction.provenance.operations_slice() != [*operation]
                    || !instruction.provenance.edges_slice().is_empty()
                    || !instruction.provenance.work_slice().is_empty()
                {
                    return Err(mismatch());
                }
            }
            if let SelectedTerminator::OperationTrap {
                instruction,
                operation,
            } = &block.terminator
                && (!matches!(block.origin, SelectedBlockOrigin::Operation { operation: owner, .. } if owner == *operation)
                    || !matches!(
                        instruction.kind,
                        selected_instructions::SelectedInstructionKind::Crash
                            | selected_instructions::SelectedInstructionKind::PrivilegedCrash
                    )
                    || instruction.provenance.operations_slice() != [*operation]
                    || !instruction.provenance.edges_slice().is_empty()
                    || !instruction.provenance.work_slice().is_empty())
            {
                return Err(mismatch());
            }
            let edges = terminator_successors(&block.terminator);
            for edge in edges {
                if edge.psi_edge.is_none()
                    != matches!(
                        edge.role,
                        SelectedSuccessorRole::OperationContinuation { .. }
                    )
                {
                    return Err(mismatch());
                }
                match (block.origin, edge.role) {
                    (
                        SelectedBlockOrigin::Source(_)
                        | SelectedBlockOrigin::CaseDispatch { .. }
                        | SelectedBlockOrigin::Operation { .. },
                        SelectedSuccessorRole::Semantic,
                    ) => {}
                    (
                        SelectedBlockOrigin::Source(_)
                        | SelectedBlockOrigin::CaseDispatch { .. }
                        | SelectedBlockOrigin::Operation { .. },
                        SelectedSuccessorRole::CaseDispatchContinuation,
                    ) if edge.work.is_empty()
                        && edge.bindings.is_empty()
                        && edge.structural_bindings.is_empty()
                        && edge.structural_case.is_none()
                        && matches!(
                            block.terminator,
                            SelectedTerminator::ConditionalBranch { .. }
                                | SelectedTerminator::ConditionalBranchZero { .. }
                        ) => {}
                    (
                        SelectedBlockOrigin::Source(_) | SelectedBlockOrigin::Operation { .. },
                        SelectedSuccessorRole::OperationContinuation { operation },
                    ) if edge.source_target == block.source_block()
                        && edge.work.is_empty()
                        && edge.bindings.is_empty()
                        && edge.structural_bindings.is_empty()
                        && edge.structural_case.is_none()
                        && selected_instructions::terminator_instruction(&block.terminator)
                            .provenance
                            .operations_slice()
                            .contains(&operation)
                        && selected_instructions::terminator_instruction(&block.terminator)
                            .provenance
                            .edges_slice()
                            .is_empty()
                        && selected_instructions::terminator_instruction(&block.terminator)
                            .provenance
                            .work_slice()
                            .is_empty() => {}
                    (
                        SelectedBlockOrigin::EdgeTransfer {
                            edge: owner,
                            target,
                        },
                        SelectedSuccessorRole::EdgeTransferContinuation,
                    ) if Some(owner) == edge.psi_edge
                        && target == edge.source_target
                        && edge.work.is_empty()
                        && matches!(block.terminator, SelectedTerminator::Jump { .. }) => {}
                    _ => return Err(mismatch()),
                }
                let destination = index
                    .block(edge.block)
                    .filter(|target| target.source_block() == edge.source_target)
                    .ok_or_else(mismatch)?;
                match destination.origin {
                    SelectedBlockOrigin::Source(_)
                        if !matches!(
                            edge.role,
                            SelectedSuccessorRole::OperationContinuation { .. }
                        ) => {}
                    SelectedBlockOrigin::Operation { source, operation }
                        if edge.role
                            == (SelectedSuccessorRole::OperationContinuation { operation })
                            && source == edge.source_target => {}
                    SelectedBlockOrigin::CaseDispatch { source, .. }
                        if edge.role == SelectedSuccessorRole::CaseDispatchContinuation
                            && source == edge.source_target => {}
                    SelectedBlockOrigin::EdgeTransfer {
                        edge: owner,
                        target,
                    } if edge.role == SelectedSuccessorRole::Semantic
                        && Some(owner) == edge.psi_edge
                        && target == edge.source_target
                        && edge
                            .bindings
                            .iter()
                            .all(|binding| binding.transport == SelectedValueTransport::Unused) => {
                    }
                    SelectedBlockOrigin::Source(_)
                    | SelectedBlockOrigin::Operation { .. }
                    | SelectedBlockOrigin::CaseDispatch { .. }
                    | SelectedBlockOrigin::EdgeTransfer { .. } => return Err(mismatch()),
                }
                validate_case_transport(function_index, &index, block, edge, destination)?;
                let target_parameters = index.parameters_slice(edge.block);
                if edge.bindings.len() > 16 {
                    let mut seen_parameters = Vec::with_capacity(edge.bindings.len());
                    for binding in &edge.bindings {
                        seen_parameters.push(binding.semantic.parameter);
                    }
                    seen_parameters.sort_unstable();
                    if seen_parameters.windows(2).any(|pair| pair[0] == pair[1]) {
                        return Err(mismatch());
                    }
                }
                let mut validated_param_mask = 0u64;
                for (binding_index, binding) in edge.bindings.iter().enumerate() {
                    if edge.bindings.len() <= 16
                        && binding_index > 0
                        && edge.bindings[..binding_index]
                            .iter()
                            .any(|other| other.semantic.parameter == binding.semantic.parameter)
                    {
                        return Err(mismatch());
                    }
                    let mut first_dest: Option<&VirtualRegister> = None;
                    let mut first_dest_pos = 0usize;
                    let mut multi_dest = false;
                    for (param_position, &(_, reg_pos)) in target_parameters.iter().enumerate() {
                        if let Some(register) = function.virtual_registers.get(reg_pos)
                            && matches!(
                                register.origin,
                                VirtualRegisterOrigin::BlockParameter { source_value, .. }
                                    if source_value == binding.semantic.parameter
                            )
                        {
                            if first_dest.is_none() {
                                first_dest = Some(register);
                                first_dest_pos = param_position;
                            } else {
                                multi_dest = true;
                                break;
                            }
                        }
                    }
                    match binding.transport {
                        SelectedValueTransport::Unused if first_dest.is_none() => {}
                        SelectedValueTransport::Registers { parameter, .. }
                            if first_dest
                                .is_some_and(|destination| destination.id == parameter)
                                && !multi_dest =>
                        {
                            incoming_argument(function_index, &index, edge, parameter)?;
                            if first_dest_pos < 64 {
                                validated_param_mask |= 1u64 << first_dest_pos;
                            }
                        }
                        SelectedValueTransport::Unused
                        | SelectedValueTransport::Registers { .. } => {
                            return Err(mismatch());
                        }
                    }
                }
                for (param_position, &(_, reg_pos)) in target_parameters.iter().enumerate() {
                    if param_position < 64 && (validated_param_mask & (1u64 << param_position)) != 0
                    {
                        continue;
                    }
                    if let Some(destination) = function.virtual_registers.get(reg_pos) {
                        incoming_argument(function_index, &index, edge, destination.id)?;
                    }
                }
            }
        }
        Ok(())
    })();
    *parameters_buf = index.into_parameters_buf();
    result
}

pub(crate) fn incoming_argument(
    function_index: usize,
    index: &FunctionIndex<'_>,
    successor: &SelectedSuccessor,
    destination: VirtualRegisterId,
) -> Result<VirtualRegisterId, LivenessError> {
    let mismatch = || LivenessError::FunctionMismatch {
        function: function_index,
    };
    let destination_register = index.unique_register(destination).ok_or_else(mismatch)?;
    let VirtualRegisterOrigin::BlockParameter {
        source_value,
        block,
        parameter_index,
    } = destination_register.origin
    else {
        return Ok(destination);
    };
    if block != successor.block {
        return Ok(destination);
    }
    use operation_evidence::provenance::ValueDefinitionSite;
    if !matches!(
        destination_register.definition_site,
        Some(ValueDefinitionSite::BlockParameter { block: semantic_block, position }
           | ValueDefinitionSite::TransportParameter { block: semantic_block, position })
            if semantic_block == successor.source_target && position as usize == parameter_index
    ) {
        return Err(mismatch());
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
                    != destination_register.scalar_type
                || Some(payload.semantic.parameter.definition_site)
                    != destination_register.definition_site
            {
                return Err(mismatch());
            }
            let selected_instructions::SelectedCasePayloadTransport::Registers {
                argument,
                parameter,
            } = payload.transport
            else {
                return Err(mismatch());
            };
            if parameter != destination
                || successor.role != SelectedSuccessorRole::EdgeTransferContinuation
            {
                return Err(mismatch());
            }
            let source = index.unique_register(argument).ok_or_else(mismatch)?;
            if source.scalar_type != destination_register.scalar_type
                || source.class != destination_register.class
                || source.definition_site.is_some()
            {
                return Err(mismatch());
            }
            let observed =
                case_payload::observed_source(index, successor, source).ok_or_else(mismatch)?;
            if !matches!(observed.origin, VirtualRegisterOrigin::StructuralObservation { place, byte_offset, .. }
                if case.source.place() == Some(place) && byte_offset == payload.semantic.field_byte_offset)
            {
                return Err(mismatch());
            }
            return Ok(argument);
        }
    }
    let mut bindings = successor
        .bindings
        .iter()
        .enumerate()
        .filter(|(_, binding)| binding.semantic.parameter == source_value);
    let (binding_position, binding) = bindings.next().ok_or_else(mismatch)?;
    if bindings.next().is_some()
        || binding_position != parameter_index
        || binding.semantic.scalar_type != destination_register.scalar_type
    {
        return Err(mismatch());
    }
    let SelectedValueTransport::Registers {
        argument,
        parameter,
    } = binding.transport
    else {
        return Err(mismatch());
    };
    if parameter != destination {
        return Err(mismatch());
    }
    let source = index.unique_register(argument).ok_or_else(mismatch)?;
    let value = match source.origin {
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::StructuralParameter { .. }
        | VirtualRegisterOrigin::SpillAddress { .. }
        | VirtualRegisterOrigin::StructuralObservation { .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { .. }
        | VirtualRegisterOrigin::InstructionScratch { .. }
        | VirtualRegisterOrigin::AbiTransport { .. } => return Err(mismatch()),
        VirtualRegisterOrigin::EntryParameter { source_value, .. }
        | VirtualRegisterOrigin::BlockParameter { source_value, .. }
        | VirtualRegisterOrigin::InstructionResult { source_value, .. } => source_value,
    };
    if value != binding.semantic.argument
        || source.scalar_type != binding.semantic.scalar_type
        || source.class != destination_register.class
    {
        return Err(mismatch());
    }
    Ok(argument)
}

fn spill_reload_slot(
    index: &FunctionIndex<'_>,
    block: &SelectedBlock,
    pointer: VirtualRegisterId,
    check_after: bool,
) -> Option<selected_instructions::LocalStorageSlotId> {
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        FrameStorageSlotId, LocalStorageSlotId, SelectedInstructionKind, SelectedMemoryAccessRole,
    };
    let virtual_register = index.unique_register(pointer)?;
    let origin_instruction = virtual_register.origin.origin_instruction()?;
    let load_pos = block
        .instructions
        .iter()
        .position(|inst| inst.id == origin_instruction)?;
    let load_instruction = &block.instructions[load_pos];
    let spill_slot = if let (
        SelectedInstructionKind::Load64Frame {
            slot: packed,
            byte_offset: 0,
        },
        [output],
    ) = (load_instruction.kind, load_instruction.operands.as_slice())
        && let FrameStorageSlotId::Local(slot @ LocalStorageSlotId::Spill { .. }) = packed.expand()
        && output.virtual_register == pointer
        && output.access == RegisterOperandAccess::Def
    {
        slot
    } else if let (SelectedInstructionKind::Load64 { byte_offset: 0 }, [address, output]) =
        (load_instruction.kind, load_instruction.operands.as_slice())
        && address.access == RegisterOperandAccess::Use
        && output.virtual_register == pointer
        && output.access == RegisterOperandAccess::Def
    {
        let address_vreg = index.unique_register(address.virtual_register)?;
        let VirtualRegisterOrigin::SpillAddress { instruction, .. } = address_vreg.origin else {
            return None;
        };
        let address_position = block.instructions[..load_pos]
            .iter()
            .position(|inst| inst.id == instruction)?;
        let SelectedInstructionKind::FrameAddress {
            slot: packed,
            byte_offset: 0,
        } = block.instructions[address_position].kind
        else {
            return None;
        };
        let FrameStorageSlotId::Local(slot @ LocalStorageSlotId::Spill { .. }) = packed.expand()
        else {
            return None;
        };
        slot
    } else {
        return None;
    };
    let window = if check_after {
        &block.instructions[load_pos + 1..]
    } else {
        &block.instructions[..load_pos]
    };
    let has_store_in_window = window.iter().any(|inst| {
        if let Some((FrameStorageSlotId::Local(written), true, _, _)) =
            inst.kind.direct_frame_access()
            && written == spill_slot
        {
            return true;
        }
        if matches!(
            inst.kind,
            SelectedInstructionKind::Store { .. }
                | SelectedInstructionKind::CopyBytes
                | SelectedInstructionKind::VectorCopyBytes
                | SelectedInstructionKind::StreamingCopy
                | SelectedInstructionKind::ZeroBytes
                | SelectedInstructionKind::VectorZeroBytes
        ) {
            let direct_spill_store = matches!(inst.kind, SelectedInstructionKind::Store { .. })
                && inst.operands.first().is_some_and(|addr| {
                    index
                        .unique_register(addr.virtual_register)
                        .and_then(|reg| match reg.origin {
                            VirtualRegisterOrigin::SpillAddress { instruction, .. } => {
                                block.instructions.iter().find(|i| i.id == instruction)
                            }
                            VirtualRegisterOrigin::ActivationOwner
                            | VirtualRegisterOrigin::InstructionScratch { .. }
                            | VirtualRegisterOrigin::StructuralObservation { .. }
                            | VirtualRegisterOrigin::ScalarAbiAddress { .. }
                            | VirtualRegisterOrigin::StructuralParameter { .. }
                            | VirtualRegisterOrigin::AbiTransport { .. }
                            | VirtualRegisterOrigin::EntryParameter { .. }
                            | VirtualRegisterOrigin::BlockParameter { .. }
                            | VirtualRegisterOrigin::InstructionResult { .. } => None,
                        })
                        .is_some_and(|def| {
                            matches!(
                                def.kind,
                                SelectedInstructionKind::FrameAddress {
                                    slot,
                                    ..
                                } if slot.expand() == FrameStorageSlotId::Local(spill_slot)
                            )
                        })
                });
            return direct_spill_store
                || index.function.memory_accesses.iter().any(|access| {
                    access.instruction == inst.id
                        && matches!(
                            access.role,
                            SelectedMemoryAccessRole::WriteLocal { slot } if slot == spill_slot
                        )
                });
        }
        false
    });
    (!has_store_in_window).then_some(spill_slot)
}

fn case_source_matches_across_edge_transfer(
    index: &FunctionIndex<'_>,
    source_block: &SelectedBlock,
    source: selected_instructions::SelectedCaseDispatchSource,
    destination: &SelectedBlock,
    next_source: selected_instructions::SelectedCaseDispatchSource,
) -> bool {
    use selected_instructions::{LocalStorageSlotId, SelectedCaseDispatchSource};
    if next_source == source {
        return true;
    }
    let (
        SelectedCaseDispatchSource::Borrowed {
            place,
            pointer: prev_ptr,
            byte_size,
        },
        SelectedCaseDispatchSource::Borrowed {
            place: next_place,
            pointer: next_ptr,
            byte_size: next_bytes,
        },
    ) = (source, next_source)
    else {
        return false;
    };
    if place != next_place || byte_size != next_bytes {
        return false;
    }
    let Some(next_slot) = spill_reload_slot(index, destination, next_ptr, false) else {
        return false;
    };
    if next_slot == (LocalStorageSlotId::Spill { register: prev_ptr }) {
        return true;
    }
    spill_reload_slot(index, source_block, prev_ptr, true) == Some(next_slot)
}

fn validate_case_transport(
    function_index: usize,
    index: &FunctionIndex<'_>,
    source_block: &SelectedBlock,
    edge: &SelectedSuccessor,
    destination: &SelectedBlock,
) -> Result<(), LivenessError> {
    use selected_instructions::SelectedCasePayloadTransport;
    let mismatch = || LivenessError::FunctionMismatch {
        function: function_index,
    };
    let Some(case) = &edge.structural_case else {
        return Ok(());
    };
    if case.source.place().is_none()
        || (edge.role == SelectedSuccessorRole::EdgeTransferContinuation
            && (!case.cleanup_actions.is_empty()))
    {
        return Err(mismatch());
    }
    if matches!(destination.origin, SelectedBlockOrigin::EdgeTransfer { .. }) {
        let SelectedTerminator::Jump {
            successor: continuation,
            ..
        } = &destination.terminator
        else {
            return Err(mismatch());
        };
        let Some(next_case) = &continuation.structural_case else {
            return Err(mismatch());
        };
        if !case_source_matches_across_edge_transfer(
            index,
            source_block,
            case.source,
            destination,
            next_case.source,
        ) || next_case.case != case.case
            || next_case.case_tag != case.case_tag
            || !next_case.cleanup_actions.is_empty()
            || next_case.payloads.len() != case.payloads.len()
            || next_case
                .payloads
                .iter()
                .zip(&case.payloads)
                .any(|(next, semantic)| next.semantic != semantic.semantic)
        {
            return Err(mismatch());
        }
    }
    for payload in &case.payloads {
        if case
            .payloads
            .iter()
            .filter(|other| other.semantic.parameter.value == payload.semantic.parameter.value)
            .count()
            != 1
            || edge
                .bindings
                .iter()
                .any(|binding| binding.semantic.parameter == payload.semantic.parameter.value)
        {
            return Err(mismatch());
        }
        let mut destinations = index.parameters_of(edge.block).filter(|register| {
            matches!(register.origin, VirtualRegisterOrigin::BlockParameter { source_value, .. }
            if source_value == payload.semantic.parameter.value)
        });
        let first_dest = destinations.next();
        match payload.transport {
            SelectedCasePayloadTransport::Unused if first_dest.is_none() => {}
            SelectedCasePayloadTransport::Registers { parameter, .. }
                if edge.role == SelectedSuccessorRole::EdgeTransferContinuation
                    && first_dest.is_some_and(|dest| dest.id == parameter)
                    && destinations.next().is_none() =>
            {
                incoming_argument(function_index, index, edge, parameter)?;
            }
            SelectedCasePayloadTransport::Unmaterialized { .. }
            | SelectedCasePayloadTransport::Unused
            | SelectedCasePayloadTransport::Registers { .. } => return Err(mismatch()),
        }
    }
    Ok(())
}
