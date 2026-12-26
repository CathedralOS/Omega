// Independently validates a retained `WholeFunctionExitContract` against the current machine layout for `exit_contract`.

use super::instructions::*;
use super::*;

fn require_artifact(condition: bool) -> Result<(), WholeFunctionExitContractError> {
    condition
        .then_some(())
        .ok_or(WholeFunctionExitContractError::ArtifactMismatch)
}

pub(super) fn check_validation_context(
    inputs: &ValidationInputs<'_>,
    custody: WholeFunctionExitLayoutCustody,
) -> Result<ValidationContext, WholeFunctionExitContractError> {
    let ValidationInputs {
        selected,
        machine,
        exits,
        physical,
        layout,
        frame,
        contract,
    } = inputs;
    let encoding = &exits.encoding;
    if encoding.machine != machine.plan
        || *layout.machine() != machine.plan
        || *layout.pre_layout() != encoding.pre_layout
        || selected.target != machine.target
        || layout.target() != machine.target
        || physical.identity() != machine.physical_register_model
    {
        return Err(WholeFunctionExitContractError::RootMismatch);
    }
    let same_frame = match (&encoding.frame, frame) {
        (None, None) => true,
        (Some(plan), Some((frame, _))) => frame.has_plan(plan),
        _ => false,
    };
    if !same_frame {
        return Err(WholeFunctionExitContractError::RootMismatch);
    }
    let (mut policy, convention, stack_name, link_name, entry) =
        target_contract_inputs(physical, machine.target, &inputs.exits.abi)?;
    if convention.result_views.len() != 1 || convention.stack_alignment == 0 {
        return Err(WholeFunctionExitContractError::InvalidConvention);
    }
    let stack = view(physical, stack_name)?;
    let link = link_name.map(|name| view(physical, name)).transpose()?;
    let entry = match (entry, link) {
        (EntryAssumptionKind::ActivationStack, None) => {
            WholeFunctionEntryAssumption::CallerReturnAddressAtStackPointerV1
        }
        (EntryAssumptionKind::LinkRegister, Some(link)) => {
            WholeFunctionEntryAssumption::CallerLinkRegisterV1 {
                link_register: link.id,
            }
        }
        _ => return Err(WholeFunctionExitContractError::InvalidConvention),
    };
    let disposition = if let Some((frame, protocol)) = frame {
        if frame.plan().post_allocation_machine != machine.plan
            || frame.plan().register_environment != machine.register_environment
            || frame.plan().physical_register_model != machine.physical_register_model
            || frame.plan().target != machine.target
            || !frame.has_plan(&protocol.frame_layout)
            || protocol.target != machine.target
        {
            return Err(WholeFunctionExitContractError::RootMismatch);
        }
        policy = match policy {
            WholeFunctionExitPolicy::MicrosoftX64FramelessLeafV1 => {
                WholeFunctionExitPolicy::MicrosoftX64CanonicalFixedFrameV1
            }
            WholeFunctionExitPolicy::SystemVAMD64FramelessLeafV1 => {
                WholeFunctionExitPolicy::SystemVAMD64CanonicalFixedFrameV1
            }
            WholeFunctionExitPolicy::Aapcs64FramelessLeafV1 => {
                WholeFunctionExitPolicy::Aapcs64CanonicalFixedFrameV1
            }
            WholeFunctionExitPolicy::DarwinAapcs64FramelessLeafV1 => {
                WholeFunctionExitPolicy::DarwinAapcs64CanonicalFixedFrameV1
            }
            WholeFunctionExitPolicy::SystemVAMD64CanonicalFixedFrameV1
            | WholeFunctionExitPolicy::Aapcs64CanonicalFixedFrameV1
            | WholeFunctionExitPolicy::DarwinAapcs64CanonicalFixedFrameV1
            | WholeFunctionExitPolicy::MicrosoftX64CanonicalFixedFrameV1 => {
                return Err(WholeFunctionExitContractError::UnsupportedTargetPolicy);
            }
        };
        WholeFunctionFrameDisposition::CanonicalFixedFrameV1 {
            layout: frame.shared_plan(),
            protocol: Arc::clone(protocol),
        }
    } else {
        WholeFunctionFrameDisposition::FramelessV1
    };
    require_artifact(
        contract.post_allocation_machine == machine.plan
            && contract.register_environment == machine.register_environment
            && contract.physical_register_model == machine.physical_register_model
            && contract.pre_layout == encoding.pre_layout
            && contract.resolved_layout == **layout
            && contract.layout_custody == custody
            && contract.target == machine.target
            && contract.policy == policy
            && contract.frame == disposition
            && contract.hardening == WholeFunctionHardeningPolicy::NoAdditionalEntryExitHardeningV1
            && contract.entry_assumption == entry
            && contract.stack_pointer == stack.id
            && contract.stack_alignment == convention.stack_alignment
            && contract.red_zone_bytes == convention.red_zone_bytes
            && contract.result_view == convention.result_views[0]
            && contract.callee_saved_units == convention.callee_saved,
    )?;
    Ok(ValidationContext {
        stack_pointer: stack.id,
        link_register: link.map(|link| link.id),
        stack_units: UnitSet::from_slice(&stack.units),
        link_units: link
            .map(|link| UnitSet::from_slice(&link.units))
            .unwrap_or_default(),
        callee_saved: UnitSet::from_slice(&convention.callee_saved),
    })
}

pub(super) fn check_ordinary_exit_roster(
    inputs: &ValidationInputs<'_>,
    context: &ValidationContext,
) -> Result<(), WholeFunctionExitContractError> {
    use WholeFunctionExitContractError::{
        ArtifactMismatch, BlockRosterMismatch, FunctionRosterMismatch, InstructionRosterMismatch,
        MissingInstruction, NonReturnControlEffect, NonReturnStackEffect, OffsetOverflow,
    };
    let ValidationInputs {
        selected,
        machine,
        exits,
        physical,
        layout,
        frame,
        contract,
    } = inputs;
    let encoding = &exits.encoding;
    require_artifact(contract.functions.len() == selected.functions.len())?;
    if let Some((frame, protocol)) = frame
        && (frame.plan().functions.len() != selected.functions.len()
            || protocol.functions.len() != selected.functions.len())
    {
        return Err(WholeFunctionExitContractError::RootMismatch);
    }
    let encoded = &encoding.decoded;
    let mut layout_rows = if layout_rows_proven_unique(layout) {
        None
    } else {
        Some(unique_layout_rows(layout)?)
    };
    let layout_functions = layout.functions();
    let mut layout_function_index: Option<Vec<(MachineId, usize)>> = None;
    let mut frame_function_index: Option<Vec<(MachineId, usize)>> = None;
    let mut protocol_function_ids: Option<Vec<MachineId>> = None;
    let mut seen = FlatMachineSet::with_capacity(contract.functions.len());
    for (function_index, (claimed, function)) in contract
        .functions
        .iter()
        .zip(&selected.functions)
        .enumerate()
    {
        let callee_saved = function_preservation(
            machine,
            function_index,
            function.machine,
            physical,
            &context.callee_saved,
        )?;
        let inserted = seen.insert(claimed.machine);
        require_artifact(
            claimed.machine == function.machine
                && inserted
                && claimed.entry_block == function.entry_block
                && claimed.body_stack_delta == 0,
        )?;
        let machine_function = exits
            .function(claimed.machine)
            .ok_or(FunctionRosterMismatch(claimed.machine))?;
        let layout_function = if let Some(row) = layout_functions
            .get(function_index)
            .filter(|row| row.machine == claimed.machine)
        {
            row
        } else {
            let index = layout_function_index.get_or_insert_with(|| {
                let mut entries: Vec<(MachineId, usize)> = layout_functions
                    .iter()
                    .enumerate()
                    .map(|(row_index, row)| (row.machine, row_index))
                    .collect();
                if !entries.is_sorted_by_key(|&(machine, _)| machine) {
                    entries.sort_by_key(|&(machine, _)| machine);
                }
                entries
            });
            let row_index = index
                .binary_search_by_key(&claimed.machine, |&(machine, _)| machine)
                .ok()
                .map(|slot| index[slot].1)
                .ok_or(FunctionRosterMismatch(claimed.machine))?;
            &layout_functions[row_index]
        };
        if machine_function.blocks.len() != function.blocks.len()
            || layout_function.blocks.len() != function.blocks.len()
        {
            return Err(FunctionRosterMismatch(claimed.machine));
        }
        let function_frame = frame
            .map(|(frame, _)| {
                let frame_functions = &frame.plan().functions;
                if let Some(row) = frame_functions
                    .get(function_index)
                    .filter(|row| row.machine == claimed.machine)
                {
                    Ok(row)
                } else {
                    let index = frame_function_index.get_or_insert_with(|| {
                        let mut entries: Vec<(MachineId, usize)> = frame_functions
                            .iter()
                            .enumerate()
                            .map(|(row_index, row)| (row.machine, row_index))
                            .collect();
                        if !entries.is_sorted_by_key(|&(machine, _)| machine) {
                            entries.sort_by_key(|&(machine, _)| machine);
                        }
                        entries
                    });
                    let row_index = index
                        .binary_search_by_key(&claimed.machine, |&(machine, _)| machine)
                        .ok()
                        .map(|slot| index[slot].1)
                        .ok_or(FunctionRosterMismatch(claimed.machine))?;
                    Ok(&frame_functions[row_index])
                }
            })
            .transpose()?;
        if let Some((_, protocol)) = frame {
            let has_protocol_function = protocol
                .functions
                .get(function_index)
                .is_some_and(|row| row.machine == claimed.machine)
                || {
                    let ids = protocol_function_ids.get_or_insert_with(|| {
                        let mut ids: Vec<MachineId> =
                            protocol.functions.iter().map(|row| row.machine).collect();
                        if !ids.is_sorted() {
                            ids.sort_unstable();
                        }
                        ids
                    });
                    ids.binary_search(&claimed.machine).is_ok()
                };
            if !has_protocol_function {
                return Err(FunctionRosterMismatch(claimed.machine));
            }
        }
        let (allowed, link_write) = frame_permissions(physical, function_frame)?;
        let exact_control_privileged_exit = function_frame
            .is_some_and(|frame| frame.frame_size_bytes == 0 && frame.callee_save_slots.is_empty())
            && !function.blocks.iter().any(|block| {
                block.instructions.iter().any(|origin| {
                    matches!(
                        origin.control(),
                        Ok(Control::Return { .. } | Control::TailCall { .. })
                    )
                })
            })
            && machine_function.blocks.iter().any(|block| {
                block.instructions.iter().any(|row| {
                    row.alternative.encoded.control == MachineEncodedControlEffect::PrivilegedStopV1
                })
            });
        let mut modified = UnitSet::default();
        let mut returns = claimed.returns.iter();
        let mut process_exits = claimed.process_exits.iter();
        let mut crashes = claimed.crashes.iter();
        let mut machine_block_index: Option<Vec<(SelectedBlockId, usize)>> = None;
        let mut layout_block_index: Option<Vec<(SelectedBlockId, usize)>> = None;
        for (block_index, block) in function.blocks.iter().enumerate() {
            let machine_block = if let Some(row) = machine_function
                .blocks
                .get(block_index)
                .filter(|row| row.block == block.id)
            {
                row
            } else {
                let index = machine_block_index.get_or_insert_with(|| {
                    let mut entries: Vec<(SelectedBlockId, usize)> = machine_function
                        .blocks
                        .iter()
                        .enumerate()
                        .map(|(row_index, row)| (row.block, row_index))
                        .collect();
                    if !entries.is_sorted_by_key(|&(block_id, _)| block_id) {
                        entries.sort_by_key(|&(block_id, _)| block_id);
                    }
                    entries
                });
                let row_index = index
                    .binary_search_by_key(&block.id, |&(block_id, _)| block_id)
                    .ok()
                    .map(|slot| index[slot].1)
                    .ok_or(BlockRosterMismatch(block.id))?;
                &machine_function.blocks[row_index]
            };
            let layout_block = if let Some(row) = layout_function
                .blocks
                .get(block_index)
                .filter(|row| row.block == block.id)
            {
                row
            } else {
                let index = layout_block_index.get_or_insert_with(|| {
                    let mut entries: Vec<(SelectedBlockId, usize)> = layout_function
                        .blocks
                        .iter()
                        .enumerate()
                        .map(|(row_index, row)| (row.block, row_index))
                        .collect();
                    if !entries.is_sorted_by_key(|&(block_id, _)| block_id) {
                        entries.sort_by_key(|&(block_id, _)| block_id);
                    }
                    entries
                });
                let row_index = index
                    .binary_search_by_key(&block.id, |&(block_id, _)| block_id)
                    .ok()
                    .map(|slot| index[slot].1)
                    .ok_or(BlockRosterMismatch(block.id))?;
                &layout_function.blocks[row_index]
            };
            if machine_block.instructions.len() != block.instructions.len() {
                return Err(BlockRosterMismatch(block.id));
            }
            for (instruction_index, (origin, actual)) in block
                .instructions
                .iter()
                .zip(&machine_block.instructions)
                .enumerate()
            {
                let instruction = &actual.source;
                let control = origin.control().map_err(|_| ArtifactMismatch)?;
                let edge = match control {
                    Control::Return { psi_return_edge } => Some(*psi_return_edge),
                    Control::EliminateEmpty { .. }
                    | Control::OperationTrap { .. }
                    | Control::Crash { .. }
                    | Control::PrivilegeExit { .. }
                    | Control::HostedExitProcess { .. }
                    | Control::None
                    | Control::Jump { .. }
                    | Control::InternalCall { .. }
                    | Control::TailCall { .. }
                    | Control::NormalizedForeignCall { .. }
                    | Control::ConditionalBranch { .. } => None,
                };
                if origin.id != instruction.id {
                    return Err(InstructionRosterMismatch(instruction.id));
                }
                if instruction.id != actual.instruction {
                    return Err(InstructionRosterMismatch(instruction.id));
                }
                let encoding_row = &actual.encoding;
                let (resolved_block, resolved) = if let Some(candidate) = layout_block
                    .instructions
                    .get(instruction_index)
                    .filter(|row| row.instruction == instruction.id)
                {
                    (layout_block, candidate)
                } else {
                    let rows = match &mut layout_rows {
                        Some(rows) => rows,
                        None => layout_rows.insert(unique_layout_rows(layout)?),
                    };
                    *lookup_sorted(rows, (claimed.machine, instruction.id))
                        .ok_or(MissingInstruction(instruction.id))?
                };
                let relaxed_comparison = contract.layout_custody.relax_conditional_branches
                    && (instruction.comparison_branch() == Some(actual.alternative.key.family))
                    && actual.alternative.key.variant == 0
                    && resolved.alternative.family == actual.alternative.key.family
                    && resolved.alternative.variant == 1;
                if resolved_block.block != block.id
                    || encoding_row.alternative != actual.alternative.key
                    || (resolved.alternative != actual.alternative.key && !relaxed_comparison)
                {
                    return Err(InstructionRosterMismatch(instruction.id));
                }
                if !exact_control_privileged_exit {
                    let write_policy = PreservationWritePolicy {
                        callee_saved: &callee_saved,
                        link_units: &context.link_units,
                        stack_units: None,
                        allowed_callee_saved: &allowed,
                        allow_link_write: link_write,
                        fast_restricted_low: None,
                    };
                    write_policy.check_writes(
                        instruction.id,
                        inputs.exits.units(actual.unit_defs),
                        inputs.exits.units(actual.unit_clobbers),
                        encoded.footprint(encoding_row.footprint),
                        &mut modified,
                        &mut [],
                    )?;
                }
                if matches!(
                    control,
                    Control::EliminateEmpty { .. }
                        | Control::Crash { .. }
                        | Control::OperationTrap { .. }
                ) {
                    let end = resolved_block
                        .offset
                        .checked_add(resolved_block.byte_count)
                        .ok_or(OffsetOverflow)?;
                    validate_trap(
                        physical,
                        instruction,
                        actual,
                        encoding_row,
                        resolved,
                        end,
                        encoded,
                    )?;
                    if let Control::Crash { psi_edge, cause } = control {
                        let crash = crashes.next().ok_or(ArtifactMismatch)?;
                        require_artifact(
                            crash.block == block.id
                                && crash.psi_edge == *psi_edge
                                && crash.cause == *cause
                                && crash.instruction == instruction.id
                                && crash.offset == resolved.offset
                                && crash.bytes == resolved.bytes,
                        )?;
                    }
                } else if let Control::HostedExitProcess { completion_edge } = control {
                    if inputs
                        .exits
                        .units(actual.unit_defs)
                        .iter()
                        .chain(inputs.exits.units(actual.unit_clobbers))
                        .any(|unit| context.stack_units.contains(unit))
                        || transformed_implicit_writes_any(
                            encoding_row,
                            &context.stack_units,
                            encoded,
                        )
                    {
                        return Err(NonReturnStackEffect(instruction.id));
                    }
                    let exited = process_exits.next().ok_or(ArtifactMismatch)?;
                    let end = resolved_block
                        .offset
                        .checked_add(resolved_block.byte_count)
                        .ok_or(OffsetOverflow)?;
                    validate_process_exit(
                        physical,
                        instruction,
                        actual,
                        encoding_row,
                        resolved,
                        end,
                        encoded,
                    )?;
                    require_artifact(
                        exited.block == block.id
                            && exited.completion_edge == *completion_edge
                            && exited.instruction == instruction.id
                            && exited.offset == resolved.offset
                            && exited.bytes == resolved.bytes,
                    )?;
                } else if let Some(edge) = edge {
                    let claimed_return = returns.next().ok_or(ArtifactMismatch)?;
                    let end = resolved_block
                        .offset
                        .checked_add(resolved_block.byte_count)
                        .ok_or(OffsetOverflow)?;
                    check_claimed_return(
                        context,
                        machine.target.architecture,
                        block.id,
                        edge,
                        instruction,
                        actual,
                        encoding_row,
                        resolved,
                        end,
                        claimed_return,
                        encoded,
                    )?;
                } else if let Some(call_target) = instruction.call() {
                    if function_frame.is_none() {
                        return Err(NonReturnControlEffect(instruction.id));
                    }
                    validate_internal_call(
                        machine.target,
                        physical,
                        context.stack_pointer,
                        instruction.id,
                        call_target,
                        encoding_row,
                        resolved,
                        encoded,
                    )?;
                } else if let Some(foreign_constraint) = instruction.foreign() {
                    if function_frame.is_none()
                        && foreign_constraint.family
                            != register_model::RegisterConstraintFamily::SystemCall
                    {
                        return Err(NonReturnControlEffect(instruction.id));
                    }
                    validate_normalized_foreign_call(
                        &exits.abi,
                        context.stack_pointer,
                        instruction.id,
                        foreign_constraint,
                        encoding_row,
                        resolved,
                        encoded,
                    )?;
                } else {
                    let is_privileged_stop = actual.alternative.encoded.control
                        == MachineEncodedControlEffect::PrivilegedStopV1;
                    if !is_privileged_stop
                        && (inputs
                            .exits
                            .units(actual.unit_defs)
                            .iter()
                            .chain(inputs.exits.units(actual.unit_clobbers))
                            .any(|unit| context.stack_units.contains(unit))
                            || transformed_implicit_writes_any(
                                encoding_row,
                                &context.stack_units,
                                encoded,
                            ))
                    {
                        return Err(NonReturnStackEffect(instruction.id));
                    }
                    validate_current_non_return(
                        instruction.id,
                        &instruction.non_return,
                        encoding_row,
                        resolved,
                        encoded,
                    )?;
                }
            }
        }
        require_artifact(
            returns.next().is_none() && process_exits.next().is_none() && crashes.next().is_none(),
        )?;
        if function_frame.is_some() && modified != allowed {
            return Err(WholeFunctionExitContractError::FramePreservationMismatch(
                claimed.machine,
            ));
        }
        require_artifact(modified.eq_sorted_slice(&claimed.modified_callee_saved_units))?;
    }
    Ok(())
}

fn check_claimed_return(
    context: &ValidationContext,
    architecture: Architecture,
    block: SelectedBlockId,
    edge: EdgeId,
    selected: &ExitSourceRequirements,
    machine: &ExitRowRequirements,
    encoding: &ExitInstructionEncoding,
    layout: &ResolvedSelectedFormRow,
    end: u64,
    claimed: &WholeFunctionReturnEvidence,
    encoded: &machine_code::SelectedFormEncodedRowStore,
) -> Result<(), WholeFunctionExitContractError> {
    use WholeFunctionExitContractError::{
        ArtifactMismatch, OffsetOverflow, ReturnEncodingMismatch,
    };
    require_artifact(
        claimed.block == block
            && claimed.psi_return_edge == edge
            && claimed.instruction == selected.id
            && claimed.offset == layout.offset
            && claimed.bytes == layout.bytes
            && layout.branch.is_none(),
    )?;
    if !matches!(encoding.form, ExitInstructionForm::Encoded) {
        return Err(ReturnEncodingMismatch(selected.id));
    }
    let Some((bytes, footprint)) = encoding.decoded(encoded) else {
        return Err(ReturnEncodingMismatch(selected.id));
    };
    require_artifact(bytes == claimed.bytes && footprint.encoded == machine.alternative.encoded)?;
    let actual_end = claimed
        .offset
        .checked_add(u64::try_from(claimed.bytes.len()).map_err(|_| OffsetOverflow)?)
        .ok_or(OffsetOverflow)?;
    require_artifact(actual_end == end)?;
    require_artifact(&claimed.value == selected.returned()?)?;
    let effects = &footprint.encoded;
    require_artifact(
        claimed.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
            && effects.trap == claimed.trap,
    )?;
    match (&claimed.mechanism, architecture) {
        (
            WholeFunctionReturnMechanism::X86ActivationStackReturnV1 {
                stack_pointer,
                read_bytes,
                pop_bytes,
            },
            Architecture::X86_64,
        ) => {
            require_artifact(
                *stack_pointer == context.stack_pointer
                    && *read_bytes == 8
                    && *pop_bytes == 8
                    && claimed.bytes == [0xc3]
                    && effects.memory
                        == MachineEncodedMemoryEffect::ReadActivationStackV1 {
                            stack_pointer: *stack_pointer,
                            byte_count: *read_bytes,
                        }
                    && effects.stack
                        == MachineEncodedStackEffect::PopBytesV1 {
                            stack_pointer: *stack_pointer,
                            byte_count: *pop_bytes,
                        }
                    && effects.control == MachineEncodedControlEffect::ReturnFromActivationStackV1,
            )?;
        }
        (
            WholeFunctionReturnMechanism::Aarch64LinkRegisterReturnV1 {
                stack_pointer,
                link_register,
            },
            Architecture::Aarch64,
        ) => {
            require_artifact(
                *stack_pointer == context.stack_pointer
                    && Some(*link_register) == context.link_register
                    && claimed.bytes == [0xc0, 0x03, 0x5f, 0xd6]
                    && effects.memory == MachineEncodedMemoryEffect::NoneV1
                    && effects.stack == MachineEncodedStackEffect::UnchangedV1
                    && effects.control
                        == MachineEncodedControlEffect::ReturnIndirectRegisterV1 {
                            target: *link_register,
                        },
            )?;
        }
        _ => return Err(ArtifactMismatch),
    }
    Ok(())
}

const FLAT_MACHINE_HASH_THRESHOLD: usize = 16;

// Flat set of seen `MachineId`s: appends in O(1) for monotone input, falls back
// to sorted binary search below `FLAT_MACHINE_HASH_THRESHOLD`, and promotes to an
// open-addressed linear-probing table once unsorted size exceeds the threshold.
struct FlatMachineSet {
    entries: Vec<MachineId>,
    buckets: Vec<usize>, // Power-of-two table of indices into `entries`; `usize::MAX` marks empty slots.
}

impl FlatMachineSet {
    fn with_capacity(capacity: usize) -> Self {
        Self {
            entries: Vec::with_capacity(capacity),
            buckets: Vec::new(),
        }
    }

    fn hash_machine(machine: MachineId) -> usize {
        let mixed = machine.get().wrapping_mul(0x9e37_79b9_7f4a_7c15);
        (mixed ^ (mixed >> 32)) as usize
    }

    fn rebuild_buckets(&mut self, min_entries: usize) {
        let bucket_count = (min_entries.saturating_mul(2)).max(32).next_power_of_two();
        self.buckets.clear();
        self.buckets.resize(bucket_count, usize::MAX);
        let mask = bucket_count - 1;
        for (entry_index, &machine) in self.entries.iter().enumerate() {
            let mut bucket_index = Self::hash_machine(machine) & mask;
            while self.buckets[bucket_index] != usize::MAX {
                bucket_index = (bucket_index + 1) & mask;
            }
            self.buckets[bucket_index] = entry_index;
        }
    }

    fn insert(&mut self, machine: MachineId) -> bool {
        if self.buckets.is_empty() {
            match self.entries.last().copied() {
                None => {
                    self.entries.push(machine);
                    return true;
                }
                Some(last) if machine > last => {
                    self.entries.push(machine);
                    return true;
                }
                Some(last) if machine == last => return false,
                Some(_) => {}
            }
            if self.entries.len() < FLAT_MACHINE_HASH_THRESHOLD {
                match self.entries.binary_search(&machine) {
                    Ok(_) => return false,
                    Err(slot) => {
                        self.entries.insert(slot, machine);
                        return true;
                    }
                }
            }
            self.rebuild_buckets(self.entries.len() + 1);
        } else if (self.entries.len() + 1) * 2 > self.buckets.len() {
            self.rebuild_buckets(self.entries.len() + 1);
        }

        let mask = self.buckets.len() - 1;
        let mut bucket_index = Self::hash_machine(machine) & mask;
        loop {
            let entry_index = self.buckets[bucket_index];
            if entry_index == usize::MAX {
                let new_index = self.entries.len();
                self.entries.push(machine);
                self.buckets[bucket_index] = new_index;
                return true;
            }
            if self.entries[entry_index] == machine {
                return false;
            }
            bucket_index = (bucket_index + 1) & mask;
        }
    }
}
