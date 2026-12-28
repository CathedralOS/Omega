// Constructs a `WholeFunctionExitContract` directly over the frozen
// `PostAllocationMachineProgram` and flat `SelectedFormEncoding` rows without
// materializing `EncodedExitRequirements` or `FragmentOrigins`.

use super::instructions::*;
use super::*;
use encoding_admission::exit_requirements::{
    prepare_process_exit, prepare_return_value, prepare_trap, scalar_return_view,
    validate_non_return_effects,
};
use encoding_admission::fragment_origins::{ExitControl, FunctionOriginCursor};
use selected_instructions::{
    MachineAlternativeFamily, SelectedInstructionKind, SelectedTerminator, terminator_instruction,
};

fn matches_positional_unique<A, B, K: Ord>(
    expected: impl ExactSizeIterator<Item = A>,
    candidate: impl ExactSizeIterator<Item = B>,
    expected_key: impl Fn(A) -> K,
    candidate_key: impl Fn(B) -> K,
) -> bool {
    if expected.len() != candidate.len() {
        return false;
    }
    let mut prev: Option<K> = None;
    for (expected_row, candidate_row) in expected.zip(candidate) {
        let key = candidate_key(candidate_row);
        if expected_key(expected_row) != key {
            return false;
        }
        if let Some(prev_key) = &prev
            && key <= *prev_key
        {
            return false;
        }
        prev = Some(key);
    }
    true
}

pub(crate) fn check_exits(
    program: &FunctionExitLayout<'_>,
    retain: bool,
) -> Result<Option<WholeFunctionExitContract>, WholeFunctionExitContractError> {
    let layout_custody = program.custody;
    let source = program.source;
    let machine = program.frame_demands;
    let physical = program.physical;
    let encoding = program.encoding;
    let layout = program.layout;
    let frame_inputs = Some((program.frame, program.protocol));
    use WholeFunctionExitContractError::{
        BlockRosterMismatch, FunctionRosterMismatch, InstructionRosterMismatch, InvalidConvention,
        MissingInstruction, NonReturnControlEffect, NonReturnMemoryEffect, NonReturnStackEffect,
        OffsetOverflow, RootMismatch,
    };
    let encoding_machine = encoding.machine();
    let pre_layout_handle = machine_code::SelectedFormEncodingHandle::of(encoding);
    if *encoding_machine != machine.plan
        || *layout.machine() != machine.plan
        || *layout.pre_layout() != pre_layout_handle
        || source.target != machine.target
        || layout.target() != machine.target
        || machine.physical_register_model != physical.identity()
    {
        return Err(RootMismatch);
    }

    if encoding.frame.as_ref() != frame_inputs.map(|(frame, _)| frame) {
        return Err(RootMismatch);
    }
    let target = machine.target;
    let abi = register_environment::TargetExitAbi::from_environment(&source.environment);
    let (frameless_policy, convention, stack_name, link_name, entry_assumption) =
        target_contract_inputs(physical, target, &abi)?;
    let (ordinary_policy, frame_disposition) = match frame_inputs {
        None => (frameless_policy, WholeFunctionFrameDisposition::FramelessV1),
        Some((frame, protocol)) => {
            if frame.post_allocation_machine != machine.plan
                || frame.register_environment != machine.register_environment
                || frame.physical_register_model != machine.physical_register_model
                || frame.target != target
                || protocol.frame_layout != *frame
                || protocol.target != target
            {
                return Err(RootMismatch);
            }
            let policy = match frameless_policy {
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
            (
                policy,
                WholeFunctionFrameDisposition::CanonicalFixedFrameV1 {
                    layout: Arc::clone(frame),
                    protocol: Arc::clone(protocol),
                },
            )
        }
    };
    if convention.result_views.len() != 1 || convention.stack_alignment == 0 {
        return Err(InvalidConvention);
    }
    let stack_pointer = view(physical, stack_name)?.id;
    let result_view = convention.result_views[0];
    let integer_view = abi
        .preservation(physical)
        .and_then(|selected| selected.convention.result_views.first())
        .and_then(|view_id| physical.model().view(*view_id));
    let link_register = link_name
        .map(|name| view(physical, name).map(|view| view.id))
        .transpose()?;
    let entry_assumption = match (entry_assumption, link_register) {
        (EntryAssumptionKind::ActivationStack, None) => {
            WholeFunctionEntryAssumption::CallerReturnAddressAtStackPointerV1
        }
        (EntryAssumptionKind::LinkRegister, Some(link_register)) => {
            WholeFunctionEntryAssumption::CallerLinkRegisterV1 { link_register }
        }
        _ => return Err(InvalidConvention),
    };

    let encoded = encoding.encoded();
    let all_enc_rows = encoding.rows();
    // Check uniqueness before any per-function refusals. Only a reordered
    // layout or a positional miss needs the shared instruction index.
    let layout_rows = std::sync::OnceLock::new();
    let indexed_rows = || {
        layout_rows
            .get_or_init(|| unique_layout_rows(layout))
            .as_ref()
            .map_err(Clone::clone)
    };
    if !layout_rows_proven_unique(layout) {
        indexed_rows()?;
    }
    let machine_rows = source.machine.functions();
    let layout_fns_slice = layout.functions();
    let machine_functions = if matches_positional_unique(
        source.functions.iter(),
        machine_rows.iter(),
        |function: &selected_instructions::SelectedFunction| function.machine,
        |function| function.machine,
    ) {
        None
    } else {
        let index = sorted_dedup_index(
            machine_rows
                .iter()
                .map(|function| (function.machine, function)),
        );
        if index.len() != source.functions.len() {
            return Err(RootMismatch);
        }
        Some(index)
    };
    let layout_functions = if matches_positional_unique(
        source.functions.iter(),
        layout_fns_slice.iter(),
        |function| function.machine,
        |function| function.machine,
    ) {
        None
    } else {
        let index = sorted_dedup_index(
            layout_fns_slice
                .iter()
                .map(|function| (function.machine, function)),
        );
        if index.len() != source.functions.len() {
            return Err(RootMismatch);
        }
        Some(index)
    };

    let callee_saved = UnitSet::from_slice(&convention.callee_saved);
    let stack_units = UnitSet::from_slice(&view(physical, stack_name)?.units);
    let link_units = link_name
        .map(|name| {
            view(physical, name).map(|register_view| UnitSet::from_slice(&register_view.units))
        })
        .transpose()?
        .unwrap_or_default();

    let (frame_functions, protocol_functions) = if let Some((frame, protocol)) = frame_inputs {
        let frame_index = if matches_positional_unique(
            source.functions.iter(),
            frame.functions.iter(),
            |function| function.machine,
            |function| function.machine,
        ) {
            None
        } else {
            let index = sorted_dedup_index(
                frame
                    .functions
                    .iter()
                    .map(|function| (function.machine, function)),
            );
            if index.len() != source.functions.len() {
                return Err(RootMismatch);
            }
            Some(index)
        };
        let protocol_index = if matches_positional_unique(
            source.functions.iter(),
            protocol.functions.iter(),
            |function| function.machine,
            |function| function.machine,
        ) {
            None
        } else {
            let index = sorted_dedup_index(
                protocol
                    .functions
                    .iter()
                    .map(|function| (function.machine, function)),
            );
            if index.len() != source.functions.len() {
                return Err(RootMismatch);
            }
            Some(index)
        };
        (frame_index, protocol_index)
    } else {
        (None, None)
    };
    let global_restricted_low = if callee_saved.high.is_empty()
        && link_units.high.is_empty()
        && stack_units.high.is_empty()
    {
        Some(callee_saved.low | link_units.low | stack_units.low)
    } else {
        None
    };

    let mut clean_footprint_addrs = [0usize; 2048];
    let mut enc_cursor = 0usize;
    let mut functions = if retain {
        Vec::with_capacity(source.functions.len())
    } else {
        Vec::new()
    };
    for (function_index, function) in source.functions.iter().enumerate() {
        let fn_row_count: usize = function
            .blocks
            .iter()
            .map(|block| block.instructions.len() + 1)
            .sum();
        let fn_end = enc_cursor
            .saturating_add(fn_row_count)
            .min(all_enc_rows.len());
        let mut enc_iter = all_enc_rows[enc_cursor..fn_end].iter();
        enc_cursor = enc_cursor.saturating_add(fn_row_count);

        let function_frame = match frame_inputs {
            None => None,
            Some((frame, _)) => match &frame_functions {
                None => Some(&frame.functions[function_index]),
                Some(index) => Some(
                    lookup_sorted(index, function.machine)
                        .copied()
                        .ok_or(FunctionRosterMismatch(function.machine))?,
                ),
            },
        };
        if let Some(index) = &protocol_functions
            && lookup_sorted(index, function.machine).is_none()
        {
            return Err(FunctionRosterMismatch(function.machine));
        }
        let (allowed_callee_saved, allow_link_write) = frame_permissions(physical, function_frame)?;
        let callee_saved = function_preservation(
            machine,
            function_index,
            function.machine,
            physical,
            &callee_saved,
        )?;
        let fast_restricted_low = global_restricted_low.filter(|&mask| {
            callee_saved.high.is_empty()
                && link_units.high.is_empty()
                && stack_units.high.is_empty()
                && ((callee_saved.low | link_units.low | stack_units.low) & !mask) == 0
        });
        let mut modified_callee_saved = UnitSet::default();
        let machine_function = match &machine_functions {
            None => machine_rows.at(function_index),
            Some(index) => lookup_sorted(index, function.machine)
                .copied()
                .ok_or(FunctionRosterMismatch(function.machine))?,
        };
        let layout_function = match &layout_functions {
            None => &layout_fns_slice[function_index],
            Some(index) => lookup_sorted(index, function.machine)
                .copied()
                .ok_or(FunctionRosterMismatch(function.machine))?,
        };
        let machine_blocks = if matches_positional_unique(
            function.blocks.iter(),
            machine_function.blocks.iter(),
            |block| block.id,
            |block| block.block,
        ) {
            None
        } else {
            let index = sorted_dedup_index(
                machine_function
                    .blocks
                    .iter()
                    .map(|block| (block.block, block)),
            );
            if index.len() != function.blocks.len() {
                return Err(FunctionRosterMismatch(function.machine));
            }
            Some(index)
        };
        let layout_blocks = if matches_positional_unique(
            function.blocks.iter(),
            layout_function.blocks.iter(),
            |block| block.id,
            |block| block.block,
        ) {
            None
        } else {
            let index = sorted_dedup_index(
                layout_function
                    .blocks
                    .iter()
                    .map(|block| (block.block, block)),
            );
            if index.len() != function.blocks.len() {
                return Err(FunctionRosterMismatch(function.machine));
            }
            Some(index)
        };

        let exact_control_privileged_exit = function_frame
            .is_some_and(|frame| frame.frame_size_bytes == 0 && frame.callee_save_slots.is_empty())
            && !function.blocks.iter().any(|block| {
                matches!(
                    block.terminator,
                    SelectedTerminator::Return { .. } | SelectedTerminator::TailCall { .. }
                )
            })
            && machine_function.blocks.iter().any(|block| {
                block.instructions.iter().any(|row| {
                    row.alternative.encoded.control == MachineEncodedControlEffect::PrivilegedStopV1
                })
            });

        let mut origin_cursor = FunctionOriginCursor::new(function);
        let mut returns = Vec::new();
        let mut process_exits = Vec::new();
        let mut crashes = Vec::new();
        for (block_index, block) in function.blocks.iter().enumerate() {
            let machine_block = match &machine_blocks {
                None => machine_function.blocks.at(block_index),
                Some(index) => lookup_sorted(index, block.id)
                    .copied()
                    .ok_or(BlockRosterMismatch(block.id))?,
            };
            let layout_block = match &layout_blocks {
                None => &layout_function.blocks[block_index],
                Some(index) => lookup_sorted(index, block.id)
                    .copied()
                    .ok_or(BlockRosterMismatch(block.id))?,
            };
            if machine_block.instructions.len() != block.instructions.len() + 1 {
                return Err(BlockRosterMismatch(block.id));
            }
            let terminal = terminator_instruction(&block.terminator);
            let terminal_id = terminal.id;
            for (instruction_index, (instruction, machine_instruction)) in block
                .instructions
                .iter()
                .chain(std::iter::once(terminal))
                .zip(&machine_block.instructions)
                .enumerate()
            {
                let enc_row = enc_iter.next().ok_or(MissingInstruction(instruction.id))?;
                if enc_row.instruction != instruction.id
                    || machine_instruction.instruction != instruction.id
                {
                    return Err(InstructionRosterMismatch(instruction.id));
                }
                let control = origin_cursor
                    .exit_control_for(function, block, terminal_id, instruction)
                    .map_err(|_| RootMismatch)?;
                let return_edge = match control {
                    ExitControl::Return { psi_return_edge } => Some(psi_return_edge),
                    ExitControl::None
                    | ExitControl::EliminateEmpty
                    | ExitControl::OperationTrap
                    | ExitControl::Crash { .. }
                    | ExitControl::HostedExitProcess { .. }
                    | ExitControl::Other => None,
                };
                let (resolved_block, resolved_row) = if let Some(candidate) = layout_block
                    .instructions
                    .get(instruction_index)
                    .filter(|row| row.instruction == instruction.id)
                {
                    (layout_block, candidate)
                } else {
                    let rows = indexed_rows()?;
                    *lookup_sorted(rows, (function.machine, instruction.id))
                        .ok_or(MissingInstruction(instruction.id))?
                };
                #[allow(clippy::wildcard_enum_match_arm)]
                // Subset dispatch over 595+ variant SelectedInstructionKind catalog.
                let comparison_branch = match instruction.kind {
                    SelectedInstructionKind::ConditionalBranchU64LessThan => {
                        Some(MachineAlternativeFamily::ConditionalBranchU64LessThan)
                    }
                    SelectedInstructionKind::ConditionalBranchI64LessThan => {
                        Some(MachineAlternativeFamily::ConditionalBranchI64LessThan)
                    }
                    SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual => {
                        Some(MachineAlternativeFamily::ConditionalBranchU64GreaterOrEqual)
                    }
                    SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual => {
                        Some(MachineAlternativeFamily::ConditionalBranchI64GreaterOrEqual)
                    }
                    SelectedInstructionKind::ConditionalBranchU64LessOrEqual => {
                        Some(MachineAlternativeFamily::ConditionalBranchU64LessOrEqual)
                    }
                    SelectedInstructionKind::ConditionalBranchU64GreaterThan => {
                        Some(MachineAlternativeFamily::ConditionalBranchU64GreaterThan)
                    }
                    _ => None,
                };
                let relaxed_less_than_alternative = layout_custody.relax_conditional_branches
                    && (comparison_branch == Some(machine_instruction.alternative.key.family))
                    && machine_instruction.alternative.key.variant == 0
                    && resolved_row.alternative.family
                        == machine_instruction.alternative.key.family
                    && resolved_row.alternative.variant == 1;
                if resolved_block.block != block.id
                    || enc_row.alternative != machine_instruction.alternative.key
                    || (resolved_row.alternative != machine_instruction.alternative.key
                        && !relaxed_less_than_alternative)
                {
                    return Err(InstructionRosterMismatch(instruction.id));
                }
                let is_privileged_stop = machine_instruction.alternative.encoded.control
                    == MachineEncodedControlEffect::PrivilegedStopV1;
                let enc_footprint = encoded.footprint(enc_row.footprint);
                let touches_stack = if !exact_control_privileged_exit {
                    let write_policy = PreservationWritePolicy {
                        callee_saved: &callee_saved,
                        link_units: &link_units,
                        stack_units: (!is_privileged_stop).then_some(&stack_units),
                        allowed_callee_saved: &allowed_callee_saved,
                        allow_link_write,
                        fast_restricted_low,
                    };
                    write_policy.check_writes(
                        instruction.id,
                        machine_instruction.unit_defs.as_slice(),
                        machine_instruction.unit_clobbers.as_slice(),
                        enc_footprint,
                        &mut modified_callee_saved,
                        &mut clean_footprint_addrs,
                    )?
                } else {
                    false
                };
                if matches!(
                    control,
                    ExitControl::EliminateEmpty
                        | ExitControl::Crash { .. }
                        | ExitControl::OperationTrap
                ) {
                    let encoding_row = ExitInstructionEncoding::from_row(enc_row);
                    let end = resolved_block
                        .offset
                        .checked_add(resolved_block.byte_count)
                        .ok_or(OffsetOverflow)?;
                    let trap_req = prepare_trap(physical, instruction, &machine_instruction)?;
                    validate_trap_bytes(
                        instruction.id,
                        &trap_req,
                        &encoding_row,
                        resolved_row,
                        end,
                        encoded,
                    )?;
                    if retain && let ExitControl::Crash { psi_edge, cause } = control {
                        crashes.push(machine_code::WholeFunctionCrashEvidence {
                            block: block.id,
                            psi_edge,
                            cause,
                            instruction: instruction.id,
                            offset: resolved_row.offset,
                            bytes: resolved_row.bytes.to_vec(),
                        });
                    }
                } else if let ExitControl::HostedExitProcess { completion_edge } = control {
                    let encoding_row = ExitInstructionEncoding::from_row(enc_row);
                    if machine_instruction
                        .unit_defs
                        .iter()
                        .chain(machine_instruction.unit_clobbers.iter())
                        .any(|unit| stack_units.contains(unit))
                        || transformed_implicit_writes_any(&encoding_row, &stack_units, encoded)
                    {
                        return Err(NonReturnStackEffect(instruction.id));
                    }
                    let end = resolved_block
                        .offset
                        .checked_add(resolved_block.byte_count)
                        .ok_or(OffsetOverflow)?;
                    let process_req = prepare_process_exit(
                        physical,
                        function,
                        block,
                        completion_edge,
                        instruction,
                        &machine_instruction,
                    )?;
                    match process_req {
                        ProcessExitRequirements::Hosted => {
                            let Some((bytes, footprint)) = encoding_row.decoded(encoded) else {
                                return Err(InstructionRosterMismatch(instruction.id));
                            };
                            if !matches!(encoding_row.form, ExitInstructionForm::Encoded)
                                || encoding_row.disposition != ExitInstructionDisposition::Retained
                                || bytes.is_empty()
                                || bytes != resolved_row.bytes
                                || resolved_row.branch.is_some()
                                || encoding_row.address.is_some()
                                || resolved_row.offset.checked_add(bytes.len() as u64) != Some(end)
                                || footprint.encoded.control
                                    != MachineEncodedControlEffect::HostedExitOrTrapV1
                                || footprint.encoded.trap
                                    != MachineEncodedTrapBehavior::HostedExitReturnedV1
                                || footprint.encoded.stack != MachineEncodedStackEffect::UnchangedV1
                                || footprint.encoded.memory != MachineEncodedMemoryEffect::NoneV1
                                || footprint.encoded.external_operand_reads != [0]
                                || !footprint.encoded.external_operand_writes.is_empty()
                            {
                                return Err(NonReturnControlEffect(instruction.id));
                            }
                        }
                        ProcessExitRequirements::Trap(trap_req) => {
                            validate_trap_bytes(
                                instruction.id,
                                &trap_req,
                                &encoding_row,
                                resolved_row,
                                end,
                                encoded,
                            )?;
                        }
                    }
                    if retain {
                        process_exits.push(machine_code::WholeFunctionProcessExitEvidence {
                            block: block.id,
                            completion_edge,
                            instruction: instruction.id,
                            offset: resolved_row.offset,
                            bytes: resolved_row.bytes.to_vec(),
                        });
                    }
                } else if let Some(psi_return_edge) = return_edge {
                    let encoding_row = ExitInstructionEncoding::from_row(enc_row);
                    let layout_block_end = resolved_block
                        .offset
                        .checked_add(resolved_block.byte_count)
                        .ok_or(OffsetOverflow)?;
                    let scalar_view = (instruction.kind == SelectedInstructionKind::ReturnScalar)
                        .then(|| {
                            scalar_return_view(
                                physical,
                                target,
                                &function.virtual_registers,
                                instruction,
                                result_view,
                            )
                        })
                        .transpose()?;
                    let value = prepare_return_value(
                        instruction,
                        &machine_instruction,
                        scalar_view.or(integer_view.map(|view| view.id)),
                    )?;
                    let (bytes, effects): (&[u8], &MachineEncodedEffects) =
                        match (&encoding_row.form, encoding_row.decoded(encoded)) {
                            (ExitInstructionForm::Encoded, Some((bytes, footprint))) => {
                                (bytes, &footprint.encoded)
                            }
                            _ => {
                                return Err(
                                    WholeFunctionExitContractError::ReturnEncodingMismatch(
                                        instruction.id,
                                    ),
                                );
                            }
                        };
                    if bytes != resolved_row.bytes
                        || resolved_row.branch.is_some()
                        || effects != &machine_instruction.alternative.encoded
                    {
                        return Err(WholeFunctionExitContractError::ReturnEncodingMismatch(
                            instruction.id,
                        ));
                    }
                    let end = resolved_row
                        .offset
                        .checked_add(bytes.len() as u64)
                        .ok_or(OffsetOverflow)?;
                    if end != layout_block_end {
                        return Err(WholeFunctionExitContractError::ReturnPlacementMismatch(
                            instruction.id,
                        ));
                    }
                    let mechanism = match target.architecture {
                        Architecture::X86_64 => {
                            if effects.memory
                                != (MachineEncodedMemoryEffect::ReadActivationStackV1 {
                                    stack_pointer,
                                    byte_count: 8,
                                })
                                || effects.stack
                                    != (MachineEncodedStackEffect::PopBytesV1 {
                                        stack_pointer,
                                        byte_count: 8,
                                    })
                                || effects.control
                                    != MachineEncodedControlEffect::ReturnFromActivationStackV1
                                || bytes != [0xc3]
                            {
                                return Err(WholeFunctionExitContractError::ReturnEffectsMismatch(
                                    instruction.id,
                                ));
                            }
                            WholeFunctionReturnMechanism::X86ActivationStackReturnV1 {
                                stack_pointer,
                                read_bytes: 8,
                                pop_bytes: 8,
                            }
                        }
                        Architecture::Aarch64 => {
                            let link_register = link_register.ok_or(
                                WholeFunctionExitContractError::ReturnEffectsMismatch(
                                    instruction.id,
                                ),
                            )?;
                            if effects.memory != MachineEncodedMemoryEffect::NoneV1
                                || effects.stack != MachineEncodedStackEffect::UnchangedV1
                                || effects.control
                                    != (MachineEncodedControlEffect::ReturnIndirectRegisterV1 {
                                        target: link_register,
                                    })
                                || bytes != [0xc0, 0x03, 0x5f, 0xd6]
                            {
                                return Err(WholeFunctionExitContractError::ReturnEffectsMismatch(
                                    instruction.id,
                                ));
                            }
                            WholeFunctionReturnMechanism::Aarch64LinkRegisterReturnV1 {
                                stack_pointer,
                                link_register,
                            }
                        }
                        Architecture::Riscv64
                        | Architecture::Alpha
                        | Architecture::Wasm32
                        | Architecture::Wasm64 => {
                            return Err(WholeFunctionExitContractError::ReturnEffectsMismatch(
                                instruction.id,
                            ));
                        }
                    };
                    if effects.trap != MachineEncodedTrapBehavior::MayArchitecturalFaultV1 {
                        return Err(WholeFunctionExitContractError::ReturnEffectsMismatch(
                            instruction.id,
                        ));
                    }
                    if retain {
                        returns.push(WholeFunctionReturnEvidence {
                            block: block.id,
                            psi_return_edge,
                            instruction: instruction.id,
                            offset: resolved_row.offset,
                            bytes: resolved_row.bytes.to_vec(),
                            value,
                            trap: effects.trap,
                            mechanism,
                        });
                    }
                } else {
                    if let Some(call_target) = instruction.kind.call_target() {
                        if function_frame.is_none() {
                            return Err(NonReturnControlEffect(instruction.id));
                        }
                        let encoding_row = ExitInstructionEncoding::from_row(enc_row);
                        validate_internal_call(
                            target,
                            physical,
                            stack_pointer,
                            instruction.id,
                            call_target,
                            &encoding_row,
                            resolved_row,
                            encoded,
                        )?;
                        continue;
                    }
                    if matches!(
                        instruction.kind,
                        SelectedInstructionKind::NormalizedForeignCall { .. }
                    ) {
                        let foreign_constraint = instruction.constraint;
                        if function_frame.is_none()
                            && foreign_constraint.family
                                != register_model::RegisterConstraintFamily::SystemCall
                        {
                            return Err(NonReturnControlEffect(instruction.id));
                        }
                        let encoding_row = ExitInstructionEncoding::from_row(enc_row);
                        validate_normalized_foreign_call(
                            &abi,
                            stack_pointer,
                            instruction.id,
                            foreign_constraint,
                            &encoding_row,
                            resolved_row,
                            encoded,
                        )?;
                        continue;
                    }
                    if !is_privileged_stop && touches_stack {
                        return Err(NonReturnStackEffect(instruction.id));
                    }
                    // Fast zero-allocation in-place non-return validation (~95% of all rows!).
                    let expected_effects = if let Some(footprint) = enc_footprint {
                        &footprint.encoded
                    } else if let machine_code::SelectedFormEncodingState::DeferredControl {
                        alternatives,
                        ..
                    } = &enc_row.state
                    {
                        &alternatives.baseline.footprint.encoded
                    } else {
                        return Err(InstructionRosterMismatch(instruction.id));
                    };
                    let address = if enc_row.address.is_some() {
                        encoded.address(enc_row.address)
                    } else {
                        None
                    };
                    validate_non_return_effects(
                        target.architecture,
                        instruction.id,
                        instruction.kind,
                        expected_effects,
                        address,
                    )?;
                    let effects = match &enc_row.state {
                        machine_code::SelectedFormEncodingState::Encoded
                        | machine_code::SelectedFormEncodingState::UnresolvedImageAddress {
                            ..
                        } => {
                            let bytes = encoded.bytes(enc_row.code);
                            let footprint = enc_footprint
                                .ok_or(InstructionRosterMismatch(instruction.id))?;
                            if bytes != resolved_row.bytes || resolved_row.branch.is_some() {
                                return Err(InstructionRosterMismatch(instruction.id));
                            }
                            &footprint.encoded
                        }
                        machine_code::SelectedFormEncodingState::UnresolvedInternalMachineCall {
                            ..
                        }
                        | machine_code::SelectedFormEncodingState::UnresolvedNormalizedForeignCall {
                            ..
                        } => return Err(NonReturnControlEffect(instruction.id)),
                        machine_code::SelectedFormEncodingState::DeferredControl { .. } => {
                            resolved_row
                                .branch
                                .as_deref()
                                .map(|branch| match branch {
                                    machine_code::ResolvedBranchEvidence::Conditional(branch_evidence) => {
                                        &branch_evidence.decoded_effects
                                    }
                                    machine_code::ResolvedBranchEvidence::Jump(branch_evidence) => {
                                        &branch_evidence.decoded_effects
                                    }
                                })
                                .ok_or(InstructionRosterMismatch(instruction.id))?
                        }
                    };
                    if !std::ptr::eq(effects, expected_effects) {
                        if effects.stack != expected_effects.stack {
                            return Err(NonReturnStackEffect(instruction.id));
                        }
                        if effects.memory != expected_effects.memory {
                            return Err(NonReturnMemoryEffect(instruction.id));
                        }
                        if effects.control != expected_effects.control
                            && !(matches!(
                                enc_row.state,
                                machine_code::SelectedFormEncodingState::DeferredControl { .. }
                            ) && resolved_row.bytes.is_empty())
                        {
                            return Err(NonReturnControlEffect(instruction.id));
                        }
                        if effects != expected_effects {
                            return Err(InstructionRosterMismatch(instruction.id));
                        }
                    }
                }
            }
        }
        if function_frame.is_some() && modified_callee_saved != allowed_callee_saved {
            return Err(WholeFunctionExitContractError::FramePreservationMismatch(
                function.machine,
            ));
        }
        if retain {
            functions.push(WholeFunctionExitEvidence {
                machine: function.machine,
                entry_block: function.entry_block,
                body_stack_delta: 0,
                modified_callee_saved_units: modified_callee_saved.to_sorted_vec(),
                returns,
                process_exits,
                crashes,
            });
        }
    }
    if let Some(row) = all_enc_rows.get(enc_cursor) {
        return Err(InstructionRosterMismatch(row.instruction));
    }

    if !retain {
        return Ok(None);
    }

    Ok(Some(WholeFunctionExitContract {
        post_allocation_machine: machine.plan.clone(),
        register_environment: machine.register_environment,
        physical_register_model: machine.physical_register_model,
        pre_layout: pre_layout_handle,
        resolved_layout: Arc::clone(layout),
        layout_custody,
        target,
        policy: ordinary_policy,
        frame: frame_disposition,
        hardening: WholeFunctionHardeningPolicy::NoAdditionalEntryExitHardeningV1,
        entry_assumption,
        stack_pointer,
        stack_alignment: convention.stack_alignment,
        red_zone_bytes: convention.red_zone_bytes,
        result_view,
        callee_saved_units: convention.callee_saved.clone(),
        functions: Arc::from(functions),
    }))
}

/// Precomputed target-ABI context shared across workers for per-function
/// streaming exit-contract verification.
pub(crate) struct StreamedExitCheckContext {
    target: NativeTarget,
    abi: TargetExitAbi,
    stack_pointer: RegisterViewId,
    result_view: RegisterViewId,
    integer_view: Option<RegisterViewId>,
    link_register: Option<RegisterViewId>,
    callee_saved: UnitSet,
    private_x64_callee_saved: Option<UnitSet>,
    stack_units: UnitSet,
    link_units: UnitSet,
    global_restricted_low: Option<u128>,
}

impl StreamedExitCheckContext {
    pub(crate) fn new(
        environment: &register_environment::ValidatedTargetRegisterEnvironment,
    ) -> Result<Self, WholeFunctionExitContractError> {
        let target = environment.target();
        let physical = environment.physical();
        let abi = TargetExitAbi::from_environment(environment);
        let (frameless_policy, convention, stack_name, link_name, entry_assumption) =
            target_contract_inputs(physical, target, &abi)?;
        match frameless_policy {
            WholeFunctionExitPolicy::MicrosoftX64FramelessLeafV1
            | WholeFunctionExitPolicy::SystemVAMD64FramelessLeafV1
            | WholeFunctionExitPolicy::Aapcs64FramelessLeafV1
            | WholeFunctionExitPolicy::DarwinAapcs64FramelessLeafV1 => {}
            WholeFunctionExitPolicy::SystemVAMD64CanonicalFixedFrameV1
            | WholeFunctionExitPolicy::Aapcs64CanonicalFixedFrameV1
            | WholeFunctionExitPolicy::DarwinAapcs64CanonicalFixedFrameV1
            | WholeFunctionExitPolicy::MicrosoftX64CanonicalFixedFrameV1 => {
                return Err(WholeFunctionExitContractError::UnsupportedTargetPolicy);
            }
        }
        if convention.result_views.len() != 1 || convention.stack_alignment == 0 {
            return Err(WholeFunctionExitContractError::InvalidConvention);
        }
        let stack_pointer = view(physical, stack_name)?.id;
        let result_view = convention.result_views[0];
        let integer_view = abi
            .preservation(physical)
            .and_then(|selected| selected.convention.result_views.first())
            .and_then(|view_id| physical.model().view(*view_id))
            .map(|register_view| register_view.id);
        let link_register = link_name
            .map(|name| view(physical, name).map(|register_view| register_view.id))
            .transpose()?;
        match (entry_assumption, link_register) {
            (EntryAssumptionKind::ActivationStack, None)
            | (EntryAssumptionKind::LinkRegister, Some(_)) => {}
            _ => return Err(WholeFunctionExitContractError::InvalidConvention),
        }
        let callee_saved = UnitSet::from_slice(&convention.callee_saved);
        let private_x64_callee_saved = (target == NativeTarget::windows_x64())
            .then(|| {
                register_environment::private_x64_saved_units(physical)
                    .map(UnitSet::from_slice)
                    .ok_or(WholeFunctionExitContractError::InvalidConvention)
            })
            .transpose()?;
        let stack_units = UnitSet::from_slice(&view(physical, stack_name)?.units);
        let link_units = link_name
            .map(|name| {
                view(physical, name).map(|register_view| UnitSet::from_slice(&register_view.units))
            })
            .transpose()?
            .unwrap_or_default();
        let global_restricted_low = if callee_saved.high.is_empty()
            && link_units.high.is_empty()
            && stack_units.high.is_empty()
        {
            Some(callee_saved.low | link_units.low | stack_units.low)
        } else {
            None
        };
        Ok(Self {
            target,
            abi,
            stack_pointer,
            result_view,
            integer_view,
            link_register,
            callee_saved,
            private_x64_callee_saved,
            stack_units,
            link_units,
            global_restricted_low,
        })
    }
}

fn single_function_rows_unique(
    layout_function: &machine_code::ResolvedSelectedFunctionLayout,
) -> Result<(), WholeFunctionExitContractError> {
    let mut ids: Vec<SelectedInstructionId> = layout_function
        .blocks
        .iter()
        .flat_map(|block| block.instructions.iter().map(|row| row.instruction))
        .collect();
    if ids.len() > 1 {
        if !ids.is_sorted() {
            ids.sort_unstable();
        }
        if let Some(dup) = ids.windows(2).find(|pair| pair[0] == pair[1]) {
            return Err(WholeFunctionExitContractError::DuplicateInstruction(dup[0]));
        }
    }
    Ok(())
}

/// Enforce every whole-function exit-contract soundness invariant for one
/// streamed function before its `SelectedFunction`, `MachineRows`,
/// `SelectedFormEncoding`, and `ResolvedSelectedFunctionLayout` are dropped.
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_streamed_function_exits(
    ctx: &StreamedExitCheckContext,
    physical: &ValidatedPhysicalRegisterModel,
    function: &selected_instructions::SelectedFunction,
    machine_function: post_allocation_machine::PostAllocationMachineFunction<'_>,
    enc_rows: &[machine_code::SelectedFormEncodingRow],
    encoded: &machine_code::SelectedFormEncodedRowStore,
    layout_function: &machine_code::ResolvedSelectedFunctionLayout,
    function_frame: &FunctionTargetFrameLayout,
    private_windows_x64: bool,
    relax_conditional_branches: bool,
    clean_footprint_addrs: &mut [usize],
) -> Result<(), WholeFunctionExitContractError> {
    use WholeFunctionExitContractError::{
        BlockRosterMismatch, FunctionRosterMismatch, InstructionRosterMismatch, MissingInstruction,
        NonReturnControlEffect, NonReturnMemoryEffect, NonReturnStackEffect, OffsetOverflow,
        RootMismatch,
    };

    single_function_rows_unique(layout_function)?;
    if function.machine != machine_function.machine
        || function.machine != layout_function.machine
        || function.machine != function_frame.machine
    {
        return Err(FunctionRosterMismatch(function.machine));
    }
    let (allowed_callee_saved, allow_link_write) =
        frame_permissions(physical, Some(function_frame))?;
    let callee_saved = if private_windows_x64 {
        ctx.private_x64_callee_saved
            .as_ref()
            .ok_or(WholeFunctionExitContractError::InvalidConvention)?
    } else {
        &ctx.callee_saved
    };
    let fast_restricted_low = ctx.global_restricted_low.filter(|&mask| {
        callee_saved.high.is_empty()
            && ctx.link_units.high.is_empty()
            && ctx.stack_units.high.is_empty()
            && ((callee_saved.low | ctx.link_units.low | ctx.stack_units.low) & !mask) == 0
    });
    let mut modified_callee_saved = UnitSet::default();

    let machine_blocks = if matches_positional_unique(
        function.blocks.iter(),
        machine_function.blocks.iter(),
        |block| block.id,
        |block| block.block,
    ) {
        None
    } else {
        let index = sorted_dedup_index(
            machine_function
                .blocks
                .iter()
                .map(|block| (block.block, block)),
        );
        if index.len() != function.blocks.len() {
            return Err(FunctionRosterMismatch(function.machine));
        }
        Some(index)
    };
    let layout_blocks = if matches_positional_unique(
        function.blocks.iter(),
        layout_function.blocks.iter(),
        |block| block.id,
        |block| block.block,
    ) {
        None
    } else {
        let index = sorted_dedup_index(
            layout_function
                .blocks
                .iter()
                .map(|block| (block.block, block)),
        );
        if index.len() != function.blocks.len() {
            return Err(FunctionRosterMismatch(function.machine));
        }
        Some(index)
    };

    let exact_control_privileged_exit = function_frame.frame_size_bytes == 0
        && function_frame.callee_save_slots.is_empty()
        && machine_function.blocks.iter().any(|block| {
            block.instructions.iter().any(|row| {
                row.alternative.encoded.control == MachineEncodedControlEffect::PrivilegedStopV1
            })
        })
        && !function.blocks.iter().any(|block| {
            matches!(
                block.terminator,
                SelectedTerminator::Return { .. } | SelectedTerminator::TailCall { .. }
            )
        });

    let mut enc_iter = enc_rows.iter();
    let mut origin_cursor = FunctionOriginCursor::new(function);
    let mut row_index_fallback: Option<
        Vec<(
            SelectedInstructionId,
            (
                &machine_code::ResolvedSelectedBlockLayout,
                &ResolvedSelectedFormRow,
            ),
        )>,
    > = None;

    for (block_index, block) in function.blocks.iter().enumerate() {
        let machine_block = match &machine_blocks {
            None => machine_function.blocks.at(block_index),
            Some(index) => lookup_sorted(index, block.id)
                .copied()
                .ok_or(BlockRosterMismatch(block.id))?,
        };
        let layout_block = match &layout_blocks {
            None => &layout_function.blocks[block_index],
            Some(index) => lookup_sorted(index, block.id)
                .copied()
                .ok_or(BlockRosterMismatch(block.id))?,
        };
        if machine_block.instructions.len() != block.instructions.len() + 1 {
            return Err(BlockRosterMismatch(block.id));
        }
        let terminal = terminator_instruction(&block.terminator);
        let terminal_id = terminal.id;
        for (instruction_index, (instruction, machine_instruction)) in block
            .instructions
            .iter()
            .chain(std::iter::once(terminal))
            .zip(&machine_block.instructions)
            .enumerate()
        {
            let enc_row = enc_iter.next().ok_or(MissingInstruction(instruction.id))?;
            if enc_row.instruction != instruction.id
                || machine_instruction.instruction != instruction.id
            {
                return Err(InstructionRosterMismatch(instruction.id));
            }
            let control = origin_cursor
                .exit_control_for(function, block, terminal_id, instruction)
                .map_err(|_| RootMismatch)?;
            let return_edge = match control {
                ExitControl::Return { psi_return_edge } => Some(psi_return_edge),
                ExitControl::None
                | ExitControl::EliminateEmpty
                | ExitControl::OperationTrap
                | ExitControl::Crash { .. }
                | ExitControl::HostedExitProcess { .. }
                | ExitControl::Other => None,
            };
            let (resolved_block, resolved_row) = if let Some(candidate) = layout_block
                .instructions
                .get(instruction_index)
                .filter(|row| row.instruction == instruction.id)
            {
                (layout_block, candidate)
            } else {
                let rows = row_index_fallback.get_or_insert_with(|| {
                    sorted_dedup_index(layout_function.blocks.iter().flat_map(|resolved_blk| {
                        resolved_blk
                            .instructions
                            .iter()
                            .map(move |row| (row.instruction, (resolved_blk, row)))
                    }))
                });
                *lookup_sorted(rows, instruction.id).ok_or(MissingInstruction(instruction.id))?
            };
            #[allow(clippy::wildcard_enum_match_arm)]
            let comparison_branch = match instruction.kind {
                SelectedInstructionKind::ConditionalBranchU64LessThan => {
                    Some(MachineAlternativeFamily::ConditionalBranchU64LessThan)
                }
                SelectedInstructionKind::ConditionalBranchI64LessThan => {
                    Some(MachineAlternativeFamily::ConditionalBranchI64LessThan)
                }
                SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual => {
                    Some(MachineAlternativeFamily::ConditionalBranchU64GreaterOrEqual)
                }
                SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual => {
                    Some(MachineAlternativeFamily::ConditionalBranchI64GreaterOrEqual)
                }
                SelectedInstructionKind::ConditionalBranchU64LessOrEqual => {
                    Some(MachineAlternativeFamily::ConditionalBranchU64LessOrEqual)
                }
                SelectedInstructionKind::ConditionalBranchU64GreaterThan => {
                    Some(MachineAlternativeFamily::ConditionalBranchU64GreaterThan)
                }
                _ => None,
            };
            let relaxed_less_than_alternative = relax_conditional_branches
                && (comparison_branch == Some(machine_instruction.alternative.key.family))
                && machine_instruction.alternative.key.variant == 0
                && resolved_row.alternative.family == machine_instruction.alternative.key.family
                && resolved_row.alternative.variant == 1;
            if resolved_block.block != block.id
                || enc_row.alternative != machine_instruction.alternative.key
                || (resolved_row.alternative != machine_instruction.alternative.key
                    && !relaxed_less_than_alternative)
            {
                return Err(InstructionRosterMismatch(instruction.id));
            }
            let is_privileged_stop = machine_instruction.alternative.encoded.control
                == MachineEncodedControlEffect::PrivilegedStopV1;
            let enc_footprint = encoded.footprint(enc_row.footprint);
            let touches_stack = if !exact_control_privileged_exit {
                let write_policy = PreservationWritePolicy {
                    callee_saved,
                    link_units: &ctx.link_units,
                    stack_units: (!is_privileged_stop).then_some(&ctx.stack_units),
                    allowed_callee_saved: &allowed_callee_saved,
                    allow_link_write,
                    fast_restricted_low,
                };
                write_policy.check_writes(
                    instruction.id,
                    machine_instruction.unit_defs.as_slice(),
                    machine_instruction.unit_clobbers.as_slice(),
                    enc_footprint,
                    &mut modified_callee_saved,
                    clean_footprint_addrs,
                )?
            } else {
                false
            };
            if matches!(
                control,
                ExitControl::EliminateEmpty
                    | ExitControl::Crash { .. }
                    | ExitControl::OperationTrap
            ) {
                let encoding_row = ExitInstructionEncoding::from_row(enc_row);
                let end = resolved_block
                    .offset
                    .checked_add(resolved_block.byte_count)
                    .ok_or(OffsetOverflow)?;
                let trap_req = prepare_trap(physical, instruction, &machine_instruction)?;
                validate_trap_bytes(
                    instruction.id,
                    &trap_req,
                    &encoding_row,
                    resolved_row,
                    end,
                    encoded,
                )?;
            } else if let ExitControl::HostedExitProcess { completion_edge } = control {
                let encoding_row = ExitInstructionEncoding::from_row(enc_row);
                if machine_instruction
                    .unit_defs
                    .iter()
                    .chain(machine_instruction.unit_clobbers.iter())
                    .any(|unit| ctx.stack_units.contains(unit))
                    || transformed_implicit_writes_any(&encoding_row, &ctx.stack_units, encoded)
                {
                    return Err(NonReturnStackEffect(instruction.id));
                }
                let end = resolved_block
                    .offset
                    .checked_add(resolved_block.byte_count)
                    .ok_or(OffsetOverflow)?;
                let process_req = prepare_process_exit(
                    physical,
                    function,
                    block,
                    completion_edge,
                    instruction,
                    &machine_instruction,
                )?;
                match process_req {
                    ProcessExitRequirements::Hosted => {
                        let Some((bytes, footprint)) = encoding_row.decoded(encoded) else {
                            return Err(InstructionRosterMismatch(instruction.id));
                        };
                        if !matches!(encoding_row.form, ExitInstructionForm::Encoded)
                            || encoding_row.disposition != ExitInstructionDisposition::Retained
                            || bytes.is_empty()
                            || bytes != resolved_row.bytes
                            || resolved_row.branch.is_some()
                            || encoding_row.address.is_some()
                            || resolved_row.offset.checked_add(bytes.len() as u64) != Some(end)
                            || footprint.encoded.control
                                != MachineEncodedControlEffect::HostedExitOrTrapV1
                            || footprint.encoded.trap
                                != MachineEncodedTrapBehavior::HostedExitReturnedV1
                            || footprint.encoded.stack != MachineEncodedStackEffect::UnchangedV1
                            || footprint.encoded.memory != MachineEncodedMemoryEffect::NoneV1
                            || footprint.encoded.external_operand_reads != [0]
                            || !footprint.encoded.external_operand_writes.is_empty()
                        {
                            return Err(NonReturnControlEffect(instruction.id));
                        }
                    }
                    ProcessExitRequirements::Trap(trap_req) => {
                        validate_trap_bytes(
                            instruction.id,
                            &trap_req,
                            &encoding_row,
                            resolved_row,
                            end,
                            encoded,
                        )?;
                    }
                }
            } else if return_edge.is_some() {
                let encoding_row = ExitInstructionEncoding::from_row(enc_row);
                let layout_block_end = resolved_block
                    .offset
                    .checked_add(resolved_block.byte_count)
                    .ok_or(OffsetOverflow)?;
                let scalar_view = (instruction.kind == SelectedInstructionKind::ReturnScalar)
                    .then(|| {
                        scalar_return_view(
                            physical,
                            ctx.target,
                            &function.virtual_registers,
                            instruction,
                            ctx.result_view,
                        )
                    })
                    .transpose()?;
                let _value = prepare_return_value(
                    instruction,
                    &machine_instruction,
                    scalar_view.or(ctx.integer_view),
                )?;
                let (bytes, effects): (&[u8], &MachineEncodedEffects) =
                    match (&encoding_row.form, encoding_row.decoded(encoded)) {
                        (ExitInstructionForm::Encoded, Some((bytes, footprint))) => {
                            (bytes, &footprint.encoded)
                        }
                        _ => {
                            return Err(WholeFunctionExitContractError::ReturnEncodingMismatch(
                                instruction.id,
                            ));
                        }
                    };
                if bytes != resolved_row.bytes
                    || resolved_row.branch.is_some()
                    || effects != &machine_instruction.alternative.encoded
                {
                    return Err(WholeFunctionExitContractError::ReturnEncodingMismatch(
                        instruction.id,
                    ));
                }
                let end = resolved_row
                    .offset
                    .checked_add(bytes.len() as u64)
                    .ok_or(OffsetOverflow)?;
                if end != layout_block_end {
                    return Err(WholeFunctionExitContractError::ReturnPlacementMismatch(
                        instruction.id,
                    ));
                }
                match ctx.target.architecture {
                    Architecture::X86_64 => {
                        if effects.memory
                            != (MachineEncodedMemoryEffect::ReadActivationStackV1 {
                                stack_pointer: ctx.stack_pointer,
                                byte_count: 8,
                            })
                            || effects.stack
                                != (MachineEncodedStackEffect::PopBytesV1 {
                                    stack_pointer: ctx.stack_pointer,
                                    byte_count: 8,
                                })
                            || effects.control
                                != MachineEncodedControlEffect::ReturnFromActivationStackV1
                            || bytes != [0xc3]
                        {
                            return Err(WholeFunctionExitContractError::ReturnEffectsMismatch(
                                instruction.id,
                            ));
                        }
                    }
                    Architecture::Aarch64 => {
                        let link_register = ctx.link_register.ok_or(
                            WholeFunctionExitContractError::ReturnEffectsMismatch(instruction.id),
                        )?;
                        if effects.memory != MachineEncodedMemoryEffect::NoneV1
                            || effects.stack != MachineEncodedStackEffect::UnchangedV1
                            || effects.control
                                != (MachineEncodedControlEffect::ReturnIndirectRegisterV1 {
                                    target: link_register,
                                })
                            || bytes != [0xc0, 0x03, 0x5f, 0xd6]
                        {
                            return Err(WholeFunctionExitContractError::ReturnEffectsMismatch(
                                instruction.id,
                            ));
                        }
                    }
                    Architecture::Riscv64
                    | Architecture::Alpha
                    | Architecture::Wasm32
                    | Architecture::Wasm64 => {
                        return Err(WholeFunctionExitContractError::ReturnEffectsMismatch(
                            instruction.id,
                        ));
                    }
                }
                if effects.trap != MachineEncodedTrapBehavior::MayArchitecturalFaultV1 {
                    return Err(WholeFunctionExitContractError::ReturnEffectsMismatch(
                        instruction.id,
                    ));
                }
            } else {
                if let Some(call_target) = instruction.kind.call_target() {
                    let encoding_row = ExitInstructionEncoding::from_row(enc_row);
                    validate_internal_call(
                        ctx.target,
                        physical,
                        ctx.stack_pointer,
                        instruction.id,
                        call_target,
                        &encoding_row,
                        resolved_row,
                        encoded,
                    )?;
                    continue;
                }
                if matches!(
                    instruction.kind,
                    SelectedInstructionKind::NormalizedForeignCall { .. }
                ) {
                    let encoding_row = ExitInstructionEncoding::from_row(enc_row);
                    validate_normalized_foreign_call(
                        &ctx.abi,
                        ctx.stack_pointer,
                        instruction.id,
                        instruction.constraint,
                        &encoding_row,
                        resolved_row,
                        encoded,
                    )?;
                    continue;
                }
                if !is_privileged_stop && touches_stack {
                    return Err(NonReturnStackEffect(instruction.id));
                }
                let expected_effects = if let Some(footprint) = enc_footprint {
                    &footprint.encoded
                } else if let machine_code::SelectedFormEncodingState::DeferredControl {
                    alternatives,
                    ..
                } = &enc_row.state
                {
                    &alternatives.baseline.footprint.encoded
                } else {
                    return Err(InstructionRosterMismatch(instruction.id));
                };
                let address = if enc_row.address.is_some() {
                    encoded.address(enc_row.address)
                } else {
                    None
                };
                validate_non_return_effects(
                    ctx.target.architecture,
                    instruction.id,
                    instruction.kind,
                    expected_effects,
                    address,
                )?;
                let effects = match &enc_row.state {
                    machine_code::SelectedFormEncodingState::Encoded
                    | machine_code::SelectedFormEncodingState::UnresolvedImageAddress { .. } => {
                        let bytes = encoded.bytes(enc_row.code);
                        let footprint =
                            enc_footprint.ok_or(InstructionRosterMismatch(instruction.id))?;
                        if bytes != resolved_row.bytes || resolved_row.branch.is_some() {
                            return Err(InstructionRosterMismatch(instruction.id));
                        }
                        &footprint.encoded
                    }
                    machine_code::SelectedFormEncodingState::UnresolvedInternalMachineCall {
                        ..
                    }
                    | machine_code::SelectedFormEncodingState::UnresolvedNormalizedForeignCall {
                        ..
                    } => return Err(NonReturnControlEffect(instruction.id)),
                    machine_code::SelectedFormEncodingState::DeferredControl { .. } => resolved_row
                        .branch
                        .as_deref()
                        .map(|branch| match branch {
                            machine_code::ResolvedBranchEvidence::Conditional(branch_evidence) => {
                                &branch_evidence.decoded_effects
                            }
                            machine_code::ResolvedBranchEvidence::Jump(branch_evidence) => {
                                &branch_evidence.decoded_effects
                            }
                        })
                        .ok_or(InstructionRosterMismatch(instruction.id))?,
                };
                if !std::ptr::eq(effects, expected_effects) {
                    if effects.stack != expected_effects.stack {
                        return Err(NonReturnStackEffect(instruction.id));
                    }
                    if effects.memory != expected_effects.memory {
                        return Err(NonReturnMemoryEffect(instruction.id));
                    }
                    if effects.control != expected_effects.control
                        && !(matches!(
                            enc_row.state,
                            machine_code::SelectedFormEncodingState::DeferredControl { .. }
                        ) && resolved_row.bytes.is_empty())
                    {
                        return Err(NonReturnControlEffect(instruction.id));
                    }
                    if effects != expected_effects {
                        return Err(InstructionRosterMismatch(instruction.id));
                    }
                }
            }
        }
    }
    if enc_iter.next().is_some() {
        return Err(RootMismatch);
    }
    if modified_callee_saved != allowed_callee_saved {
        return Err(WholeFunctionExitContractError::FramePreservationMismatch(
            function.machine,
        ));
    }
    Ok(())
}
