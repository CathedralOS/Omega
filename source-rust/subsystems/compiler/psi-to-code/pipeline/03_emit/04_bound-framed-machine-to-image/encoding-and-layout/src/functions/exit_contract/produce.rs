// Constructs a `WholeFunctionExitContract` from the current layout, frame plan, and exit requirements for `exit_contract`.

use super::instructions::*;
use super::*;

fn matches_positional_unique<A, B, K: Ord>(
    expected: &[A],
    candidate: &[B],
    expected_key: impl Fn(&A) -> K,
    candidate_key: impl Fn(&B) -> K,
) -> bool {
    if expected.len() != candidate.len() {
        return false;
    }
    let mut prev: Option<K> = None;
    for (a, b) in expected.iter().zip(candidate) {
        let key = candidate_key(b);
        if expected_key(a) != key {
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
) -> Result<WholeFunctionExitContract, WholeFunctionExitContractError> {
    let layout_custody = program.custody;
    let selected_plan = program.fragment_origins;
    let machine = program.frame_demands;
    let physical = program.physical;
    let encoding = &program.exit_requirements.encoding;
    let layout = program.layout;
    let frame_inputs = Some((program.frame, program.protocol));
    use WholeFunctionExitContractError::{
        BlockRosterMismatch, FunctionRosterMismatch, InstructionRosterMismatch, InvalidConvention,
        MissingInstruction, NonReturnControlEffect, NonReturnStackEffect, OffsetOverflow,
        RootMismatch,
    };
    if encoding.machine != machine.plan
        || *layout.machine() != machine.plan
        || *layout.pre_layout() != encoding.pre_layout
        || selected_plan.target != machine.target
        || layout.target() != machine.target
        || machine.physical_register_model != physical.identity()
    {
        return Err(RootMismatch);
    }

    if encoding.frame.as_ref() != frame_inputs.map(|(frame, _)| frame) {
        return Err(RootMismatch);
    }
    let target = machine.target;
    let (frameless_policy, convention, stack_name, link_name, entry_assumption) =
        target_contract_inputs(physical, target, &program.exit_requirements.abi)?;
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

    let encoded = &encoding.decoded;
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
    let machine_fns_slice = &program.exit_requirements.functions;
    let layout_fns_slice = layout.functions();
    let machine_functions = if matches_positional_unique(
        &selected_plan.functions,
        machine_fns_slice,
        |f| f.machine,
        |f| f.machine,
    ) {
        None
    } else {
        let index = sorted_dedup_index(
            machine_fns_slice
                .iter()
                .map(|function| (function.machine, function)),
        );
        if index.len() != selected_plan.functions.len() {
            return Err(RootMismatch);
        }
        Some(index)
    };
    let layout_functions = if matches_positional_unique(
        &selected_plan.functions,
        layout_fns_slice,
        |f| f.machine,
        |f| f.machine,
    ) {
        None
    } else {
        let index = sorted_dedup_index(
            layout_fns_slice
                .iter()
                .map(|function| (function.machine, function)),
        );
        if index.len() != selected_plan.functions.len() {
            return Err(RootMismatch);
        }
        Some(index)
    };

    let callee_saved = UnitSet::from_slice(&convention.callee_saved);
    let stack_units = UnitSet::from_slice(&view(physical, stack_name)?.units);
    let link_units = link_name
        .map(|name| view(physical, name).map(|v| UnitSet::from_slice(&v.units)))
        .transpose()?
        .unwrap_or_default();

    let (frame_functions, protocol_functions) = if let Some((frame, protocol)) = frame_inputs {
        let frame_idx = if matches_positional_unique(
            &selected_plan.functions,
            &frame.functions,
            |f| f.machine,
            |f| f.machine,
        ) {
            None
        } else {
            let index = sorted_dedup_index(
                frame
                    .functions
                    .iter()
                    .map(|function| (function.machine, function)),
            );
            if index.len() != selected_plan.functions.len() {
                return Err(RootMismatch);
            }
            Some(index)
        };
        let protocol_idx = if matches_positional_unique(
            &selected_plan.functions,
            &protocol.functions,
            |f| f.machine,
            |f| f.machine,
        ) {
            None
        } else {
            let index = sorted_dedup_index(
                protocol
                    .functions
                    .iter()
                    .map(|function| (function.machine, function)),
            );
            if index.len() != selected_plan.functions.len() {
                return Err(RootMismatch);
            }
            Some(index)
        };
        (frame_idx, protocol_idx)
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
    let mut clean_footprint_addrs = [0usize; 512];
    let check_function = |function_index: usize| {
        let function = &selected_plan.functions[function_index];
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
            None => &machine_fns_slice[function_index],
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
            &function.blocks,
            &machine_function.blocks,
            |b| b.id,
            |b| b.block,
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
            &function.blocks,
            &layout_function.blocks,
            |b| b.id,
            |b| b.block,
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

        // A zero-frame function with no returns or tail calls that terminates via
        // `PrivilegedStopV1` never returns to a caller, so it is exempt from
        // callee-saved and link-register preservation checks.
        let exact_control_privileged_exit = function_frame
            .is_some_and(|frame| frame.frame_size_bytes == 0 && frame.callee_save_slots.is_empty())
            && machine_function.blocks.iter().any(|block| {
                block.instructions.iter().any(|row| {
                    row.alternative.encoded.control == MachineEncodedControlEffect::PrivilegedStopV1
                })
            })
            && !function.blocks.iter().any(|block| {
                block.instructions.iter().any(|origin| {
                    matches!(
                        origin.control(),
                        Ok(Control::Return { .. } | Control::TailCall { .. })
                    )
                })
            });

        let mut returns = Vec::new();
        let mut process_exits = Vec::new();
        let mut crashes = Vec::new();
        for (block_index, block) in function.blocks.iter().enumerate() {
            let machine_block = match &machine_blocks {
                None => &machine_function.blocks[block_index],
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
            if machine_block.instructions.len() != block.instructions.len() {
                return Err(BlockRosterMismatch(block.id));
            }
            for (instruction_index, (origin, machine_instruction)) in block
                .instructions
                .iter()
                .zip(&machine_block.instructions)
                .enumerate()
            {
                let instruction = &machine_instruction.source;
                let control = origin.control().map_err(|_| RootMismatch)?;
                let return_edge = match control {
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
                if machine_instruction.instruction != instruction.id {
                    return Err(InstructionRosterMismatch(instruction.id));
                }
                let encoding_row = &machine_instruction.encoding;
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
                // When conditional-branch relaxation ran, a baseline variant-0
                // comparison branch is permitted to appear as its relaxed
                // variant-1 encoding in the resolved layout.
                let relaxed_less_than_alternative = layout_custody.relax_conditional_branches
                    && (instruction.comparison_branch()
                        == Some(machine_instruction.alternative.key.family))
                    && machine_instruction.alternative.key.variant == 0
                    && resolved_row.alternative.family
                        == machine_instruction.alternative.key.family
                    && resolved_row.alternative.variant == 1;
                if resolved_block.block != block.id
                    || encoding_row.alternative != machine_instruction.alternative.key
                    || (resolved_row.alternative != machine_instruction.alternative.key
                        && !relaxed_less_than_alternative)
                {
                    return Err(InstructionRosterMismatch(instruction.id));
                }
                let is_privileged_stop = machine_instruction.alternative.encoded.control
                    == MachineEncodedControlEffect::PrivilegedStopV1;
                let touches_stack = if !exact_control_privileged_exit {
                    validate_writes_and_check_stack(
                        machine_instruction,
                        &program.exit_requirements.unit_pool,
                        encoding_row,
                        &callee_saved,
                        &link_units,
                        &stack_units,
                        &allowed_callee_saved,
                        allow_link_write,
                        instruction.id,
                        &mut modified_callee_saved,
                        encoded,
                        fast_restricted_low,
                        &mut clean_footprint_addrs,
                        !is_privileged_stop,
                    )?
                } else {
                    false
                };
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
                        machine_instruction,
                        encoding_row,
                        resolved_row,
                        end,
                        encoded,
                    )?;
                    if let Control::Crash { psi_edge, cause } = control {
                        crashes.push(machine_code::WholeFunctionCrashEvidence {
                            block: block.id,
                            psi_edge: *psi_edge,
                            cause: *cause,
                            instruction: instruction.id,
                            offset: resolved_row.offset,
                            bytes: resolved_row.bytes.to_vec(),
                        });
                    }
                } else if let Control::HostedExitProcess { completion_edge } = control {
                    if program
                        .exit_requirements
                        .units(machine_instruction.unit_defs)
                        .iter()
                        .chain(
                            program
                                .exit_requirements
                                .units(machine_instruction.unit_clobbers),
                        )
                        .any(|unit| stack_units.contains(unit))
                        || transformed_implicit_writes_any(encoding_row, &stack_units, encoded)
                    {
                        return Err(NonReturnStackEffect(instruction.id));
                    }
                    let end = resolved_block
                        .offset
                        .checked_add(resolved_block.byte_count)
                        .ok_or(OffsetOverflow)?;
                    validate_process_exit(
                        physical,
                        instruction,
                        machine_instruction,
                        encoding_row,
                        resolved_row,
                        end,
                        encoded,
                    )?;
                    process_exits.push(machine_code::WholeFunctionProcessExitEvidence {
                        block: block.id,
                        completion_edge: *completion_edge,
                        instruction: instruction.id,
                        offset: resolved_row.offset,
                        bytes: resolved_row.bytes.to_vec(),
                    });
                } else if let Some(psi_return_edge) = return_edge {
                    let layout_block_end = resolved_block
                        .offset
                        .checked_add(resolved_block.byte_count)
                        .ok_or(OffsetOverflow)?;
                    returns.push(validate_return(
                        target,
                        stack_pointer,
                        link_register,
                        block.id,
                        psi_return_edge,
                        instruction,
                        machine_instruction,
                        encoding_row,
                        resolved_row,
                        layout_block_end,
                        encoded,
                    )?);
                } else {
                    if let Some(call_target) = instruction.call() {
                        if function_frame.is_none() {
                            return Err(NonReturnControlEffect(instruction.id));
                        }
                        validate_internal_call(
                            target,
                            physical,
                            stack_pointer,
                            instruction.id,
                            call_target,
                            encoding_row,
                            resolved_row,
                            encoded,
                        )?;
                        continue;
                    }
                    if let Some(foreign_constraint) = instruction.foreign() {
                        if function_frame.is_none()
                            && foreign_constraint.family
                                != register_model::RegisterConstraintFamily::SystemCall
                        {
                            return Err(NonReturnControlEffect(instruction.id));
                        }
                        validate_normalized_foreign_call(
                            &program.exit_requirements.abi,
                            stack_pointer,
                            instruction.id,
                            foreign_constraint,
                            encoding_row,
                            resolved_row,
                            encoded,
                        )?;
                        continue;
                    }
                    if !is_privileged_stop && touches_stack {
                        return Err(NonReturnStackEffect(instruction.id));
                    }
                    validate_current_non_return(
                        instruction.id,
                        &instruction.non_return,
                        encoding_row,
                        resolved_row,
                        encoded,
                    )?;
                }
            }
        }
        if function_frame.is_some() && modified_callee_saved != allowed_callee_saved {
            return Err(WholeFunctionExitContractError::FramePreservationMismatch(
                function.machine,
            ));
        }
        Ok(WholeFunctionExitEvidence {
            machine: function.machine,
            entry_block: function.entry_block,
            body_stack_delta: 0,
            modified_callee_saved_units: modified_callee_saved.to_sorted_vec(),
            returns,
            process_exits,
            crashes,
        })
    };
    let indices = 0..selected_plan.functions.len();
    let functions = indices.map(check_function).collect::<Result<Vec<_>, _>>()?;

    let contract = WholeFunctionExitContract {
        post_allocation_machine: machine.plan.clone(),
        register_environment: machine.register_environment,
        physical_register_model: machine.physical_register_model,
        pre_layout: encoding.pre_layout.clone(),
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
        functions: Box::new(functions),
    };
    Ok(contract)
}
