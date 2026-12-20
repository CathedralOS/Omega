// Support module projecting per-function return, trap, process-exit, and non-return effect requirements from a `PostAllocationMachineProgram` and its `SelectedFormEncoding`.

use machine_code::exit_requirements::*;
use machine_code::{
    SelectedFormEncodedRowStore, SelectedFormEncoding, SelectedFormEncodingRow,
    SelectedFormEncodingState, WholeFunctionReturnValueEvidence,
};
use post_allocation_machine::{
    PhysicalOperandFootprint, PostAllocationMachineInstruction, PostAllocationMachineProgram,
};
use register_model::{RegisterOperandAccess, RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    MachineAlternativeFamily, MachineEncodedControlEffect, MachineEncodedEffects,
    MachineEncodedMemoryEffect, MachineEncodedStackEffect, MachineEncodedTrapBehavior,
    SelectedInstruction, SelectedInstructionId, SelectedInstructionKind, SelectedTerminator,
};
use semantic_vocabulary::EdgeId;
use target::{Architecture, NativeTarget};

/// Prepare exit requirements. They name the encoding's frame by sharing its
/// plan, so the exit check compares the plan the encoder used.
pub fn prepare_exit_requirements(
    program: &PostAllocationMachineProgram,
    encoding: &std::sync::Arc<SelectedFormEncoding>,
) -> Result<EncodedExitRequirements, WholeFunctionExitContractError> {
    use WholeFunctionExitContractError as Error;
    let all_rows = encoding.rows();
    let physical = program.physical();
    let abi = register_environment::TargetExitAbi::from_environment(&program.environment);
    let integer = abi
        .preservation(physical)
        .and_then(|selected| selected.convention.result_views.first())
        .and_then(|view| physical.model().view(*view));

    // Precompute each function's exact row slice so functions can be prepared
    // in parallel while preserving exact error precedence when rows are short.
    let mut function_slices: Vec<(
        &selected_instructions::SelectedFunction,
        &[SelectedFormEncodingRow],
    )> = Vec::with_capacity(program.functions.len());
    let mut cursor = 0usize;
    for function in program.functions.iter() {
        let count: usize = function
            .blocks
            .iter()
            .map(|block| block.instructions.len() + 1)
            .sum();
        let end = cursor.saturating_add(count).min(all_rows.len());
        function_slices.push((function, &all_rows[cursor..end]));
        cursor = cursor.saturating_add(count);
    }

    let prepare_function =
        |(function, fn_rows): (
            &selected_instructions::SelectedFunction,
            &[SelectedFormEncodingRow],
        )|
         -> Result<ExitFunctionRequirements, WholeFunctionExitContractError> {
            let machine = program
                .machine
                .function(function.machine)
                .ok_or(Error::FunctionRosterMismatch(function.machine))?;
            let mut rows = fn_rows.iter();
            let mut blocks = Vec::with_capacity(function.blocks.len());
            let mut sorted_machine_blocks: Option<
                Vec<(selected_instructions::SelectedBlockId, usize)>,
            > = None;
            for (block_index, block) in function.blocks.iter().enumerate() {
                let machine_block = if let Some(candidate) = machine
                    .blocks
                    .get(block_index)
                    .filter(|b| b.block == block.id)
                {
                    candidate
                } else {
                    let index = sorted_machine_blocks.get_or_insert_with(|| {
                        let mut entries: Vec<_> = machine
                            .blocks
                            .iter()
                            .enumerate()
                            .map(|(machine_block_index, row)| (row.block, machine_block_index))
                            .collect();
                        entries.sort_unstable();
                        entries
                    });
                    let pos = index.partition_point(|&(candidate_id, _)| candidate_id < block.id);
                    match index.get(pos) {
                        Some(&(candidate_id, machine_block_index)) if candidate_id == block.id => {
                            &machine.blocks[machine_block_index]
                        }
                        _ => return Err(Error::BlockRosterMismatch(block.id)),
                    }
                };
                if machine_block.instructions.len() != block.instructions.len() + 1 {
                    return Err(Error::BlockRosterMismatch(block.id));
                }
                let mut instructions = Vec::with_capacity(machine_block.instructions.len());
                for (instruction, machine) in block
                    .instructions
                    .iter()
                    .chain(std::iter::once(
                        selected_instructions::terminator_instruction(&block.terminator),
                    ))
                    .zip(&machine_block.instructions)
                {
                    let row = rows
                        .next()
                        .ok_or(Error::MissingInstruction(instruction.id))?;
                    if row.instruction != instruction.id || machine.instruction != instruction.id {
                        return Err(Error::InstructionRosterMismatch(instruction.id));
                    }
                    let returned = if matches!(
                        instruction.kind,
                        SelectedInstructionKind::ReturnAggregate { .. }
                            | SelectedInstructionKind::ReturnScalar
                            | SelectedInstructionKind::ReturnUnit
                    ) {
                        integer
                            .ok_or(Error::InvalidConvention)
                            .and_then(|integer| {
                                scalar_return_view(
                                    physical,
                                    program.target,
                                    &function.virtual_registers,
                                    instruction,
                                    integer.id,
                                )
                            })
                            .and_then(|view| prepare_return_value(instruction, machine, Some(view)))
                    } else {
                        Err(Error::NonReturnControlEffect(instruction.id))
                    };
                    let process_exit = match &block.terminator {
                        SelectedTerminator::HostedExitProcess {
                            instruction: terminal,
                            completion_edge,
                        } if terminal.id == instruction.id => prepare_process_exit(
                            physical,
                            function,
                            block,
                            *completion_edge,
                            instruction,
                            machine,
                        ),
                        SelectedTerminator::EliminateEmpty { .. }
                        | SelectedTerminator::InvokeNoNormal { .. }
                        | SelectedTerminator::OperationInvokeNoNormal { .. }
                        | SelectedTerminator::OperationTrap { .. }
                        | SelectedTerminator::Crash { .. }
                        | SelectedTerminator::PrivilegeExit { .. }
                        | SelectedTerminator::HostedExitProcess { .. }
                        | SelectedTerminator::Jump { .. }
                        | SelectedTerminator::ConditionalBranch { .. }
                        | SelectedTerminator::ConditionalBranchZero { .. }
                        | SelectedTerminator::ConditionalBranchU64LessThan { .. }
                        | SelectedTerminator::ConditionalBranchI64LessThan { .. }
                        | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
                        | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
                        | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
                        | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
                        | SelectedTerminator::Return { .. }
                        | SelectedTerminator::TailCall { .. } => {
                            Err(Error::NonReturnControlEffect(instruction.id))
                        }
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
                    let call = instruction.kind.call_target();
                    let foreign = matches!(
                        instruction.kind,
                        SelectedInstructionKind::NormalizedForeignCall { .. }
                    )
                    .then_some(instruction.constraint);
                    let trap = prepare_trap(physical, instruction, machine);
                    let default_err = Error::NonReturnControlEffect(instruction.id);
                    let special = (comparison_branch.is_some()
                        || call.is_some()
                        || foreign.is_some()
                        || returned.as_ref().err() != Some(&default_err)
                        || trap.as_ref().err() != Some(&default_err)
                        || process_exit.as_ref().err() != Some(&default_err))
                    .then(|| {
                        Box::new(ExitSpecialSourceRequirements {
                            comparison_branch,
                            call,
                            foreign,
                            returned,
                            trap,
                            process_exit,
                        })
                    });
                    let source = ExitSourceRequirements {
                        id: instruction.id,
                        non_return: prepare_non_return(
                            program.target.architecture,
                            instruction.id,
                            instruction.kind,
                            row,
                            encoding.encoded(),
                        ),
                        special,
                    };
                    instructions.push(ExitRowRequirements {
                        encoding: ExitInstructionEncoding::from_row(row),
                        instruction: instruction.id,
                        alternative: crate::layout_requirements::prepare_alternative(machine)
                            .alternative,
                        unit_defs: machine.unit_defs.as_slice().into(),
                        unit_clobbers: machine.unit_clobbers.as_slice().into(),
                        source,
                    });
                }
                blocks.push(ExitBlockRequirements {
                    block: block.id,
                    instructions,
                });
            }
            Ok(ExitFunctionRequirements {
                machine: function.machine,
                blocks,
            })
        };

    let functions = if worker_budget::current_workers() > 1 && function_slices.len() >= 2 {
        use worker_budget::prelude::*;
        function_slices
            .into_par_iter()
            .map(prepare_function)
            .collect::<Result<Vec<_>, _>>()?
    } else {
        function_slices
            .into_iter()
            .map(prepare_function)
            .collect::<Result<Vec<_>, _>>()?
    };
    if let Some(row) = all_rows.get(cursor) {
        return Err(Error::DuplicateInstruction(row.instruction));
    }
    Ok(EncodedExitRequirements {
        abi,
        encoding: ExitEncoding {
            machine: encoding.machine().clone(),
            pre_layout: machine_code::SelectedFormEncodingHandle::of(encoding),
            frame: encoding.frame.clone(),
            decoded: std::sync::Arc::clone(&encoding.encoded),
        },
        functions,
    })
}

pub fn prepare_non_return(
    architecture: Architecture,
    instruction: SelectedInstructionId,
    kind: SelectedInstructionKind,
    row: &SelectedFormEncodingRow,
    encoded: &SelectedFormEncodedRowStore,
) -> Result<NonReturnRequirements, WholeFunctionExitContractError> {
    let expected = if let Some(footprint) = encoded.share_footprint(row.footprint) {
        NonReturnExpectedEffects::Shared(footprint)
    } else if let SelectedFormEncodingState::DeferredControl { alternatives, .. } = &row.state {
        NonReturnExpectedEffects::Inline(Box::new(alternatives.baseline.footprint.encoded.clone()))
    } else {
        return Err(WholeFunctionExitContractError::InstructionRosterMismatch(
            instruction,
        ));
    };
    validate_non_return_effects(
        architecture,
        instruction,
        kind,
        expected.encoded(),
        row.address(),
    )?;
    Ok(NonReturnRequirements {
        effects: expected,
        address: row.address.clone(),
    })
}

fn view<'model>(
    physical: &'model ValidatedPhysicalRegisterModel,
    name: &'static str,
) -> Result<&'model register_model::RegisterView, WholeFunctionExitContractError> {
    physical.model().view_named(name).ok_or(
        WholeFunctionExitContractError::MissingArchitecturalView(name),
    )
}

fn lookup_virtual_register(
    registers: &[selected_instructions::VirtualRegister],
    id: selected_instructions::VirtualRegisterId,
) -> Option<&selected_instructions::VirtualRegister> {
    let direct = id.0 as usize;
    if let Some(register) = registers.get(direct)
        && register.id == id
    {
        return Some(register);
    }
    if let Some(prev) = direct.checked_sub(1)
        && let Some(register) = registers.get(prev)
        && register.id == id
    {
        return Some(register);
    }
    if registers.len() > 4 && registers.is_sorted_by_key(|register| register.id) {
        return registers
            .binary_search_by_key(&id, |register| register.id)
            .ok()
            .map(|pos| &registers[pos]);
    }
    registers.iter().find(|register| register.id == id)
}

pub fn scalar_return_view(
    physical: &ValidatedPhysicalRegisterModel,
    target: NativeTarget,
    registers: &[selected_instructions::VirtualRegister],
    instruction: &selected_instructions::SelectedInstruction,
    integer_result: RegisterViewId,
) -> Result<RegisterViewId, WholeFunctionExitContractError> {
    if instruction.kind != SelectedInstructionKind::ReturnScalar {
        return Ok(integer_result);
    }
    let invalid = || WholeFunctionExitContractError::ReturnOperandMismatch(instruction.id);
    let [operand] = instruction.operands.as_slice() else {
        return Err(invalid());
    };
    let register =
        lookup_virtual_register(registers, operand.virtual_register).ok_or_else(invalid)?;
    let expected = if matches!(
        register.scalar_type,
        semantic_vocabulary::ScalarType::IeeeFloat(_)
    ) {
        view(
            physical,
            match target.architecture {
                Architecture::X86_64 => "xmm0",
                Architecture::Aarch64 => "d0",
                Architecture::Riscv64
                | Architecture::Alpha
                | Architecture::Wasm32
                | Architecture::Wasm64 => {
                    return Err(invalid());
                }
            },
        )?
    } else {
        physical.model().view(integer_result).ok_or_else(invalid)?
    };
    if register.class != expected.class
        || operand.class != expected.class
        || operand.fixed_view != Some(expected.id)
        || operand.access != RegisterOperandAccess::Use
    {
        return Err(invalid());
    }
    Ok(expected.id)
}

pub fn prepare_return_value(
    selected: &SelectedInstruction,
    machine: &PostAllocationMachineInstruction,
    result_view: Option<RegisterViewId>,
) -> Result<WholeFunctionReturnValueEvidence, WholeFunctionExitContractError> {
    use WholeFunctionExitContractError::ReturnOperandMismatch;
    #[allow(clippy::wildcard_enum_match_arm)]
    // Subset dispatch over 595+ variant SelectedInstructionKind catalog.
    let value = match selected.kind {
        SelectedInstructionKind::ReturnAggregate { fragment_count } => {
            if !(1..=2).contains(&fragment_count)
                || selected.operands.len() != usize::from(fragment_count)
                || machine.operands.len() != usize::from(fragment_count)
            {
                return Err(ReturnOperandMismatch(selected.id));
            }
            let mut fragments = Vec::with_capacity(usize::from(fragment_count));
            for (ordinal, (selected_operand, operand)) in
                selected.operands.iter().zip(&machine.operands).enumerate()
            {
                if operand.operand != ordinal as u16
                    || operand.access != RegisterOperandAccess::Use
                    || selected_operand.fixed_view != Some(operand.view)
                    || selected_operand.virtual_register != operand.virtual_register
                    || operand.read_units != operand.storage_units
                    || !operand.write_units.is_empty()
                {
                    return Err(ReturnOperandMismatch(selected.id));
                }
                fragments.push(machine_code::WholeFunctionReturnFragmentEvidence {
                    virtual_register: operand.virtual_register,
                    view: operand.view,
                    units: operand.storage_units.to_vec(),
                });
            }
            WholeFunctionReturnValueEvidence::AggregateV1 { fragments }
        }
        SelectedInstructionKind::ReturnScalar => {
            let Some(result_view) = result_view else {
                return Err(ReturnOperandMismatch(selected.id));
            };
            let [operand]: &[PhysicalOperandFootprint] = &machine.operands else {
                return Err(ReturnOperandMismatch(selected.id));
            };
            if selected.operands.len() != 1
                || operand.operand != 0
                || operand.access != RegisterOperandAccess::Use
                || operand.view != result_view
                || selected.operands[0].fixed_view != Some(operand.view)
                || selected.operands[0].virtual_register != operand.virtual_register
                || operand.read_units != operand.storage_units
                || !operand.write_units.is_empty()
            {
                return Err(ReturnOperandMismatch(selected.id));
            }
            WholeFunctionReturnValueEvidence::ScalarV1 {
                virtual_register: operand.virtual_register,
                view: operand.view,
                units: operand.storage_units.to_vec(),
            }
        }
        SelectedInstructionKind::ReturnUnit => {
            if !selected.operands.is_empty() || !machine.operands.is_empty() {
                return Err(ReturnOperandMismatch(selected.id));
            }
            WholeFunctionReturnValueEvidence::UnitV1
        }
        _ => {
            return Err(ReturnOperandMismatch(selected.id));
        }
    };
    Ok(value)
}
pub fn prepare_trap(
    physical: &ValidatedPhysicalRegisterModel,
    instruction: &SelectedInstruction,
    machine: &PostAllocationMachineInstruction,
) -> Result<TrapRequirements, WholeFunctionExitContractError> {
    use WholeFunctionExitContractError as Error;
    if !matches!(
        instruction.kind,
        SelectedInstructionKind::Crash | SelectedInstructionKind::PrivilegedCrash
    ) {
        return Err(Error::NonReturnControlEffect(instruction.id));
    }
    let counter_name = match physical.model().architecture {
        Architecture::X86_64 => "rip",
        Architecture::Aarch64 => "pc",
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => {
            return Err(Error::NonReturnControlEffect(instruction.id));
        }
    };
    let counter = physical
        .model()
        .view_named(counter_name)
        .ok_or(Error::NonReturnControlEffect(instruction.id))?;
    #[allow(clippy::wildcard_enum_match_arm)]
    // Subset dispatch over 595+ variant SelectedInstructionKind catalog.
    let (control, trap, clobbers) = match instruction.kind {
        SelectedInstructionKind::Crash => (
            MachineEncodedControlEffect::CrashV1,
            MachineEncodedTrapBehavior::ExplicitCrashV1,
            Vec::new(),
        ),
        SelectedInstructionKind::PrivilegedCrash
            if physical.model().architecture == Architecture::X86_64 =>
        {
            let flags = physical
                .model()
                .view_named("control_flags")
                .ok_or(Error::NonReturnControlEffect(instruction.id))?;
            (
                MachineEncodedControlEffect::PrivilegedStopV1,
                MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
                flags.units.clone(),
            )
        }
        _ => return Err(Error::NonReturnControlEffect(instruction.id)),
    };
    if !instruction.operands.is_empty()
        || instruction.implicit_uses != counter.units
        || instruction.implicit_defs != counter.units
        || instruction.clobbers != clobbers
        || !machine.operands.is_empty()
        || machine.address.is_some()
        || machine.unit_uses != counter.units
        || machine.unit_defs != counter.units
        || machine.unit_clobbers != clobbers
        || machine.implicit_unit_uses != counter.units
        || machine.implicit_unit_defs != counter.units
        || machine.implicit_unit_clobbers != clobbers
    {
        return Err(Error::NonReturnControlEffect(instruction.id));
    }
    Ok(TrapRequirements {
        control,
        trap,
        counter_units: counter.units.clone(),
        clobbers,
    })
}
fn prepare_process_exit(
    physical: &ValidatedPhysicalRegisterModel,
    function: &selected_instructions::SelectedFunctionContracts,
    block: &selected_instructions::SelectedBlock,
    completion_edge: EdgeId,
    instruction: &SelectedInstruction,
    machine: &PostAllocationMachineInstruction,
) -> Result<ProcessExitRequirements, WholeFunctionExitContractError> {
    use WholeFunctionExitContractError as Error;
    if instruction.kind == SelectedInstructionKind::Crash {
        let mut rows = function.normalized_foreign_calls.iter().filter(|row| {
            row.invocation_site
                == semantic_vocabulary::InvocationSite::ExternalCompletion(completion_edge)
        });
        let foreign = rows.next();
        let mut checked = function.calls.iter().filter(|row| {
            row.owner == target_vocabulary::CallSiteOwner::ExternalCompletion(completion_edge)
        });
        let checked_call = checked.next();
        let call = block
            .instructions
            .last()
            .ok_or(Error::NonReturnControlEffect(instruction.id))?;
        if rows.next().is_some()
            || checked.next().is_some()
            || match (foreign, checked_call, &call.kind) {
                (
                    Some(row),
                    None,
                    SelectedInstructionKind::NormalizedForeignCall { boundary, ordinal },
                ) => row.instruction != call.id
                    || row.call.boundary != *boundary
                    || function.normalized_foreign_calls.get(*ordinal as usize) != Some(row)
                    || selected_instructions::calls::normalized_foreign::return_transport::resolve(
                        function, block, row,
                    )
                    .is_none(),
                (None, Some(row), SelectedInstructionKind::CallUnit { target }) => {
                    row.instruction != call.id
                        || *target
                            != selected_instructions::SelectedCallTarget::from_native(
                                row.call.target,
                            )
                        || row.call.result_placement.is_some()
                        || row.call.structural_result.is_some()
                        || !row.call.crash_continuations.is_empty()
                        || !matches!(
                            row.call.source,
                            target_vocabulary::NativeCallOrigin::InstalledProvider { .. }
                        )
                        || row.call.validate_source(&[]).is_err()
                        || call.provenance.edges != [completion_edge]
                }
                _ => true,
            }
        {
            return Err(Error::NonReturnControlEffect(instruction.id));
        }
        return prepare_trap(physical, instruction, machine).map(ProcessExitRequirements::Trap);
    }
    if instruction.kind != SelectedInstructionKind::HostedExitProcessI32
        || instruction.operands.len() != 1
    {
        return Err(Error::NonReturnControlEffect(instruction.id));
    }
    Ok(ProcessExitRequirements::Hosted)
}
fn x86_stack_pointer_view() -> RegisterViewId {
    static X86_STACK_POINTER_VIEW: std::sync::OnceLock<RegisterViewId> = std::sync::OnceLock::new();
    *X86_STACK_POINTER_VIEW.get_or_init(|| {
        isa_x86_64::validated_x86_64_physical_register_model()
            .model()
            .view_named("rsp")
            .expect("canonical x86 stack pointer")
            .id
    })
}

fn balanced_temporary_stack(
    architecture: Architecture,
    kind: SelectedInstructionKind,
    effects: &MachineEncodedEffects,
) -> bool {
    if architecture == Architecture::Aarch64
        && matches!(
            kind,
            SelectedInstructionKind::RegisterAccess {
                operation: selected_instructions::RegisterOperation::CpuFeatureProbe(
                    target::CpuFeature::Aarch64(_)
                )
            }
        )
    {
        return *effects == isa_aarch64::cpu_probe_effects();
    }
    if architecture != Architecture::X86_64 {
        return false;
    }
    if matches!(
        kind,
        SelectedInstructionKind::InstalledInterruptCpuCheck { .. }
            | SelectedInstructionKind::InstalledInterruptTaskCommit { .. }
    ) {
        let stack_pointer = x86_stack_pointer_view();
        let check = matches!(
            kind,
            SelectedInstructionKind::InstalledInterruptCpuCheck { .. }
        );
        let memory = if check {
            MachineEncodedMemoryEffect::InstalledInterruptCpuCheckV1 {
                table_pointer_operand: 0,
                task_pointer_operand: 1,
                scratch_pointer_operand: 2,
                stack_pointer,
            }
        } else {
            MachineEncodedMemoryEffect::InstalledInterruptTaskCommitV1 {
                table_pointer_operand: 0,
                task_pointer_operand: 1,
                scratch_pointer_operand: 2,
                stack_pointer,
            }
        };
        return effects.memory == memory
            && effects.stack
                == MachineEncodedStackEffect::TemporaryBytesV1 {
                    stack_pointer,
                    byte_count: 8,
                }
            && effects.external_operand_reads == [0, 1, 2]
            && effects.external_operand_writes.as_slice()
                == if check { &[3][..] } else { &[][..] }
            && effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
    }
    if let SelectedInstructionKind::RegisterAccess {
        operation: selected_instructions::RegisterOperation::SegmentReload(reload),
    } = kind
    {
        let stack_pointer = x86_stack_pointer_view();
        return effects.memory
            == MachineEncodedMemoryEffect::SegmentDescriptorReloadV1 {
                table_pointer_operand: 0,
                selector_operand: 1,
                scratch_pointer_operand: 2,
                table_byte_count_operand: 3,
                stack_pointer,
            }
            && effects.stack
                == MachineEncodedStackEffect::TemporaryBytesV1 {
                    stack_pointer,
                    byte_count: match reload {
                        selected_instructions::SegmentReload::Code => 16,
                        selected_instructions::SegmentReload::Data => 8,
                    },
                }
            && effects.external_operand_reads == [0, 1, 2, 3]
            && effects.external_operand_writes == [4]
            && effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
    }
    if matches!(
        kind,
        SelectedInstructionKind::RegisterAccess {
            operation: selected_instructions::RegisterOperation::TaskRegisterActivate
        }
    ) {
        let stack_pointer = x86_stack_pointer_view();
        return effects.memory
            == MachineEncodedMemoryEffect::TaskRegisterActivationV1 {
                table_pointer_operand: 0,
                task_pointer_operand: 1,
                selector_operand: 2,
                scratch_pointer_operand: 3,
                table_byte_count_operand: 4,
                stack_pointer,
            }
            && effects.stack
                == MachineEncodedStackEffect::TemporaryBytesV1 {
                    stack_pointer,
                    byte_count: 8,
                }
            && effects.external_operand_reads == [0, 1, 2, 3, 4]
            && effects.external_operand_writes == [5]
            && effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
    }
    #[allow(clippy::wildcard_enum_match_arm)]
    // Subset dispatch over 595+ variant SelectedInstructionKind catalog.
    let (bytes, operands_match) = match kind {
        SelectedInstructionKind::NearestIeeeFloatArithmetic { form }
            if form.operation.rounding_direction().is_some() =>
        {
            (16, true)
        }
        SelectedInstructionKind::RegisterAccess {
            operation:
                selected_instructions::RegisterOperation::SystemRead(
                    selected_instructions::SystemRegister::Rflags,
                ),
        } => (
            8,
            effects.external_operand_reads.is_empty() && effects.external_operand_writes == [0],
        ),
        SelectedInstructionKind::RegisterAccess {
            operation:
                selected_instructions::RegisterOperation::SystemWrite(
                    selected_instructions::SystemRegister::Rflags,
                ),
        } => (
            8,
            effects.external_operand_reads == [0] && effects.external_operand_writes.is_empty(),
        ),
        _ => return false,
    };
    let stack_pointer = x86_stack_pointer_view();
    operands_match
        && effects.memory
            == MachineEncodedMemoryEffect::TemporaryStackStorageV1 {
                stack_pointer,
                byte_count: bytes,
            }
        && effects.stack
            == MachineEncodedStackEffect::TemporaryBytesV1 {
                stack_pointer,
                byte_count: bytes,
            }
        && effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
}

fn validate_non_return_effects(
    architecture: Architecture,
    instruction: SelectedInstructionId,
    kind: SelectedInstructionKind,
    effects: &MachineEncodedEffects,
    address: Option<machine_code::ResolvedPhysicalAddress>,
) -> Result<(), WholeFunctionExitContractError> {
    use WholeFunctionExitContractError::{
        NonReturnControlEffect, NonReturnMemoryEffect, NonReturnStackEffect,
    };
    #[allow(clippy::wildcard_enum_match_arm)]
    // Subset dispatch over 595+ variant SelectedInstructionKind catalog.
    let expected_control = match kind {
        SelectedInstructionKind::InstalledInterruptTaskCommit { .. } => {
            MachineEncodedControlEffect::FallThroughOrStopV1
        }
        SelectedInstructionKind::RegisterAccess {
            operation: selected_instructions::RegisterOperation::PrivilegeExit(_),
        } => MachineEncodedControlEffect::PrivilegedStopV1,
        SelectedInstructionKind::AtomicAccess { form }
            if form.operation.retries_until_commit(architecture) =>
        {
            MachineEncodedControlEffect::AtomicRetryUntilCommitV1
        }
        SelectedInstructionKind::FloatResultPolicy { form } if form.can_trap() => {
            MachineEncodedControlEffect::FallThroughOrTrapV1
        }
        SelectedInstructionKind::HostedWriteByteI32 { .. } => {
            MachineEncodedControlEffect::HostedWriteReturnOrTrapV1
        }
        SelectedInstructionKind::TrappingInteger { .. }
        | SelectedInstructionKind::NearestIeeeFloatArithmetic {
            form:
                selected_instructions::IeeeFloatArithmeticForm {
                    operation:
                        selected_instructions::IeeeFloatArithmeticOperation::TruncateToInteger {
                            domain: selected_instructions::IeeeFloatToIntegerDomain::Trapping,
                            ..
                        },
                    ..
                },
        } => MachineEncodedControlEffect::FallThroughOrTrapV1,
        SelectedInstructionKind::Jump => MachineEncodedControlEffect::UnconditionalRelativeBranchV1,
        SelectedInstructionKind::ConditionalBranchNonZero
        | SelectedInstructionKind::ConditionalBranchZero
        | SelectedInstructionKind::BranchIfNonZeroI64
        | SelectedInstructionKind::BranchIfZeroI64
        | SelectedInstructionKind::ConditionalBranchU64LessThan
        | SelectedInstructionKind::ConditionalBranchI64LessThan
        | SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual
        | SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual
        | SelectedInstructionKind::ConditionalBranchU64LessOrEqual
        | SelectedInstructionKind::ConditionalBranchU64GreaterThan => {
            MachineEncodedControlEffect::ConditionalRelativeBranchV1
        }
        _ => MachineEncodedControlEffect::FallThroughV1,
    };
    let temporary_stack = balanced_temporary_stack(architecture, kind, effects);
    if effects.stack != MachineEncodedStackEffect::UnchangedV1 && !temporary_stack {
        return Err(NonReturnStackEffect(instruction));
    }
    let memory_matches = match (kind, effects.memory, address) {
        (
            SelectedInstructionKind::InstalledInterruptCpuCheck { .. },
            MachineEncodedMemoryEffect::InstalledInterruptCpuCheckV1 { .. },
            None,
        )
        | (
            SelectedInstructionKind::InstalledInterruptTaskCommit { .. },
            MachineEncodedMemoryEffect::InstalledInterruptTaskCommitV1 { .. },
            None,
        ) => temporary_stack,
        (
            SelectedInstructionKind::InstalledInterruptTablePublication { .. },
            MachineEncodedMemoryEffect::InstalledInterruptTablePublicationV1 {
                table_pointer_operand: 0,
                scratch_pointer_operand: 1,
            },
            None,
        ) => {
            architecture == Architecture::X86_64
                && effects.external_operand_reads == [0, 1]
                && effects.external_operand_writes.is_empty()
                && effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
        }
        (
            SelectedInstructionKind::RegisterAccess {
                operation: selected_instructions::RegisterOperation::SegmentReload(_),
            },
            MachineEncodedMemoryEffect::SegmentDescriptorReloadV1 { .. },
            None,
        ) => temporary_stack,
        (
            SelectedInstructionKind::RegisterAccess {
                operation: selected_instructions::RegisterOperation::TaskRegisterActivate,
            },
            MachineEncodedMemoryEffect::TaskRegisterActivationV1 { .. },
            None,
        ) => temporary_stack,
        (
            SelectedInstructionKind::RegisterAccess {
                operation:
                    selected_instructions::RegisterOperation::GlobalDescriptorTable(operation),
            },
            memory,
            None,
        ) => {
            let expected = match operation {
                selected_instructions::GlobalDescriptorTableOperation::Store => {
                    MachineEncodedMemoryEffect::WriteFixedPointerV1 {
                        pointer_operand: 0,
                        byte_count: 10,
                    }
                }
                selected_instructions::GlobalDescriptorTableOperation::Load => {
                    MachineEncodedMemoryEffect::ReadPointerV1 {
                        pointer_operand: 0,
                        byte_count: 10,
                    }
                }
            };
            memory == expected
                && effects.external_operand_reads == [0]
                && effects.external_operand_writes.is_empty()
                && effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
        }
        (
            SelectedInstructionKind::RegisterAccess {
                operation: selected_instructions::RegisterOperation::FxState(operation),
            },
            memory,
            None,
        ) => {
            let expected = match operation {
                selected_instructions::FxStateOperation::Save => {
                    MachineEncodedMemoryEffect::WriteFixedPointerV1 {
                        pointer_operand: 0,
                        byte_count: 512,
                    }
                }
                selected_instructions::FxStateOperation::Restore => {
                    MachineEncodedMemoryEffect::ReadPointerV1 {
                        pointer_operand: 0,
                        byte_count: 512,
                    }
                }
            };
            memory == expected
                && effects.external_operand_reads == [0]
                && effects.external_operand_writes.is_empty()
                && effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
        }
        (
            SelectedInstructionKind::RegisterAccess {
                operation:
                    selected_instructions::RegisterOperation::PrivilegeExit(
                        kind @ (selected_instructions::PrivilegeExitKind::InterruptReturnFullContext
                        | selected_instructions::PrivilegeExitKind::SystemReturnFullContext),
                    ),
            },
            memory,
            None,
        ) => {
            let (pointer_operand, expected_reads): (u16, &[u16]) = match kind {
                selected_instructions::PrivilegeExitKind::InterruptReturnFullContext => {
                    (5, &[0, 1, 2, 3, 4, 5])
                }
                selected_instructions::PrivilegeExitKind::SystemReturnFullContext => {
                    (3, &[0, 1, 2, 3])
                }
                selected_instructions::PrivilegeExitKind::InterruptReturn | selected_instructions::PrivilegeExitKind::SystemReturn => unreachable!(),
            };
            memory
                == (MachineEncodedMemoryEffect::ReadPointerV1 {
                    pointer_operand,
                    byte_count: 120,
                })
                && effects.external_operand_reads == expected_reads
                && effects.external_operand_writes.is_empty()
                && effects.control == MachineEncodedControlEffect::PrivilegedStopV1
                && effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
        }
        (
            SelectedInstructionKind::RegisterAccess {
                operation: selected_instructions::RegisterOperation::MemoryFence(_),
            },
            MachineEncodedMemoryEffect::CatalogFenceV1,
            None,
        ) => effects == &selected_instructions::MachineEncodedEffects::catalog_fence_v1(),
        (SelectedInstructionKind::AtomicFence, MachineEncodedMemoryEffect::AtomicFenceV1, None) => {
            effects == &selected_instructions::MachineEncodedEffects::atomic_fence_v1()
        }
        (_, MachineEncodedMemoryEffect::TemporaryStackStorageV1 { .. }, None) => temporary_stack,
        (
            SelectedInstructionKind::FloatResultPolicy { form },
            MachineEncodedMemoryEffect::NoneV1,
            None,
        ) => {
            let inputs = form.operand_count() as u16;
            let expected_trap = if form.can_trap() {
                MachineEncodedTrapBehavior::TrappingIntegerV1
            } else {
                MachineEncodedTrapBehavior::NeverV1
            };
            effects.trap == expected_trap
                && effects.external_operand_reads.iter().copied().eq(0..inputs)
                && effects.external_operand_writes == [inputs]
        }
        (
            SelectedInstructionKind::AtomicAccess { form },
            MachineEncodedMemoryEffect::AtomicPointerV1 {
                pointer_operand: 0,
                form: encoded_form,
            },
            None,
        ) => {
            form == encoded_form
                && effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
                && effects
                    .external_operand_reads
                    .iter()
                    .copied()
                    .eq(0..form.input_count())
                && effects
                    .external_operand_writes
                    .iter()
                    .copied()
                    .eq(form.output_operands())
        }
        (
            SelectedInstructionKind::SaveFloatingControl { slot },
            MachineEncodedMemoryEffect::WriteFrameStorageV1 {
                byte_count: 4 | 8, ..
            },
            Some(address),
        ) => {
            matches!(
                slot,
                selected_instructions::LocalStorageSlotId::Boundary { .. }
            ) && address.symbolic
                == post_allocation_machine::PhysicalAddressOperation::SaveFloatingControl { slot }
                && effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
        }
        (
            SelectedInstructionKind::RestoreFloatingControl { slot },
            MachineEncodedMemoryEffect::ReadFrameStorageV1 {
                byte_count: 4 | 8, ..
            },
            Some(address),
        ) => {
            matches!(
                slot,
                selected_instructions::LocalStorageSlotId::Boundary { .. }
            ) && address.symbolic
                == post_allocation_machine::PhysicalAddressOperation::RestoreFloatingControl {
                    slot,
                }
                && effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
        }
        (
            SelectedInstructionKind::CopyBytes
            | SelectedInstructionKind::VectorCopyBytes
            | SelectedInstructionKind::StreamingCopy,
            MachineEncodedMemoryEffect::CopyBytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
                count_operand: 2,
            },
            None,
        ) => true,
        (
            SelectedInstructionKind::PackedAddI16x8
            | SelectedInstructionKind::PackedSubI16x8
            | SelectedInstructionKind::PackedShuffleI16x8 { .. }
            | SelectedInstructionKind::PackedAddU8x16
            | SelectedInstructionKind::PackedMinI16x8
            | SelectedInstructionKind::PackedCmpGtI16x8
            | SelectedInstructionKind::PackedBitAndI16x8
            | SelectedInstructionKind::PackedBitAndNotI16x8
            | SelectedInstructionKind::PackedAddU32x4
            | SelectedInstructionKind::PackedUdotU8x16ToU32x4
            | SelectedInstructionKind::PackedBitXorU64x2
            | SelectedInstructionKind::PackedClmulStepU64x2
            | SelectedInstructionKind::PackedAesEncryptRound
            | SelectedInstructionKind::PackedAesEncryptLastRound
            | SelectedInstructionKind::PackedAesDecryptRound
            | SelectedInstructionKind::PackedAesDecryptLastRound
            | SelectedInstructionKind::PackedSha256Message1
            | SelectedInstructionKind::PackedSha256Message2
            | SelectedInstructionKind::PackedAddF32x4
            | SelectedInstructionKind::PackedSubF32x4
            | SelectedInstructionKind::PackedMulF32x4
            | SelectedInstructionKind::PackedAbsDiffI16x8
            | SelectedInstructionKind::PackedMulI16x8
            | SelectedInstructionKind::PackedTblU8x16
            | SelectedInstructionKind::PackedAlignRightBytesU8x16 { .. }
            | SelectedInstructionKind::PackedBitOrU8x16
            | SelectedInstructionKind::PackedCmpEqU8x16
            | SelectedInstructionKind::PackedCmpGtI8x16
            | SelectedInstructionKind::PackedBitAndU8x16
            | SelectedInstructionKind::PackedBitAndU32x4
            | SelectedInstructionKind::PackedBitAndNotU32x4
            | SelectedInstructionKind::PackedBitXorU32x4
            | SelectedInstructionKind::PackedBitOrU32x4
            | SelectedInstructionKind::PackedSubU8x16
            | SelectedInstructionKind::PackedMinU8x16
            | SelectedInstructionKind::PackedMaxU8x16
            | SelectedInstructionKind::PackedCmpEqU32x4
            | SelectedInstructionKind::PackedCmpGtI32x4
            | SelectedInstructionKind::PackedDivF32x4
            | SelectedInstructionKind::PackedAddF64x2
            | SelectedInstructionKind::PackedSubF64x2
            | SelectedInstructionKind::PackedMulF64x2
            | SelectedInstructionKind::PackedDivF64x2
            | SelectedInstructionKind::PackedCmpEqF32x4
            | SelectedInstructionKind::PackedCmpLtF32x4
            | SelectedInstructionKind::PackedCmpLeF32x4
            | SelectedInstructionKind::PackedCmpEqF64x2
            | SelectedInstructionKind::PackedCmpLtF64x2
            | SelectedInstructionKind::PackedCmpLeF64x2
            | SelectedInstructionKind::PackedMinF32x4
            | SelectedInstructionKind::PackedMaxF32x4
            | SelectedInstructionKind::PackedMinF64x2
            | SelectedInstructionKind::PackedMaxF64x2
            | SelectedInstructionKind::PackedMulHighI16x8
            | SelectedInstructionKind::PackedMulHighRoundScaleI16x8
            | SelectedInstructionKind::PackedAddU64x2
            | SelectedInstructionKind::PackedSubU64x2
            | SelectedInstructionKind::PackedMaxI16x8
            | SelectedInstructionKind::PackedCmpEqI16x8
            | SelectedInstructionKind::PackedSaturatingAddU8x16
            | SelectedInstructionKind::PackedSaturatingSubU8x16
            | SelectedInstructionKind::PackedSaturatingAddI8x16
            | SelectedInstructionKind::PackedSaturatingSubI8x16
            | SelectedInstructionKind::PackedSaturatingAddI16x8
            | SelectedInstructionKind::PackedSaturatingSubI16x8
            | SelectedInstructionKind::PackedSaturatingAddU16x8
            | SelectedInstructionKind::PackedSaturatingSubU16x8
            | SelectedInstructionKind::PackedMinI8x16
            | SelectedInstructionKind::PackedMaxI8x16
            | SelectedInstructionKind::PackedMinU16x8
            | SelectedInstructionKind::PackedMaxU16x8
            | SelectedInstructionKind::PackedMinI32x4
            | SelectedInstructionKind::PackedMaxI32x4
            | SelectedInstructionKind::PackedMinU32x4
            | SelectedInstructionKind::PackedMaxU32x4
            | SelectedInstructionKind::PackedAvgU8x16
            | SelectedInstructionKind::PackedAvgU16x8
            | SelectedInstructionKind::PackedMulHighU16x8
            | SelectedInstructionKind::PackedMulAddWordsToI32x4
            | SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x8
            | SelectedInstructionKind::PackedCmpEqU64x2
            | SelectedInstructionKind::PackedCmpGtI64x2
            | SelectedInstructionKind::PackedMulI32x4
            | SelectedInstructionKind::PackedSubI32x4
            | SelectedInstructionKind::PackedPackI32x4PairToI16x8Saturating
            | SelectedInstructionKind::PackedConcatU8x8
            | SelectedInstructionKind::PackedWidenAddU8x8ToI16x8
            | SelectedInstructionKind::PackedWidenAddLowU8x16ToI16x8
            | SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8
            | SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16Saturating,
            MachineEncodedMemoryEffect::PackedBinary16BytesV1 {
                left_pointer_operand: 0,
                right_pointer_operand: 1,
                destination_pointer_operand: 2,
            },
            None,
        ) => {
            effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
                && effects.external_operand_reads == [0, 1, 2]
                && effects.external_operand_writes.is_empty()
        }
        (
            SelectedInstructionKind::PackedFmaF32x4
            | SelectedInstructionKind::PackedSha256Rounds2
            | SelectedInstructionKind::PackedFmaF64x2
            | SelectedInstructionKind::PackedBitSelectF32x4
            | SelectedInstructionKind::PackedTableLookup2U8x16
            | SelectedInstructionKind::PackedUdotAddU8x16ToU32x4
            | SelectedInstructionKind::PackedSdotAddI8x16ToI32x4
            | SelectedInstructionKind::PackedUsdotAddU8I8x16ToI32x4,
            MachineEncodedMemoryEffect::PackedTernary16BytesV1 {
                a_pointer_operand: 0,
                b_pointer_operand: 1,
                c_pointer_operand: 2,
                destination_pointer_operand: 3,
            },
            None,
        ) => {
            effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
                && effects.external_operand_reads == [0, 1, 2, 3]
                && effects.external_operand_writes.is_empty()
        }
        (
            SelectedInstructionKind::PackedShuffleGeneralI16x8 { .. },
            MachineEncodedMemoryEffect::PackedBinary16BytesV1 {
                left_pointer_operand: 0,
                right_pointer_operand: 1,
                destination_pointer_operand: 2,
            },
            None,
        ) => {
            effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
                && effects.external_operand_reads == [0, 1, 2]
                && effects.external_operand_writes == [3]
        }
        (
            SelectedInstructionKind::PackedShiftRightArithmeticI16x8 { .. }
            | SelectedInstructionKind::PackedShiftRightArithmeticI32x4 { .. }
            | SelectedInstructionKind::PackedRoundingShiftRightArithmeticI32x4 { .. }
            | SelectedInstructionKind::PackedShiftLeftU32x4 { .. }
            | SelectedInstructionKind::PackedShiftRightLogicalU32x4 { .. }
            | SelectedInstructionKind::PackedShiftLeftI16x8 { .. }
            | SelectedInstructionKind::PackedShiftRightLogicalI16x8 { .. }
            | SelectedInstructionKind::PackedShiftLeftU64x2 { .. }
            | SelectedInstructionKind::PackedShiftRightLogicalU64x2 { .. }
            | SelectedInstructionKind::PackedShiftLeftBytesU8x16 { .. }
            | SelectedInstructionKind::PackedShiftRightBytesU8x16 { .. }
            | SelectedInstructionKind::PackedShuffleU32x4 { .. }
            | SelectedInstructionKind::PackedWidenLowI16x8ToI32x4
            | SelectedInstructionKind::PackedWidenHighI16x8ToI32x4
            | SelectedInstructionKind::PackedAbsI16x8
            | SelectedInstructionKind::PackedAbsI8x16
            | SelectedInstructionKind::PackedAbsI32x4
            | SelectedInstructionKind::PackedSqrtF32x4
            | SelectedInstructionKind::PackedNegF32x4
            | SelectedInstructionKind::PackedSqrtF64x2
            | SelectedInstructionKind::PackedConvertI32x4ToF32x4
            | SelectedInstructionKind::PackedConvertF32x4ToI32x4Saturating
            | SelectedInstructionKind::PackedDeinterleave3U8x16
            | SelectedInstructionKind::PackedInterleave3U8x16
            | SelectedInstructionKind::PackedDeinterleave4U8x16
            | SelectedInstructionKind::PackedInterleave4U8x16
            | SelectedInstructionKind::PackedInterleave4U8x8,
            MachineEncodedMemoryEffect::PackedUnary16To16BytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
            },
            None,
        )
        | (
            SelectedInstructionKind::PackedWidenU8x8ToI16x8
            | SelectedInstructionKind::PackedLoadI16x4ZeroExtend
            | SelectedInstructionKind::PackedWidenI16x4ToI32x4,
            MachineEncodedMemoryEffect::PackedUnary8To16BytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
            },
            None,
        )
        | (
            SelectedInstructionKind::PackedNarrowI16x8ToU8x8Saturating
            | SelectedInstructionKind::PackedNarrowI32x4ToI16x4Saturating,
            MachineEncodedMemoryEffect::PackedUnary16To8BytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
            },
            None,
        )
        | (
            SelectedInstructionKind::PackedWidenU8x4ToI16x8
            | SelectedInstructionKind::PackedWidenDupU8x4ToI16x8,
            MachineEncodedMemoryEffect::PackedUnary4To16BytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
            },
            None,
        )
        | (
            SelectedInstructionKind::PackedNarrowI16x8ToU8x4Saturating,
            MachineEncodedMemoryEffect::PackedUnary16To4BytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
            },
            None,
        ) => {
            effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
                && effects.external_operand_reads == [0, 1]
                && effects.external_operand_writes.is_empty()
        }
        (
            SelectedInstructionKind::PackedMovemaskU8x16
            | SelectedInstructionKind::PackedMovemaskU32x4
            | SelectedInstructionKind::PackedMovemaskU64x2,
            MachineEncodedMemoryEffect::PackedUnary16To4BytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
            },
            None,
        ) => {
            effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
                && effects.external_operand_reads == [0, 1]
                && effects.external_operand_writes == [2]
        }
        (
            SelectedInstructionKind::PackedLoad512 { .. } | SelectedInstructionKind::PackedLoadInteger512 { .. },
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: 64,
            },
            None,
        )
        | (
            SelectedInstructionKind::PackedLoad256 { .. },
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: 32,
            },
            None,
        )
        | (
            SelectedInstructionKind::PackedLoad128 { .. },
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: 16,
            },
            None,
        )
        | (
            SelectedInstructionKind::PackedLoad64ZeroExtend { .. }
            | SelectedInstructionKind::PackedBroadcastLoad64To256 { .. },
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: 8,
            },
            None,
        )
        | (
            SelectedInstructionKind::PackedBroadcastLoad128To256 { .. },
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: 16,
            },
            None,
        )
        | (
            SelectedInstructionKind::PackedLoad32ZeroExtend { .. },
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: 4,
            },
            None,
        ) => {
            effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
                && effects.external_operand_reads == [0]
                && effects.external_operand_writes == [1]
        }
        (
            SelectedInstructionKind::PackedLoad32ZeroExtendIndexed
            | SelectedInstructionKind::PackedLoad32ScaledIndexed { .. },
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: 4,
            },
            None,
        )
        | (
            SelectedInstructionKind::PackedLoad64ZeroExtendIndexed { .. },
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: 8,
            },
            None,
        )
        | (
            SelectedInstructionKind::PackedLoad256Indexed { .. },
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: 32,
            },
            None,
        )
        | (
            SelectedInstructionKind::PackedLoad128Indexed { .. },
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: 16,
            },
            None,
        ) => {
            effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
                && effects.external_operand_reads == [0, 1]
                && effects.external_operand_writes == [2]
        }
        (
            SelectedInstructionKind::PackedLoad128Pair { .. },
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: 32,
            },
            None,
        )
        | (
            SelectedInstructionKind::Load64Pair { .. },
            MachineEncodedMemoryEffect::ReadPointerV1 {
                pointer_operand: 0,
                byte_count: 16,
            },
            None,
        ) => {
            effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
                && effects.external_operand_reads == [0]
                && effects.external_operand_writes == [1, 2]
        }
        (
            SelectedInstructionKind::PackedStore512 { .. } | SelectedInstructionKind::PackedStoreInteger512 { .. },
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count: 64,
            },
            None,
        )
        | (
            SelectedInstructionKind::PackedStore256 { .. },
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count: 32,
            },
            None,
        )
        | (
            SelectedInstructionKind::PackedStore128 { .. },
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count: 16,
            },
            None,
        )
        | (
            SelectedInstructionKind::PackedStore64 { .. },
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count: 8,
            },
            None,
        )
        | (
            SelectedInstructionKind::PackedStore32 { .. },
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count: 4,
            },
            None,
        ) => {
            effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
                && effects.external_operand_reads == [0, 1]
                && effects.external_operand_writes.is_empty()
        }
        (
            SelectedInstructionKind::PackedStore32Indexed,
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count: 4,
            },
            None,
        )
        | (
            SelectedInstructionKind::PackedStore128Indexed { .. },
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count: 16,
            },
            None,
        )
        | (
            SelectedInstructionKind::PackedStore64Indexed { .. },
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count: 8,
            },
            None,
        )
        | (
            SelectedInstructionKind::PackedStore128Pair { .. }
            | SelectedInstructionKind::PackedStore256Indexed { .. },
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count: 32,
            },
            None,
        )
        | (
            SelectedInstructionKind::Store64Pair { .. },
            MachineEncodedMemoryEffect::WritePointerV1 { pointer_operand: 0 },
            None,
        ) => {
            effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
                && effects.external_operand_reads == [0, 1, 2]
                && effects.external_operand_writes.is_empty()
        }
        (
            SelectedInstructionKind::PackedDeinterleave3U8x16MemToRegs,
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: 48,
            },
            None,
        ) => {
            effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
                && effects.external_operand_reads == [0]
                && effects.external_operand_writes == [1, 2, 3]
        }
        (
            SelectedInstructionKind::PackedDeinterleave4U8x16MemToRegs,
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: 64,
            },
            None,
        ) => {
            effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
                && effects.external_operand_reads == [0]
                && effects.external_operand_writes == [1, 2, 3, 4]
        }
        (
            SelectedInstructionKind::PackedInterleave3U8x16RegsToMem,
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count: 48,
            },
            None,
        ) => {
            effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
                && effects.external_operand_reads == [0, 1, 2, 3]
                && effects.external_operand_writes.is_empty()
        }
        (
            SelectedInstructionKind::PackedInterleave4U8x16RegsToMem,
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count: 64,
            },
            None,
        )
        | (
            SelectedInstructionKind::PackedInterleave4U8x8RegsToMem,
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count: 32,
            },
            None,
        ) => {
            effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
                && effects.external_operand_reads == [0, 1, 2, 3, 4]
                && effects.external_operand_writes.is_empty()
        }
        (
            SelectedInstructionKind::ZeroBytes | SelectedInstructionKind::VectorZeroBytes,
            MachineEncodedMemoryEffect::ZeroBytesV1 {
                destination_pointer_operand: 0,
                count_operand: 1,
            },
            None,
        ) => {
            effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
                && effects.external_operand_reads == [0, 1]
                && effects.external_operand_writes == [2]
        }
        (
            SelectedInstructionKind::LoadEncodedScalar,
            MachineEncodedMemoryEffect::ReadEncodedScalarV1 {
                pointer_operand: 0,
                codec_operand: 1,
            },
            None,
        ) => {
            effects.external_operand_reads == [0, 1]
                && effects.external_operand_writes == [2, 3, 4, 5]
                && effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
        }
        (
            SelectedInstructionKind::StoreEncodedScalar,
            MachineEncodedMemoryEffect::WriteEncodedScalarV1 {
                pointer_operand: 0,
                codec_operand: 1,
            },
            None,
        ) => {
            effects.external_operand_reads == [0, 1, 2]
                && effects.external_operand_writes == [3, 4, 5]
                && effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
        }
        (
            SelectedInstructionKind::ScanByteSequence { .. },
            MachineEncodedMemoryEffect::ScanByteSequenceV1 {
                base_pointer_operand: 0,
                count_operand: 1,
            },
            None,
        ) => true,
        (
            SelectedInstructionKind::CompareByteSequences,
            MachineEncodedMemoryEffect::CompareByteSequencesV1 {
                left_base_operand: 0,
                left_count_operand: 1,
                right_base_operand: 2,
                right_count_operand: 3,
            },
            None,
        ) => {
            effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
                && effects.external_operand_reads == [0, 1, 2, 3]
                && effects.external_operand_writes == [4, 5, 6, 7]
        }
        (
            SelectedInstructionKind::LoadPacked { byte_offset, width },
            MachineEncodedMemoryEffect::ReadPointerV1 {
                pointer_operand: 0,
                byte_count,
            },
            Some(address),
        ) => {
            byte_count == u16::from(width.byte_size())
                && address.displacement == i64::from(byte_offset)
                && address.symbolic
                    == post_allocation_machine::PhysicalAddressOperation::LoadPacked {
                        base_operand: 0,
                        byte_offset,
                        width,
                    }
        }
        (
            SelectedInstructionKind::StorePacked { byte_offset, width },
            MachineEncodedMemoryEffect::WritePointerV1 { pointer_operand: 0 },
            Some(address),
        ) => {
            address.displacement == i64::from(byte_offset)
                && address.symbolic
                    == post_allocation_machine::PhysicalAddressOperation::StorePacked {
                        base_operand: 0,
                        byte_offset,
                        width,
                    }
        }
        (
            SelectedInstructionKind::HostedWriteByteI32 { slot },
            MachineEncodedMemoryEffect::HostedWriteByteV1 { .. },
            Some(address),
        ) => {
            matches!(
                slot,
                selected_instructions::LocalStorageSlotId::Boundary { .. }
            ) && address.symbolic
                == post_allocation_machine::PhysicalAddressOperation::HostedWriteByteI32 { slot }
                && effects.trap == MachineEncodedTrapBehavior::HostedWriteFailureV1
        }
        (
            SelectedInstructionKind::Store {
                byte_offset,
                byte_size,
            },
            MachineEncodedMemoryEffect::WritePointerV1 { pointer_operand: 0 },
            Some(address),
        ) => {
            matches!(byte_size, 1 | 2 | 4 | 8)
                && address.displacement == i64::from(byte_offset)
                && address.symbolic
                    == post_allocation_machine::PhysicalAddressOperation::Store {
                        base_operand: 0,
                        byte_offset,
                        byte_size,
                    }
        }
        (
            SelectedInstructionKind::AddressOffset { byte_offset },
            MachineEncodedMemoryEffect::NoneV1,
            Some(address),
        ) => {
            address.displacement == i64::from(byte_offset)
                && address.symbolic
                    == post_allocation_machine::PhysicalAddressOperation::AddressOffset {
                        base_operand: 0,
                        byte_offset,
                    }
        }
        (
            kind @ (SelectedInstructionKind::Load16Indexed
            | SelectedInstructionKind::Load32Indexed
            | SelectedInstructionKind::Load64Indexed),
            MachineEncodedMemoryEffect::ReadScaledIndexV1 {
                pointer_operand: 0,
                index_operand: 1,
                element_bytes,
            },
            Some(address),
        ) => {
            kind.indexed_load_bytes() == Some(element_bytes)
                && address.displacement == 0
                && address.symbolic
                    == post_allocation_machine::PhysicalAddressOperation::LoadScaledIndex {
                        base_operand: 0,
                        index_operand: 1,
                        element_bytes,
                    }
        }
        (
            SelectedInstructionKind::Load8Indexed,
            MachineEncodedMemoryEffect::ReadIndexedPointerV1 {
                pointer_operand: 0,
                index_operand: 1,
                byte_count: 1,
            },
            Some(address),
        ) => {
            address.symbolic
                == post_allocation_machine::PhysicalAddressOperation::Load8Indexed {
                    base_operand: 0,
                    index_operand: 1,
                }
                && address.displacement == 0
        }
        (
            SelectedInstructionKind::LoadIndexed {
                byte_offset,
                byte_size,
                scale,
                signed,
            },
            MachineEncodedMemoryEffect::ReadIndexedPointerV1 {
                pointer_operand: 0,
                index_operand: 1,
                byte_count,
            },
            Some(address),
        ) => {
            matches!(byte_size, 1 | 2 | 4 | 8)
                && (!signed || byte_size != 8)
                && matches!(scale, 1 | 2 | 4 | 8)
                && byte_count == u16::from(byte_size)
                && address.displacement == i64::from(byte_offset)
                && address.symbolic
                    == post_allocation_machine::PhysicalAddressOperation::LoadIndexed {
                        base_operand: 0,
                        index_operand: 1,
                        byte_offset,
                        byte_size,
                        scale,
                    }
        }
        (
            SelectedInstructionKind::StoreIndexed {
                byte_offset,
                byte_size,
                scale,
            },
            MachineEncodedMemoryEffect::WriteIndexedPointerV1 {
                pointer_operand: 0,
                index_operand: 1,
            },
            Some(address),
        ) => {
            matches!(byte_size, 1 | 2 | 4 | 8)
                && matches!(scale, 1 | 2 | 4 | 8)
                && address.displacement == i64::from(byte_offset)
                && address.symbolic
                    == post_allocation_machine::PhysicalAddressOperation::StoreIndexed {
                        base_operand: 0,
                        index_operand: 1,
                        byte_offset,
                        byte_size,
                        scale,
                    }
        }
        (
            SelectedInstructionKind::CompareMemI64 {
                byte_offset,
                mem_on_left,
            },
            MachineEncodedMemoryEffect::ReadPointerV1 {
                pointer_operand: 1,
                byte_count: 8,
            },
            Some(address),
        ) => {
            address.displacement == i64::from(byte_offset)
                && address.symbolic
                    == post_allocation_machine::PhysicalAddressOperation::CompareMemI64 {
                        base_operand: 1,
                        byte_offset,
                        mem_on_left,
                    }
        }
        (
            SelectedInstructionKind::CompareMemI64Immediate {
                byte_offset,
                byte_size,
                ..
            },
            MachineEncodedMemoryEffect::ReadPointerV1 {
                pointer_operand: 0,
                byte_count,
            },
            Some(address),
        ) => {
            matches!(byte_size, 1 | 8)
                && byte_count == u16::from(byte_size)
                && address.displacement == i64::from(byte_offset)
                && address.symbolic
                    == post_allocation_machine::PhysicalAddressOperation::CompareMemI64Immediate {
                        base_operand: 0,
                        byte_offset,
                        byte_size,
                    }
        }
        (
            SelectedInstructionKind::AddMemI64 { byte_offset },
            MachineEncodedMemoryEffect::ReadPointerV1 {
                pointer_operand: 1,
                byte_count: 8,
            },
            Some(address),
        ) => {
            address.displacement == i64::from(byte_offset)
                && address.symbolic
                    == post_allocation_machine::PhysicalAddressOperation::AddMemI64 {
                        base_operand: 1,
                        byte_offset,
                    }
        }
        (
            SelectedInstructionKind::Load64 { byte_offset },
            MachineEncodedMemoryEffect::ReadPointerV1 {
                pointer_operand: 0,
                byte_count: 8,
            },
            Some(address),
        ) => {
            address.displacement == i64::from(byte_offset)
                && address.symbolic
                    == post_allocation_machine::PhysicalAddressOperation::Load64 {
                        base_operand: 0,
                        byte_offset,
                    }
        }
        (
            SelectedInstructionKind::Load8 { byte_offset },
            MachineEncodedMemoryEffect::ReadPointerV1 {
                pointer_operand: 0,
                byte_count: 1,
            },
            Some(address),
        ) => {
            address.displacement == i64::from(byte_offset)
                && address.symbolic
                    == post_allocation_machine::PhysicalAddressOperation::Load8 {
                        base_operand: 0,
                        byte_offset,
                    }
        }
        (
            SelectedInstructionKind::Load16 { byte_offset },
            MachineEncodedMemoryEffect::ReadPointerV1 {
                pointer_operand: 0,
                byte_count: 2,
            },
            Some(address),
        ) => {
            address.displacement == i64::from(byte_offset)
                && address.symbolic
                    == post_allocation_machine::PhysicalAddressOperation::Load16 {
                        base_operand: 0,
                        byte_offset,
                    }
        }
        (
            SelectedInstructionKind::AccessorScalarAccess {
                form,
                contract,
                byte_offset,
            },
            memory,
            Some(address),
        ) => {
            let expected_memory = if form.write {
                MachineEncodedMemoryEffect::WritePointerV1 { pointer_operand: 0 }
            } else {
                MachineEncodedMemoryEffect::ReadPointerV1 {
                    pointer_operand: 0,
                    byte_count: u16::from(form.bytes),
                }
            };
            memory == expected_memory
                && form.ordinary_semantic().is_some()
                && effects.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
                && effects.external_operand_reads == if form.write { vec![0, 1] } else { vec![0] }
                && effects.external_operand_writes == if form.write { vec![] } else { vec![1] }
                && address.displacement == i64::from(byte_offset)
                && address.symbolic
                    == post_allocation_machine::PhysicalAddressOperation::AccessorScalarAccess {
                        base_operand: 0,
                        byte_offset,
                        form,
                        contract,
                    }
        }
        (
            SelectedInstructionKind::Load32 { byte_offset },
            MachineEncodedMemoryEffect::ReadPointerV1 {
                pointer_operand: 0,
                byte_count: 4,
            },
            Some(address),
        ) => {
            address.displacement == i64::from(byte_offset)
                && address.symbolic
                    == post_allocation_machine::PhysicalAddressOperation::Load32 {
                        base_operand: 0,
                        byte_offset,
                    }
        }
        (
            SelectedInstructionKind::Store64 { slot, byte_offset },
            MachineEncodedMemoryEffect::WriteFrameStorageV1 { byte_count: 8, .. },
            Some(address),
        ) => {
            address.symbolic
                == post_allocation_machine::PhysicalAddressOperation::Store64 { slot, byte_offset }
        }
        (
            SelectedInstructionKind::Load8Frame { slot, byte_offset },
            MachineEncodedMemoryEffect::ReadFrameStorageV1 { byte_count: 1, .. },
            Some(address),
        ) => {
            address.symbolic
                == post_allocation_machine::PhysicalAddressOperation::LoadFrame {
                    slot,
                    byte_offset,
                    byte_size: 1,
                }
        }
        (
            SelectedInstructionKind::Load16Frame { slot, byte_offset },
            MachineEncodedMemoryEffect::ReadFrameStorageV1 { byte_count: 2, .. },
            Some(address),
        ) => {
            address.symbolic
                == post_allocation_machine::PhysicalAddressOperation::LoadFrame {
                    slot,
                    byte_offset,
                    byte_size: 2,
                }
        }
        (
            SelectedInstructionKind::Load32Frame { slot, byte_offset },
            MachineEncodedMemoryEffect::ReadFrameStorageV1 { byte_count: 4, .. },
            Some(address),
        ) => {
            address.symbolic
                == post_allocation_machine::PhysicalAddressOperation::LoadFrame {
                    slot,
                    byte_offset,
                    byte_size: 4,
                }
        }
        (
            SelectedInstructionKind::Load64Frame { slot, byte_offset },
            MachineEncodedMemoryEffect::ReadFrameStorageV1 { byte_count: 8, .. },
            Some(address),
        ) => {
            address.symbolic
                == post_allocation_machine::PhysicalAddressOperation::LoadFrame {
                    slot,
                    byte_offset,
                    byte_size: 8,
                }
        }
        (
            SelectedInstructionKind::PackedLoad256Frame { slot, byte_offset },
            MachineEncodedMemoryEffect::ReadFrameStorageV1 { byte_count: 32, .. },
            Some(address),
        ) => {
            address.symbolic
                == post_allocation_machine::PhysicalAddressOperation::LoadFrame {
                    slot,
                    byte_offset,
                    byte_size: 32,
                }
        }
        (
            SelectedInstructionKind::PackedLoad512Frame { slot, byte_offset },
            MachineEncodedMemoryEffect::ReadFrameStorageV1 { byte_count: 64, .. },
            Some(address),
        ) => {
            address.symbolic
                == post_allocation_machine::PhysicalAddressOperation::LoadFrame {
                    slot,
                    byte_offset,
                    byte_size: 64,
                }
        }
        (
            SelectedInstructionKind::PackedLoad128Frame { slot, byte_offset },
            MachineEncodedMemoryEffect::ReadFrameStorageV1 { byte_count: 16, .. },
            Some(address),
        ) => {
            address.symbolic
                == post_allocation_machine::PhysicalAddressOperation::LoadFrame {
                    slot,
                    byte_offset,
                    byte_size: 16,
                }
        }
        (
            SelectedInstructionKind::PackedLoad128FramePair { slot, byte_offset },
            MachineEncodedMemoryEffect::ReadFrameStorageV1 { byte_count: 32, .. },
            Some(address),
        ) => {
            address.symbolic
                == post_allocation_machine::PhysicalAddressOperation::LoadFrame {
                    slot,
                    byte_offset,
                    byte_size: 32,
                }
        }
        (
            SelectedInstructionKind::LoadFloat64Frame { slot, byte_offset },
            MachineEncodedMemoryEffect::ReadFrameStorageV1 { byte_count: 8, .. },
            Some(address),
        ) => {
            address.symbolic
                == post_allocation_machine::PhysicalAddressOperation::LoadFrame {
                    slot,
                    byte_offset,
                    byte_size: 8,
                }
        }
        (
            SelectedInstructionKind::Store8Frame { slot, byte_offset },
            MachineEncodedMemoryEffect::WriteFrameStorageV1 { byte_count: 1, .. },
            Some(address),
        ) => {
            address.symbolic
                == post_allocation_machine::PhysicalAddressOperation::StoreFrame {
                    slot,
                    byte_offset,
                    byte_size: 1,
                }
        }
        (
            SelectedInstructionKind::Store16Frame { slot, byte_offset },
            MachineEncodedMemoryEffect::WriteFrameStorageV1 { byte_count: 2, .. },
            Some(address),
        ) => {
            address.symbolic
                == post_allocation_machine::PhysicalAddressOperation::StoreFrame {
                    slot,
                    byte_offset,
                    byte_size: 2,
                }
        }
        (
            SelectedInstructionKind::Store32Frame { slot, byte_offset },
            MachineEncodedMemoryEffect::WriteFrameStorageV1 { byte_count: 4, .. },
            Some(address),
        ) => {
            address.symbolic
                == post_allocation_machine::PhysicalAddressOperation::StoreFrame {
                    slot,
                    byte_offset,
                    byte_size: 4,
                }
        }
        (
            SelectedInstructionKind::PackedStore256Frame { slot, byte_offset },
            MachineEncodedMemoryEffect::WriteFrameStorageV1 { byte_count: 32, .. },
            Some(address),
        ) => {
            address.symbolic
                == post_allocation_machine::PhysicalAddressOperation::StoreFrame {
                    slot,
                    byte_offset,
                    byte_size: 32,
                }
        }
        (
            SelectedInstructionKind::PackedStore512Frame { slot, byte_offset },
            MachineEncodedMemoryEffect::WriteFrameStorageV1 { byte_count: 64, .. },
            Some(address),
        ) => {
            address.symbolic
                == post_allocation_machine::PhysicalAddressOperation::StoreFrame {
                    slot,
                    byte_offset,
                    byte_size: 64,
                }
        }
        (
            SelectedInstructionKind::PackedStore128Frame { slot, byte_offset },
            MachineEncodedMemoryEffect::WriteFrameStorageV1 { byte_count: 16, .. },
            Some(address),
        ) => {
            address.symbolic
                == post_allocation_machine::PhysicalAddressOperation::StoreFrame {
                    slot,
                    byte_offset,
                    byte_size: 16,
                }
        }
        (
            SelectedInstructionKind::PackedStore128FramePair { slot, byte_offset },
            MachineEncodedMemoryEffect::WriteFrameStorageV1 { byte_count: 32, .. },
            Some(address),
        ) => {
            address.symbolic
                == post_allocation_machine::PhysicalAddressOperation::StoreFrame {
                    slot,
                    byte_offset,
                    byte_size: 32,
                }
        }
        (
            SelectedInstructionKind::StoreFloat64Frame { slot, byte_offset },
            MachineEncodedMemoryEffect::WriteFrameStorageV1 { byte_count: 8, .. },
            Some(address),
        ) => {
            address.symbolic
                == post_allocation_machine::PhysicalAddressOperation::StoreFrame {
                    slot,
                    byte_offset,
                    byte_size: 8,
                }
        }
        (
            SelectedInstructionKind::FrameAddress { slot, byte_offset },
            MachineEncodedMemoryEffect::NoneV1,
            Some(address),
        ) => {
            address.symbolic
                == post_allocation_machine::PhysicalAddressOperation::FrameAddress {
                    slot,
                    byte_offset,
                }
        }
        (_, MachineEncodedMemoryEffect::NoneV1, None) => !matches!(
            kind,
            SelectedInstructionKind::InstalledInterruptCpuCheck { .. }
                | SelectedInstructionKind::InstalledInterruptTaskCommit { .. }
                | SelectedInstructionKind::InstalledInterruptTablePublication { .. }
                | SelectedInstructionKind::RegisterAccess {
                    operation: selected_instructions::RegisterOperation::SegmentReload(_)
                        | selected_instructions::RegisterOperation::TaskRegisterActivate
                        | selected_instructions::RegisterOperation::GlobalDescriptorTable(_)
                        | selected_instructions::RegisterOperation::FxState(_)
                        | selected_instructions::RegisterOperation::PrivilegeExit(
                            selected_instructions::PrivilegeExitKind::InterruptReturnFullContext
                                | selected_instructions::PrivilegeExitKind::SystemReturnFullContext,
                        )
                        | selected_instructions::RegisterOperation::MemoryFence(_),
                }
                | SelectedInstructionKind::RegisterAccess {
                    operation: selected_instructions::RegisterOperation::CpuFeatureProbe(
                        target::CpuFeature::Aarch64(_),
                    ),
                } if architecture == Architecture::Aarch64
        ) && !matches!(
            kind,
            SelectedInstructionKind::RegisterAccess {
                operation: selected_instructions::RegisterOperation::SystemRead(
                    selected_instructions::SystemRegister::Rflags,
                )
                | selected_instructions::RegisterOperation::SystemWrite(
                    selected_instructions::SystemRegister::Rflags,
                ),
            } if architecture == Architecture::X86_64
        ) && !matches!(
            kind,
            SelectedInstructionKind::NearestIeeeFloatArithmetic { form }
                if architecture == Architecture::X86_64
                    && form.operation.rounding_direction().is_some()
        ) && !matches!(
            kind,
            SelectedInstructionKind::CopyBytes
                | SelectedInstructionKind::VectorCopyBytes
                | SelectedInstructionKind::StreamingCopy
                | SelectedInstructionKind::ZeroBytes
                | SelectedInstructionKind::VectorZeroBytes
                | SelectedInstructionKind::ScanByteSequence { .. }
                | SelectedInstructionKind::LoadEncodedScalar
                | SelectedInstructionKind::StoreEncodedScalar
                | SelectedInstructionKind::CompareByteSequences
                | SelectedInstructionKind::FloatResultPolicy { .. }
                | SelectedInstructionKind::AtomicFence
                | SelectedInstructionKind::AtomicAccess { .. }
                | SelectedInstructionKind::SaveFloatingControl { .. }
                | SelectedInstructionKind::RestoreFloatingControl { .. }
                | SelectedInstructionKind::LoadPacked { .. }
                | SelectedInstructionKind::StorePacked { .. }
                | SelectedInstructionKind::HostedWriteByteI32 { .. }
                | SelectedInstructionKind::Store { .. }
                | SelectedInstructionKind::AddressOffset { .. }
                | SelectedInstructionKind::FrameAddress { .. }
                | SelectedInstructionKind::Load8Indexed
                | SelectedInstructionKind::Load16Indexed
                | SelectedInstructionKind::Load32Indexed
                | SelectedInstructionKind::Load64Indexed
                | SelectedInstructionKind::LoadIndexed { .. }
                | SelectedInstructionKind::StoreIndexed { .. }
                | SelectedInstructionKind::CompareMemI64 { .. }
                | SelectedInstructionKind::CompareMemI64Immediate { .. }
                | SelectedInstructionKind::AddMemI64 { .. }
                | SelectedInstructionKind::Load64 { .. }
                | SelectedInstructionKind::Load8 { .. }
                | SelectedInstructionKind::Load16 { .. }
                | SelectedInstructionKind::Load32 { .. }
                | SelectedInstructionKind::AccessorScalarAccess { .. }
                | SelectedInstructionKind::Store64 { .. }
                | SelectedInstructionKind::Load8Frame { .. }
                | SelectedInstructionKind::Load16Frame { .. }
                | SelectedInstructionKind::Load32Frame { .. }
                | SelectedInstructionKind::Load64Frame { .. }
                | SelectedInstructionKind::PackedLoad256Frame { .. }
                | SelectedInstructionKind::PackedLoad512Frame { .. }
                | SelectedInstructionKind::PackedLoad128Frame { .. }
                | SelectedInstructionKind::PackedLoad128FramePair { .. }
                | SelectedInstructionKind::LoadFloat64Frame { .. }
                | SelectedInstructionKind::Store8Frame { .. }
                | SelectedInstructionKind::Store16Frame { .. }
                | SelectedInstructionKind::Store32Frame { .. }
                | SelectedInstructionKind::PackedStore256Frame { .. }
                | SelectedInstructionKind::PackedStore512Frame { .. }
                | SelectedInstructionKind::PackedStore128Frame { .. }
                | SelectedInstructionKind::PackedStore128FramePair { .. }
                | SelectedInstructionKind::StoreFloat64Frame { .. }
                | SelectedInstructionKind::PackedLoad512 { .. } | SelectedInstructionKind::PackedLoadInteger512 { .. }
                | SelectedInstructionKind::PackedLoad256 { .. }
                | SelectedInstructionKind::PackedLoad128 { .. }
                | SelectedInstructionKind::PackedLoad64ZeroExtend { .. }
                | SelectedInstructionKind::PackedBroadcastLoad64To256 { .. }
                | SelectedInstructionKind::PackedBroadcastLoad128To256 { .. }
                | SelectedInstructionKind::PackedLoad32ZeroExtend { .. }
                | SelectedInstructionKind::PackedLoad32ZeroExtendIndexed
                | SelectedInstructionKind::PackedLoad32ScaledIndexed { .. }
                | SelectedInstructionKind::PackedLoad64ZeroExtendIndexed { .. }
                | SelectedInstructionKind::PackedLoad256Indexed { .. }
                | SelectedInstructionKind::PackedLoad128Indexed { .. }
                | SelectedInstructionKind::PackedLoad128Pair { .. }
                | SelectedInstructionKind::Load64Pair { .. }
                | SelectedInstructionKind::PackedStore512 { .. } | SelectedInstructionKind::PackedStoreInteger512 { .. }
                | SelectedInstructionKind::PackedStore256 { .. }
                | SelectedInstructionKind::PackedStore128 { .. }
                | SelectedInstructionKind::PackedStore64 { .. }
                | SelectedInstructionKind::PackedStore32 { .. }
                | SelectedInstructionKind::PackedStore32Indexed
                | SelectedInstructionKind::PackedStore128Indexed { .. }
                | SelectedInstructionKind::PackedStore64Indexed { .. }
                | SelectedInstructionKind::PackedStore128Pair { .. }
                | SelectedInstructionKind::PackedStore256Indexed { .. }
                | SelectedInstructionKind::Store64Pair { .. }
                | SelectedInstructionKind::PackedDeinterleave3U8x16MemToRegs
                | SelectedInstructionKind::PackedDeinterleave4U8x16MemToRegs
                | SelectedInstructionKind::PackedInterleave3U8x16RegsToMem
                | SelectedInstructionKind::PackedInterleave4U8x16RegsToMem
                | SelectedInstructionKind::PackedInterleave4U8x8RegsToMem
                | SelectedInstructionKind::PackedAddI16x8
                | SelectedInstructionKind::PackedSubI16x8
                | SelectedInstructionKind::PackedShuffleI16x8 { .. }
                | SelectedInstructionKind::PackedShuffleGeneralI16x8 { .. }
                | SelectedInstructionKind::PackedShiftRightArithmeticI16x8 { .. }
                | SelectedInstructionKind::PackedWidenU8x8ToI16x8
                | SelectedInstructionKind::PackedNarrowI16x8ToU8x8Saturating
                | SelectedInstructionKind::PackedLoadI16x4ZeroExtend
                | SelectedInstructionKind::PackedWidenU8x4ToI16x8
                | SelectedInstructionKind::PackedNarrowI16x8ToU8x4Saturating
                | SelectedInstructionKind::PackedMovemaskU8x16
                | SelectedInstructionKind::PackedMovemaskU32x4
                | SelectedInstructionKind::PackedMovemaskU64x2
                | SelectedInstructionKind::PackedAddU8x16
                | SelectedInstructionKind::PackedMinI16x8
                | SelectedInstructionKind::PackedCmpGtI16x8
                | SelectedInstructionKind::PackedBitAndI16x8
                | SelectedInstructionKind::PackedBitAndNotI16x8
                | SelectedInstructionKind::PackedAddU32x4
                | SelectedInstructionKind::PackedUdotU8x16ToU32x4
                | SelectedInstructionKind::PackedUdotAddU8x16ToU32x4
                | SelectedInstructionKind::PackedSdotAddI8x16ToI32x4
                | SelectedInstructionKind::PackedUsdotAddU8I8x16ToI32x4
                | SelectedInstructionKind::PackedBitXorU64x2
                | SelectedInstructionKind::PackedClmulStepU64x2
                | SelectedInstructionKind::PackedAesEncryptRound
                | SelectedInstructionKind::PackedAesEncryptLastRound
                | SelectedInstructionKind::PackedAesDecryptRound
                | SelectedInstructionKind::PackedAesDecryptLastRound
                | SelectedInstructionKind::PackedSha256Message1
                | SelectedInstructionKind::PackedSha256Message2
                | SelectedInstructionKind::PackedAddF32x4
                | SelectedInstructionKind::PackedSubF32x4
                | SelectedInstructionKind::PackedMulF32x4
                | SelectedInstructionKind::PackedFmaF32x4
                | SelectedInstructionKind::PackedSha256Rounds2
                | SelectedInstructionKind::PackedFmaF64x2
                | SelectedInstructionKind::PackedBitSelectF32x4
                | SelectedInstructionKind::PackedTableLookup2U8x16
                | SelectedInstructionKind::PackedAbsDiffI16x8
                | SelectedInstructionKind::PackedMulI16x8
                | SelectedInstructionKind::PackedTblU8x16
                | SelectedInstructionKind::PackedAlignRightBytesU8x16 { .. }
                | SelectedInstructionKind::PackedBitOrU8x16
                | SelectedInstructionKind::PackedCmpEqU8x16
                | SelectedInstructionKind::PackedCmpGtI8x16
                | SelectedInstructionKind::PackedBitAndU8x16
                | SelectedInstructionKind::PackedBitAndU32x4
                | SelectedInstructionKind::PackedBitAndNotU32x4
                | SelectedInstructionKind::PackedBitXorU32x4
                | SelectedInstructionKind::PackedBitOrU32x4
                | SelectedInstructionKind::PackedSubU8x16
                | SelectedInstructionKind::PackedMinU8x16
                | SelectedInstructionKind::PackedMaxU8x16
                | SelectedInstructionKind::PackedCmpEqU32x4
                | SelectedInstructionKind::PackedCmpGtI32x4
                | SelectedInstructionKind::PackedDivF32x4
                | SelectedInstructionKind::PackedAddF64x2
                | SelectedInstructionKind::PackedSubF64x2
                | SelectedInstructionKind::PackedMulF64x2
                | SelectedInstructionKind::PackedDivF64x2
                | SelectedInstructionKind::PackedCmpEqF32x4
                | SelectedInstructionKind::PackedCmpLtF32x4
                | SelectedInstructionKind::PackedCmpLeF32x4
                | SelectedInstructionKind::PackedCmpEqF64x2
                | SelectedInstructionKind::PackedCmpLtF64x2
                | SelectedInstructionKind::PackedCmpLeF64x2
                | SelectedInstructionKind::PackedMinF32x4
                | SelectedInstructionKind::PackedMaxF32x4
                | SelectedInstructionKind::PackedMinF64x2
                | SelectedInstructionKind::PackedMaxF64x2
                | SelectedInstructionKind::PackedMulHighI16x8
                | SelectedInstructionKind::PackedMulHighRoundScaleI16x8
                | SelectedInstructionKind::PackedAddU64x2
                | SelectedInstructionKind::PackedSubU64x2
                | SelectedInstructionKind::PackedMaxI16x8
                | SelectedInstructionKind::PackedCmpEqI16x8
                | SelectedInstructionKind::PackedSaturatingAddU8x16
                | SelectedInstructionKind::PackedSaturatingSubU8x16
                | SelectedInstructionKind::PackedSaturatingAddI8x16
                | SelectedInstructionKind::PackedSaturatingSubI8x16
                | SelectedInstructionKind::PackedSaturatingAddI16x8
                | SelectedInstructionKind::PackedSaturatingSubI16x8
                | SelectedInstructionKind::PackedSaturatingAddU16x8
                | SelectedInstructionKind::PackedSaturatingSubU16x8
                | SelectedInstructionKind::PackedMinI8x16
                | SelectedInstructionKind::PackedMaxI8x16
                | SelectedInstructionKind::PackedMinU16x8
                | SelectedInstructionKind::PackedMaxU16x8
                | SelectedInstructionKind::PackedMinI32x4
                | SelectedInstructionKind::PackedMaxI32x4
                | SelectedInstructionKind::PackedMinU32x4
                | SelectedInstructionKind::PackedMaxU32x4
                | SelectedInstructionKind::PackedAvgU8x16
                | SelectedInstructionKind::PackedAvgU16x8
                | SelectedInstructionKind::PackedMulHighU16x8
                | SelectedInstructionKind::PackedMulAddWordsToI32x4
                | SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x8
                | SelectedInstructionKind::PackedCmpEqU64x2
                | SelectedInstructionKind::PackedCmpGtI64x2
                | SelectedInstructionKind::PackedMulI32x4
                | SelectedInstructionKind::PackedShiftRightArithmeticI32x4 { .. }
                | SelectedInstructionKind::PackedShiftLeftU32x4 { .. }
                | SelectedInstructionKind::PackedShiftRightLogicalU32x4 { .. }
                | SelectedInstructionKind::PackedShiftLeftI16x8 { .. }
                | SelectedInstructionKind::PackedShiftRightLogicalI16x8 { .. }
                | SelectedInstructionKind::PackedShiftLeftU64x2 { .. }
                | SelectedInstructionKind::PackedShiftRightLogicalU64x2 { .. }
                | SelectedInstructionKind::PackedShiftLeftBytesU8x16 { .. }
                | SelectedInstructionKind::PackedShiftRightBytesU8x16 { .. }
                | SelectedInstructionKind::PackedShuffleU32x4 { .. }
                | SelectedInstructionKind::PackedWidenI16x4ToI32x4
                | SelectedInstructionKind::PackedNarrowI32x4ToI16x4Saturating
                | SelectedInstructionKind::PackedSubI32x4
                | SelectedInstructionKind::PackedPackI32x4PairToI16x8Saturating
                | SelectedInstructionKind::PackedDeinterleave3U8x16
                | SelectedInstructionKind::PackedInterleave3U8x16
                | SelectedInstructionKind::PackedDeinterleave4U8x16
                | SelectedInstructionKind::PackedInterleave4U8x16
                | SelectedInstructionKind::PackedInterleave4U8x8
                | SelectedInstructionKind::PackedConcatU8x8
                | SelectedInstructionKind::PackedWidenAddU8x8ToI16x8
                | SelectedInstructionKind::PackedWidenAddLowU8x16ToI16x8
                | SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8
                | SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16Saturating
                | SelectedInstructionKind::PackedWidenDupU8x4ToI16x8
                | SelectedInstructionKind::PackedRoundingShiftRightArithmeticI32x4 { .. }
                | SelectedInstructionKind::PackedWidenLowI16x8ToI32x4
                | SelectedInstructionKind::PackedWidenHighI16x8ToI32x4
                | SelectedInstructionKind::PackedAbsI16x8
                | SelectedInstructionKind::PackedAbsI8x16
                | SelectedInstructionKind::PackedAbsI32x4
                | SelectedInstructionKind::PackedSqrtF32x4
                | SelectedInstructionKind::PackedNegF32x4
                | SelectedInstructionKind::PackedSqrtF64x2
                | SelectedInstructionKind::PackedConvertI32x4ToF32x4
                | SelectedInstructionKind::PackedConvertF32x4ToI32x4Saturating
        ),
        _ => false,
    };
    if !memory_matches {
        return Err(NonReturnMemoryEffect(instruction));
    }
    if effects.control != expected_control {
        return Err(NonReturnControlEffect(instruction));
    }
    Ok(())
}

#[test]
fn indexed_ymm_transfers_require_the_encoded_index_read() {
    use selected_instructions::{
        MachineAlternativeFamily as Family, MachineAlternativeKey, SelectedInstructionKind as Kind,
    };

    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let physical = environment.physical();
    let [base, index, vector] =
        ["rdi", "r9", "ymm3"].map(|name| physical.model().view_named(name).unwrap().id);
    let encode = |kind, family, operands: &[RegisterViewId]| {
        let key = MachineAlternativeKey { family, variant: 0 };
        isa_x86_64::encode_x86_64_selected_form(physical, kind, key, operands).unwrap()
    };
    let instruction = SelectedInstructionId(0);
    let check = |kind, effects: &MachineEncodedEffects| {
        validate_non_return_effects(Architecture::X86_64, instruction, kind, effects, None)
    };
    for (indexed, indexed_family, direct, direct_family) in [
        (
            Kind::PackedLoad256Indexed {
                byte_offset: 32,
                scale: 4,
            },
            Family::PackedLoad256Indexed,
            Kind::PackedLoad256 { byte_offset: 32 },
            Family::PackedLoad256,
        ),
        (
            Kind::PackedStore256Indexed {
                byte_offset: 32,
                scale: 2,
            },
            Family::PackedStore256Indexed,
            Kind::PackedStore256 { byte_offset: 32 },
            Family::PackedStore256,
        ),
    ] {
        let indexed_encoding = encode(indexed, indexed_family, &[base, index, vector]);
        let direct_encoding = encode(direct, direct_family, &[base, vector]);
        let indexed_effects = &indexed_encoding.footprint().encoded;
        let direct_effects = &direct_encoding.footprint().encoded;
        assert_eq!(check(indexed, indexed_effects), Ok(()));
        assert_eq!(check(direct, direct_effects), Ok(()));
        let mismatch = Err(WholeFunctionExitContractError::NonReturnMemoryEffect(
            instruction,
        ));
        assert_eq!(check(indexed, direct_effects), mismatch);
        assert_eq!(check(direct, indexed_effects), mismatch);
    }
}

#[test]
fn non_return_effects_reject_missing_memory_effects_and_mismatched_addresses() {
    use machine_code::ResolvedPhysicalAddress;
    use post_allocation_machine::PhysicalAddressOperation as Operation;
    use selected_instructions::{
        FrameStorageSlotId, LocalStorageSlotId, SelectedInstructionKind as Kind, VirtualRegisterId,
    };

    let instruction = SelectedInstructionId(7);
    let mismatch = Err(WholeFunctionExitContractError::NonReturnMemoryEffect(
        instruction,
    ));
    let none_effects = MachineEncodedEffects::fallthrough_v1(vec![0], vec![1]);
    let slot_a = FrameStorageSlotId::Local(LocalStorageSlotId::Spill {
        register: VirtualRegisterId(1),
    });
    let slot_b = FrameStorageSlotId::Local(LocalStorageSlotId::Spill {
        register: VirtualRegisterId(2),
    });
    let frame_addr_a = ResolvedPhysicalAddress {
        symbolic: Operation::FrameAddress {
            slot: slot_a,
            byte_offset: 0,
        },
        displacement: 16,
        frame_alignment_bytes: 1,
    };
    let frame_addr_b = ResolvedPhysicalAddress {
        symbolic: Operation::FrameAddress {
            slot: slot_b,
            byte_offset: 0,
        },
        displacement: 24,
        frame_alignment_bytes: 1,
    };

    assert_eq!(
        validate_non_return_effects(
            Architecture::X86_64,
            instruction,
            Kind::FrameAddress {
                slot: slot_a,
                byte_offset: 0,
            },
            &none_effects,
            Some(frame_addr_a),
        ),
        Ok(())
    );
    assert_eq!(
        validate_non_return_effects(
            Architecture::X86_64,
            instruction,
            Kind::FrameAddress {
                slot: slot_a,
                byte_offset: 0,
            },
            &none_effects,
            None,
        ),
        mismatch
    );
    assert_eq!(
        validate_non_return_effects(
            Architecture::X86_64,
            instruction,
            Kind::FrameAddress {
                slot: slot_a,
                byte_offset: 0,
            },
            &none_effects,
            Some(frame_addr_b),
        ),
        mismatch
    );
    assert_eq!(
        validate_non_return_effects(
            Architecture::X86_64,
            instruction,
            Kind::CopyI64,
            &none_effects,
            None,
        ),
        Ok(())
    );
    assert_eq!(
        validate_non_return_effects(
            Architecture::X86_64,
            instruction,
            Kind::CopyI64,
            &none_effects,
            Some(frame_addr_a),
        ),
        mismatch
    );
    for forbidden_none in [
        Kind::Load64 { byte_offset: 0 },
        Kind::Store {
            byte_offset: 0,
            byte_size: 8,
        },
        Kind::Store64 {
            slot: slot_a,
            byte_offset: 0,
        },
        Kind::Load64Frame {
            slot: slot_a,
            byte_offset: 0,
        },
        Kind::AddressOffset { byte_offset: 8 },
        Kind::PackedLoad128 { byte_offset: 0 },
        Kind::PackedUdotAddU8x16ToU32x4,
    ] {
        assert_eq!(
            validate_non_return_effects(
                Architecture::X86_64,
                instruction,
                forbidden_none,
                &none_effects,
                None,
            ),
            mismatch,
            "{forbidden_none:?} must not admit NoneV1 memory effects"
        );
    }
    let load64_effects = MachineEncodedEffects {
        memory: MachineEncodedMemoryEffect::ReadPointerV1 {
            pointer_operand: 0,
            byte_count: 8,
        },
        ..none_effects.clone()
    };
    assert_eq!(
        validate_non_return_effects(
            Architecture::X86_64,
            instruction,
            Kind::Load64 { byte_offset: 8 },
            &load64_effects,
            Some(ResolvedPhysicalAddress {
                symbolic: Operation::Load64 {
                    base_operand: 0,
                    byte_offset: 8,
                },
                displacement: 16,
                frame_alignment_bytes: 1,
            }),
        ),
        mismatch
    );
}
