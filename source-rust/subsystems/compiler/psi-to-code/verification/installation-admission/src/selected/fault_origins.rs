// Support module for installation-admission::selected: correlates every
// physical instruction 1:1 with its selected instruction and classifies its
// architectural fault category (call, memory/stack, privileged, or other).
use selected_instructions::{SelectedInstructionId, SelectedInstructionKind as Kind};
use semantic_vocabulary::MachineId;

pub fn capture(
    selected: &post_allocation_machine::PostAllocationMachineProgram,
) -> Result<machine_code::fault_origins::PhysicalFaultOrigins, String> {
    use machine_code::fault_origins::*;
    let physical = &selected.machine;
    if selected.functions.len() != physical.functions().len() {
        return Err("installed fault analysis changed its exact function roster".into());
    }
    // Fast path: when both function rosters are already aligned and strictly
    // ascending, correlate each function directly without allocating or sorting
    // global index tables.
    let mut aligned_strictly_ascending = true;
    let mut previous_machine = None;
    for (selected_function, physical_function) in
        selected.functions.iter().zip(physical.functions().iter())
    {
        if selected_function.machine != physical_function.machine
            || previous_machine.is_some_and(|prior| prior >= selected_function.machine)
        {
            aligned_strictly_ascending = false;
            break;
        }
        previous_machine = Some(selected_function.machine);
    }
    let selected_by_machine: Vec<(MachineId, usize)> = if aligned_strictly_ascending {
        Vec::new()
    } else {
        let mut selected_order: Vec<_> = selected
            .functions
            .iter()
            .enumerate()
            .map(|(index, function)| (function.machine, index))
            .collect();
        let mut physical_machines: Vec<_> = physical
            .functions()
            .iter()
            .map(|function| function.machine)
            .collect();
        if selected_order.len() > 1 {
            if !selected_order.is_sorted_by_key(|entry| entry.0) {
                selected_order.sort_unstable_by_key(|entry| entry.0);
            }
            if !physical_machines.is_sorted() {
                physical_machines.sort_unstable();
            }
        }
        let roster_mismatch = selected_order.windows(2).any(|pair| pair[0].0 == pair[1].0)
            || physical_machines.windows(2).any(|pair| pair[0] == pair[1])
            || selected_order.iter().zip(physical_machines.iter()).any(
                |(&(selected_machine, _), &physical_machine)| selected_machine != physical_machine,
            );
        if roster_mismatch {
            return Err("installed fault analysis changed its exact function roster".into());
        }
        selected_order
    };

    let mut selected_rows: Vec<(SelectedInstructionId, Kind)> = Vec::new();
    let mut seen: Vec<bool> = Vec::new();
    let mut functions = Vec::with_capacity(physical.functions().len());
    for (position, physical_function) in physical.functions().iter().enumerate() {
        let selected_function = if aligned_strictly_ascending {
            &selected.functions[position]
        } else {
            let found = selected_by_machine
                .binary_search_by_key(&physical_function.machine, |entry| entry.0)
                .map_err(|_| {
                    "installed fault analysis changed its exact function roster".to_owned()
                })?;
            &selected.functions[selected_by_machine[found].1]
        };
        functions.push(capture_function_with_scratch(
            selected_function,
            &physical_function,
            &mut selected_rows,
            &mut seen,
        )?);
    }
    Ok(PhysicalFaultOrigins {
        psi: selected.psi,
        entry: selected.entry,
        target: physical.target,
        post_allocation_machine: post_allocation_machine::PostAllocationMachinePlanHandle::of(
            &selected.machine,
        ),
        functions,
    })
}

/// Correlate a single physical function's instructions 1:1 with its selected
/// function without constructing a whole-program `PostAllocationMachineProgram`.
pub fn capture_function(
    selected_function: &selected_instructions::SelectedFunction,
    physical_function: &post_allocation_machine::PostAllocationMachineFunction<'_>,
) -> Result<machine_code::fault_origins::PhysicalFunctionFaultOrigins, String> {
    let mut selected_rows = Vec::new();
    let mut seen = Vec::new();
    capture_function_with_scratch(
        selected_function,
        physical_function,
        &mut selected_rows,
        &mut seen,
    )
}

fn capture_function_with_scratch(
    selected_function: &selected_instructions::SelectedFunction,
    physical_function: &post_allocation_machine::PostAllocationMachineFunction<'_>,
    selected_rows: &mut Vec<(SelectedInstructionId, Kind)>,
    seen: &mut Vec<bool>,
) -> Result<machine_code::fault_origins::PhysicalFunctionFaultOrigins, String> {
    use machine_code::fault_origins::*;
    if selected_function.machine != physical_function.machine {
        return Err("installed fault analysis changed its exact function roster".into());
    }
    let function_instruction_count: usize = selected_function
        .blocks
        .iter()
        .map(|block| block.instructions.len() + 1)
        .sum();
    selected_rows.clear();
    selected_rows.reserve(function_instruction_count);
    for block in &selected_function.blocks {
        for instruction in &block.instructions {
            selected_rows.push((instruction.id, instruction.kind));
        }
        let terminator = selected_instructions::terminator_instruction(&block.terminator);
        selected_rows.push((terminator.id, terminator.kind));
    }
    if selected_rows.len() > 1 {
        if !selected_rows.is_sorted_by_key(|entry| entry.0) {
            selected_rows.sort_unstable_by_key(|entry| entry.0);
        }
        if selected_rows.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err("installed fault analysis has duplicate selected instructions".into());
        }
    }
    seen.clear();
    seen.resize(selected_rows.len(), false);
    let mut instructions = Vec::with_capacity(selected_rows.len());
    let mut next_expected_index = 0usize;
    for row in physical_function.instructions() {
        let matched_index = if let Some(&(candidate_id, _)) = selected_rows.get(next_expected_index)
            && candidate_id == row.instruction
        {
            next_expected_index
        } else {
            selected_rows
                .binary_search_by_key(&row.instruction, |entry| entry.0)
                .map_err(|_| {
                    "installed physical instruction has no exact selected source".to_owned()
                })?
        };
        next_expected_index = matched_index + 1;
        if std::mem::replace(&mut seen[matched_index], true) {
            return Err("installed physical instruction is duplicated".into());
        }
        let selected_kind = selected_rows[matched_index].1;
        instructions.push(PhysicalInstructionFaultOrigin {
            instruction: row.instruction,
            operation: classify(&selected_kind),
            selected_kind,
        });
    }
    if instructions.len() != selected_rows.len() {
        return Err("installed physical closure omits a selected instruction".into());
    }
    Ok(PhysicalFunctionFaultOrigins {
        machine: physical_function.machine,
        instructions,
    })
}

pub fn classify(kind: &Kind) -> machine_code::fault_origins::FaultOperation {
    use machine_code::fault_origins::FaultOperation;
    if let Some(target) = kind.call_target() {
        return FaultOperation::Call(target);
    }
    let memory = kind.direct_frame_access().is_some()
        || matches!(
            *kind,
            Kind::CopyBytes
                | Kind::StreamingCopy
                | Kind::ZeroBytes
                | Kind::LoadEncodedScalar
                | Kind::StoreEncodedScalar
                | Kind::ScanByteSequence { .. }
                | Kind::CompareByteSequences
                | Kind::LoadPacked { .. }
                | Kind::StorePacked { .. }
                | Kind::Store { .. }
                | Kind::Load8Indexed
                | Kind::Load16Indexed
                | Kind::Load32Indexed
                | Kind::Load64Indexed
                | Kind::LoadIndexed { .. }
                | Kind::StoreIndexed { .. }
                | Kind::CompareMemI64 { .. }
                | Kind::CompareMemI64Immediate { .. }
                | Kind::AddMemI64 { .. }
                | Kind::Load8 { .. }
                | Kind::Load16 { .. }
                | Kind::Load32 { .. }
                | Kind::Load64 { .. }
                | Kind::Load64Pair { .. }
                | Kind::Store64Pair { .. }
                | Kind::PackedLoad128Pair { .. }
                | Kind::PackedStore128Pair { .. }
                | Kind::PackedStore128Streaming { .. }
                | Kind::AtomicAccess { .. }
                | Kind::ReturnUnit
                | Kind::ReturnScalar
                | Kind::ReturnAggregate { .. }
        );
    if memory {
        return FaultOperation::MemoryOrStack;
    }
    // Only PrivilegedCrash, PortWrite, and RegisterAccess can be privileged.
    #[allow(clippy::wildcard_enum_match_arm)]
    let privileged = match *kind {
        Kind::PrivilegedCrash | Kind::PortWrite { .. } => true,
        Kind::RegisterAccess { operation } => matches!(
            operation,
            terminal_psi::RegisterOperation::ProcessorHalt
                | terminal_psi::RegisterOperation::SwapGsBase
                | terminal_psi::RegisterOperation::SoftwareInterrupt(_)
                | terminal_psi::RegisterOperation::InterruptControl(
                    language_core::inline_assembly::AsmInterruptControlKind::Disable
                )
                | terminal_psi::RegisterOperation::PrivilegeExit(_)
                | terminal_psi::RegisterOperation::MemoryFence(_)
                | terminal_psi::RegisterOperation::PortRead
                | terminal_psi::RegisterOperation::PortWrite
                | terminal_psi::RegisterOperation::PortRead16
                | terminal_psi::RegisterOperation::PortWrite16
                | terminal_psi::RegisterOperation::PortRead32
                | terminal_psi::RegisterOperation::PortWrite32
                | terminal_psi::RegisterOperation::CpuFeatureProbe(_)
                | terminal_psi::RegisterOperation::TimeStampCounterRead
                | terminal_psi::RegisterOperation::SystemRead(_)
                | terminal_psi::RegisterOperation::SystemWrite(
                    language_core::inline_assembly::AsmSystemRegister::Control(
                        language_core::inline_assembly::AsmControlRegister::Cr3,
                    )
                )
        ),
        _ => false,
    };
    if privileged {
        FaultOperation::Privileged
    } else {
        FaultOperation::Other
    }
}
