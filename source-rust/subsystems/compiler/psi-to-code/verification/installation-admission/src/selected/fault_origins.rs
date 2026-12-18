// Support module for installation-admission::selected: correlates every
// physical instruction 1:1 with its selected instruction and classifies its
// architectural fault category (call, memory/stack, privileged, or other).
use super::correlate_native_instruction_sources;
use selected_instructions::SelectedInstructionKind as Kind;

pub fn capture(
    selected: &post_allocation_machine::PostAllocationMachineProgram,
) -> Result<machine_code::fault_origins::PhysicalFaultOrigins, String> {
    use machine_code::fault_origins::*;
    let physical = &selected.machine;
    let correlated = correlate_native_instruction_sources(
        selected,
        physical.functions.iter().flat_map(|function| {
            function
                .instructions()
                .map(move |row| (function.machine, row.instruction))
        }),
    )
    .map_err(|error| error.to_string())?;
    if selected.functions.len() != physical.functions.len() {
        return Err("installed fault analysis changed its exact function roster".into());
    }
    // Fast path: avoid allocating and sorting two machine-ID vectors when both
    // function rosters are already aligned and strictly ascending.
    let mut aligned_strictly_ascending = true;
    let mut previous_machine = None;
    for (selected_function, physical_function) in
        selected.functions.iter().zip(physical.functions.iter())
    {
        if selected_function.machine != physical_function.machine
            || previous_machine.is_some_and(|prior| prior >= selected_function.machine)
        {
            aligned_strictly_ascending = false;
            break;
        }
        previous_machine = Some(selected_function.machine);
    }
    if !aligned_strictly_ascending {
        let mut machines: Vec<_> = selected
            .functions
            .iter()
            .map(|function| function.machine)
            .collect();
        let mut physical_machines: Vec<_> = physical
            .functions
            .iter()
            .map(|function| function.machine)
            .collect();
        if machines.len() > 1 {
            if !machines.is_sorted() {
                machines.sort_unstable();
            }
            if !physical_machines.is_sorted() {
                physical_machines.sort_unstable();
            }
        }
        if machines != physical_machines || machines.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err("installed fault analysis changed its exact function roster".into());
        }
    }
    let mut correlated = correlated.into_iter();
    let mut functions = Vec::with_capacity(physical.functions.len());
    for function in &physical.functions {
        let mut instructions = Vec::new();
        for row in function.instructions() {
            let (machine, instruction) = correlated
                .next()
                .ok_or("installed physical instruction has no exact selected source")?;
            if machine != function.machine {
                return Err("physical instruction changed its owning machine".into());
            }
            let operation = classify(&instruction.kind);
            instructions.push(PhysicalInstructionFaultOrigin {
                instruction: row.instruction,
                operation,
                description: format!("{:?}", instruction.kind),
            });
        }
        functions.push(PhysicalFunctionFaultOrigins {
            machine: function.machine,
            instructions,
        });
    }
    if correlated.next().is_some() {
        return Err("installed physical closure omits a selected instruction".into());
    }
    Ok(PhysicalFaultOrigins {
        psi: selected.psi,
        entry: selected.entry,
        target: physical.target,
        physical_identity: selected.identity,
        functions,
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
