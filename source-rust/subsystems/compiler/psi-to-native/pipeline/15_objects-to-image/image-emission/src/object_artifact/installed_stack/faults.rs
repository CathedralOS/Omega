use crate::{FunctionFragmentObjectArtifactError as Error, ObjectArtifact};
use installation_conditions::InstalledBodyFaultPremises;
use selected_instructions::MachineEncodedTrapBehavior as Trap;

pub(super) fn derive(body: &ObjectArtifact) -> Result<Option<InstalledBodyFaultPremises>, Error> {
    let execution = body.installed_entry_execution().ok_or(Error::Mismatch(
        "installed body stack demand has no exact execution domain",
    ))?;
    if execution.scope().fatal_entries().is_empty() {
        return Ok(None);
    }
    if execution.scope().interrupt_delivery_assumption().is_none() {
        return Err(Error::Mismatch(
            "installed fatal closure lacks its delivery condition",
        ));
    }
    if !body.foreign_calls.is_empty() || !body.private_functions.is_empty() {
        return Err(Error::Mismatch(
            "installed quiet closure has an unresolved foreign or private execution dependency",
        ));
    }
    let current = body.emission_input.readback();
    let origins = body
        .emission_input
        .emission_facts()
        .physical
        .faults
        .as_ref()
        .map_err(|detail| Error::PhysicalSourceObservation(detail.clone()))?;
    if origins.psi != body.psi() || origins.entry != body.entry() || origins.target != body.target()
    {
        return Err(Error::Mismatch(
            "installed fault analysis changed its body or target",
        ));
    }
    let mut machines: Vec<_> = origins
        .functions
        .iter()
        .map(|function| function.machine)
        .collect();
    machines.sort_unstable();
    if machines.windows(2).any(|pair| pair[0] == pair[1]) {
        return Err(Error::Mismatch(
            "installed fault analysis changed its exact function roster",
        ));
    }
    installation_admission::ram::validate(
        &body.emission_facts().program,
        body.call_origins(),
        body.emission_input
            .installation_authority()
            .installed_interrupts(),
        execution,
        &machines,
    )?;
    crate::observe_native_body_cpu_state(
        body,
        execution.entry().entry().inbound().state.preemption,
    )?
    .require_without_floating_state()?;
    let mut encoded = current.instruction_effects.iter();
    for function in &origins.functions {
        let mut placements = body
            .functions()
            .iter()
            .filter(|placed| placed.machine == function.machine);
        let placed = placements.next().ok_or(Error::Mismatch(
            "installed fault analysis has no exact placed function",
        ))?;
        if placements.next().is_some() {
            return Err(Error::Mismatch(
                "installed function has multiple object placements",
            ));
        }
        let function_bytes = placed
            .text_offset
            .checked_add(placed.byte_count)
            .and_then(|end| body.text_bytes().get(placed.text_offset..end))
            .ok_or(Error::Mismatch(
                "installed function bytes exceed the object text",
            ))?;
        let relative_branches = body
            .emission_input
            .publication()
            .body()
            .check_installed_branches(function.machine, function_bytes)
            .map_err(|source| Error::InstalledRelativeBranches {
                machine: function.machine,
                source,
            })?;
        for instruction in &function.instructions {
            let machine = function.machine;
            let row = encoded
                .next()
                .filter(|row| row.machine == machine && row.instruction == instruction.instruction)
                .ok_or(Error::Mismatch(
                    "installed encoding differs from physical instruction order",
                ))?;
            let effects = row.effects().ok_or(Error::Mismatch(
                "installed instruction lacks encoded effects",
            ))?;
            let fail = |reason: &str| Error::InstalledFaultSurface {
                machine,
                instruction: instruction.instruction,
                detail: format!(
                    "{reason}; selected={}, encoded={effects:?}",
                    instruction.description
                ),
            };
            if let machine_code::fault_origins::FaultOperation::Call(target) = instruction.operation
            {
                let Some(target) = target.machine() else {
                    return Err(fail("dynamic call has no closed fault analysis"));
                };
                if machines.binary_search(&target).is_err() {
                    return Err(fail("callee is outside the exact retained body closure"));
                }
            }
            match effects.trap {
                Trap::NeverV1 => {}
                Trap::MayArchitecturalFaultV1 => {
                    use machine_code::fault_origins::FaultOperation;
                    let memory = instruction.operation == FaultOperation::MemoryOrStack;
                    let privileged = instruction.operation == FaultOperation::Privileged;
                    let relative = relative_branches.contains(instruction.instruction);
                    if !memory
                        && !privileged
                        && !relative
                        && !matches!(instruction.operation, FaultOperation::Call(_))
                    {
                        return Err(fail(
                            "architectural fault source is not discharged by checked RAM/stack or CPL0",
                        ));
                    }
                }
                _ => {
                    return Err(fail(
                        "instruction retains an architectural trap or hosted failure route",
                    ));
                }
            }
        }
    }
    if encoded.next().is_some() {
        return Err(Error::Mismatch(
            "installed physical closure omits a selected instruction",
        ));
    }
    Ok(Some(InstalledBodyFaultPremises {
        physical_program_identity: origins.physical_identity,
    }))
}
