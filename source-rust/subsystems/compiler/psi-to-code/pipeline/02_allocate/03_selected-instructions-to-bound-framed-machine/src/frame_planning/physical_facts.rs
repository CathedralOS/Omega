// Assembles pre-encoding `PhysicalEmissionFacts` (call origins, boundary settlements, stack bounds, port writes, and foreign/internal call plans) and re-derives them during explicit audit.

pub fn for_emission(
    frame: &crate::PhysicalFrameProgram,
    installations: &installation_admission::PlannedInstallationResources,
    semantic: &target_vocabulary::publication::EmissionProgramFacts,
) -> Result<physical_program::PhysicalEmissionFacts, &'static str> {
    super::assembly_returns::validate(frame)?;
    let program = &frame.instructions;
    let layout = frame.frame.plan();
    if worker_budget::current_workers() > 1 && program.functions.len() > 1 {
        let (left, right) = worker_budget::join(
            || {
                worker_budget::join(
                    || {
                        worker_budget::join(
                            || crate::stack_demand::plan_physical_stack_program(frame),
                            || {
                                worker_budget::join(
                                    || {
                                        installation_admission::selected::verify_privileged_termination(
                                            installations.installed_entry_execution(),
                                            program,
                                        )
                                        .map_err(|error| error.to_string())
                                    },
                                    || {
                                        installation_admission::selected::cpu_origins::capture(
                                            program,
                                        )
                                    },
                                )
                            },
                        )
                    },
                    || installation_admission::selected::fault_origins::capture(program),
                )
            },
            || {
                worker_budget::join(
                    || {
                        let internal_calls =
                            crate::internal_call_plans::capture(program, layout, semantic);
                        let boundary_settlements = crate::boundary_settlements::capture(program);
                        let port_writes = port_writes(program);
                        let temporary_stack = temporary_stack_bounds(program);
                        (
                            internal_calls,
                            boundary_settlements,
                            port_writes,
                            temporary_stack,
                        )
                    },
                    || {
                        let calls = std::sync::Arc::new(crate::call_origins::capture(program));
                        let image_origins = crate::image_origins::capture(program.functions.iter());
                        let foreign_calls = crate::foreign_call_plans::capture(program, layout)
                            .map(std::sync::Arc::new);
                        (calls, image_origins, foreign_calls)
                    },
                )
            },
        );
        let ((stack, (termination, cpu)), faults) = left;
        let (
            (internal_calls, boundary_settlements, port_writes, temporary_stack),
            (calls, image_origins, foreign_calls),
        ) = right;
        let stack = stack?;
        return Ok(physical_program::PhysicalEmissionFacts {
            termination,
            faults,
            entry_cpu: std::sync::Arc::clone(&frame.entry_cpu),
            cpu,
            internal_calls,
            boundary_settlements,
            contracts: std::sync::Arc::clone(&program.contracts),
            port_writes,
            temporary_stack,
            stack,
            calls,
            image_origins,
            foreign_calls,
        });
    }
    let stack = crate::stack_demand::plan_physical_stack_program(frame)?;
    Ok(physical_program::PhysicalEmissionFacts {
        termination: installation_admission::selected::verify_privileged_termination(
            installations.installed_entry_execution(),
            program,
        )
        .map_err(|error| error.to_string()),
        faults: installation_admission::selected::fault_origins::capture(program),
        entry_cpu: std::sync::Arc::clone(&frame.entry_cpu),
        cpu: installation_admission::selected::cpu_origins::capture(program),
        internal_calls: crate::internal_call_plans::capture(program, layout, semantic),
        boundary_settlements: crate::boundary_settlements::capture(program),
        contracts: std::sync::Arc::clone(&program.contracts),
        port_writes: port_writes(program),
        temporary_stack: temporary_stack_bounds(program),
        stack,
        calls: std::sync::Arc::new(crate::call_origins::capture(program)),
        image_origins: crate::image_origins::capture(program.functions.iter()),
        foreign_calls: crate::foreign_call_plans::capture(program, layout).map(std::sync::Arc::new),
    })
}

pub(crate) fn verify_emission_facts(
    program: &post_allocation_machine::PostAllocationMachineProgram,
    layout: &machine_code::TargetFrameLayoutPlan,
    semantic: &target_vocabulary::publication::EmissionProgramFacts,
    physical: &physical_program::PhysicalEmissionFacts,
    artifact_calls: &machine_code::call_origins::PhysicalCallOrigins,
    artifact_foreign: &machine_code::foreign_call_plans::PhysicalForeignCallPlans,
) -> Result<(), &'static str> {
    let calls = crate::call_origins::capture(program);
    if &calls != physical.calls.as_ref() || &calls != artifact_calls {
        return Err("object call origins differ from retained physical instructions");
    }
    let foreign = crate::foreign_call_plans::capture(program, layout);
    if foreign.as_ref() != physical.foreign_calls.as_ref().map(std::sync::Arc::as_ref)
        || foreign.as_ref().ok() != Some(artifact_foreign)
    {
        return Err("object foreign call plans differ from retained physical instructions");
    }
    if crate::image_origins::capture(program.functions.iter()) != physical.image_origins {
        return Err("image address origins differ from retained physical instructions");
    }
    if temporary_stack_bounds(program) != physical.temporary_stack {
        return Err("temporary stack demands differ from retained physical instructions");
    }
    if port_writes(program) != physical.port_writes {
        return Err("port event origins differ from retained physical instructions");
    }
    if crate::boundary_settlements::capture(program) != physical.boundary_settlements {
        return Err("boundary settlements differ from retained physical instructions");
    }
    if crate::internal_call_plans::capture(program, layout, semantic) != physical.internal_calls {
        return Err("internal call plans differ from retained physical instructions");
    }
    Ok(())
}

pub fn temporary_stack_bounds(
    program: &post_allocation_machine::PostAllocationMachineProgram,
) -> Vec<machine_code::function_metadata::FunctionTemporaryStack> {
    program
        .machine
        .functions
        .iter()
        .map(|function| {
            let byte_count = function
                .instructions()
                .filter_map(|instruction| match instruction.alternative.encoded.stack {
                    selected_instructions::MachineEncodedStackEffect::TemporaryBytesV1 {
                        byte_count,
                        ..
                    } => Some(u32::from(byte_count)),
                    selected_instructions::MachineEncodedStackEffect::UnchangedV1 | selected_instructions::MachineEncodedStackEffect::PopBytesV1 { .. } | selected_instructions::MachineEncodedStackEffect::CallReturnAddressLifecycleV1 { .. } => None,
                })
                .max()
                .unwrap_or(0);
            machine_code::function_metadata::FunctionTemporaryStack {
                machine: function.machine,
                byte_count,
            }
        })
        .collect()
}

pub fn port_writes(
    program: &post_allocation_machine::PostAllocationMachineProgram,
) -> Result<Vec<machine_code::function_metadata::PhysicalPortWrite>, &'static str> {
    let mut rows = Vec::new();
    for function in program.functions.iter() {
        extend_port_writes_for_function(function.machine, function.instructions(), &mut rows)?;
    }
    Ok(rows)
}

#[cfg(feature = "test-support")]
pub fn port_writes_for_function<'a>(
    machine: semantic_vocabulary::MachineId,
    instructions: impl IntoIterator<Item = &'a selected_instructions::SelectedInstruction>,
) -> Result<Vec<machine_code::function_metadata::PhysicalPortWrite>, &'static str> {
    let mut rows = Vec::new();
    extend_port_writes_for_function(machine, instructions, &mut rows)?;
    Ok(rows)
}

fn extend_port_writes_for_function<'a>(
    machine: semantic_vocabulary::MachineId,
    instructions: impl IntoIterator<Item = &'a selected_instructions::SelectedInstruction>,
    rows: &mut Vec<machine_code::function_metadata::PhysicalPortWrite>,
) -> Result<(), &'static str> {
    for instruction in instructions {
        let selected_instructions::SelectedInstructionKind::PortWrite {
            service,
            port,
            value,
        } = instruction.kind
        else {
            continue;
        };
        let [operation] = instruction.provenance.operations.as_slice() else {
            return Err("port event has no exact source occurrence");
        };
        rows.push(machine_code::function_metadata::PhysicalPortWrite {
            machine,
            instruction: instruction.id,
            operation: *operation,
            service,
            port,
            value,
        });
    }
    Ok(())
}
