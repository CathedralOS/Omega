use crate::{FunctionFragmentObjectArtifactError as Error, PrivateFunctionObject};
use installation_conditions::InstalledInterruptStackRequirement;
mod faults {
    use crate::{FunctionFragmentObjectArtifactError as Error, ObjectArtifact};
    use installation_conditions::InstalledBodyFaultPremises;
    use selected_instructions::MachineEncodedTrapBehavior as Trap;

    pub(super) fn derive(
        body: &ObjectArtifact,
    ) -> Result<Option<InstalledBodyFaultPremises>, Error> {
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
        if origins.psi != body.psi()
            || origins.entry != body.entry()
            || origins.target != body.target()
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
                    .filter(|row| {
                        row.machine == machine && row.instruction == instruction.instruction
                    })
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
                if let machine_code::fault_origins::FaultOperation::Call(target) =
                    instruction.operation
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
}

impl From<installation_admission::arrival::ArrivalCompositionError> for Error {
    fn from(error: installation_admission::arrival::ArrivalCompositionError) -> Self {
        match error {
            installation_admission::arrival::ArrivalCompositionError::Mismatch(reason) => {
                Self::Mismatch(reason)
            }
            installation_admission::arrival::ArrivalCompositionError::Overflow => Self::Overflow,
        }
    }
}

pub fn installed_interrupt_stack_requirement(
    private: &PrivateFunctionObject,
    installation_machine: semantic_vocabulary::MachineId,
    operation: semantic_vocabulary::OperationId,
) -> Result<InstalledInterruptStackRequirement, Error> {
    let placement_index =
        private
            .identity
            .callback_thunk_placement_index()
            .ok_or(Error::Mismatch(
                "installed stack demand has no private placement",
            ))?;
    if function_identity::MachineFunctionIdentity::callback_thunk(
        private.body.psi(),
        placement_index,
    ) != Some(private.identity)
        || private.body.composition_source.is_some()
        || private.body.physical_entry.is_some()
    {
        return Err(Error::Mismatch(
            "installed stack demand changed its original private body",
        ));
    }
    let bridge = private
        .entry_bridge
        .as_ref()
        .filter(|bridge| bridge.installed_interrupt().is_some())
        .ok_or(Error::Mismatch(
            "installed stack demand has no admitted arrival bridge",
        ))?;
    let body = super::stack_demand::derive_body_stack_demand(&private.body, private.body.entry())
        .map_err(Error::PrivateFunctions)?;
    let requirement = InstalledInterruptStackRequirement {
        installation_machine,
        arrival: None,
        fault_exclusion: faults::derive(&private.body)?,
        psi: private.body.psi(),
        target: private.body.target(),
        operation,
        placement_index,
        entry: private.body.entry(),
        entry_plan: bridge
            .installed_interrupt()
            .ok_or(Error::Mismatch("installed entry plan is missing"))?,
        body_bytes: body.ceiling_bytes().ok_or(Error::Mismatch(
            "installed stack requires a finite demand without hosted foreign calls",
        ))?,
        bridge_bytes: bridge.frame_bytes(),
        call_stack_bias: bridge.call_stack_bias(),
        alignment: body
            .stack_alignment()
            .max(u32::from(bridge.request().internal.stack_alignment)),
    };
    requirement.required_bytes().ok_or(Error::Overflow)?;
    Ok(requirement)
}

pub(crate) fn validate_installed_stack_requirements(
    root: &crate::ObjectArtifact,
    private_objects: &[PrivateFunctionObject],
) -> Result<(), Error> {
    let key = |identity: function_identity::MachineFunctionIdentity| {
        (
            identity.caller().vocabulary_marker.get(),
            *identity.caller().program_fingerprint.as_bytes(),
            identity.callback_thunk_placement_index(),
        )
    };
    let mut objects: Vec<_> = private_objects.iter().collect();
    objects.sort_unstable_by_key(|row| key(row.identity));
    if objects
        .windows(2)
        .any(|pair| key(pair[0].identity) == key(pair[1].identity))
    {
        return Err(Error::Mismatch("final private identity is duplicated"));
    }
    for body in std::iter::once(root).chain(private_objects.iter().map(|row| row.body.as_ref())) {
        let authority = body.emission_input.installation_authority();
        let mut actual_requirements = Vec::new();
        for expected in authority.installed_stack_requirements() {
            let identity = function_identity::MachineFunctionIdentity::callback_thunk(
                expected.psi,
                expected.placement_index,
            )
            .ok_or(Error::Mismatch(
                "installed stack requirement has invalid private identity",
            ))?;
            let private = objects
                .binary_search_by_key(&key(identity), |row| key(row.identity))
                .ok()
                .and_then(|position| objects.get(position))
                .copied()
                .ok_or(Error::Mismatch(
                    "installed stack guard has no final private body",
                ))?;
            actual_requirements.push(installed_interrupt_stack_requirement(
                private,
                expected.installation_machine,
                expected.operation,
            )?);
        }
        for scope in authority.installed_interrupts().scopes() {
            let first = actual_requirements.partition_point(|row| {
                (row.installation_machine, row.operation) < (scope.machine(), scope.operation())
            });
            let last = actual_requirements.partition_point(|row| {
                (row.installation_machine, row.operation) <= (scope.machine(), scope.operation())
            });
            if first == last {
                continue;
            }
            let entries: Vec<_> = authority
                .installed_interrupts()
                .entries()
                .iter()
                .filter(|entry| {
                    entry.machine == scope.machine() && entry.operation == scope.operation()
                })
                .collect();
            let proposed_root = authority.installed_stack_requirements()[first]
                .arrival
                .as_ref()
                .map(|arrival| arrival.physical_entry);
            if proposed_root
                .is_some_and(|entry| !std::ptr::eq(body, root) || entry.adapter != root.entry())
            {
                return Err(Error::Mismatch(
                    "private installation cannot borrow the application's physical entry stack",
                ));
            }
            installation_admission::arrival::compose(
                scope,
                &entries,
                &mut actual_requirements[first..last],
                proposed_root,
            )?;
        }
        if actual_requirements != authority.installed_stack_requirements() {
            return Err(Error::Mismatch(
                "installed stack guard differs from final body and complete arrival demand",
            ));
        }
    }
    Ok(())
}

pub(crate) fn root_reserve(
    artifact: &crate::ObjectArtifact,
    root: installation_conditions::InstalledPhysicalStackRoot,
) -> Result<u64, Error> {
    if artifact.entry() != root.adapter {
        return Err(Error::Mismatch(
            "installed root stack has a different physical adapter",
        ));
    }
    let source = artifact.composition_source.as_deref().unwrap_or(artifact);
    let mut reserve = 0;
    for body in std::iter::once(source).chain(
        artifact
            .private_functions
            .iter()
            .map(|entry| entry.body.as_ref()),
    ) {
        for requirement in body
            .emission_input
            .installation_authority()
            .installed_stack_requirements()
        {
            let Some(arrival) = &requirement.arrival else {
                continue;
            };
            let expected = arrival.physical_entry;
            if expected != root
                || !std::ptr::eq(body, source)
                || requirement.psi != artifact.psi()
                || requirement.target != artifact.target()
            {
                return Err(Error::Mismatch(
                    "arrival root demand differs from the actual physical entry binding",
                ));
            }
            reserve = reserve.max(arrival.root_reserve_bytes);
        }
    }
    Ok(reserve)
}

pub(crate) fn requires_root_provision(artifact: &crate::ObjectArtifact) -> bool {
    let source = artifact.composition_source.as_deref().unwrap_or(artifact);
    std::iter::once(source)
        .chain(
            artifact
                .private_functions
                .iter()
                .map(|entry| entry.body.as_ref()),
        )
        .any(|body| {
            body.emission_input
                .installation_authority()
                .installed_stack_requirements()
                .iter()
                .any(|row| row.arrival.is_some())
        })
}

pub fn require_installed_root_provision(artifact: &crate::ObjectArtifact) -> Result<(), Error> {
    if requires_root_provision(artifact) && artifact.physical_entry_binding().is_none() {
        return Err(Error::Mismatch(
            "interrupt installation has no matching physical-entry stack provision",
        ));
    }
    Ok(())
}
