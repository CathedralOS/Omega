// Validates generic callback substitutions and static-reach summaries against
// lowered calls, and resolves per-call reach contributions for ceiling checks.

use semantic_vocabulary::{InvocationSite, MachineId, ServiceId};
use terminal_check_tables::contracts::{Ceiling, StaticImplementation};
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{Checked, Construct, RefusalReason};

fn fault(machine: MachineId, detail: &str) -> terminal_check_tables::Refusal {
    crate::refusal(
        RefusalReason::ForeignIdentity,
        machine,
        Construct::Machine,
        detail,
    )
}

pub(crate) fn validate(elaboration: &Elaboration) -> Checked<()> {
    if elaboration.generic_binders.is_empty()
        && elaboration.static_reach_parameters.is_empty()
        && elaboration.static_reach_applications.is_empty()
        && elaboration.static_reach_summaries.is_empty()
        && elaboration.generic_callable_declarations.is_empty()
    {
        return Ok(());
    }
    let first = MachineId::new(1).expect("nonzero diagnostic coordinate");
    if elaboration
        .generic_callable_declarations
        .windows(2)
        .any(|pair| pair[0].machine >= pair[1].machine)
    {
        return Err(fault(
            first,
            "generic callable declarations are not strictly ordered",
        ));
    }
    let mut requirements = elaboration.requirements.clone();
    if requirements.len() > 1 && !requirements.is_sorted() {
        requirements.sort_unstable();
    }
    if !elaboration.generic_binders.is_empty() {
        let mut undeclared = elaboration
            .undeclared
            .iter()
            .map(|(id, _)| *id)
            .collect::<Vec<_>>();
        if undeclared.len() > 1 && !undeclared.is_sorted() {
            undeclared.sort_unstable();
        }
        for machine in &elaboration.module.machines {
            if machine.declaration.is_none()
                && requirements.binary_search(&machine.id).is_err()
                && undeclared.binary_search(&machine.id).is_err()
                && elaboration
                    .generic_callable_declarations
                    .binary_search_by_key(&machine.id, |row| row.machine)
                    .is_err()
            {
                return Err(fault(
                    machine.id,
                    "generic body lost its complete source contract",
                ));
            }
        }
    }
    if elaboration.static_reach_parameters.is_empty()
        && elaboration.static_reach_applications.is_empty()
        && elaboration.static_reach_summaries.is_empty()
        && elaboration.generic_callable_declarations.is_empty()
    {
        return Ok(());
    }
    let declarations = crate::static_contracts::requirement_declarations(elaboration)?;
    let requirement = |id| {
        declarations
            .get(id)
            .and_then(|row| *row)
            .and_then(|row| row.instance.as_ref())
    };
    for parameter in &elaboration.static_reach_parameters {
        if requirement(parameter.requirement).is_none() {
            return Err(fault(
                parameter.owner,
                "static reach parameter has no complete originating header",
            ));
        }
    }
    let mut pending = Vec::new();
    for application in &elaboration.static_reach_applications {
        pending.clear();
        pending.extend(&application.arguments);
        while let Some(argument) = pending.pop() {
            let source = declarations
                .get(argument.requirement)
                .and_then(|row| *row)
                .ok_or_else(|| {
                    fault(
                        application.caller,
                        "static callback has no originating declaration",
                    )
                })?;
            let instance = source.instance.as_ref().ok_or_else(|| {
                fault(
                    application.caller,
                    "static callback lost its applied header",
                )
            })?;
            let question = elaboration
                .static_conformances
                .get(argument.conformance as usize)
                .ok_or_else(|| {
                    fault(
                        application.caller,
                        "static callback lost its refinement question",
                    )
                })?;
            let mut required = question.required.clone();
            // Proof IDs are allocated per site, so we align them before comparing
            // the rest of the required header structurally.
            required.proof.id = instance.header.proof.id;
            if required != instance.header
                || question.envelope != source.envelope
                || question.declaration != source.declaration
                || question.requirement
                    != instance.nominal_requirement.unwrap_or(source.declaration)
                || match question.implementation {
                    StaticImplementation::Machine(selected) => selected != argument.selected,
                    StaticImplementation::Parameter(parameter) => {
                        parameter.owner != application.caller
                            || parameter.requirement != argument.selected
                            || instance.nominal_requirement.is_some_and(|nominal| {
                                requirement(parameter.requirement)
                                    .and_then(|actual| actual.nominal_requirement)
                                    != Some(nominal)
                            })
                            || !argument.arguments.is_empty()
                            || elaboration
                                .static_reach_parameters
                                .binary_search(&parameter)
                                .is_err()
                    }
                    StaticImplementation::Requirement(_) | StaticImplementation::Native { .. } => {
                        true
                    }
                }
            {
                return Err(fault(
                    application.caller,
                    "static callback substitution differs from its complete refinement question",
                ));
            }
            pending.extend(&argument.arguments);
        }
    }
    if requirements
        .iter()
        .any(|id| elaboration.requirement_ceilings.get(*id).is_none())
    {
        return Err(fault(
            first,
            "static reach lost its abstract requirement bounds",
        ));
    }
    let derived = terminal_semantics::static_reach::derive(
        &elaboration.module,
        &elaboration.static_reach_parameters,
        &elaboration.static_reach_applications,
        |id| {
            requirements.binary_search(&id).ok().and_then(|_| {
                elaboration
                    .requirement_ceilings
                    .get(id)
                    .map(|row| match &row.reaches {
                        Ceiling::Inferred => None,
                        Ceiling::Authored(reach) => Some(reach.as_slice()),
                    })
            })
        },
        |header| {
            header
                .selected_application
                .as_ref()
                .map(|selection| selection.realization)
        },
    )
    .map_err(|error| {
        let machine = error.call.as_ref().map_or(first, |call| call.caller);
        fault(machine, &error.to_string())
    })?;
    if derived != elaboration.static_reach_summaries {
        return Err(fault(
            first,
            "generic reach summary differs from its lowered calls",
        ));
    }
    let machines = &elaboration.module.machines;
    let services = crate::ceilings::ServiceIndex::new(&elaboration.module);
    for declaration in &elaboration.generic_callable_declarations {
        let id = declaration.machine;
        // Machine IDs are usually dense and 1-based; probe the direct slot first
        // and fall back to binary search when holes exist.
        let machine = usize::try_from(id.get() - 1)
            .ok()
            .and_then(|slot| machines.get(slot))
            .filter(|row| row.id == id)
            .or_else(|| {
                machines
                    .binary_search_by_key(&id, |row| row.id)
                    .ok()
                    .map(|position| &machines[position])
            })
            .ok_or_else(|| fault(id, "generic declaration has no exact body"))?;
        if machine.blocks.is_empty()
            || machine.declaration.is_some()
            || elaboration.generic_binders.is_empty()
            || requirements.binary_search(&id).is_ok()
            || declaration.declaration.specialization.is_some()
            || elaboration
                .module
                .execution
                .callables
                .machine_envelope(id)
                .is_some()
        {
            return Err(fault(
                id,
                "generic checking contract overlaps executable or abstract declaration authority",
            ));
        }
        if declaration.declaration.published_may_suspend != machine.published_may_suspend
            || declaration.declaration.published_may_block != machine.published_may_block
        {
            return Err(fault(
                id,
                "generic declaration changes its operational bounds",
            ));
        }
        let summary = derived
            .binary_search_by_key(&id, |row| row.machine)
            .ok()
            .map(|position| &derived[position])
            .ok_or_else(|| fault(id, "generic declaration has no derived reach"))?;
        if summary.term != declaration.reach
            || !declaration
                .projections
                .iter()
                .map(|row| row.requirement)
                .eq(summary.term.parameters.iter().copied())
        {
            return Err(fault(
                id,
                "generic declaration drops or changes a callback dependency",
            ));
        }
        let binder_position = |requirement: MachineId| -> Checked<u32> {
            let mut origins = elaboration
                .static_reach_parameters
                .iter()
                .filter(|row| row.owner == id && row.requirement == requirement);
            let origin = origins.next().ok_or_else(|| {
                fault(
                    id,
                    "generic operational dependency escapes its originating static binder",
                )
            })?;
            if origins.next().is_some() {
                return Err(fault(
                    id,
                    "generic operational dependency has multiple originating static binders",
                ));
            }
            Ok(origin.parameter)
        };
        let expected_suspension = summary.suspension.substitute(|requirement| {
            Ok(terminal_psi::ContractDependency::parameter(
                binder_position(requirement)?,
                true,
            ))
        })?;
        let expected_blocking = summary.blocking.substitute(|requirement| {
            Ok(terminal_psi::ContractDependency::parameter(
                binder_position(requirement)?,
                true,
            ))
        })?;
        let expected_crashes = [
            summary.crashes[0].substitute(|requirement| {
                Ok(terminal_psi::ContractDependency::parameter(
                    binder_position(requirement)?,
                    true,
                ))
            })?,
            summary.crashes[1].substitute(|requirement| {
                Ok(terminal_psi::ContractDependency::parameter(
                    binder_position(requirement)?,
                    true,
                ))
            })?,
        ];
        let expected_termination = summary.termination.substitute(|requirement| {
            Ok(terminal_psi::ContractDependency::parameter(
                binder_position(requirement)?,
                true,
            ))
        })?;
        if declaration.suspension != expected_suspension
            || declaration.blocking != expected_blocking
            || declaration.crashes != expected_crashes
            || declaration.termination != expected_termination
        {
            return Err(fault(
                id,
                "generic declaration drops or changes an operational callback dependency",
            ));
        }
        if machine.contract.termination == semantic_vocabulary::Termination::Terminates
            && declaration.termination.concrete
        {
            return Err(fault(
                id,
                "generic termination promise depends on a non-terminating callee",
            ));
        }
        for projection in &declaration.projections {
            let parameter = terminal_psi::static_reach::StaticReachParameter {
                owner: id,
                parameter: projection.parameter,
                requirement: projection.requirement,
            };
            let origin = requirement(projection.requirement).ok_or_else(|| {
                fault(
                    id,
                    "generic dependency lost its full originating requirement",
                )
            })?;
            if elaboration
                .static_reach_parameters
                .binary_search(&parameter)
                .is_err()
                || projection.member != origin.member
            {
                return Err(fault(
                    id,
                    "generic dependency changes its parameter or member identity",
                ));
            }
        }
        let projections = declaration
            .projections
            .iter()
            .map(|projection| {
                elaboration
                    .module
                    .identities
                    .text(projection.member)
                    .filter(|identity| !identity.is_empty())
                    .map(|identity| (projection.parameter, identity))
                    .ok_or_else(|| fault(id, "generic dependency has no portable member identity"))
            })
            .collect::<Checked<Vec<_>>>()?;
        let checking = &declaration.envelope;
        crate::static_contracts::check_envelope(&services, id, checking, None)?;
        if !checking
            .invocations
            .iter()
            .filter_map(|entry| entry.service().copied())
            .eq(machine.published_synchronous_entries.iter().copied())
        {
            return Err(fault(
                id,
                "generic checking header changes its published invocation row",
            ));
        }
        if checking.suspends != machine.published_may_suspend
            || checking.blocks != machine.published_may_block
        {
            return Err(fault(
                id,
                "generic checking header changes its operational bounds",
            ));
        }
        let static_callbacks: Vec<_> = machine
            .module_invocations()
            .filter_map(|invocation| {
                let param = elaboration
                    .static_reach_parameters
                    .iter()
                    .find(|row| row.owner == id && row.requirement == invocation.inputs.callee)?;
                Some((invocation.site, param.parameter, invocation.inputs.callee))
            })
            .collect();
        let request = terminal_semantics::borrowed_storage::DirectWriteFrameRequest {
            owner: id,
            static_callbacks: &static_callbacks,
            forwarded_calls: &[],
        };
        let derived_writes = terminal_semantics::borrowed_storage::direct_write_frame_dependencies(
            &elaboration.module,
            &[request],
        )
        .map_err(|error| fault(error.machine.unwrap_or(id), error.detail))?;
        let expected_write_frame = derived_writes
            .into_iter()
            .next()
            .map(|row| row.term)
            .ok_or_else(|| {
                fault(
                    id,
                    "generic declaration lost its derived write-frame dependency",
                )
            })?;
        if declaration.write_frame != expected_write_frame {
            return Err(fault(
                id,
                "generic declaration drops or changes a write-frame callback dependency",
            ));
        }
        let portable_write_frame =
            terminal_semantics::borrowed_storage::portable_write_frame_dependency(
                &elaboration.module,
                &machine.contract,
                &declaration.write_frame,
            )
            .map_err(|reason| fault(id, reason))?;
        let commitment = terminal_semantics::static_reach::template_commitment(
            declaration.base_contract,
            &summary.term.concrete,
            projections,
            &checking.invocations,
            &declaration.suspension,
            &declaration.blocking,
            &declaration.crashes,
            &declaration.termination,
            &portable_write_frame,
            |service| {
                elaboration
                    .module
                    .interfaces
                    .services
                    .binary_search_by_key(&service, |row| row.id)
                    .ok()
                    .and_then(|position| {
                        elaboration
                            .module
                            .identities
                            .text(elaboration.module.interfaces.services[position].identity)
                    })
            },
        )
        .map_err(|reason| fault(id, reason))?;
        if commitment != declaration.declaration.contract {
            return Err(fault(
                id,
                "generic callable contract does not commit its complete reach dependency",
            ));
        }
    }
    Ok(())
}

pub(crate) struct ReachContribution {
    pub services: Vec<ServiceId>, // Sorted, deduplicated concrete service IDs reached by this call.
    pub open: bool, // True when an unsubstituted callback parameter has an inferred (unbounded) ceiling.
}

/// Apply the selected published contracts before comparing a call with its
/// caller's ceiling. Unsubstituted callbacks still use their declared bounds.
pub(crate) fn call_reach(
    elaboration: &Elaboration,
    caller: MachineId,
    site: InvocationSite,
    inputs: crate::call_contracts::Inputs<'_>,
) -> Checked<Option<ReachContribution>> {
    let terminal_check_tables::edges::Callee::Declared(
        semantic_vocabulary::TargetMachineCallable::Machine(callee),
    ) = inputs.callee
    else {
        return Ok(None);
    };
    if inputs.required_contract.is_some() {
        return Ok(None);
    }
    let unsubstituted = terminal_psi::static_reach::StaticReachApplication {
        caller,
        site,
        callee,
        arguments: Vec::new(),
    };
    let application = match elaboration
        .static_reach_applications
        .binary_search_by_key(&(caller, site), |row| (row.caller, row.site))
    {
        Ok(position) => &elaboration.static_reach_applications[position],
        Err(_)
            if elaboration
                .static_reach_summaries
                .binary_search_by_key(&callee, |row| row.machine)
                .is_ok() =>
        {
            &unsubstituted
        }
        Err(_) => return Ok(None),
    };
    if application.callee != callee {
        return Err(fault(
            caller,
            "static substitution changed its exact called machine",
        ));
    }
    let term = terminal_semantics::static_reach::applied_reach(
        &elaboration.static_reach_summaries,
        application,
    )
    .map_err(|reason| fault(caller, reason))?;
    let mut services = term.concrete;
    let mut open = false;
    for requirement in term.parameters {
        let bounds = elaboration
            .requirement_ceilings
            .get(requirement)
            .ok_or_else(|| fault(caller, "callback reach lost its originating bound"))?;
        match &bounds.reaches {
            Ceiling::Inferred => open = true,
            Ceiling::Authored(reach) => services.extend_from_slice(reach),
        }
    }
    services.sort_unstable();
    services.dedup();
    Ok(Some(ReachContribution { services, open }))
}
