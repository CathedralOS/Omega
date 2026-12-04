use super::*;

pub(crate) type TemplateCommitments =
    arena::HandleKeyMap<SymbolHandle, Result<Option<[u8; 32]>, &'static str>>;

/// Why a prepared application did not close.
///
/// A selected callback whose published contract exceeds its binder's bound
/// is wrong in every program: a binding must refine the complete
/// requirement, effects included (conformances.md, "Binding a machine to a
/// requirement"), and a bounded projection fits only if its bound fits
/// (effects.md, "Static callback reach dependencies"). That is a rejection.
/// Every other reason names a form this stage does not close yet.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum CloseError {
    Unclosed(&'static str),
    ExceedsBound(&'static str),
}

impl From<&'static str> for CloseError {
    fn from(reason: &'static str) -> Self {
        Self::Unclosed(reason)
    }
}

impl CloseError {
    pub(crate) fn into_refusal(self, owner: MachineId) -> terminal_check_tables::Refusal {
        match self {
            Self::Unclosed(reason) => crate::refuse(
                owner,
                terminal_check_tables::Construct::Machine,
                crate::Unserved::Declaration(reason),
            ),
            Self::ExceedsBound(reason) => crate::reject(
                owner,
                crate::SourceOrigin::Unpositioned(crate::Unpositioned::MachineEntry),
                format!(
                    "{reason}: the selected machine does not satisfy trait requirement \
                     its static binder names, so the application is not admitted"
                ),
            ),
        }
    }
}

pub(crate) fn close_specializations(
    bases: &TemplateCommitments,
    applications: Vec<(MachineId, PreparedApplication)>,
    closure: &mut Elaboration,
) -> Result<(), (MachineId, CloseError)> {
    let (polymorphic, direct): (Vec<_>, Vec<_>) =
        applications.into_iter().partition(|(_, application)| {
            application.telescope.iter().any(|parameter| {
                matches!(
                    parameter,
                    PreparedParameter::Machine {
                        template: Some(_),
                        ..
                    }
                )
            })
        });
    if !direct.is_empty() {
        close_specialization_wave(bases, direct, closure)?;
    }
    if !polymorphic.is_empty() {
        close_specialization_wave(bases, polymorphic, closure)?;
    }
    Ok(())
}

pub(super) fn close_specialization_wave(
    bases: &TemplateCommitments,
    applications: Vec<(MachineId, PreparedApplication)>,
    closure: &mut Elaboration,
) -> Result<(), (MachineId, CloseError)> {
    let mut chosen = applications
        .iter()
        .flat_map(|(_, application)| {
            application
                .telescope
                .iter()
                .filter_map(|parameter| match parameter {
                    PreparedParameter::Machine {
                        selected,
                        template: None,
                        ..
                    } => Some(*selected),
                    _ => None,
                })
        })
        .collect::<Vec<_>>();
    chosen.sort_unstable();
    chosen.dedup();
    let mut selections = if chosen.is_empty() {
        Vec::new()
    } else {
        closure
            .module
            .machines
            .iter()
            .filter_map(|machine| {
                let declaration = machine.declaration.as_ref()?;
                chosen
                    .binary_search(&declaration.semantic_declaration)
                    .ok()?;
                Some((
                    declaration.semantic_declaration,
                    ReachSelection {
                        callee: Some(machine.id),
                        contract: declaration.contract,
                        reach: machine.published_service_ceiling.clone(),
                        writes: machine.contract.published_writes.clone(),
                        may_suspend: declaration.published_may_suspend,
                        may_block: declaration.published_may_block,
                        crashes: terminal_semantics::static_reach::crash_flags(
                            &machine.crash_routes,
                        ),
                        terminates: machine.contract.termination
                            == semantic_vocabulary::Termination::Terminates,
                        schema: None,
                    },
                ))
            })
            .collect::<Vec<_>>()
    };
    let mut schema_chosen = applications
        .iter()
        .flat_map(|(_, application)| {
            application
                .telescope
                .iter()
                .filter_map(|parameter| match parameter {
                    PreparedParameter::Machine {
                        selected,
                        template: Some(template),
                        ..
                    } => Some((*selected, *template)),
                    _ => None,
                })
        })
        .collect::<Vec<_>>();
    schema_chosen.sort_unstable_by_key(|(selected, _)| *selected);
    schema_chosen.dedup_by_key(|(selected, _)| *selected);
    for (selected, template) in schema_chosen {
        let mut instances = closure.module.machines.iter().filter(|machine| {
            machine
                .closed_reach_application
                .as_ref()
                .is_some_and(|app| app.template_identity == selected)
        });
        let selection = if let Some(first) = instances.next() {
            let first_app = first
                .closed_reach_application
                .as_ref()
                .expect("filtered for closed_reach_application");
            let template_commitment = first_app.template_commitment;
            let mut reach = first.published_service_ceiling.clone();
            let first_decl = first.declaration.as_ref();
            let mut may_suspend = first_decl.is_some_and(|decl| decl.published_may_suspend);
            let mut may_block = first_decl.is_some_and(|decl| decl.published_may_block);
            let mut crashes = terminal_semantics::static_reach::crash_flags(&first.crash_routes);
            let mut terminates =
                first.contract.termination == semantic_vocabulary::Termination::Terminates;
            let mut all_writes_empty = first
                .contract
                .published_writes
                .as_ref()
                .is_some_and(Vec::is_empty);
            for instance in instances {
                let app = instance
                    .closed_reach_application
                    .as_ref()
                    .expect("filtered for closed_reach_application");
                if app.template_commitment != template_commitment {
                    return Err((
                        instance.id,
                        "polymorphic callback instances disagree on their template commitment"
                            .into(),
                    ));
                }
                reach.extend_from_slice(&instance.published_service_ceiling);
                if let Some(decl) = instance.declaration.as_ref() {
                    may_suspend |= decl.published_may_suspend;
                    may_block |= decl.published_may_block;
                }
                let instance_crashes =
                    terminal_semantics::static_reach::crash_flags(&instance.crash_routes);
                crashes[0] |= instance_crashes[0];
                crashes[1] |= instance_crashes[1];
                terminates &=
                    instance.contract.termination == semantic_vocabulary::Termination::Terminates;
                all_writes_empty &= instance
                    .contract
                    .published_writes
                    .as_ref()
                    .is_some_and(Vec::is_empty);
            }
            reach.sort_unstable();
            reach.dedup();
            ReachSelection {
                callee: None,
                contract: template_commitment,
                reach,
                writes: all_writes_empty.then(Vec::new),
                may_suspend,
                may_block,
                crashes,
                terminates,
                schema: Some(terminal_psi::ClosedReachSchema {
                    template_identity: selected,
                    template_commitment,
                }),
            }
        } else if let Some(Ok(Some(base))) = bases.get(&template).copied() {
            ReachSelection {
                callee: None,
                contract: base,
                reach: Vec::new(),
                writes: Some(Vec::new()),
                may_suspend: false,
                may_block: false,
                crashes: [false, false],
                terminates: true,
                schema: Some(terminal_psi::ClosedReachSchema {
                    template_identity: selected,
                    template_commitment: base,
                }),
            }
        } else {
            continue;
        };
        selections.push((selected, selection));
    }
    selections.sort_unstable_by_key(|(identity, _)| *identity);
    struct StagedApplication {
        owner: MachineId,
        template_base_commitment: [u8; 32],
        enclosing_capture: bool,
        authored_terminates: bool,
        parameter_kinds: Vec<u8>,
        telescope: Vec<ClosedReachParameter>,
        calls: Vec<terminal_psi::ClosedReachCall>,
        forwarded_calls: Vec<terminal_psi::ClosedForwardedCall>,
        reach: terminal_psi::ContractDependency<Vec<semantic_vocabulary::ServiceId>, Vec<u32>>,
        operational: [terminal_psi::ContractDependency<bool, Vec<u32>>; 5],
        write_frame: terminal_psi::ClosedWriteFrameDependency,
    }

    let mut staged = Vec::with_capacity(applications.len());
    let mut identities = std::mem::take(&mut closure.module.identities).into_builder();
    for (owner, application) in applications {
        let result: Result<Option<StagedApplication>, CloseError> = (|| {
            let machine = closure
                .module
                .machine(owner)
                .ok_or("a prepared application has no exact emitted owner")?;
            let Some(template_base_commitment) = bases
                .get(&application.template)
                .copied()
                .ok_or("a checked specialization has no prepared template contract")??
            else {
                // The template's own failed check form reports its reason and
                // prevents the compilation from reaching publication.
                return Ok(None);
            };
            if application.telescope.iter().any(|parameter| {
                matches!(
                    parameter,
                    PreparedParameter::Machine {
                        template: Some(template),
                        ..
                    } if matches!(bases.get(template), Some(Ok(None)))
                )
            }) {
                // The polymorphic callback's own failed check form reports its
                // reason and prevents the compilation from reaching publication.
                return Ok(None);
            }
            let telescope = application
                .telescope
                .into_iter()
                .map(|parameter| parameter.close(&selections))
                .collect::<Result<Vec<_>, _>>()?;
            let mut calls = Vec::new();
            for invocation in machine.module_invocations() {
                let Some(binder) = invocation.static_reach_binding else {
                    continue;
                };
                let Some(ClosedReachParameter::Machine(binding)) = telescope.get(binder as usize)
                else {
                    return Err(
                        "a static callback invocation lost its exact application binder".into(),
                    );
                };
                let call_application = if let Some(schema) = &binding.schema {
                    let callee = closure
                        .module
                        .machine(invocation.inputs.callee)
                        .ok_or("a polymorphic callback invocation names an absent callee")?;
                    let selected = callee.closed_reach_application.as_ref().ok_or_else(|| {
                        closure
                            .undeclared
                            .iter()
                            .find(|(machine, _)| *machine == invocation.inputs.callee)
                            .map_or(
                                "a polymorphic callback callee has no retained application",
                                |(_, reason)| *reason,
                            )
                    })?;
                    if selected.template_identity != schema.template_identity
                        || selected.template_commitment != schema.template_commitment
                    {
                        return Err(
                            "a polymorphic callback invocation differs from its template schema"
                                .into(),
                        );
                    }
                    let arguments = selected
                        .telescope
                        .iter()
                        .map(|parameter| match parameter {
                            ClosedReachParameter::Type { argument } => {
                                Ok(terminal_psi::ClosedReachArgument::Type(
                                    identities.intern(argument),
                                ))
                            }
                            ClosedReachParameter::Const { argument } => {
                                let text = argument.index_identity().ok_or(
                                    "a polymorphic callback const argument has no identity",
                                )?;
                                Ok(terminal_psi::ClosedReachArgument::Const(
                                    identities.intern(&text),
                                ))
                            }
                            ClosedReachParameter::Proposition { argument } => {
                                Ok(terminal_psi::ClosedReachArgument::Proposition(
                                    identities.intern(argument),
                                ))
                            }
                            ClosedReachParameter::Machine(nested) => {
                                Ok(terminal_psi::ClosedReachArgument::Machine {
                                    identity: nested.selected_identity,
                                    contract_commitment: nested.selected_contract_commitment,
                                })
                            }
                        })
                        .collect::<Result<Vec<_>, &'static str>>()?;
                    Some(terminal_psi::ClosedReachCallApplication {
                        callee: invocation.inputs.callee,
                        specialization_commitment: selected.specialization_commitment,
                        arguments,
                    })
                } else {
                    if binding.callee != Some(invocation.inputs.callee) {
                        return Err(
                            "a static callback invocation changed its selected machine".into()
                        );
                    }
                    None
                };
                calls.push(terminal_psi::ClosedReachCall {
                    site: invocation.site,
                    binder,
                    application: call_application,
                });
            }
            calls.sort_unstable_by_key(|call| call.site);
            let mut forwarded_calls = application.forwarded_calls;
            forwarded_calls.sort_unstable_by_key(|call| call.site);
            let authored_terminates = application.authored_terminates;
            Ok(Some(StagedApplication {
                owner,
                template_base_commitment,
                enclosing_capture: application.enclosing_capture,
                authored_terminates,
                parameter_kinds: application.parameter_kinds,
                telescope,
                calls,
                forwarded_calls,
                reach: Default::default(),
                operational: [
                    false.into(),
                    false.into(),
                    false.into(),
                    false.into(),
                    (!authored_terminates).into(),
                ],
                write_frame: Some(terminal_psi::ContractDependency::default()),
            }))
        })();
        match result {
            Ok(Some(entry)) => staged.push(entry),
            Ok(None) => {}
            Err(reason) => {
                closure.module.identities = identities.build();
                return Err((owner, reason));
            }
        }
    }
    closure.module.identities = identities.build();
    staged.sort_unstable_by_key(|entry| entry.owner);
    // Keep only forwarded calls targeting a closed specialized machine in this
    // module and ensure their binder bindings match exact machine parameters.
    let staged_owners: Vec<MachineId> = staged.iter().map(|entry| entry.owner).collect();
    for entry in &mut staged {
        entry
            .forwarded_calls
            .retain(|call| staged_owners.binary_search(&call.callee).is_ok());
    }
    // Derive reach, suspension, and blocking dependencies in one unified
    // fixed point across direct callback calls and forwarded wrapper calls.
    let mut fixed_reach_base: Vec<Vec<semantic_vocabulary::ServiceId>> =
        Vec::with_capacity(staged.len());
    for entry in &staged {
        let machine = closure.module.machine(entry.owner).ok_or((
            entry.owner,
            "a prepared application has no exact emitted owner".into(),
        ))?;
        let base = if let Some(ceiling) = &machine.declared_service_reach {
            ceiling.clone()
        } else {
            let mut fixed = terminal_semantics::static_reach::fixed_specialization_reach(
                &closure.module,
                machine,
            )
            .map_err(|reason| (entry.owner, reason.into()))?;
            // Exclude services contributed by forwarded calls from the fixed base;
            // the fixed point below re-adds their exact concrete/non-forwarded parts.
            if !entry.forwarded_calls.is_empty() {
                fixed = terminal_semantics::static_reach::direct_machine_service_reach(
                    &closure.module,
                    machine,
                )
                .map_err(|reason| (entry.owner, reason.into()))?;
                for call in machine
                    .module_invocations()
                    .filter(|call| call.static_reach_binding.is_none())
                {
                    let site = match call.site {
                        semantic_vocabulary::InvocationSite::Operation(id) => {
                            terminal_psi::CallSite::Operation(id)
                        }
                        semantic_vocabulary::InvocationSite::ExternalCompletion(id)
                        | semantic_vocabulary::InvocationSite::InvokeNoNormal(id)
                        | semantic_vocabulary::InvocationSite::Cleanup { edge: id, .. } => {
                            terminal_psi::CallSite::Edge(id)
                        }
                    };
                    if call.inputs.required_contract.is_none()
                        && entry
                            .forwarded_calls
                            .binary_search_by_key(&site, |forwarded| forwarded.site)
                            .is_ok_and(|pos| {
                                entry.forwarded_calls[pos].callee == call.inputs.callee
                            })
                    {
                        continue;
                    }
                    let contract = closure
                        .module
                        .invocation_machine_contract(
                            call.inputs.callee,
                            call.inputs.required_contract,
                        )
                        .ok_or((
                            entry.owner,
                            "fixed reach call has no exact public contract".into(),
                        ))?;
                    fixed.extend_from_slice(&contract.published_service_ceiling);
                }
                fixed.sort_unstable();
                fixed.dedup();
            }
            fixed
        };
        fixed_reach_base.push(base);
    }
    let direct_write_frames = {
        let mut callback_lists: Vec<Vec<(semantic_vocabulary::InvocationSite, u32, MachineId)>> =
            Vec::with_capacity(staged.len());
        for entry in &staged {
            let machine = closure.module.machine(entry.owner).ok_or((
                entry.owner,
                "a prepared application has no exact emitted owner".into(),
            ))?;
            let callbacks = machine
                .module_invocations()
                .filter_map(|invocation| {
                    Some((
                        invocation.site,
                        invocation.static_reach_binding?,
                        invocation.inputs.callee,
                    ))
                })
                .collect();
            callback_lists.push(callbacks);
        }
        let requests: Vec<_> = staged
            .iter()
            .zip(&callback_lists)
            .map(|(entry, callbacks)| {
                terminal_semantics::borrowed_storage::DirectWriteFrameRequest {
                    owner: entry.owner,
                    static_callbacks: callbacks,
                    forwarded_calls: &entry.forwarded_calls,
                }
            })
            .collect();
        terminal_semantics::borrowed_storage::direct_write_frame_dependencies(
            &closure.module,
            &requests,
        )
        .map_err(|error| {
            (
                error.machine.unwrap_or(staged[0].owner),
                error.detail.into(),
            )
        })?
    };
    for (entry, direct) in staged.iter_mut().zip(&direct_write_frames) {
        entry.write_frame = direct.term.clone();
    }
    let propagate_closed = |staged: &mut [StagedApplication],
                            apply_conservative: bool|
     -> Result<(), (MachineId, CloseError)> {
        loop {
            let mut changed = false;
            for index in 0..staged.len() {
                let owner = staged[index].owner;
                let machine = closure.module.machine(owner).ok_or((
                    owner,
                    "a prepared application has no exact emitted owner".into(),
                ))?;
                let mut next_reach = terminal_psi::ContractDependency {
                    concrete: fixed_reach_base[index].clone(),
                    parameters: Vec::new(),
                };
                if machine.declared_service_reach.is_none() {
                    for call in &staged[index].calls {
                        next_reach.insert_parameter(call.binder);
                    }
                    for forwarded in &staged[index].forwarded_calls {
                        let Ok(callee_idx) = staged_owners.binary_search(&forwarded.callee) else {
                            continue;
                        };
                        let substituted = staged[callee_idx]
                            .reach
                            .substitute(|callee_binder| {
                                if let Ok(pos) = forwarded
                                    .bindings
                                    .binary_search_by_key(&callee_binder, |(c, _)| *c)
                                {
                                    Ok(terminal_psi::ContractDependency {
                                        concrete: Vec::new(),
                                        parameters: vec![forwarded.bindings[pos].1],
                                    })
                                } else {
                                    let Some(ClosedReachParameter::Machine(binding)) =
                                        staged[callee_idx].telescope.get(callee_binder as usize)
                                    else {
                                        return Err(
                                            "forwarded reach dependency is outside callee telescope",
                                        );
                                    };
                                    Ok(terminal_psi::ContractDependency {
                                        concrete: binding.selected_reach.clone(),
                                        parameters: Vec::new(),
                                    })
                                }
                            })
                            .map_err(|reason| (owner, reason.into()))?;
                        next_reach.join(&substituted);
                    }
                }
                let mut next_ops: [terminal_psi::ContractDependency<bool, Vec<u32>>; 5] =
                    Default::default();
                let own_crashes = terminal_semantics::static_reach::direct_machine_crashes(machine);
                let mut fixed_ops = [false, false, own_crashes[0], own_crashes[1], false];
                let binding_upper = |binding: &terminal_psi::ClosedReachMachineBinding,
                                     axis: usize| match axis {
                    0 => binding.upper_bound_may_suspend,
                    1 => binding.upper_bound_may_block,
                    2 => binding.upper_bound_crashes[0],
                    3 => binding.upper_bound_crashes[1],
                    _ => !binding.upper_bound_terminates,
                };
                let binding_selected =
                    |binding: &terminal_psi::ClosedReachMachineBinding, axis: usize| match axis {
                        0 => binding.selected_may_suspend,
                        1 => binding.selected_may_block,
                        2 => binding.selected_crashes[0],
                        3 => binding.selected_crashes[1],
                        _ => !binding.selected_terminates,
                    };
                let substitute_forwarded_ops =
                    |callee_idx: usize,
                     bindings: &[(u32, u32)],
                     next_ops: &mut [terminal_psi::ContractDependency<bool, Vec<u32>>; 5]|
                     -> Result<(), (MachineId, CloseError)> {
                        for (axis, next_axis) in next_ops.iter_mut().enumerate() {
                            let substituted = staged[callee_idx].operational[axis]
                                .substitute(|callee_binder| {
                                    if let Ok(bpos) =
                                        bindings.binary_search_by_key(&callee_binder, |(c, _)| *c)
                                    {
                                        let caller_binder = bindings[bpos].1;
                                        let Some(ClosedReachParameter::Machine(binding)) =
                                            staged[index].telescope.get(caller_binder as usize)
                                        else {
                                            return Err(
                                                "forwarded binder is outside caller telescope",
                                            );
                                        };
                                        Ok(terminal_psi::ContractDependency::parameter(
                                            caller_binder,
                                            binding_upper(binding, axis),
                                        ))
                                    } else {
                                        let Some(ClosedReachParameter::Machine(binding)) = staged
                                            [callee_idx]
                                            .telescope
                                            .get(callee_binder as usize)
                                        else {
                                            return Err(
                                                "forwarded callee binder is outside telescope",
                                            );
                                        };
                                        Ok(binding_selected(binding, axis).into())
                                    }
                                })
                                .map_err(|reason| (owner, reason.into()))?;
                            next_axis.join(&substituted);
                        }
                        Ok(())
                    };
                let invocation_may_diverge =
                    |callee: MachineId,
                     required_contract: Option<semantic_vocabulary::ContractId>,
                     header: &terminal_psi::MachineContract| {
                        if header.termination == semantic_vocabulary::Termination::Terminates {
                            return false;
                        }
                        if required_contract.is_none()
                            && closure
                                .module
                                .execution
                                .callables
                                .machine_envelope(callee)
                                .is_some_and(|envelope| {
                                    matches!(
                                        &envelope.termination,
                                        terminal_psi::TerminalCallableTermination::Terminates {
                                            premises
                                        } if premises.is_empty()
                                    )
                                })
                        {
                            return false;
                        }
                        true
                    };
                for call in machine.module_invocations() {
                    if let Some(binder) = call.static_reach_binding {
                        let Some(ClosedReachParameter::Machine(binding)) =
                            staged[index].telescope.get(binder as usize)
                        else {
                            return Err((
                                owner,
                                "worker call lost its declared callable binder".into(),
                            ));
                        };
                        for (axis, next_axis) in next_ops.iter_mut().enumerate() {
                            if binding_upper(binding, axis) {
                                next_axis.insert_parameter(binder);
                            }
                        }
                    } else {
                        let site = match call.site {
                            semantic_vocabulary::InvocationSite::Operation(id) => {
                                terminal_psi::CallSite::Operation(id)
                            }
                            semantic_vocabulary::InvocationSite::ExternalCompletion(id)
                            | semantic_vocabulary::InvocationSite::InvokeNoNormal(id)
                            | semantic_vocabulary::InvocationSite::Cleanup { edge: id, .. } => {
                                terminal_psi::CallSite::Edge(id)
                            }
                        };
                        if call.inputs.required_contract.is_none()
                            && let Ok(pos) = staged[index]
                                .forwarded_calls
                                .binary_search_by_key(&site, |forwarded| forwarded.site)
                            && staged[index].forwarded_calls[pos].callee == call.inputs.callee
                        {
                            let bindings = &staged[index].forwarded_calls[pos].bindings;
                            let callee_idx = staged_owners
                                .binary_search(&call.inputs.callee)
                                .map_err(|_| {
                                    (owner, "forwarded callee lost its closed row".into())
                                })?;
                            substitute_forwarded_ops(callee_idx, bindings, &mut next_ops)?;
                        } else {
                            let header = closure
                                .module
                                .invocation_machine_contract(
                                    call.inputs.callee,
                                    call.inputs.required_contract,
                                )
                                .ok_or((
                                    owner,
                                    "fixed call has no public operational contract".into(),
                                ))?;
                            let crashes =
                                terminal_semantics::static_reach::crash_flags(&header.crash_routes);
                            fixed_ops[0] |= header.published_may_suspend;
                            fixed_ops[1] |= header.published_may_block;
                            fixed_ops[2] |= crashes[0];
                            fixed_ops[3] |= crashes[1];
                            fixed_ops[4] |= invocation_may_diverge(
                                call.inputs.callee,
                                call.inputs.required_contract,
                                header,
                            );
                        }
                    }
                }
                for formation in &machine.call_formations {
                    let Some(callee) = formation.tail_callee else {
                        continue;
                    };
                    if let Ok(pos) = staged[index]
                        .forwarded_calls
                        .binary_search_by_key(&formation.site, |forwarded| forwarded.site)
                        && staged[index].forwarded_calls[pos].callee == callee
                    {
                        let bindings = &staged[index].forwarded_calls[pos].bindings;
                        let callee_idx = staged_owners.binary_search(&callee).map_err(|_| {
                            (owner, "forwarded tail callee lost its closed row".into())
                        })?;
                        substitute_forwarded_ops(callee_idx, bindings, &mut next_ops)?;
                    } else {
                        let header = closure.module.machine(callee).ok_or((
                            owner,
                            "tail call has no public operational contract".into(),
                        ))?;
                        let crashes =
                            terminal_semantics::static_reach::crash_flags(&header.crash_routes);
                        fixed_ops[0] |= header.published_may_suspend;
                        fixed_ops[1] |= header.published_may_block;
                        fixed_ops[2] |= crashes[0];
                        fixed_ops[3] |= crashes[1];
                        if callee != owner {
                            fixed_ops[4] |= invocation_may_diverge(callee, None, &header.contract);
                        }
                    }
                }
                for call in machine.boundary_invocations() {
                    let boundary = closure
                        .module
                        .boundary_machine(call.boundary)
                        .ok_or((owner, "boundary call has no public contract".into()))?;
                    let crashes =
                        terminal_semantics::static_reach::crash_flags(&boundary.crash_routes);
                    if let Some(header) = closure
                        .module
                        .execution
                        .callables
                        .boundary_envelope(call.boundary)
                    {
                        fixed_ops[0] |= header.suspends;
                        fixed_ops[1] |= header.blocks;
                        fixed_ops[4] |= !matches!(
                            header.termination,
                            terminal_psi::TerminalCallableTermination::Terminates { .. }
                        );
                    } else if terminal_semantics::static_reach::is_generated_accessor_boundary(
                        &closure.module,
                        call.boundary,
                    ) {
                        fixed_ops[4] |= !boundary.unconditional_termination;
                    } else {
                        return Err((
                            owner,
                            "boundary call has no public operational contract".into(),
                        ));
                    }
                    fixed_ops[2] |= crashes[0];
                    fixed_ops[3] |= crashes[1];
                }
                for call in machine.callable_invocations() {
                    let contract = closure
                        .module
                        .execution
                        .callables
                        .contract(call.inputs.contract)
                        .ok_or((
                            owner,
                            "runtime call has no public operational contract".into(),
                        ))?;
                    let crashes =
                        terminal_semantics::static_reach::crash_flags(&contract.proof.crash_routes);
                    fixed_ops[0] |= contract.envelope.suspends;
                    fixed_ops[1] |= contract.envelope.blocks;
                    fixed_ops[2] |= crashes[0];
                    fixed_ops[3] |= crashes[1];
                    fixed_ops[4] |= !matches!(
                        contract.envelope.termination,
                        terminal_psi::TerminalCallableTermination::Terminates { .. }
                    );
                }
                let declared_crashes = machine
                    .contract
                    .declared_crash_routes
                    .as_deref()
                    .map(terminal_semantics::static_reach::crash_flags);
                let published_crashes =
                    terminal_semantics::static_reach::crash_flags(&machine.crash_routes);
                let published = [
                    machine.published_may_suspend,
                    machine.published_may_block,
                    published_crashes[0],
                    published_crashes[1],
                    !staged[index].authored_terminates,
                ];
                for axis in 0..5 {
                    if (axis == 2 || axis == 3)
                        && declared_crashes.is_some_and(|declared| !declared[axis - 2])
                    {
                        next_ops[axis] = false.into();
                    } else if axis == 4 && !staged[index].authored_terminates {
                        next_ops[4] = true.into();
                    } else if fixed_ops[axis]
                        || (axis < 4
                            && apply_conservative
                            && !next_ops[axis].possible()
                            && published[axis])
                    {
                        next_ops[axis] = true.into();
                    } else {
                        next_ops[axis].normalize();
                    }
                }
                if staged[index].reach != next_reach {
                    staged[index].reach = next_reach;
                    changed = true;
                }
                if staged[index].operational != next_ops {
                    staged[index].operational = next_ops;
                    changed = true;
                }
                let mut next_write_frame = direct_write_frames[index].term.clone();
                if next_write_frame.is_some() {
                    for site in &direct_write_frames[index].forwarded {
                        let Ok(callee_idx) = staged_owners.binary_search(&site.callee) else {
                            next_write_frame = None;
                            break;
                        };
                        let substituted = terminal_psi::substitute_write_frame_dependency(
                            &staged[callee_idx].write_frame,
                            |callee_formal| {
                                site.arg_targets
                                    .get(callee_formal as usize)
                                    .map_or(&[][..], Vec::as_slice)
                            },
                            |callee_binder| {
                                if let Ok(pos) = site
                                    .bindings
                                    .binary_search_by_key(&callee_binder, |(c, _)| *c)
                                {
                                    Ok(Ok(site.bindings[pos].1))
                                } else {
                                    let Some(ClosedReachParameter::Machine(binding)) =
                                        staged[callee_idx].telescope.get(callee_binder as usize)
                                    else {
                                        return Err(
                                            "forwarded write-frame dependency is outside callee telescope",
                                        );
                                    };
                                    Ok(Err(binding.selected_writes.as_deref()))
                                }
                            },
                            64,
                        )
                        .map_err(|reason| (owner, reason.into()))?;
                        terminal_psi::join_write_frame_dependency(
                            &mut next_write_frame,
                            &substituted,
                        );
                    }
                }
                if staged[index].write_frame != next_write_frame {
                    staged[index].write_frame = next_write_frame;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        Ok(())
    };
    propagate_closed(&mut staged, false)?;
    propagate_closed(&mut staged, true)?;

    for entry in staged {
        let owner = entry.owner;
        let result = (|| {
            let [
                suspension_dependency,
                blocking_dependency,
                trap_dependency,
                abort_dependency,
                termination_dependency,
            ] = entry.operational;
            let crash_dependencies = [trap_dependency, abort_dependency];
            let reach_dependency = entry.reach;
            let mut write_frame_dependency = entry.write_frame;
            let mut parameter_kinds = entry.parameter_kinds;
            let mut telescope = entry.telescope;
            let derived = reach_dependency.evaluate(|position| {
                let Some(ClosedReachParameter::Machine(binding)) = telescope.get(position as usize)
                else {
                    return Err("a static reach dependency is not a machine binder");
                };
                Ok(binding.selected_reach.as_slice())
            })?;
            let derived_writes = terminal_psi::evaluate_write_frame_dependency(
                &write_frame_dependency,
                |position| {
                    let Some(ClosedReachParameter::Machine(binding)) =
                        telescope.get(position as usize)
                    else {
                        return Err("a static write-frame dependency is not a machine binder");
                    };
                    Ok(binding.selected_writes.as_deref())
                },
            )?;
            let template_commitment = {
                let machine = closure
                    .module
                    .machine(owner)
                    .ok_or("a prepared application has no exact emitted owner")?;
                if derived_writes != machine.contract.published_writes {
                    // Polymorphic schema callbacks with differing type instantiations
                    // or opaque selected frames widen the generic dependency to ceiling.
                    if derived_writes.is_none() {
                        write_frame_dependency = None;
                    } else {
                        return Err(
                            "static callback write-frame dependency differs from the checked machine's published write frame",
                        );
                    }
                }
                let service_identity = |id| {
                    let services = &closure.module.interfaces.services;
                    let position = services
                        .binary_search_by_key(&id, |service| service.id)
                        .ok()?;
                    closure.module.identities.text(services[position].identity)
                };
                terminal_psi::closed_reach_template_commitment(
                    entry.template_base_commitment,
                    &telescope,
                    &suspension_dependency,
                    &blocking_dependency,
                    &crash_dependencies,
                    &termination_dependency,
                    &write_frame_dependency,
                    service_identity,
                    |formal, fields| {
                        terminal_semantics::borrowed_storage::portable_write_path(
                            &closure.module,
                            &machine.contract,
                            formal,
                            fields,
                        )
                    },
                )?
            };
            let machine = closure
                .module
                .machines
                .iter_mut()
                .find(|machine| machine.id == owner)
                .ok_or("a prepared application has no exact emitted owner")?;
            if derived != machine.published_service_ceiling {
                return Err(
                    "static callback reach differs from the checked machine's published reach",
                );
            }
            let specialization = machine
                .declaration
                .as_mut()
                .and_then(|declaration| declaration.specialization.as_mut())
                .ok_or("a prepared application has no checked declaration")?;
            let capture = entry.enclosing_capture.then(|| {
                let template_identity = specialization.template_callable;
                // The map supplied all the bindings. The owned method has
                // no separate static arguments at this call.
                specialization.capture = Some(CheckedMachineCapture {
                    template_identity,
                    template_commitment,
                    specialization_commitment: specialization.commitment,
                });
                ClosedReachCapture {
                    template_identity,
                    template_base_commitment: entry.template_base_commitment,
                    template_commitment,
                    suspension_dependency: suspension_dependency.clone(),
                    blocking_dependency: blocking_dependency.clone(),
                    crash_dependencies: crash_dependencies.clone(),
                    termination_dependency: termination_dependency.clone(),
                    write_frame_dependency: write_frame_dependency.clone(),
                    specialization_commitment: specialization.commitment,
                    parameter_kinds: std::mem::take(&mut parameter_kinds),
                    telescope: std::mem::take(&mut telescope),
                }
            });
            let template_identity = specialization.template_semantic_declaration;
            let specialization_commitment = specialization.commitment;
            machine.closed_reach_application = Some(ClosedReachApplication {
                template_identity,
                template_base_commitment: entry.template_base_commitment,
                template_commitment,
                suspension_dependency,
                blocking_dependency,
                crash_dependencies,
                termination_dependency,
                write_frame_dependency,
                specialization_commitment,
                parameter_kinds,
                telescope,
                capture,
                reach_dependency,
                calls: entry.calls,
                forwarded_calls: entry.forwarded_calls,
            });
            Ok(())
        })();
        result.map_err(|reason| (owner, reason.into()))?;
    }
    Ok(())
}

pub(super) struct ReachSelection {
    callee: Option<MachineId>,
    contract: [u8; 32],
    reach: Vec<semantic_vocabulary::ServiceId>,
    writes: terminal_psi::PublishedWriteFrame,
    may_suspend: bool,
    may_block: bool,
    crashes: [bool; 2],
    terminates: bool,
    schema: Option<terminal_psi::ClosedReachSchema>,
}

impl PreparedParameter {
    pub(super) fn close(
        self,
        selections: &[(terminal_psi::TerminalIdentityIndex, ReachSelection)],
    ) -> Result<ClosedReachParameter, CloseError> {
        let (selected, bounds) = match self {
            Self::Ready(parameter) => return Ok(parameter),
            Self::Machine {
                selected, bounds, ..
            } => (selected, bounds),
        };
        let first = selections.partition_point(|(identity, _)| *identity < selected);
        let Some((_, callee)) = selections
            .get(first)
            .filter(|(identity, _)| *identity == selected)
        else {
            return Err("a selected static callback has no admitted executable declaration".into());
        };
        if selections
            .get(first + 1)
            .is_some_and(|(identity, _)| *identity == selected)
        {
            return Err(
                "a selected static callback has multiple admitted executable declarations".into(),
            );
        }
        bounds
            .admits(
                &callee.reach,
                callee.may_suspend,
                callee.may_block,
                callee.crashes,
                callee.terminates,
            )
            .map_err(CloseError::ExceedsBound)?;
        Ok(ClosedReachParameter::Machine(
            terminal_psi::ClosedReachMachineBinding {
                nominal_requirement: None,
                requirement_parameter_kinds: Vec::new(),
                requirement_arguments: Vec::new(),
                upper_bound: bounds.reach,
                upper_bound_may_suspend: bounds.may_suspend,
                upper_bound_may_block: bounds.may_block,
                upper_bound_crashes: bounds.crashes,
                upper_bound_terminates: bounds.terminates,
                selected_may_suspend: callee.may_suspend,
                selected_may_block: callee.may_block,
                selected_crashes: callee.crashes,
                selected_terminates: callee.terminates,
                selected_identity: selected,
                selected_contract_commitment: callee.contract,
                selected_reach: callee.reach.clone(),
                selected_writes: callee.writes.clone(),
                callee: callee.callee,
                schema: callee.schema.clone(),
            },
        ))
    }
}

/// Rigid and finite check forms share the same template owner. Commit the
/// complete ordered contract roster so no representative can hide a form.
pub(crate) fn template_commitment_for<'form>(
    template: SymbolHandle,
    forms: impl ExactSizeIterator<Item = &'form Elaboration>,
) -> Result<Option<[u8; 32]>, &'static str> {
    use terminal_psi::TargetMachineCallable;
    if forms.len() == 0 {
        return Err("a specialization's template has no check form");
    }
    let mut digest =
        DomainDigestEncoder::new(b"omega.lowered-machine-template-contract-forms.v1\0");
    digest.len(forms.len());
    for form in forms {
        let Some(TargetMachineCallable::Machine(entry)) = form.module.entry else {
            return Err("a specialization's template check form has no machine entry");
        };
        if form.machines.get(entry) != Some(&template) {
            return Err("a specialization's template check form belongs to another declaration");
        }
        // Report why the form declared no contract, when it recorded one.
        let declaration = form
            .module
            .machine(entry)
            .and_then(|machine| machine.declaration.as_ref())
            .or_else(|| {
                form.generic_callable_declarations
                    .binary_search_by_key(&entry, |row| row.machine)
                    .ok()
                    .map(|position| &form.generic_callable_declarations[position].declaration)
            })
            .ok_or_else(|| {
                form.undeclared
                    .iter()
                    .find(|(machine, _)| *machine == entry)
                    .map_or(
                        "a specialization's template check form has no exact contract",
                        |(_, reason)| *reason,
                    )
            })?;
        digest.raw(&declaration.contract);
    }
    Ok(Some(digest.finish()))
}

#[cfg(test)]
mod crash_bound_tests {
    use super::{CallbackBounds, CloseError, PreparedParameter, ReachSelection};
    use semantic_vocabulary::MachineId;
    use terminal_psi::{ClosedReachParameter, TerminalIdentityIndex};

    /// effects.md: "`crashes none` admits only crash-free selections". The
    /// callee's published routes include inferred ones, so a private body
    /// with no `crashes` clause that can trap is refused too. Without the
    /// bound, the binder defers to whatever the selection publishes.
    fn close(
        bounds: [bool; 2],
        crashes: [bool; 2],
        bound_terminates: bool,
        selected_terminates: bool,
    ) -> Result<ClosedReachParameter, CloseError> {
        let selected = TerminalIdentityIndex(5);
        PreparedParameter::Machine {
            selected,
            template: None,
            bounds: CallbackBounds {
                reach: None,
                may_suspend: false,
                may_block: false,
                crashes: bounds,
                terminates: bound_terminates,
            },
        }
        .close(&[(
            selected,
            ReachSelection {
                callee: Some(MachineId::new(2).unwrap()),
                contract: [1; 32],
                reach: Vec::new(),
                may_suspend: false,
                may_block: false,
                crashes,
                terminates: selected_terminates,
                writes: Some(Vec::new()),
                schema: None,
            },
        )])
    }

    #[test]
    fn a_crashes_none_binder_refuses_a_callee_with_a_crash_route() {
        assert_eq!(
            close([false, false], [true, false], false, false).unwrap_err(),
            CloseError::ExceedsBound("a selected static callback exceeds its crash bound")
        );
        assert_eq!(
            close([true, false], [false, true], false, false).unwrap_err(),
            CloseError::ExceedsBound("a selected static callback exceeds its crash bound")
        );
        assert_eq!(
            close([true, true], [false, false], true, false).unwrap_err(),
            CloseError::ExceedsBound(
                "a selected static callback omits `terminates`, and its binder promises termination"
            )
        );
        let Ok(ClosedReachParameter::Machine(binding)) =
            close([false, false], [false, false], false, false)
        else {
            panic!("a crash-free callee satisfies `crashes none`");
        };
        assert_eq!(binding.upper_bound_crashes, [false, false]);
        assert_eq!(binding.selected_crashes, [false, false]);
        let Ok(ClosedReachParameter::Machine(binding)) =
            close([true, true], [true, false], false, true)
        else {
            panic!("an omitted crash bound defers to the selected callee");
        };
        assert_eq!(binding.upper_bound_crashes, [true, true]);
        assert_eq!(binding.selected_crashes, [true, false]);
        assert!(!binding.upper_bound_terminates && binding.selected_terminates);
    }
}
