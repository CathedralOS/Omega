// Support module admitting guarded x86 static-interrupt installation scopes,
// hardware gate anchors, pre-publication masking, and CPU configuration leases.

use crate::{AdmissionSource, ProviderAdmissionRequest};
use crate::{
    AdmittedFatalInterruptEntry, AdmittedInstalledInterruptEntry, AdmittedInstalledInterruptScope,
    AdmittedInterruptContextAnchor,
};
use arena::IdSet;
mod controller_access;
use language_core::inline_assembly::AsmGlobalDescriptorTableOperation;
use language_core::static_interrupts::StaticInterruptOperation;
use semantic_vocabulary::{BoundaryMachineId, MachineId, OperationId, ServiceId};
use terminal_psi::{
    OperationKind, OperationResult, RegisterOperation, StructuralAccess, TerminalModule,
};

pub(super) fn prepare(
    input: &AdmissionSource<'_>,
    analyses: Option<&terminal_semantics::ModuleAnalyses<'_>>,
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    request: &ProviderAdmissionRequest<'_, '_>,
    installation: Option<&psi_provider_selections::AdmittedProviderSelections>,
    entries: &[AdmittedInstalledInterruptEntry],
    helpers: &[crate::AdmittedInstalledInterruptHelper],
    operations: &[(super::OperationSite, &terminal_psi::Operation)],
    reached: &[super::OperationSite],
) -> Result<Vec<AdmittedInstalledInterruptScope>, String> {
    let mut scopes = Vec::new();
    let module = input.module();
    let mut ordered_entries: Vec<_> = entries.iter().collect();
    if ordered_entries.len() > 1
        && !ordered_entries.is_sorted_by_key(|entry| (entry.machine, entry.operation))
    {
        ordered_entries.sort_unstable_by_key(|entry| (entry.machine, entry.operation));
    }
    let mut helper_roots = helpers
        .iter()
        .map(|helper| (helper.installation_machine(), helper.installation()))
        .collect::<Vec<_>>();
    if helper_roots.len() > 1 && !helper_roots.is_sorted() {
        helper_roots.sort_unstable();
    }
    helper_roots.dedup();

    let calls = crate::selected_synchronous_call_graph(
        artifact.view(),
        analyses,
        input.target_context(),
        installation,
        request.profile,
    )?;
    let program_calls = if let Some(context) = request.program_provider_context {
        Some(crate::selected_synchronous_call_graph(
            artifact.view(),
            analyses,
            input.target_context(),
            context.providers(),
            request.profile,
        )?)
    } else {
        None
    };
    let assumed_calls = program_calls.as_ref().unwrap_or(&calls);
    let callback_entries: Option<Vec<MachineId>> = (request.installation_assumptions.len() > 1
        && request.callback_occurrences.len() > 8)
        .then(|| {
            let mut entries: Vec<MachineId> = request
                .callback_occurrences
                .iter()
                .map(|row| row.callback_thunk_artifact().entry())
                .collect();
            if !entries.is_sorted() {
                entries.sort_unstable();
            }
            entries.dedup();
            entries
        });
    let mut assumed_entries = Vec::new();
    for assumption in request.installation_assumptions {
        assumption.validate_description()?;
        if assumption.psi() != input.plan().psi || assumption.profile() != request.profile {
            return Err("installation assumption names another program or target".into());
        }
        let known_callback_entry = match &callback_entries {
            Some(indexed) => indexed.binary_search(&assumption.entry()).is_ok(),
            None => request
                .callback_occurrences
                .iter()
                .any(|row| row.callback_thunk_artifact().entry() == assumption.entry()),
        };
        if assumption.entry() != request.bootstrap_entry && !known_callback_entry {
            return Err(
                "installation assumption names no admitted semantic or callable entry".into(),
            );
        }
        assumed_entries.push(assumption.entry());
    }
    if assumed_entries.len() > 1 && !assumed_entries.is_sorted() {
        assumed_entries.sort_unstable();
    }
    assumed_entries.dedup();
    let assumed_entries = assumed_entries
        .into_iter()
        .map(|entry| {
            assumed_calls
                .from_root(entry)
                .map(|closure| (entry, closure))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let assumed_installations = assumed_installation_sites(module, &assumed_entries);
    let service_ids: Option<Vec<ServiceId>> =
        (module.interfaces.installed_interrupt_registrations.len() > 1
            && module.interfaces.services.len() > 8)
            .then(|| {
                let mut ids: Vec<ServiceId> = module
                    .interfaces
                    .services
                    .iter()
                    .map(|service| service.id)
                    .collect();
                if !ids.is_sorted() {
                    ids.sort_unstable();
                }
                ids.dedup();
                ids
            });
    for registration in &module.interfaces.installed_interrupt_registrations {
        let installation = (registration.machine, registration.operation);
        let first = ordered_entries
            .partition_point(|entry| (entry.machine, entry.operation) < installation);
        let last = first
            + ordered_entries[first..]
                .partition_point(|entry| (entry.machine, entry.operation) == installation);
        if first == last && helper_roots.binary_search(&installation).is_err() {
            continue;
        }
        let operation = operations
            .binary_search_by_key(&installation, |(id, _)| *id)
            .ok()
            .map(|position| operations[position].1)
            .ok_or("installation has no unique canonical operation")?;
        let OperationKind::BoundaryCall {
            boundary,
            arguments,
            structural_arguments,
            ..
        } = &operation.kind
        else {
            return Err("installation changed its operation kind".into());
        };
        let declaration = module
            .boundary_machine(*boundary)
            .ok_or("installation boundary is missing")?;
        let failure = |reason| format!("installation {:?}: {reason}", operation.id);
        if !declaration
            .published_service_ceiling
            .contains(&registration.service)
        {
            return Err(failure(format!(
                "selected service {:?} is outside boundary {:?}'s published reach {:?}",
                registration.service, boundary, declaration.published_service_ceiling
            )));
        }
        let has_service = match &service_ids {
            Some(indexed) => indexed.binary_search(&registration.service).is_ok(),
            None => module
                .interfaces
                .services
                .iter()
                .any(|service| service.id == registration.service),
        };
        if !has_service {
            return Err(failure(format!(
                "selected service {:?} has no declaration",
                registration.service
            )));
        }
        if *boundary != registration.installer {
            return Err(failure(format!(
                "call boundary {boundary:?} differs from retained installer {:?}",
                registration.installer
            )));
        }
        if !arguments.is_empty() {
            return Err(failure(format!(
                "expected no scalar operands, found {arguments:?}"
            )));
        }
        let execution = declaration
            .declaration
            .as_ref()
            .and_then(|declaration| declaration.execution.static_interrupt_operation());
        if execution != Some(StaticInterruptOperation::Install) {
            return Err(failure(format!(
                "boundary has operation {execution:?}, expected Install"
            )));
        }
        if !matches!(declaration.structural_parameters.len(), 6 | 7) {
            return Err(failure(format!(
                "expected six or seven structural formals, found {}",
                declaration.structural_parameters.len()
            )));
        }
        if !matches!(operation.result, OperationResult::Scalar(result) if result.scalar_type == semantic_vocabulary::ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE))
        {
            return Err(failure(format!(
                "expected Boolean refusal result, found {:?}",
                operation.result
            )));
        }
        let arguments: Vec<terminal_psi::StructuralArgument> = structural_arguments.to_vec();
        if arguments.len() != declaration.structural_parameters.len() {
            return Err("installation must retain all six or seven ordinary operands".into());
        }
        if arguments
            .iter()
            .zip(&declaration.structural_parameters)
            .any(|(actual, formal)| actual.access != formal.access)
            || arguments[0].access != StructuralAccess::MutableBorrow
            || arguments[1].access != StructuralAccess::MutableBorrow
            || arguments[2].access != StructuralAccess::SharedBorrow
            || arguments[3].access != StructuralAccess::MutableBorrow
            || arguments[4].access != StructuralAccess::SharedBorrow
            || arguments[5].access != StructuralAccess::SharedBorrow
            || arguments
                .get(6)
                .is_some_and(|state| state.access != StructuralAccess::MutableBorrow)
        {
            return Err(
                "installation changed its exclusive table/GDT/stacks/state or shared TSS/arrivals/context loans"
                    .into(),
            );
        }
        if let Some(state) = arguments.get(6) {
            require_separate_work_place(state, &arguments[..6]).map_err(failure)?;
        }
        let validator =
            super::arrival_helpers::selected_body(module, registration.machine, operation.id, 1)?;
        let work =
            super::arrival_helpers::selected_body(module, registration.machine, operation.id, 2)?;
        let completion =
            super::arrival_helpers::selected_body(module, registration.machine, operation.id, 3)?;
        let acknowledgement_application = super::arrival_helpers::acknowledgement_entry(
            module,
            registration,
            request.profile,
            request.installed_calling,
        )?;
        let table_type = declaration.structural_parameters[0].structural_type;
        let context_type = declaration.structural_parameters[5].structural_type;
        let work_state_type = declaration
            .structural_parameters
            .get(6)
            .map(|param| param.structural_type);
        for entry in &ordered_entries[first..last] {
            require_table_destination(module, entry, table_type)?;
        }
        require_helper_input(module, validator, table_type, HelperResult::Boolean)?;
        require_work_input(module, work, context_type, work_state_type)?;
        require_retained_work(module, work)?;
        let mut configuration = ConfigurationLease::new(registration.service);
        let work_closure = calls.from_root(work)?;
        configuration.require(module, &calls, &work_closure)?;
        // Reject early interrupt enablement and privilege exit before table
        // publication (in Validate or on any pre-publication path in the installer).
        let validator_closure = calls.from_root(validator)?;
        configuration.require_masked(&validator_closure)?;
        require_no_privilege_exit(&validator_closure)?;
        require_masked_before_install(
            module,
            registration.machine,
            operation.id,
            &calls,
            &mut configuration,
        )?;
        // When Work (or a helper it calls) enables interrupts after publication,
        // require InterruptControl authority on both Work and the installer scope.
        // Work that stays masked requires no InterruptControl reach.
        require_authorized_post_publication_enablement(
            module,
            work,
            declaration,
            registration.service,
            &work_closure,
        )?;
        let completion_ack_type = module
            .machine(completion)
            .and_then(|body| body.structural_parameters.first())
            .filter(|param| {
                param.access == StructuralAccess::Owned
                    && module
                        .machine(completion)
                        .is_some_and(|completion_machine| {
                            completion_machine.structural_parameters.len() == 1
                                && completion_machine.parameters.is_empty()
                        })
            })
            .map(|param| param.structural_type)
            .ok_or("installation completion lost its owned acknowledgement formal")?;
        let mut acknowledgement_entries = Vec::new();
        let mut fatal_entries = Vec::new();
        let mut anchor = None;
        let mut gates = Vec::with_capacity(last - first);
        let mut table_bytes = None;
        for entry in &ordered_entries[first..last] {
            let body = entry.entry().machine();
            let closure = calls.from_root(body)?;
            configuration.require(module, &calls, &closure)?;
            configuration.require_masked(&closure)?;
            let gate = context_anchor(entry)?;
            if table_bytes.is_some_and(|prior| prior != gate.table_bytes) {
                return Err("installed entries disagree on their table's complete extent".into());
            }
            table_bytes = Some(gate.table_bytes);
            gates.push(gate.gate_byte_offset);
            let is_ack_body = module.machine(body).is_some_and(|machine| {
                machine.parameters.is_empty()
                    && machine.structural_parameters.len() == 1
                    && machine.structural_parameters[0].access == StructuralAccess::Owned
                    && machine.structural_parameters[0].structural_type == completion_ack_type
            });
            if entry.placement.application_index == acknowledgement_application || is_ack_body {
                if !is_ack_body {
                    return Err(
                        "designated acknowledgement slot does not take an owned InterruptAcknowledgement"
                            .into(),
                    );
                }
                if !matches!(
                    entry.entry().inbound().state.stack,
                    calling_conventions::EntryStack::Dedicated { .. }
                ) {
                    return Err(
                        "acknowledgement handler must use a dedicated IST stack domain".into(),
                    );
                }
                if entry.entry().inbound().call.entry_control
                    != calling_conventions::EntryControl::InterruptReturn
                {
                    return Err(
                        "acknowledgement handler does not use the admitted interrupt arrival family"
                            .into(),
                    );
                }
                let vector = gate.gate_byte_offset / 16;
                if gate.gate_byte_offset % 16 != 0 || vector > 255 {
                    return Err("acknowledgement handler gate exceeds x86 IDT vectors".into());
                }
                if entry.placement.application_index == acknowledgement_application
                    && anchor.replace(gate.clone()).is_some()
                {
                    return Err("installation repeats its selected context recovery entry".into());
                }
                require_authorized_handler_privilege_exit(module, body, declaration, &closure)?;
                acknowledgement_entries.push(
                    bound_installations::BoundAcknowledgementInterruptEntry {
                        application: entry.placement.application_index,
                        gate_byte_offset: gate.gate_byte_offset,
                        machine: body,
                        has_error_code: bound_installations::x86_vector_has_error_code(vector),
                    },
                );
                continue;
            }
            require_no_privilege_exit(&closure)?;
            require_helper_input(module, body, context_type, HelperResult::UnitOrEmpty)?;
            if terminal_semantics::control_graph::normal_completion_possible(module, body)
                .map_err(|error| format!("fatal handler has invalid control flow: {error:?}"))?
            {
                return Err(format!(
                    "installed fatal handler {body:?} can return to an uninterpreted hardware frame",
                ));
            }
            match entry.entry().inbound().state.stack {
                calling_conventions::EntryStack::Interrupted
                | calling_conventions::EntryStack::Dedicated { .. } => {}
                _ => {
                    return Err(
                        "fatal handler must name its interrupted or dedicated stack domain".into(),
                    );
                }
            }
            if entry.entry().inbound().call.entry_control
                != calling_conventions::EntryControl::InterruptReturn
            {
                return Err(
                    "fatal handler does not use the admitted interrupt arrival family".into(),
                );
            }
            fatal_entries.push(AdmittedFatalInterruptEntry {
                application: entry.placement.application_index,
                gate_byte_offset: gate.gate_byte_offset,
                machine: body,
            });
        }
        if gates.len() > 1 && !gates.is_sorted() {
            gates.sort_unstable();
        }
        if gates.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err("installed callbacks overlap one hardware gate".into());
        }
        let installation_reached = reached.binary_search(&installation).is_ok();
        if anchor.is_none() && installation_reached {
            return Err("executing installation has no selected context recovery gate".into());
        }
        if acknowledgement_entries.len() > 1
            && !acknowledgement_entries.is_sorted_by_key(|entry| entry.application)
        {
            acknowledgement_entries.sort_unstable_by_key(|entry| entry.application);
        }
        if fatal_entries.len() > 1 && !fatal_entries.is_sorted_by_key(|entry| entry.application) {
            fatal_entries.sort_unstable_by_key(|entry| entry.application);
        }
        if installation_reached {
            require_authorized_software_interrupt_targets(&work_closure, &acknowledgement_entries)?;
            let protected =
                controller_access::Protected::from_entries(module, &acknowledgement_entries)?;
            protected.exclude_interference(&work_closure)?;
            for entry in &fatal_entries {
                protected.exclude_interference(&calls.from_root(entry.machine())?)?;
            }
        }
        let mut installation_assumptions = Vec::new();
        for assumption in request
            .installation_assumptions
            .iter()
            .filter(|row| row.installation() == operation.id)
        {
            let Some(Some(owner)) = assumed_installations
                .binary_search_by_key(
                    &(assumption.entry(), assumption.installation()),
                    |(key, _)| *key,
                )
                .ok()
                .map(|index| assumed_installations[index].1)
            else {
                return Err(
                    "installation assumption entry has no unique matching installation".into(),
                );
            };
            if owner == installation {
                installation_assumptions.push(assumption.clone());
            }
        }
        let mut bootstrap = None;
        let mut delivery = None;
        for assumption in &installation_assumptions {
            let occupied = match assumption {
                installation_conditions::InstallationEnvironmentAssumption::Bootstrap(row) => {
                    bootstrap.replace(row).is_some()
                }
                installation_conditions::InstallationEnvironmentAssumption::InterruptDelivery(
                    row,
                ) => delivery.replace(row).is_some(),
            };
            if occupied {
                return Err("installation repeats one kind of platform assumption".into());
            }
        }
        if matches!((bootstrap, delivery), (Some(left), Some(right)) if left.entry != right.entry) {
            return Err("installation conditions name different physical entries".into());
        }
        if reached.binary_search(&installation).is_ok() {
            if bootstrap.is_none() {
                return Err("installation requires an explicit bootstrap environment assumption through publication".into());
            }
            if delivery.is_none() {
                return Err("installation requires an explicit interrupt delivery assumption for its installed lifetime".into());
            }
        }
        scopes.push(AdmittedInstalledInterruptScope::issue(
            provider_cohorts::issuer::PROVIDER_COHORT_ISSUER,
            std::sync::Arc::new(bound_installations::BoundInterruptInstallation {
                machine: registration.machine,
                service: registration.service,
                operation: operation.id,
                boundary: *boundary,
                arguments,
                table_type,
                context_type,
                validator,
                work,
                completion,
                acknowledgement_application,
                acknowledgement_entries,
                fatal_entries,
                context_anchor: anchor,
                installation_assumptions,
            }),
        ));
    }
    Ok(scopes)
}

// The public assumption names an entry and a machine-local operation.
// Resolve that pair only when the selected entry closure contains one exact
// checked installation. Two owners with the same local number are ambiguous.
fn assumed_installation_sites(
    module: &TerminalModule,
    assumed_entries: &[(
        MachineId,
        terminal_semantics::synchronous_calls::SynchronousCallClosure<'_>,
    )],
) -> Vec<((MachineId, OperationId), Option<super::OperationSite>)> {
    let mut registration_sites: Vec<_> = module
        .interfaces
        .installed_interrupt_registrations
        .iter()
        .map(|registration| {
            (
                (registration.machine, registration.operation),
                registration.installer,
            )
        })
        .collect();
    registration_sites.sort_by_key(|(site, _)| *site);
    let mut write = 0;
    for read in 0..registration_sites.len() {
        if write > 0 && registration_sites[write - 1].0 == registration_sites[read].0 {
            registration_sites[write - 1] = registration_sites[read];
        } else {
            registration_sites[write] = registration_sites[read];
            write += 1;
        }
    }
    registration_sites.truncate(write);

    let mut raw_installations: Vec<((MachineId, OperationId), super::OperationSite)> = Vec::new();
    for (entry, closure) in assumed_entries {
        for machine in &closure.machines {
            for operation in machine.operations() {
                let site = (machine.id, operation.id);
                let Ok(reg_idx) = registration_sites.binary_search_by_key(&site, |(key, _)| *key)
                else {
                    continue;
                };
                let installer = registration_sites[reg_idx].1;
                if !matches!(&operation.kind, OperationKind::BoundaryCall { boundary, .. }
                    if *boundary == installer)
                {
                    continue;
                }
                raw_installations.push(((*entry, operation.id), site));
            }
        }
    }
    if raw_installations.len() > 1 && !raw_installations.is_sorted_by_key(|(key, _)| *key) {
        raw_installations.sort_unstable_by_key(|(key, _)| *key);
    }
    let mut assumed_installations: Vec<((MachineId, OperationId), Option<super::OperationSite>)> =
        Vec::with_capacity(raw_installations.len());
    for (key, site) in raw_installations {
        if let Some(last) = assumed_installations.last_mut()
            && last.0 == key
        {
            if last.1 != Some(site) {
                last.1 = None;
            }
        } else {
            assumed_installations.push((key, Some(site)));
        }
    }
    assumed_installations
}

#[derive(Clone, Copy)]
enum HelperResult {
    Boolean,
    UnitOrEmpty,
}

fn valid_helper_result(
    module: &terminal_psi::TerminalModule,
    result: &terminal_psi::TerminalMachineResult,
    expected_result: HelperResult,
) -> Result<bool, String> {
    Ok(match expected_result {
        HelperResult::Boolean => {
            matches!(result, terminal_psi::TerminalMachineResult::Scalar(result)
                if result.scalar_type == semantic_vocabulary::ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE))
        }
        HelperResult::UnitOrEmpty => match result {
            terminal_psi::TerminalMachineResult::Unit => true,
            terminal_psi::TerminalMachineResult::Structural(result) => {
                let contracts = terminal_semantics::inhabitation::TerminalContracts::new(
                    &module.types.structural_types,
                );
                let inhabitation = terminal_semantics::inhabitation::Inhabitation::prepare(
                    &contracts,
                )
                .map_err(|error| format!("installation helper type contracts: {error:?}"))?;
                inhabitation.status(result.structural_type)
                    == terminal_semantics::inhabitation::Status::ProvedEmpty
            }
            terminal_psi::TerminalMachineResult::Scalar(_) => false,
        },
    })
}

fn require_helper_input(
    module: &terminal_psi::TerminalModule,
    helper: semantic_vocabulary::MachineId,
    referent: semantic_vocabulary::StructuralTypeId,
    expected_result: HelperResult,
) -> Result<(), String> {
    let body = module
        .machine(helper)
        .ok_or("installation helper body is missing")?;
    let [parameter] = body.structural_parameters.as_slice() else {
        return Err("installation helper must receive one exact retained borrow".into());
    };
    if !body.parameters.is_empty()
        || parameter.structural_type != referent
        || parameter.access != StructuralAccess::SharedBorrow
    {
        return Err("installation helper changed its retained table/context input".into());
    }
    if !valid_helper_result(module, &body.result, expected_result)? {
        return Err("installation helper changed its checked result".into());
    }
    Ok(())
}

// Preserve the distinction between sibling projections when one owner
// supplies several operands. This checks the actual places at the install
// site in addition to the ordinary borrow checks on their referents.
fn require_separate_work_place(
    state: &terminal_psi::StructuralArgument,
    retained: &[terminal_psi::StructuralArgument],
) -> Result<(), String> {
    if retained.iter().any(|input| {
        input.place == state.place
            && terminal_semantics::structural_paths_may_overlap(&input.path, &state.path)
    }) {
        return Err("exclusive work state overlaps a retained installation operand".into());
    }
    Ok(())
}

fn require_work_input(
    module: &terminal_psi::TerminalModule,
    work: semantic_vocabulary::MachineId,
    context_type: semantic_vocabulary::StructuralTypeId,
    state_type: Option<semantic_vocabulary::StructuralTypeId>,
) -> Result<(), String> {
    let Some(state_type) = state_type else {
        return require_helper_input(module, work, context_type, HelperResult::UnitOrEmpty);
    };
    let body = module
        .machine(work)
        .ok_or("installation work body is missing")?;
    let [context, state] = body.structural_parameters.as_slice() else {
        return Err(
            "installation work with state must receive shared context and exclusive state borrows"
                .into(),
        );
    };
    if !body.parameters.is_empty()
        || context.structural_type != context_type
        || context.access != StructuralAccess::SharedBorrow
        || state.structural_type != state_type
        || state.access != StructuralAccess::MutableBorrow
    {
        return Err(
            "installation work changed its retained context or exclusive state input".into(),
        );
    }
    if !valid_helper_result(module, &body.result, HelperResult::UnitOrEmpty)? {
        return Err("installation work changed its checked result".into());
    }
    Ok(())
}

fn require_retained_work(
    module: &terminal_psi::TerminalModule,
    work: semantic_vocabulary::MachineId,
) -> Result<(), String> {
    if terminal_semantics::control_graph::normal_completion_possible(module, work)
        .map_err(|error| format!("installation work has invalid control flow: {error:?}"))?
    {
        return Err(
            "installation work can return while its table and context remain published".into(),
        );
    }
    Ok(())
}

fn require_table_destination(
    module: &terminal_psi::TerminalModule,
    entry: &AdmittedInstalledInterruptEntry,
    table: semantic_vocabulary::StructuralTypeId,
) -> Result<(), String> {
    let materialization = entry
        .placement
        .private_materialization
        .as_ref()
        .ok_or("installed entry has no private table destination")?;
    let calling_conventions::NativePlace::Field { parameter, .. } = materialization.destination
    else {
        return Err("installed entry requires a field in the retained table".into());
    };
    let signature = module
        .calling_abi_signature(materialization.registrar_application.abi.id())
        .ok_or("installed table destination lost its exact registrar ABI")?;
    if signature.identity(&module.identities)? != materialization.registrar_application.abi {
        return Err("installed table destination changed its full registrar ABI".into());
    }
    let storage = signature.storage.as_ref().map_err(ToString::to_string)?;
    let mut matching = storage
        .telescope
        .parameters
        .iter()
        .enumerate()
        .filter(|(_, formal)| formal.identity == parameter);
    let (Some((ordinal, _)), None) = (matching.next(), matching.next()) else {
        return Err("installed table destination has no unique registrar formal".into());
    };
    let formal = storage
        .parameters
        .get(ordinal)
        .ok_or("installed table destination has no retained formal storage")?;
    if formal.access != StructuralAccess::MutableBorrow || formal.callback_backing != Some(table) {
        return Err(
            "installed registrar destination is not Scope's exact exclusive table type".into(),
        );
    }
    Ok(())
}

fn context_anchor(
    entry: &AdmittedInstalledInterruptEntry,
) -> Result<AdmittedInterruptContextAnchor, String> {
    if entry.entry().target().architecture != target::Architecture::X86_64 {
        return Err("installed interrupt gate geometry requires x86-64".into());
    }
    let materialization = entry
        .placement
        .private_materialization
        .as_ref()
        .ok_or("installed entry has no retained table materialization")?;
    let signature = &materialization.registrar_application.signature;
    let layouts = signature
        .callback_layouts
        .span(signature.callback_layout_rows)
        .ok_or("installed entry has a stale callback layout roster")?;
    let mut matching = layouts
        .iter()
        .filter(|layout| layout.destination == materialization.destination);
    let (Some(layout), None) = (matching.next(), matching.next()) else {
        return Err("installed entry has no unique destination layout".into());
    };
    let table_bytes =
        u32::try_from(layout.root.size).map_err(|_| "installed table exceeds native storage")?;
    let placements = materialization
        .destination_application
        .placements()
        .ok_or("installed entry does not occupy a table field")?;
    let gate = calling_conventions::interrupt_gate_address(placements.as_slice(), table_bytes)?;
    Ok(AdmittedInterruptContextAnchor {
        application: entry.placement.application_index,
        function: entry.callback_function,
        destination: materialization.destination.clone(),
        gate_byte_offset: gate.gate_byte_offset,
        table_bytes,
    })
}

// Tracks which bodies and boundaries have already been verified against the
// scope's CPU configuration lease (GDTR, TR, segment descriptors, and MSR/system
// writes) and masked-interrupt requirement across `work`, `validator`, and all
// installed handlers.
struct ConfigurationLease {
    machine_control: ServiceId, // Scope's owning machine-control service; opaque boundaries reaching it reject.
    bodies: IdSet<MachineId>,
    boundaries: IdSet<BoundaryMachineId>,
    masked_bodies: IdSet<MachineId>,
}

impl ConfigurationLease {
    fn new(machine_control: ServiceId) -> Self {
        Self {
            machine_control,
            bodies: IdSet::default(),
            boundaries: IdSet::default(),
            masked_bodies: IdSet::default(),
        }
    }

    fn require(
        &mut self,
        module: &TerminalModule,
        calls: &terminal_semantics::synchronous_calls::SynchronousCallGraph<'_>,
        closure: &terminal_semantics::synchronous_calls::SynchronousCallClosure<'_>,
    ) -> Result<(), String> {
        for body in &closure.machines {
            if !self.bodies.insert(body.id) {
                continue;
            }
            for operation in body.blocks.iter().flat_map(|block| &block.operations) {
                let replaces_configuration = match &operation.kind {
                    OperationKind::ActivateTaskRegister { .. }
                    | OperationKind::ReloadSegmentDescriptors { .. } => true,
                    OperationKind::GlobalDescriptorTable { operation, .. } => {
                        *operation == AsmGlobalDescriptorTableOperation::Load
                    }
                    OperationKind::RegisterAccess { event, .. } => {
                        changes_configuration(event.operation())
                    }
                    OperationKind::CpuSupports { .. }
                    | OperationKind::PackedIntegerUnary { .. }
                    | OperationKind::PackedIntegerBinary { .. }
                    | OperationKind::PackedIntegerTernary { .. }
                    | OperationKind::PackedFloatUnary { .. }
                    | OperationKind::PackedFloatBinary { .. }
                    | OperationKind::PackedFloatTernary { .. }
                    | OperationKind::ReadTaskRegister { .. }
                    | OperationKind::ReadSegmentSelector { .. }
                    | OperationKind::ReadScalarApplication { .. }
                    | OperationKind::EstablishNativeCodeLayout { .. }
                    | OperationKind::MachineAddress { .. }
                    | OperationKind::BorrowAt { .. }
                    | OperationKind::UpgradeMutability { .. }
                    | OperationKind::StorageAddress { .. }
                    | OperationKind::StorageAlignment { .. }
                    | OperationKind::FixedArrayLength { .. }
                    | OperationKind::FxState { .. }
                    | OperationKind::EstablishAccessReference { .. }
                    | OperationKind::EstablishReference { .. }
                    | OperationKind::ReleaseReference { .. }
                    | OperationKind::EstablishScalarArray { .. }
                    | OperationKind::EstablishActivationClaim { .. }
                    | OperationKind::ReleaseActivationClaim { .. }
                    | OperationKind::SplitActivationClaim { .. }
                    | OperationKind::MergeActivationClaim { .. }
                    | OperationKind::EstablishStructuralArray { .. }
                    | OperationKind::EstablishZeroedStructural { .. }
                    | OperationKind::EstablishStructuralLocal { .. }
                    | OperationKind::EstablishPrimitiveLocal { .. }
                    | OperationKind::PrimitiveScalarRead { .. }
                    | OperationKind::StructuralByteSequenceFieldLength { .. }
                    | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                    | OperationKind::WriteOnlyPrimitiveStore { .. }
                    | OperationKind::ByteSequenceStore { .. }
                    | OperationKind::StructuralByteSequenceFieldStore { .. }
                    | OperationKind::StructuralByteViewFieldStore { .. }
                    | OperationKind::StructuralByteSequenceFieldRead { .. }
                    | OperationKind::StructuralScalarFieldStore { .. }
                    | OperationKind::MoveStructuralField { .. }
                    | OperationKind::StoreStructuralField { .. }
                    | OperationKind::EstablishScalarCase { .. }
                    | OperationKind::EstablishStructuralCase { .. }
                    | OperationKind::StructuralCaseMembership { .. }
                    | OperationKind::MoveStructuralValue { .. }
                    | OperationKind::DecomposeStructuralValue { .. }
                    | OperationKind::TransformContent { .. }
                    | OperationKind::StructuralLeafCopy { .. }
                    | OperationKind::StructuralCaseLeafCopy { .. }
                    | OperationKind::EstablishByteSequenceConcatenation { .. }
                    | OperationKind::EstablishByteSequenceLiteral { .. }
                    | OperationKind::ByteSequenceLength { .. }
                    | OperationKind::ByteSequenceRead { .. }
                    | OperationKind::ByteSequenceWrite { .. }
                    | OperationKind::ByteSequenceSubslice { .. }
                    | OperationKind::ByteSequencePredicate { .. }
                    | OperationKind::ByteSequenceEqual { .. }
                    | OperationKind::EstablishElementView { .. }
                    | OperationKind::EstablishMutableElementView { .. }
                    | OperationKind::ElementViewLength { .. }
                    | OperationKind::ElementViewRead { .. }
                    | OperationKind::ElementViewSubslice { .. }
                    | OperationKind::ElementViewFixedArray { .. }
                    | OperationKind::ElementViewWrite { .. }
                    | OperationKind::EstablishTrivialAffineLocal { .. }
                    | OperationKind::EstablishRecord { .. }
                    | OperationKind::SelectMachine { .. }
                    | OperationKind::CallMachine { .. }
                    | OperationKind::Call { .. }
                    | OperationKind::CallUnit { .. }
                    | OperationKind::CallStructuralScalar { .. }
                    | OperationKind::CallStructural { .. }
                    | OperationKind::CallStructuralWithScalarArguments { .. }
                    | OperationKind::BoundaryCall { .. }
                    | OperationKind::PortWrite { .. }
                    | OperationKind::IntegerConstant { .. }
                    | OperationKind::BooleanConstant { .. }
                    | OperationKind::IeeeFloatConstant { .. }
                    | OperationKind::FloatResultPolicy { .. }
                    | OperationKind::IeeeFloatCompare { .. }
                    | OperationKind::ScalarRepresentationView { .. }
                    | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | OperationKind::ScalarStructuralField { .. }
                    | OperationKind::BooleanNot { .. }
                    | OperationKind::BooleanEqual { .. }
                    | OperationKind::IntegerEqual { .. }
                    | OperationKind::IntegerLessThan { .. }
                    | OperationKind::IntegerLessOrEqual { .. }
                    | OperationKind::IntegerBitwiseNot { .. }
                    | OperationKind::IntegerBitOp { .. }
                    | OperationKind::IntegerWiden { .. }
                    | OperationKind::IntegerExactCast { .. }
                    | OperationKind::IntegerBitwiseAnd { .. }
                    | OperationKind::IntegerBitwiseOr { .. }
                    | OperationKind::IntegerBitwiseXor { .. }
                    | OperationKind::WrappingIntegerShiftLeft { .. }
                    | OperationKind::WrappingIntegerShiftRight { .. }
                    | OperationKind::ExactIntegerShiftLeft { .. }
                    | OperationKind::ExactIntegerShiftRight { .. }
                    | OperationKind::ExactIntegerAdd { .. }
                    | OperationKind::ExactIntegerSubtract { .. }
                    | OperationKind::ExactIntegerMultiply { .. }
                    | OperationKind::ExactIntegerDivide { .. }
                    | OperationKind::ExactIntegerRemainder { .. }
                    | OperationKind::WrappingIntegerDivide { .. }
                    | OperationKind::WrappingIntegerRemainder { .. }
                    | OperationKind::SaturatingIntegerDivide { .. }
                    | OperationKind::SaturatingIntegerRemainder { .. }
                    | OperationKind::WrappingIntegerAdd { .. }
                    | OperationKind::SaturatingIntegerAdd { .. }
                    | OperationKind::WrappingIntegerSubtract { .. }
                    | OperationKind::SaturatingIntegerSubtract { .. }
                    | OperationKind::WrappingIntegerMultiply { .. }
                    | OperationKind::SaturatingIntegerMultiply { .. }
                    | OperationKind::TrappingInteger { .. }
                    | OperationKind::AtomicAccess { .. }
                    | OperationKind::ScalarSelect { .. }
                    | OperationKind::ScalarClassify { .. }
                    | OperationKind::ScalarDeclassify { .. }
                    | OperationKind::ReclassifyStorage { .. }
                    | OperationKind::AtomicFence { .. } => false,
                };
                if replaces_configuration {
                    return Err(format!(
                        "installed context requires stable CPU configuration; machine {:?} operation {:?} can replace it",
                        body.id, operation.id,
                    ));
                }
            }
            // Checked `Terminator::PrivilegeExit` (`iretq`/`sysretq`) is allowed
            // inside post-publication `Work` and installed handlers: Stage 06
            // enforces canonical RIP/RSP, valid Ring-0/Ring-3 selectors, safe
            // RFLAGS, MSR/GS.base regime, `MachineControl + InterruptControl`,
            // and linear `InterruptAcknowledgement in Pending` discharge before
            // exit. It never modifies GDTR, IDTR, or TR and leaves `Work`'s
            // borrowed tables, stacks, and context pinned.
        }
        for &boundary in &closure.boundaries {
            if !self.boundaries.insert(boundary) {
                continue;
            }
            let declaration = module
                .boundary_machine(boundary)
                .ok_or("installed execution reaches a missing boundary")?;
            let intrinsic = declaration
                .declaration
                .as_ref()
                .and_then(|declaration| declaration.execution.static_interrupt_operation());
            match intrinsic {
                Some(StaticInterruptOperation::Install) => {
                    return Err("installed execution can publish another table before retiring the live root".into());
                }
                Some(
                    StaticInterruptOperation::Context
                    | StaticInterruptOperation::ArrivalFrame
                    | StaticInterruptOperation::BeginCompletion
                    | StaticInterruptOperation::FinishCompletion,
                ) => {}
                None if declaration
                    .published_service_ceiling
                    .contains(&self.machine_control) =>
                {
                    // A selected checked provider is part of the same call
                    // closure. Its exact body and callees were scanned above.
                    // An opaque boundary has no such evidence.
                    if let Some(callee) = calls.boundary_callee(boundary)?
                        && closure.machines.iter().any(|body| body.id == callee)
                    {
                        continue;
                    }
                    return Err(format!(
                        "installed context requires a checked configuration-preserving body for machine-control boundary {boundary:?}",
                    ));
                }
                None => {}
            }
        }
        Ok(())
    }

    fn require_masked(
        &mut self,
        closure: &terminal_semantics::synchronous_calls::SynchronousCallClosure<'_>,
    ) -> Result<(), String> {
        for body in &closure.machines {
            if !self.masked_bodies.insert(body.id) {
                continue;
            }
            for operation in body.blocks.iter().flat_map(|block| &block.operations) {
                if is_interrupt_enable(&operation.kind) {
                    return Err(format!(
                        "masked installed handler machine {:?} operation {:?} enables nested maskable arrivals",
                        body.id, operation.id,
                    ));
                }
            }
        }
        Ok(())
    }
}

fn require_no_privilege_exit(
    closure: &terminal_semantics::synchronous_calls::SynchronousCallClosure<'_>,
) -> Result<(), String> {
    for body in &closure.machines {
        for block in &body.blocks {
            if matches!(
                block.terminator,
                terminal_psi::Terminator::PrivilegeExit { .. }
            ) {
                return Err(format!(
                    "pre-publication machine {:?} block {:?} executes a privilege exit before table publication",
                    body.id, block.id,
                ));
            }
        }
    }
    Ok(())
}

fn is_interrupt_enable(kind: &OperationKind) -> bool {
    matches!(
        kind,
        OperationKind::RegisterAccess { event, .. }
            if matches!(
                event.operation(),
                RegisterOperation::InterruptControl(
                    language_core::inline_assembly::AsmInterruptControlKind::Enable
                ) | RegisterOperation::SoftwareInterrupt(_)
                    | RegisterOperation::SystemWrite(
                        language_core::inline_assembly::AsmSystemRegister::Rflags
                    )
            )
    )
}

fn require_authorized_software_interrupt_targets(
    work_closure: &terminal_semantics::synchronous_calls::SynchronousCallClosure<'_>,
    acknowledgement_entries: &[bound_installations::BoundAcknowledgementInterruptEntry],
) -> Result<(), String> {
    for body in &work_closure.machines {
        for operation in body.blocks.iter().flat_map(|block| &block.operations) {
            if let OperationKind::RegisterAccess { event, .. } = &operation.kind
                && let RegisterOperation::SoftwareInterrupt(vector) = event.operation()
            {
                let expected_offset = u32::from(vector) * 16;
                if !acknowledgement_entries
                    .iter()
                    .any(|entry| entry.gate_byte_offset == expected_offset)
                {
                    return Err(format!(
                        "software interrupt vector {vector} in machine {:?} operation {:?} does not target an installed acknowledgement handler in this scope",
                        body.id, operation.id,
                    ));
                }
            }
        }
    }
    Ok(())
}

/// Reject early interrupt enablement and privilege exits on operations that can
/// execute before `X86StaticInterruptScope::run` publishes the interrupt table,
/// including through helper calls and across arbitrary CFG block orderings.
fn require_masked_before_install(
    module: &TerminalModule,
    installer: MachineId,
    install_operation: OperationId,
    calls: &terminal_semantics::synchronous_calls::SynchronousCallGraph<'_>,
    configuration: &mut ConfigurationLease,
) -> Result<(), String> {
    let body = module.machine(installer).ok_or_else(|| {
        format!("missing installer machine {installer:?} before table publication")
    })?;
    let Some(install_block_idx) = body.blocks.iter().position(|block| {
        block
            .operations
            .iter()
            .any(|operation| operation.id == install_operation)
    }) else {
        return Err(format!(
            "missing install operation {install_operation:?} in machine {installer:?}"
        ));
    };

    let (can_reach_install, reachable_before_install) =
        compute_pre_install_reachability(body, install_block_idx);

    for (block_index, block) in body.blocks.iter().enumerate() {
        if !can_reach_install[block_index] {
            continue;
        }
        for operation in &block.operations {
            if block_index == install_block_idx && operation.id == install_operation {
                break;
            }
            if is_interrupt_enable(&operation.kind) {
                return Err(format!(
                    "early interrupt enablement in machine {:?} operation {:?} precedes table publication",
                    installer, operation.id,
                ));
            }
            if let Some(callee) = operation.kind.direct_callee() {
                let closure = calls.from_root(callee)?;
                configuration.require_masked(&closure).map_err(|_| {
                    format!(
                        "early interrupt enablement through helper {:?} called from machine {:?} operation {:?} precedes table publication",
                        callee, installer, operation.id,
                    )
                })?;
                require_no_privilege_exit(&closure).map_err(|_| {
                    format!(
                        "pre-publication privilege exit through helper {:?} called from machine {:?} operation {:?} precedes table publication",
                        callee, installer, operation.id,
                    )
                })?;
            }
        }
    }

    for (block_index, block) in body.blocks.iter().enumerate() {
        if !reachable_before_install[block_index] || block_index == install_block_idx {
            continue;
        }
        if matches!(
            block.terminator,
            terminal_psi::Terminator::PrivilegeExit { .. }
        ) {
            return Err(format!(
                "pre-publication privilege exit in machine {:?} block {:?} precedes table publication",
                installer, block.id,
            ));
        }
        if !can_reach_install[block_index] {
            for operation in &block.operations {
                if let Some(callee) = operation.kind.direct_callee() {
                    let closure = calls.from_root(callee)?;
                    require_no_privilege_exit(&closure).map_err(|_| {
                        format!(
                            "pre-publication privilege exit through helper {:?} called from machine {:?} operation {:?} precedes table publication",
                            callee, installer, operation.id,
                        )
                    })?;
                }
            }
        }
    }
    Ok(())
}

/// Computes `(can_reach_install, reachable_before_install)` in O(B + E) using
/// flat CSR adjacency:
/// - `can_reach_install`: backward BFS from `install_block_index`.
/// - `reachable_before_install`: forward BFS from `body.entry`, stopping at
///   `install_block_index` so post-publication blocks are excluded.
fn compute_pre_install_reachability(
    body: &terminal_psi::TerminalMachine,
    install_block_index: usize,
) -> (Vec<bool>, Vec<bool>) {
    let block_count = body.blocks.len();
    let mut sorted_block_indices: Option<Vec<(semantic_vocabulary::BlockId, usize)>> = None;
    let mut resolve_block_index = |target: semantic_vocabulary::BlockId| -> Option<usize> {
        if let Some(direct_index) = usize::try_from(target.get())
            .ok()
            .and_then(|value| value.checked_sub(1))
            && body
                .blocks
                .get(direct_index)
                .is_some_and(|block| block.id == target)
        {
            return Some(direct_index);
        }
        let table = sorted_block_indices.get_or_insert_with(|| {
            let mut entries: Vec<(semantic_vocabulary::BlockId, usize)> = body
                .blocks
                .iter()
                .enumerate()
                .map(|(block_index, block)| (block.id, block_index))
                .collect();
            if !entries.is_sorted_by_key(|(block_id, _)| *block_id) {
                entries.sort_by_key(|(block_id, _)| *block_id);
            }
            entries.dedup_by_key(|(block_id, _)| *block_id);
            entries
        });
        table
            .binary_search_by_key(&target, |(block_id, _)| *block_id)
            .ok()
            .map(|entry_index| table[entry_index].1)
    };

    let mut resolved_edges: Vec<(usize, usize)> = Vec::new();
    for (block_index, block) in body.blocks.iter().enumerate() {
        for target in block.terminator.successor_targets() {
            if let Some(target_block_index) = resolve_block_index(target) {
                resolved_edges.push((block_index, target_block_index));
            }
        }
    }
    let entry_block_index = resolve_block_index(body.entry);

    compute_pre_install_reachability_from_edges(
        block_count,
        entry_block_index,
        install_block_index,
        &resolved_edges,
    )
}

fn compute_pre_install_reachability_from_edges(
    block_count: usize,
    entry_block_index: Option<usize>,
    install_block_index: usize,
    edges: &[(usize, usize)],
) -> (Vec<bool>, Vec<bool>) {
    let mut forward_offsets = vec![0usize; block_count + 1];
    let mut reverse_offsets = vec![0usize; block_count + 1];
    for &(source_block_index, target_block_index) in edges {
        forward_offsets[source_block_index + 1] += 1;
        reverse_offsets[target_block_index + 1] += 1;
    }
    for block_index in 0..block_count {
        forward_offsets[block_index + 1] += forward_offsets[block_index];
        reverse_offsets[block_index + 1] += reverse_offsets[block_index];
    }
    let mut forward_targets = vec![0usize; edges.len()];
    let mut reverse_sources = vec![0usize; edges.len()];
    let mut forward_cursors = forward_offsets[..block_count].to_vec();
    let mut reverse_cursors = reverse_offsets[..block_count].to_vec();
    for &(source_block_index, target_block_index) in edges {
        let forward_slot = forward_cursors[source_block_index];
        forward_targets[forward_slot] = target_block_index;
        forward_cursors[source_block_index] = forward_slot + 1;

        let reverse_slot = reverse_cursors[target_block_index];
        reverse_sources[reverse_slot] = source_block_index;
        reverse_cursors[target_block_index] = reverse_slot + 1;
    }

    let mut can_reach_install = vec![false; block_count];
    let mut queue = std::collections::VecDeque::new();
    if install_block_index < block_count {
        can_reach_install[install_block_index] = true;
        queue.push_back(install_block_index);
        while let Some(block_index) = queue.pop_front() {
            for &predecessor_index in
                &reverse_sources[reverse_offsets[block_index]..reverse_offsets[block_index + 1]]
            {
                if !can_reach_install[predecessor_index] {
                    can_reach_install[predecessor_index] = true;
                    queue.push_back(predecessor_index);
                }
            }
        }
    }

    let mut reachable_before_install = vec![false; block_count];
    if let Some(entry_index) = entry_block_index
        && entry_index < block_count
    {
        reachable_before_install[entry_index] = true;
        queue.push_back(entry_index);
        while let Some(block_index) = queue.pop_front() {
            if block_index == install_block_index {
                continue;
            }
            for &target_block_index in
                &forward_targets[forward_offsets[block_index]..forward_offsets[block_index + 1]]
            {
                if !reachable_before_install[target_block_index] {
                    reachable_before_install[target_block_index] = true;
                    queue.push_back(target_block_index);
                }
            }
        }
    }

    (can_reach_install, reachable_before_install)
}

/// Require `InterruptControl` authority on both `Work` and the installer
/// boundary whenever `Work` (or any helper it calls) enables maskable
/// interrupts or executes a `PrivilegeExit` after table publication, and
/// reject wrong-CPU / cross-scope interrupt operations. Work that stays masked
/// adds no `InterruptControl` requirement.
fn require_authorized_post_publication_enablement(
    module: &TerminalModule,
    work: MachineId,
    installer_boundary: &terminal_psi::BoundaryMachineDeclaration,
    scope_service: semantic_vocabulary::ServiceId,
    work_closure: &terminal_semantics::synchronous_calls::SynchronousCallClosure<'_>,
) -> Result<(), String> {
    // Reject any boundary call inside `Work` (or its helpers) that invokes an
    // installed-interrupt operation owned by a different CPU / scope service.
    for body in &work_closure.machines {
        for operation in body.blocks.iter().flat_map(|block| &block.operations) {
            if let OperationKind::BoundaryCall { boundary, .. } = operation.kind
                && let Some(decl) = module.boundary_machine(boundary)
                && decl
                    .declaration
                    .as_ref()
                    .and_then(|boundary_decl| boundary_decl.execution.static_interrupt_operation())
                    .is_some()
                && !decl.published_service_ceiling.contains(&scope_service)
            {
                return Err(format!(
                    "post-publication interrupt operation in machine {:?} operation {:?} uses authority for another CPU/scope service (missing {:?})",
                    body.id, operation.id, scope_service,
                ));
            }
        }
    }
    let enabling_site = work_closure.machines.iter().find_map(|body| {
        body.blocks.iter().find_map(|block| {
            block
                .operations
                .iter()
                .find(|operation| is_interrupt_enable(&operation.kind))
                .map(|operation| format!("machine {:?} operation {:?}", body.id, operation.id))
                .or_else(|| {
                    matches!(
                        block.terminator,
                        terminal_psi::Terminator::PrivilegeExit { .. }
                    )
                    .then(|| format!("machine {:?} block {:?} privilege exit", body.id, block.id))
                })
        })
    });
    let Some(enabling_site) = enabling_site else {
        return Ok(());
    };
    let canonical_interrupt_control = terminal_psi::core_marker_service_application(
        language_core::static_interrupts::ControlService::Interrupt.name(),
    );
    let interrupt_control = module
        .interfaces
        .services
        .iter()
        .find(|svc| {
            module
                .identities
                .text(svc.identity)
                .is_some_and(|name| {
                    is_interrupt_control_service_identity(name, &canonical_interrupt_control)
                })
        })
        .map(|svc| svc.id)
        .ok_or_else(|| {
            format!(
                "post-publication interrupt enablement in {enabling_site} lacks InterruptControl authority",
            )
        })?;
    let work_machine = module
        .machine(work)
        .ok_or("installed work machine body is missing")?;
    if !work_machine
        .published_service_ceiling
        .contains(&interrupt_control)
        || !installer_boundary
            .published_service_ceiling
            .contains(&interrupt_control)
    {
        return Err(format!(
            "post-publication interrupt enablement in {enabling_site} lacks propagated InterruptControl authority on Work/installer",
        ));
    }
    Ok(())
}

fn require_authorized_handler_privilege_exit(
    module: &TerminalModule,
    handler: MachineId,
    installer_boundary: &terminal_psi::BoundaryMachineDeclaration,
    handler_closure: &terminal_semantics::synchronous_calls::SynchronousCallClosure<'_>,
) -> Result<(), String> {
    let exit_site = handler_closure.machines.iter().find_map(|body| {
        body.blocks.iter().find_map(|block| {
            matches!(
                block.terminator,
                terminal_psi::Terminator::PrivilegeExit { .. }
            )
            .then(|| format!("machine {:?} block {:?} privilege exit", body.id, block.id))
        })
    });
    let Some(exit_site) = exit_site else {
        return Ok(());
    };
    let canonical_interrupt_control = terminal_psi::core_marker_service_application(
        language_core::static_interrupts::ControlService::Interrupt.name(),
    );
    let interrupt_control = module
        .interfaces
        .services
        .iter()
        .find(|svc| {
            module.identities.text(svc.identity).is_some_and(|name| {
                is_interrupt_control_service_identity(name, &canonical_interrupt_control)
            })
        })
        .map(|svc| svc.id)
        .ok_or_else(|| format!("installed handler {exit_site} lacks InterruptControl authority"))?;
    let handler_machine = module
        .machine(handler)
        .ok_or("installed acknowledgement handler body is missing")?;
    if !handler_machine
        .published_service_ceiling
        .contains(&interrupt_control)
        || !installer_boundary
            .published_service_ceiling
            .contains(&interrupt_control)
    {
        return Err(format!(
            "installed handler {exit_site} lacks propagated InterruptControl authority on handler/installer",
        ));
    }
    Ok(())
}

fn is_interrupt_control_service_identity(name: &str, canonical: &str) -> bool {
    name == canonical
        || name == language_core::static_interrupts::ControlService::Interrupt.identity()
        || name == "omega::assembly::InterruptControl"
}

#[test]
fn interrupt_authority_requires_a_complete_core_identity() {
    let canonical = terminal_psi::core_marker_service_application("InterruptControl");
    assert!(is_interrupt_control_service_identity(
        &canonical, &canonical
    ));
    for forged in [
        "InterruptControl",
        "user/core/assembly.omg::InterruptControl",
        "other::InterruptControl",
    ] {
        assert!(!is_interrupt_control_service_identity(forged, &canonical));
    }
}

// Writing CR3 is permitted within a configuration lease (address-space switches
// do not replace GDTR/TR/segment descriptors); all other system-register writes
// and GDT/TR/segment/MSR writes can invalidate the pinned interrupt tables.
fn changes_configuration(operation: RegisterOperation) -> bool {
    matches!(
        operation,
        RegisterOperation::GlobalDescriptorTable(AsmGlobalDescriptorTableOperation::Load)
            | RegisterOperation::TaskRegisterActivate
            | RegisterOperation::SegmentReload(_)
            | RegisterOperation::ModelSpecificWrite
            | RegisterOperation::ModelSpecificEntryWrite
    ) || matches!(
        operation,
        RegisterOperation::SystemWrite(register)
            if register
                != language_core::inline_assembly::AsmSystemRegister::Control(
                    language_core::inline_assembly::AsmControlRegister::Cr3,
                )
    )
}

#[cfg(test)]
mod assumption_owner_tests;

#[cfg(test)]
mod reachability_tests {
    use super::compute_pre_install_reachability_from_edges;

    #[test]
    fn csr_pre_install_reachability_matches_backward_and_forward_semantics() {
        // CFG with arbitrary block ordering (0=side_exit, 1=post_install, 2=install, 3=loop_body, 4=entry, 5=unreachable):
        // entry(4) -> loop_body(3), side_exit(0)
        // loop_body(3) -> loop_body(3), install(2)
        // install(2) -> post_install(1)
        // unreachable(5) -> install(2)
        let edges = [(4, 3), (4, 0), (3, 3), (3, 2), (2, 1), (5, 2)];
        let (can_reach_install, reachable_before_install) =
            compute_pre_install_reachability_from_edges(6, Some(4), 2, &edges);

        // Blocks that can reach install(2): 2, 3, 4, 5 (not 0=side_exit, not 1=post_install).
        assert_eq!(
            can_reach_install,
            vec![false, false, true, true, true, true]
        );
        // Blocks reachable from entry(4) stopping at install(2): 0, 2, 3, 4 (not 1=post_install, not 5=unreachable).
        assert_eq!(
            reachable_before_install,
            vec![true, false, true, true, true, false]
        );
    }
}
