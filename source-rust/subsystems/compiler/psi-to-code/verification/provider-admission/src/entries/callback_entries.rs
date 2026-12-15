// Callback argument projection and inbound handler entry ABI admission.
//
// `project_native_callback_arguments` projects callback arguments in occurrence
// order from retained placements without validating the thunk body or replacing
// the target lowerer's independent application replay. `PreparedEntries` and
// `admit_entries` retain the selected handler ABI independently of emitted
// entry metadata so both foreign registrations and installed arrivals use the
// same exact body, Calling selection, and nominal-formal join before receiving
// an `AdmittedCallbackEntry`.

use crate::{
    AdmissionSource, AdmittedCallbackEntry, AdmittedNativeCallbackArgument,
    ProviderAdmissionRequest,
};
use arena::IdTable;
use calling_conventions::{BoundaryCallingApplication, BoundaryNativeParameterOrigin};
use diagnostics::Diagnostic;
use provider_correspondence::callbacks::TerminalCallbackOccurrenceProposal;
use semantic_vocabulary::{BoundaryMachineId, MachineId};
use terminal_psi::{TerminalCallbackApplication, TerminalMachine};

pub fn project_native_callback_arguments(
    module: &terminal_psi::TerminalModule,
    placements: &[provider_correspondence::callbacks::NativeCallbackPlacement],
    occurrences: &[provider_correspondence::callbacks::TerminalCallbackOccurrenceProposal],
) -> Result<Option<Vec<crate::NativeCallbackArgumentProposal>>, Vec<Diagnostic>> {
    if occurrences.is_empty() {
        return Ok(Some(Vec::new()));
    }
    let mut admitted = Vec::with_capacity(occurrences.len());
    let mut admitted_placements = vec![false; placements.len()];
    for occurrence in occurrences {
        if let Some(seen) = admitted_placements.get_mut(occurrence.placement_index()) {
            if *seen {
                return Err(callback_error(
                    "two callback occurrences share one retained placement",
                ));
            }
            *seen = true;
        }
        let placement = placements
            .get(occurrence.placement_index())
            .ok_or_else(|| {
                callback_error("callback occurrence names an absent retained placement")
            })?;
        let Some(materialization) = placement.private_materialization.as_ref() else {
            return Ok(None);
        };
        let callback = module
            .callback_application(occurrence.application_index())
            .filter(|callback| callback.registrar == occurrence.terminal_operation())
            .ok_or_else(|| {
                callback_error("callback occurrence lost its exact checked registrar")
            })?;
        let application = materialization.destination_application.application();
        admitted.push(crate::NativeCallbackArgumentProposal {
            registrar_invokes_callback: materialization.registrar_invokes_callback,
            registrar_machine: callback.registrar_machine,
            terminal_operation: occurrence.terminal_operation(),
            placement_index: occurrence.placement_index(),
            callback_function: occurrence.callback_thunk_identity(),
            destination: materialization.destination.clone(),
            field_placements: materialization
                .destination_application
                .placements()
                .cloned(),
            application: application.clone(),
            registrar_boundary_entry_plan: materialization.registrar_boundary_entry_plan.clone(),
            registrar_context: materialization.context.clone(),
            registrar_application_commitment: materialization.registrar_application_commitment,
            registrar_application: materialization.registrar_application.clone(),
            binder: materialization.binder,
        });
    }
    Ok(Some(admitted))
}

fn callback_error(message: impl std::fmt::Display) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(format!("Terminal callback custody: {message}"))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
    ]
}

pub(crate) fn admit_entries(
    input: &AdmissionSource<'_>,
    request: &ProviderAdmissionRequest<'_, '_>,
    entries: &PreparedEntries<'_>,
) -> Result<Vec<AdmittedNativeCallbackArgument>, String> {
    request
        .native_callbacks
        .iter()
        .map(|proposal| {
            let occurrence = entries.occurrence(proposal.placement_index)?;
            if occurrence.terminal_operation() != proposal.terminal_operation
                || occurrence.callback_thunk_identity() != proposal.callback_function
            {
                return Err("callback argument changed its original entry occurrence".into());
            }
            let callback = input
                .module()
                .callback_application(occurrence.application_index())
                .ok_or("callback entry lost its checked application")?;
            if proposal.registrar_machine != callback.registrar_machine {
                return Err("callback argument changed its registrar machine".into());
            }
            let entry = entries.admit(callback, occurrence)?;
            Ok(AdmittedNativeCallbackArgument::admit(
                provider_cohorts::issuer::PROVIDER_COHORT_ISSUER,
                proposal.clone(),
                entry,
            ))
        })
        .collect()
}

pub(crate) struct PreparedEntries<'a> {
    input: &'a AdmissionSource<'a>,
    request: &'a ProviderAdmissionRequest<'a, 'a>,
    pub(crate) bodies: IdTable<MachineId, Option<&'a TerminalMachine>>,
    occurrences: Vec<(usize, &'a TerminalCallbackOccurrenceProposal)>,
    calling: Vec<(
        (&'a semantic_vocabulary::CallingAbiIdentity, Option<&'a str>),
        &'a BoundaryCallingApplication,
    )>,
}

impl<'a> PreparedEntries<'a> {
    pub(crate) fn new(
        input: &'a AdmissionSource<'a>,
        request: &'a ProviderAdmissionRequest<'a, 'a>,
    ) -> Result<Self, String> {
        let bodies = if request.callback_occurrences.is_empty()
            && input
                .module()
                .interfaces
                .installed_interrupt_registrations
                .is_empty()
        {
            IdTable::default()
        } else {
            let mut machines: Vec<_> = input
                .module()
                .machines
                .iter()
                .map(|machine| (machine.id, Some(machine)))
                .collect();
            if machines.len() > 1 && !machines.is_sorted_by_key(|(id, _)| *id) {
                machines.sort_unstable_by_key(|(id, _)| *id);
            }
            IdTable::from_rows_with_gaps(machines, usize::MAX).map_err(|error| match error {
                arena::IdTableBuildError::RepeatedOrUnordered { .. } => {
                    "canonical callback body identity is duplicated"
                }
                arena::IdTableBuildError::AllocationFailed => {
                    "callback body identity span cannot be allocated"
                }
                arena::IdTableBuildError::SpanOverflow
                | arena::IdTableBuildError::SpanLimit { .. } => {
                    "callback body identity span overflows"
                }
            })?
        };
        if request.callback_occurrences.is_empty() {
            return Ok(Self {
                input,
                request,
                bodies,
                occurrences: Vec::new(),
                calling: Vec::new(),
            });
        }
        let mut occurrences: Vec<_> = request
            .callback_occurrences
            .iter()
            .map(|row| (row.placement_index(), row))
            .collect();
        if occurrences.len() > 1 {
            if !occurrences.is_sorted_by_key(|row| row.0) {
                occurrences.sort_unstable_by_key(|row| row.0);
            }
            if occurrences.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return Err("retained callback placement is duplicated".into());
            }
        }
        if occurrences.len() == 2 {
            if occurrences[0].1.application_index() == occurrences[1].1.application_index() {
                return Err("retained callback application is duplicated".into());
            }
        } else if occurrences.len() > 2
            && !occurrences
                .windows(2)
                .all(|pair| pair[0].1.application_index() < pair[1].1.application_index())
        {
            let mut applications: Vec<_> = occurrences
                .iter()
                .map(|(_, row)| row.application_index())
                .collect();
            applications.sort_unstable();
            if applications.windows(2).any(|pair| pair[0] == pair[1]) {
                return Err("retained callback application is duplicated".into());
            }
        }
        let mut calling: Vec<_> = request
            .installed_calling
            .iter()
            .map(|row| ((&row.abi, row.calling_owner_application.as_deref()), row))
            .collect();
        if calling.len() > 1 {
            if !calling.is_sorted_by_key(|(key, _)| *key) {
                calling.sort_unstable_by_key(|(key, _)| *key);
            }
            if calling.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return Err("selected Calling application is duplicated".into());
            }
        }
        Ok(Self {
            input,
            request,
            bodies,
            occurrences,
            calling,
        })
    }

    pub(crate) fn occurrence(
        &self,
        placement: usize,
    ) -> Result<&'a TerminalCallbackOccurrenceProposal, String> {
        self.occurrences
            .binary_search_by_key(&placement, |row| row.0)
            .ok()
            .map(|i| self.occurrences[i].1)
            .ok_or("entry has no independently retained callback occurrence".into())
    }

    pub(crate) fn selected(
        &self,
        boundary: BoundaryMachineId,
        owner: &str,
    ) -> Result<&'a BoundaryCallingApplication, String> {
        let abi = self.input.selected_calling_abi_identity(boundary)?;
        let row = self
            .calling
            .binary_search_by(|(key, _)| key.cmp(&(&abi, Some(owner))))
            .ok()
            .map(|index| self.calling[index].1)
            .ok_or("entry has no independently selected Calling application")?;
        if row.target != self.request.target() || row.recomputed_commitment()? != row.commitment {
            return Err(
                "selected Calling application changed its target or complete payload".into(),
            );
        }
        Ok(row)
    }

    pub(crate) fn admit(
        &self,
        callback: &TerminalCallbackApplication,
        occurrence: &TerminalCallbackOccurrenceProposal,
    ) -> Result<AdmittedCallbackEntry, String> {
        let module = self.input.module();
        let thunk = occurrence.callback_thunk_artifact();
        if !callback.entry_admitted
            || callback.application_index != occurrence.application_index()
            || callback.registrar != occurrence.terminal_operation()
            || occurrence.callback_thunk_identity().caller() != self.input.plan().psi
            || occurrence
                .callback_thunk_identity()
                .callback_thunk_placement_index()
                != Some(occurrence.placement_index())
            || thunk.artifact().view().identity() != self.input.plan().psi
        {
            return Err("entry changed its canonical program or callback application".into());
        }
        let body = self
            .bodies
            .get(thunk.entry())
            .and_then(|body| *body)
            .ok_or("entry lost its exact canonical body")?;
        let declaration = body
            .declaration
            .as_ref()
            .ok_or("entry body has no checked declaration")?;
        let formals = body.runtime_parameter_formals()?;
        if !declaration.same_identity_as(&module.identities, &callback.body, &module.identities)
            || formals.as_slice() != thunk.parameter_formals()
        {
            return Err("entry changed its canonical body declaration or formal order".into());
        }
        let boundary = callback.boundary.ok_or("entry lost its inbound boundary")?;
        let inbound = self.selected(boundary, &callback.calling_owner_application)?;
        if inbound.plan.plan() != occurrence.boundary_entry_plan() {
            return Err("entry changed its independently selected inbound plan".into());
        }
        let parameters = calling_conventions::TerminalCallingTelescope::for_application(
            module, boundary, inbound,
        )?
        .parameters;
        if inbound.dispatch_only_formal.is_some()
            || parameters.len() != occurrence.entry_parameters().len()
            || parameters.len() != formals.len()
        {
            return Err("entry changed its complete inbound parameter roster".into());
        }
        let projection = inbound.call_projection()?;
        let mut formal_ordinals = Vec::with_capacity(parameters.len());
        for (expected, actual) in parameters.iter().zip(occurrence.entry_parameters()) {
            let ordinal = projection
                .parameter_ordinal(expected.native_ordinal)?
                .ok_or("entry contains a dispatch-only parameter")?;
            let placement = inbound
                .plan
                .plan()
                .call
                .parameters
                .get(ordinal)
                .ok_or("entry parameter has no inbound placement")?;
            let BoundaryNativeParameterOrigin::SemanticFormal { formal_ordinal } = actual.origin
            else {
                return Err("entry contains a non-formal inbound parameter".into());
            };
            if actual.origin != expected.origin
                || actual.application.parameter != expected.identity
                || usize::try_from(actual.application.native_ordinal).ok() != Some(ordinal)
                || actual.application.placement != *placement
                || actual.application.shape != placement.shape
            {
                return Err(
                    "entry parameter changed its declared origin or inbound placement".into(),
                );
            }
            formal_ordinals.push((formal_ordinal, actual.application.native_ordinal));
        }
        if formal_ordinals.len() > 1 {
            if !formal_ordinals.is_sorted() {
                formal_ordinals.sort_unstable();
            }
            if formal_ordinals
                .windows(2)
                .any(|pair| pair[0].0 == pair[1].0)
            {
                return Err("entry repeats an inbound semantic formal".into());
            }
        }
        let inbound_ordinals = if formal_ordinals
            .iter()
            .zip(formals.iter())
            .all(|((ordinal, _), formal)| ordinal == formal)
        {
            formal_ordinals
                .into_iter()
                .map(|(_, native_ordinal)| native_ordinal)
                .collect()
        } else {
            formals
                .iter()
                .map(|formal| {
                    formal_ordinals
                        .binary_search_by_key(formal, |row| row.0)
                        .ok()
                        .map(|i| formal_ordinals[i].1)
                        .ok_or("entry lost a canonical body's semantic formal".to_owned())
                })
                .collect::<Result<Vec<_>, _>>()?
        };
        Ok(AdmittedCallbackEntry::issue(
            provider_cohorts::issuer::PROVIDER_COHORT_ISSUER,
            std::sync::Arc::new(bound_installations::BoundCallbackEntry {
                psi: self.input.plan().psi,
                target: self.request.target(),
                machine: body.id,
                inbound: inbound.plan.plan().clone(),
                inbound_ordinals,
            }),
        ))
    }
}
