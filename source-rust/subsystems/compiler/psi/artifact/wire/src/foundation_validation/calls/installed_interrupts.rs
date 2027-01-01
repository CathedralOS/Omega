// Validates 1:1 correspondence between `StaticInterruptInstall` boundary calls and
// `installed_interrupt_registrations`, including control service reach, registrar boundary,
// slot commitments, and unique callback application IDs.

use super::super::*;
use terminal_psi::{CheckedBoundaryExecution, OperationKind};

pub fn validate(module: &TerminalModule) -> Result<(), CodecError> {
    let mut calls = Vec::new();
    let mut calls_sorted_unique = true;
    let mut last_call_key = None;
    for (machine, operation) in module.machines.iter().flat_map(|machine| {
        machine
            .operations()
            .map(move |operation| (machine.id, operation))
    }) {
        let OperationKind::BoundaryCall { boundary, .. } = operation.kind else {
            continue;
        };
        if module
            .boundary_machine(boundary)
            .and_then(|row| row.declaration.as_ref())
            .is_some_and(|row| {
                matches!(
                    row.execution,
                    CheckedBoundaryExecution::StaticInterruptInstall
                )
            })
        {
            let key = (machine, operation.id);
            if last_call_key.is_some_and(|previous| previous >= key) {
                calls_sorted_unique = false;
            }
            last_call_key = Some(key);
            calls.push((key, boundary, false));
        }
    }
    if calls.is_empty()
        && module
            .interfaces
            .installed_interrupt_registrations
            .is_empty()
    {
        return Ok(());
    }
    if !calls_sorted_unique {
        calls.sort_unstable_by_key(|&(key, _, _)| key);
        if calls.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return malformed("interrupt installation has no unique exact core operation");
        }
    }
    let mut previous = None;
    let mut call_cursor = 0usize;
    let mut callback_ids = arena::DirectProbeTable::<u32, ()>::with_capacity(
        module.interfaces.callback_applications.len(),
    );
    for application in &module.interfaces.callback_applications {
        callback_ids.insert(application.application_index, ());
    }
    for registration in &module.interfaces.installed_interrupt_registrations {
        let key = (registration.machine, registration.operation);
        if previous.is_some_and(|previous| previous >= key) {
            return malformed("interrupt installation has no unique exact core operation");
        }
        let Some(slot) = find_call_slot_from(&calls, call_cursor, key) else {
            return malformed("interrupt installation has no unique exact core operation");
        };
        call_cursor = slot + 1;
        if calls[slot].2 || calls[slot].1 != registration.installer {
            return malformed("interrupt installation has no unique exact core operation");
        }
        calls[slot].2 = true;
        previous = Some(key);
        let installer = module.boundary_machine(registration.installer).ok_or(
            CodecError::MalformedStructuralFoundation("interrupt installation lost its boundary"),
        )?;
        validate_control_service(
            module,
            registration.service,
            &installer.published_service_ceiling,
        )?;
        let Some(registrar) = module
            .boundary_machine(registration.registrar_boundary)
            .and_then(|boundary| boundary.declaration.as_ref())
        else {
            return malformed("interrupt registrar lost its exact boundary declaration");
        };
        if module.identities.text(registrar.source.callable)
            != Some(registration.registrar_requirement.as_ref())
        {
            return malformed("interrupt registrar boundary names another checked requirement");
        }
        if registration.registrar_application.is_empty()
            || registration.registrar_declaring_application.is_empty()
            || registration
                .registrar_arguments
                .iter()
                .chain(&registration.registrar_lifetimes)
                .any(|item| item.is_empty())
            || registration.registrar_requirement.is_empty()
            || registration.slot_encoding.is_empty()
            || registration.slot_commitment == [0; 32]
            || application_identity::conformance_identity::source_identity_commitments(
                &registration.slot_encoding,
            )
            .1 != registration.slot_commitment
        {
            return malformed(
                "interrupt installation lost its complete registrar or slot application",
            );
        }
        for identity in [
            &registration.registrar,
            &registration.registrar_owner,
            &registration.slot_declaration,
        ] {
            if !module
                .identities
                .text(identity.identity())
                .is_some_and(|text| !text.is_empty())
            {
                return malformed("interrupt installation lost a selected declaration identity");
            }
        }
        if registration.callbacks.is_empty() {
            return malformed("interrupt installation has no checked callback selection");
        }
        let mut previous_callback = None;
        for (ordinal, callback) in registration.callbacks.iter().enumerate() {
            if callback.registrar_machine != registration.machine
                || callback.registrar != registration.operation
                || callback.static_machine_ordinal as usize != ordinal
                || callback.boundary.is_none()
                || callback.calling_owner_application.is_empty()
                || callback.requirement.is_empty()
                || !callback.entry_admitted
                || previous_callback.is_some_and(|previous| previous >= callback.application_index)
            {
                return malformed("interrupt callback does not belong to its exact installation");
            }
            if callback_ids
                .insert(callback.application_index, ())
                .is_some()
            {
                return malformed("interrupt callback does not belong to its exact installation");
            }
            previous_callback = Some(callback.application_index);
        }
    }
    if calls.iter().any(|&(_, _, matched)| !matched) {
        return malformed("interrupt installation call has no checked registrar and slot record");
    }
    Ok(())
}

fn validate_control_service(
    module: &TerminalModule,
    selected: semantic_vocabulary::ServiceId,
    published_reach: &[semantic_vocabulary::ServiceId],
) -> Result<(), CodecError> {
    let Some(required) =
        language_core::static_interrupts::StaticInterruptOperation::Install.required_service()
    else {
        return malformed("interrupt installation lost its exact core control service");
    };
    let applied = terminal_psi::core_marker_service_application(required.name());
    let identity = module
        .interfaces
        .services
        .iter()
        .find(|service| service.id == selected)
        .and_then(|service| module.identities.text(service.identity));
    let matches = identity == Some(required.identity()) || identity == Some(applied.as_str());
    if !matches || !published_reach.contains(&selected) {
        return malformed("interrupt installation lost its exact core control service");
    }
    Ok(())
}

fn find_call_slot_from<K: Copy + Ord, V>(
    calls: &[(K, V, bool)],
    start: usize,
    target: K,
) -> Option<usize> {
    crate::sorted_lookup::find_index_by_key_from(calls, start, &target, |&(existing, _, _)| {
        existing
    })
}
