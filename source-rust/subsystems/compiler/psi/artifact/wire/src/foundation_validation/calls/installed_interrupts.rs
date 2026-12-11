use super::super::*;
use terminal_psi::{CheckedBoundaryExecution, OperationKind};

const DENSE_CALLBACK_LIMIT: usize = 65_536;

struct CallbackIdSet {
    dense: Vec<bool>,
    sparse: Vec<u32>,
}

impl CallbackIdSet {
    fn from_applications(rows: &[terminal_psi::TerminalCallbackApplication]) -> Self {
        let mut dense_max = 0usize;
        for row in rows {
            let index = row.application_index as usize;
            if index < DENSE_CALLBACK_LIMIT {
                dense_max = dense_max.max(index + 1);
            }
        }
        let mut dense = vec![false; dense_max];
        let mut sparse = Vec::new();
        for row in rows {
            let index = row.application_index as usize;
            if index < DENSE_CALLBACK_LIMIT {
                dense[index] = true;
            } else {
                sparse.push(row.application_index);
            }
        }
        if sparse.len() > 1 {
            sparse.sort_unstable();
            sparse.dedup();
        }
        Self { dense, sparse }
    }

    fn insert(&mut self, id: u32) -> bool {
        let index = id as usize;
        if index < DENSE_CALLBACK_LIMIT {
            if index >= self.dense.len() {
                self.dense.resize(index + 1, false);
            }
            if self.dense[index] {
                return false;
            }
            self.dense[index] = true;
            true
        } else if self.sparse.last().is_some_and(|&last| last < id) {
            self.sparse.push(id);
            true
        } else {
            match self.sparse.binary_search(&id) {
                Ok(_) => false,
                Err(slot) => {
                    self.sparse.insert(slot, id);
                    true
                }
            }
        }
    }
}

pub(crate) fn validate(module: &TerminalModule) -> Result<(), CodecError> {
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
        // Stable sort preserves last-seen boundary when duplicate (machine, operation) keys exist.
        calls.sort_by_key(|&(key, _, _)| key);
        let mut write = 0usize;
        for read in 0..calls.len() {
            if write > 0 && calls[write - 1].0 == calls[read].0 {
                calls[write - 1].1 = calls[read].1;
            } else {
                calls[write] = calls[read];
                write += 1;
            }
        }
        calls.truncate(write);
    }
    let mut previous = None;
    let mut callback_ids =
        CallbackIdSet::from_applications(&module.interfaces.callback_applications);
    for registration in &module.interfaces.installed_interrupt_registrations {
        let key = (registration.machine, registration.operation);
        if previous.is_some_and(|previous| previous >= key) {
            return malformed("interrupt installation has no unique exact core operation");
        }
        let Ok(slot) = calls.binary_search_by_key(&key, |&(existing, _, _)| existing) else {
            return malformed("interrupt installation has no unique exact core operation");
        };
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
            != Some(registration.registrar_requirement.as_str())
        {
            return malformed("interrupt registrar boundary names another checked requirement");
        }
        if registration.registrar_application.is_empty()
            || registration.registrar_declaring_application.is_empty()
            || registration
                .registrar_arguments
                .iter()
                .chain(&registration.registrar_lifetimes)
                .any(String::is_empty)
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
            if module
                .identities
                .text(identity.identity())
                .is_none_or(str::is_empty)
            {
                return malformed("interrupt installation lost a selected declaration identity");
            }
        }
        if registration.callbacks.is_empty() {
            return malformed("interrupt installation has no checked callback selection");
        }
        let mut previous_callback = None;
        for callback in &registration.callbacks {
            if callback.registrar_machine != registration.machine
                || callback.registrar != registration.operation
                || !callback.entry_admitted
                || previous_callback.is_some_and(|previous| previous >= callback.application_index)
            {
                return malformed("interrupt callback does not belong to its exact installation");
            }
            if !callback_ids.insert(callback.application_index) {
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
    let Some(required) = language_core::static_interrupts::StaticInterruptOperation::Install
        .required_service_identity()
    else {
        return malformed("interrupt installation lost its exact core control service");
    };
    let applied = required
        .strip_prefix("toolchain::")
        .map(terminal_psi::core_marker_service_application);
    let identity = module
        .interfaces
        .services
        .iter()
        .find(|service| service.id == selected)
        .and_then(|service| module.identities.text(service.identity));
    let matches = identity == Some(required)
        || applied
            .as_deref()
            .is_some_and(|expected| identity == Some(expected));
    if !matches || !published_reach.contains(&selected) {
        return malformed("interrupt installation lost its exact core control service");
    }
    Ok(())
}
