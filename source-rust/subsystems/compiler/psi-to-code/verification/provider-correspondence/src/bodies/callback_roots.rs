// Resolves the three ordinary helper machine roots owned by each installed
// interrupt registration so target lowering retains their bodies before optimization.

pub struct CallbackProviderDeclarations;

impl CallbackProviderDeclarations {
    // The installed operation owns these three ordinary helpers. Native scope
    // consumes the checked identity of each helper.
    // Each error remains attached to its operation until that operation is used.
    pub fn installed_helper_roots(
        module: &terminal_psi::TerminalModule,
    ) -> Vec<(
        (
            semantic_vocabulary::MachineId,
            semantic_vocabulary::OperationId,
        ),
        Result<[semantic_vocabulary::MachineId; 3], String>,
    )> {
        let registrations = &module.interfaces.installed_interrupt_registrations;
        if registrations.is_empty() {
            return Vec::new();
        }
        // Fast path for the common single-installation case: resolves ordinals
        // 1..=3 in place without sorting or allocating index vectors, while
        // keeping ordinal-1 error precedence intact.
        if let [registration] = registrations.as_slice() {
            let mut apps: [Option<&terminal_psi::TerminalCallbackApplication>; 3] = [None; 3];
            let mut app_counts = [0u8; 3];
            for application in &module.interfaces.callback_applications {
                if application.registrar_machine == registration.machine
                    && application.registrar == registration.operation
                    && (1..=3).contains(&application.static_machine_ordinal)
                {
                    let slot = (application.static_machine_ordinal - 1) as usize;
                    app_counts[slot] = app_counts[slot].saturating_add(1);
                    if app_counts[slot] == 1 {
                        apps[slot] = Some(application);
                    }
                }
            }
            if app_counts[0] != 1 {
                return vec![(
                    (registration.machine, registration.operation),
                    Err(format!(
                        "interrupt installation {:?} has no unique checked helper at ordinal 1",
                        registration.operation
                    )),
                )];
            }
            let mut body_ids: [Option<semantic_vocabulary::MachineId>; 3] = [None; 3];
            let mut body_counts = [0u8; 3];
            for machine in &module.machines {
                let Some(declaration) = machine.declaration.as_ref() else {
                    continue;
                };
                for slot in 0..3 {
                    if app_counts[slot] == 1
                        && let Some(selection) = apps[slot]
                        && declaration.callable == selection.body.callable
                        && declaration.contract == selection.body.contract
                        && declaration.same_identity_as(
                            &module.identities,
                            &selection.body,
                            &module.identities,
                        )
                    {
                        body_counts[slot] = body_counts[slot].saturating_add(1);
                        if body_counts[slot] == 1 {
                            body_ids[slot] = Some(machine.id);
                        }
                    }
                }
            }
            let mut resolved = [registration.machine; 3];
            for slot in 0..3 {
                let ordinal = slot + 1;
                if app_counts[slot] != 1 {
                    return vec![(
                        (registration.machine, registration.operation),
                        Err(format!(
                            "interrupt installation {:?} has no unique checked helper at ordinal {ordinal}",
                            registration.operation
                        )),
                    )];
                }
                let Some(body_id) = (body_counts[slot] == 1).then_some(body_ids[slot]).flatten()
                else {
                    return vec![(
                        (registration.machine, registration.operation),
                        Err(format!(
                            "interrupt installation {:?} helper {ordinal} has no unique retained body",
                            registration.operation
                        )),
                    )];
                };
                resolved[slot] = body_id;
            }
            return vec![((registration.machine, registration.operation), Ok(resolved))];
        }
        let mut bodies = module
            .machines
            .iter()
            .filter_map(|machine| {
                machine.declaration.as_ref().map(|declaration| {
                    (
                        (declaration.callable, declaration.contract),
                        machine,
                        declaration,
                    )
                })
            })
            .collect::<Vec<_>>();
        if bodies.len() > 1 && !bodies.is_sorted_by_key(|(contract, _, _)| *contract) {
            bodies.sort_unstable_by_key(|(contract, _, _)| *contract);
        }
        let mut applications = module
            .interfaces
            .callback_applications
            .iter()
            .collect::<Vec<_>>();
        if applications.len() > 1
            && !applications.is_sorted_by_key(|application| {
                (
                    application.registrar_machine,
                    application.registrar,
                    application.static_machine_ordinal,
                )
            })
        {
            applications.sort_unstable_by_key(|application| {
                (
                    application.registrar_machine,
                    application.registrar,
                    application.static_machine_ordinal,
                )
            });
        }
        let mut result = Vec::with_capacity(registrations.len());
        for registration in registrations {
            let roots = (|| {
                let resolve_ordinal =
                    |ordinal: u32| -> Result<semantic_vocabulary::MachineId, String> {
                        let key = (registration.machine, registration.operation, ordinal);
                        let first = applications.partition_point(|application| {
                            (
                                application.registrar_machine,
                                application.registrar,
                                application.static_machine_ordinal,
                            ) < key
                        });
                        let mut selections =
                            applications[first..].iter().take_while(|application| {
                                (
                                    application.registrar_machine,
                                    application.registrar,
                                    application.static_machine_ordinal,
                                ) == key
                            });
                        let (Some(selection), None) = (selections.next(), selections.next()) else {
                            return Err(format!(
                                "interrupt installation {:?} has no unique checked helper at ordinal {ordinal}",
                                registration.operation
                            ));
                        };
                        let first = bodies.partition_point(|(contract, _, _)| {
                            *contract < (selection.body.callable, selection.body.contract)
                        });
                        let mut matching = bodies[first..]
                            .iter()
                            .take_while(|(contract, _, _)| {
                                *contract == (selection.body.callable, selection.body.contract)
                            })
                            .filter(|(_, _, declaration)| {
                                declaration.same_identity_as(
                                    &module.identities,
                                    &selection.body,
                                    &module.identities,
                                )
                            });
                        let (Some((_, body, _)), None) = (matching.next(), matching.next()) else {
                            return Err(format!(
                                "interrupt installation {:?} helper {ordinal} has no unique retained body",
                                registration.operation
                            ));
                        };
                        Ok(body.id)
                    };
                Ok([
                    resolve_ordinal(1)?,
                    resolve_ordinal(2)?,
                    resolve_ordinal(3)?,
                ])
            })();
            result.push(((registration.machine, registration.operation), roots));
        }
        // Compact sorted results so duplicate `(machine, operation)`
        // registrations turn into a single explicit error rather than silently
        // keeping one entry.
        if result.len() > 1 && !result.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            if !result.is_sorted_by_key(|(operation, _)| *operation) {
                result.sort_unstable_by_key(|(operation, _)| *operation);
            }
            let mut write = 0;
            let mut read = 0;
            while read < result.len() {
                let operation = result[read].0;
                let mut next = read + 1;
                while next < result.len() && result[next].0 == operation {
                    next += 1;
                }
                if next > read + 1 {
                    result[read].1 = Err(format!(
                        "interrupt installation {operation:?} has duplicate retained registrations"
                    ));
                }
                if write != read {
                    result.swap(write, read);
                }
                write += 1;
                read = next;
            }
            result.truncate(write);
        }
        result
    }
}

#[cfg(test)]
#[path = "callback_roots_tests.rs"]
mod callback_roots_tests;
