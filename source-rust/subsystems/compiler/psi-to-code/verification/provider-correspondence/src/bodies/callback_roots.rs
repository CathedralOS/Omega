// Include the functions that an installed interrupt entry can call when
// selecting their target operations.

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
        if module
            .interfaces
            .installed_interrupt_registrations
            .is_empty()
        {
            return Vec::new();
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
        let mut result =
            Vec::with_capacity(module.interfaces.installed_interrupt_registrations.len());
        for registration in &module.interfaces.installed_interrupt_registrations {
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
        if result.len() > 1 && !result.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            if !result.is_sorted_by_key(|(operation, _)| *operation) {
                result.sort_unstable_by_key(|(operation, _)| *operation);
            }
            let mut first = 0;
            while first < result.len() {
                let end = result.partition_point(|(operation, _)| *operation <= result[first].0);
                if end != first + 1 {
                    for (operation, roots) in &mut result[first..end] {
                        *roots = Err(format!(
                            "interrupt installation {operation:?} has duplicate retained registrations"
                        ));
                    }
                }
                first = end;
            }
            result.dedup_by_key(|(operation, _)| *operation);
        }
        result
    }
}
