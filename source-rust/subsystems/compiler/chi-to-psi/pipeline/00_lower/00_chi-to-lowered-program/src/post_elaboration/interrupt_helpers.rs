// The helper selections belong to the individual call, even when several
// calls share the same sealed specialization. They are internal calls and
// confer no permission to enter through the native callback ABI.
use super::*;
use terminal_psi::{
    CheckedBoundaryExecution, ClosedReachArgument, OperationKind, TerminalCallbackApplication,
    TerminalModule,
};

pub(super) fn publish(
    context: &InterruptSources,
    module: &mut TerminalModule,
) -> Result<Vec<LoweredNativeCallback>, &'static str> {
    let mut installed = Vec::new();
    if context.selections.is_empty() {
        return Ok(installed);
    }
    let mut next = module
        .interfaces
        .callback_applications
        .iter()
        .chain(
            module
                .interfaces
                .installed_interrupt_registrations
                .iter()
                .flat_map(|registration| &registration.callbacks),
        )
        .map(|row| row.application_index)
        .max()
        .map_or(0, |index| index.saturating_add(1));
    let mut registrations = Vec::new();
    let mut callbacks = Vec::new();
    let mut selections = Vec::new();
    for machine in &module.machines {
        for operation in machine.operations() {
            let OperationKind::BoundaryCall { boundary, .. } = operation.kind else {
                continue;
            };
            let Some(application) = context
                .selections
                .iter()
                .find(|row| row.boundary == boundary)
            else {
                continue;
            };
            let execution = module
                .boundary_machine(boundary)
                .and_then(|row| row.declaration.as_ref())
                .ok_or("missing static interrupt declaration")?
                .execution;
            // The validation policy occupies slot zero in the installation
            // protocol. Only the three executable helpers have bodies.
            let (first, count) = match execution {
                CheckedBoundaryExecution::StaticInterruptInstall => {
                    let registrar = context
                        .owners
                        .iter()
                        .find(|(id, _)| *id == machine.id)
                        .map(|&(_, b)| b)
                        .ok_or("sealed installation must belong to a selected registrar")?;
                    let source = context
                        .registrars
                        .iter()
                        .find(|(id, _)| *id == registrar)
                        .ok_or("missing interrupt registrar selection")?
                        .1
                        .as_ref()
                        .map_err(|&reason| reason)?;
                    let (operands, handlers) = registrar_operands(
                        source,
                        module,
                        registrar,
                        machine.id,
                        operation.id,
                        &mut next,
                        &mut installed,
                    )?;
                    let slot = recovery_slot(
                        module,
                        application.recovery_record.ok_or("missing recovery gate")?,
                    )?;
                    if handlers
                        .iter()
                        .filter(|h| h.requirement == slot.requirement_identity)
                        .count()
                        != 1
                    {
                        return Err("recovery layout must identify one installed handler");
                    };
                    let header = module
                        .boundary_machine(registrar)
                        .ok_or("missing registrar header")?;
                    let declared = header
                        .declaration
                        .as_ref()
                        .ok_or("missing registrar declaration")?;
                    let requirement = module
                        .identities
                        .text(declared.source.callable)
                        .ok_or("missing registrar callable")?;
                    let receiver = source.owner.as_ref();
                    let control =
                        language_core::static_interrupts::StaticInterruptOperation::Install
                            .required_service()
                            .ok_or("missing interrupt control service")?;
                    let applied = terminal_psi::core_marker_service_application(control.name());
                    let installer = module
                        .boundary_machine(boundary)
                        .ok_or("missing installer boundary")?;
                    let mut services = module.interfaces.services.iter().filter(|s| {
                        let id = module.identities.text(s.identity);
                        (id == Some(control.identity()) || id == Some(applied.as_str()))
                            && installer.published_service_ceiling.contains(&s.id)
                    });
                    let (Some(service), None) = (services.next(), services.next()) else {
                        return Err("installation requires the exact control service");
                    };
                    let registrar_arguments = handlers
                        .iter()
                        .map(|h| {
                            module
                                .identities
                                .text(h.body.semantic_declaration)
                                .map(std::sync::Arc::from)
                                .ok_or("handler lost its portable identity")
                        })
                        .collect::<Result<_, _>>()?;
                    registrations.push((
                        slot.declaration_identity.clone(),
                        terminal_psi::TerminalInstalledInterruptRegistration {
                            machine: machine.id,
                            operation: operation.id,
                            installer: boundary,
                            service: service.id,
                            registrar_boundary: registrar,
                            registrar: declared.source.machine.clone(),
                            registrar_owner: header.owner.clone(),
                            registrar_application: receiver.into(),
                            registrar_declaring_application: receiver.into(),
                            registrar_arguments,
                            registrar_lifetimes: vec![],
                            registrar_requirement: requirement.into(),
                            slot_declaration: terminal_psi::NominalDeclarationIdentity::new(
                                terminal_psi::TerminalIdentityIndex::ABSENT,
                            ),
                            slot_encoding: slot.application_encoding.to_vec(),
                            slot_commitment: slot.application_commitment,
                            callbacks: handlers,
                        },
                    ));
                    selections.push((registrar, operands));
                    (1u32, 3u32)
                }
                CheckedBoundaryExecution::StaticInterruptBeginCompletion => (0, 1),
                _ => return Err("static interrupt helper changed execution"),
            };
            let mut ordinal = first;
            let mut operands = Vec::with_capacity(count as usize);
            for helper in &application.helpers {
                let body = module
                    .machine(helper.selected)
                    .and_then(|body| body.declaration.as_ref())
                    .ok_or("static interrupt helper lost its checked declaration")?;
                operands.push(ClosedReachArgument::Machine {
                    identity: body.semantic_declaration,
                    contract_commitment: body.contract,
                });
                callbacks.push(TerminalCallbackApplication {
                    application_index: next,
                    registrar_machine: machine.id,
                    registrar: operation.id,
                    static_machine_ordinal: ordinal,
                    requirement: helper.requirement.clone(),
                    calling_owner_application: helper.owner.clone(),
                    boundary: None,
                    published_contract: body.contract,
                    entry_admitted: false,
                    body: body.clone(),
                });
                next = next
                    .checked_add(1)
                    .ok_or("too many interrupt callback applications")?;
                ordinal += 1;
            }
            if ordinal != first + count {
                return Err(match execution {
                    CheckedBoundaryExecution::StaticInterruptBeginCompletion => {
                        "missing interrupt completion helper"
                    }
                    _ => "incomplete static interrupt validator, work and completion selection",
                });
            }
            selections.push((boundary, operands));
        }
    }
    // Calls reuse the sealed specialization. Its executable operands are
    // shared, while each operation owns a separate set of callback rows.
    for (boundary, operands) in selections {
        let header = module
            .interfaces
            .boundary_machines
            .iter_mut()
            .find(|row| row.id == boundary)
            .and_then(|row| row.declaration.as_mut())
            .ok_or("missing static interrupt declaration")?;
        if header.method_arguments.is_empty() {
            header.method_arguments = operands;
        } else if header.method_arguments != operands {
            return Err("inconsistent interrupt helper selections for one specialization");
        }
        if header.source.specialization.is_none() {
            use application_identity::conformance_identity::{
                MachineOperandSelectionIdentity, requirement_application_commitment,
            };
            let requirement = module
                .identities
                .text(header.source.callable)
                .ok_or("interrupt specialization lacks its requirement")?;
            let arguments = header
                .method_arguments
                .iter()
                .map(|operand| {
                    let ClosedReachArgument::Machine { identity, .. } = operand else {
                        return Err("interrupt executable operand must name a machine");
                    };
                    let name = module
                        .identities
                        .text(*identity)
                        .ok_or("interrupt executable operand lost its declaration")?;
                    Ok(MachineOperandSelectionIdentity::Machine(name.into()))
                })
                .collect::<Result<Vec<_>, _>>()?;
            let commitment = requirement_application_commitment(requirement, &arguments)
                .map_err(|_| "invalid interrupt requirement application")?;
            header.source.specialization = Some(terminal_psi::CheckedMachineSpecialization {
                capture: None,
                template: header.source.machine.clone(),
                template_entry: header.source.state.clone(),
                template_callable: header.source.callable,
                template_semantic_declaration: header.source.semantic_declaration,
                commitment,
            });
        }
    }
    if !registrations.is_empty() {
        let mut identities = std::mem::take(&mut module.identities).into_builder();
        for (declaration, mut registration) in registrations {
            registration.slot_declaration =
                terminal_psi::NominalDeclarationIdentity::new(identities.intern(&declaration));
            module
                .interfaces
                .installed_interrupt_registrations
                .push(registration);
        }
        module.identities = identities.build();
        module
            .interfaces
            .installed_interrupt_registrations
            .sort_by_key(|r| (r.machine, r.operation));
    }
    module.interfaces.callback_applications.extend(callbacks);
    Ok(installed)
}

// Keep declaration order separate from the materialization order selected by
// the calling policy. A bound operand alone grants no hardware entry.
fn registrar_operands(
    source: &InterruptRegistrar,
    module: &TerminalModule,
    registrar: semantic_vocabulary::BoundaryMachineId,
    machine: semantic_vocabulary::MachineId,
    operation: semantic_vocabulary::OperationId,
    next: &mut u32,
    installed: &mut Vec<LoweredNativeCallback>,
) -> Result<(Vec<ClosedReachArgument>, Vec<TerminalCallbackApplication>), &'static str> {
    let mut handlers = Vec::new();
    let mut operands = Vec::new();
    for (callback, no_action) in &source.handlers {
        let selected = callback.body_machine;
        let inbound_id = callback.inbound_boundary;
        let inbound = module
            .boundary_machine(inbound_id)
            .and_then(|row| row.declaration.as_ref())
            .ok_or("installed interrupt binder lost its inbound declaration")?;
        let entry = module
            .machine(selected)
            .ok_or("installed interrupt binder needs a closed handler body")?;
        // Absence of a command is a positive statement by the receiver.
        // Consult the receiver's authenticated ancestry, never a marker
        // supplied by the completion implementation or a sibling entry.
        if entry
            .structural_parameters
            .first()
            .is_some_and(|formal| formal.access == terminal_psi::StructuralAccess::Owned)
        {
            let effects = terminal_semantics::plain_affine::completion_effects::required(entry)?;
            if *no_action != effects.is_empty() {
                return Err(
                    "installed acknowledgement entry requires either an explicit NoDeviceAction contract or exact device effects",
                );
            }
        }
        let body = entry
            .declaration
            .as_ref()
            .ok_or("installed interrupt binder needs a checked declaration")?;
        if inbound.source.contract == [0; 32] || body.contract == [0; 32] {
            return Err("installed interrupt binder lost its contract");
        }
        let requirement_name = module
            .boundary_machine(inbound_id)
            .and_then(|header| module.identities.text(header.identity))
            .ok_or("missing handler requirement name")?;
        let ordinal = operands.len() as u32;
        if !installed
            .iter()
            .any(|row| row.registrar_boundary == registrar && row.static_machine_ordinal == ordinal)
        {
            installed.push(callback.clone());
        }
        handlers.push(TerminalCallbackApplication {
            application_index: *next,
            registrar_machine: machine,
            registrar: operation,
            static_machine_ordinal: operands.len() as u32,
            requirement: requirement_name.into(),
            calling_owner_application: callback.inbound_owner_name.clone(),
            boundary: Some(inbound_id),
            published_contract: inbound.source.contract,
            entry_admitted: false,
            body: body.clone(),
        });
        *next = next.checked_add(1).ok_or("too many installed handlers")?;
        operands.push(ClosedReachArgument::Machine {
            identity: body.semantic_declaration,
            contract_commitment: body.contract,
        });
    }
    if operands.is_empty() {
        return Err("interrupt registrar has no handler selections");
    }
    Ok((operands, handlers))
}

fn recovery_slot<'m>(
    module: &'m TerminalModule,
    record_id: semantic_vocabulary::StructuralTypeId,
) -> Result<
    &'m application_identity::callback_declarations::PrivateCallbackSlotSelection,
    &'static str,
> {
    let catalog = &module.layouts.native_layouts;
    let record = catalog
        .record(record_id)
        .ok_or("missing native recovery record")?;
    let mut selected = None;
    for realization in catalog
        .realizations(record)
        .map_err(|_| "lost native recovery targets")?
    {
        let [demand] = realization.report.private_callback_demands.as_slice() else {
            return Err("recovery layout must contain exactly one private callback destination");
        };
        let slot = &demand.slot_application;
        slot.validate_identity_encoding()
            .map_err(|_| "incomplete recovery slot")?;
        if selected
            .replace(slot)
            .is_some_and(|previous| previous != slot)
        {
            return Err("recovery gate declaration changed across targets");
        }
    }
    selected.ok_or("recovery layout has no realization")
}

// Only the authenticated Core requirement may dispose of the opaque pending
// token. Device providers must prove their exact effects before returning.
// The bundled installed completion leaves that proof to the enclosing
// installation and its linear completion permit.
pub(super) fn publish_interrupt_disposals(context: &InterruptSources, module: &mut TerminalModule) {
    for &(machine_id, installed_completion) in &context.completions {
        let Some(machine) = module.machine(machine_id) else {
            continue;
        };
        let [parameter] = machine.structural_parameters.as_slice() else {
            continue;
        };
        if parameter.access != terminal_psi::StructuralAccess::Owned
            || parameter.multiplicity != terminal_psi::StructuralMultiplicity::Linear
            || !matches!(machine.result, terminal_psi::TerminalMachineResult::Unit)
            || (!installed_completion
                && !machine.operations().any(|op| {
                    matches!(
                        op.kind,
                        terminal_psi::OperationKind::PortWrite { .. }
                            | terminal_psi::OperationKind::RegisterAccess {
                                event: terminal_psi::RegisterAccessEvent::PortWrite { .. }
                                    | terminal_psi::RegisterAccessEvent::PortWrite16 { .. }
                                    | terminal_psi::RegisterAccessEvent::PortWrite32 { .. }
                                    | terminal_psi::RegisterAccessEvent::ModelSpecificWrite { .. },
                                ..
                            }
                    )
                }))
        {
            continue;
        }
        let row = terminal_psi::AssemblyLinearDisposal {
            machine: machine.id,
            parameter: parameter.place,
        };
        module.proofs.assembly_linear_disposals.push(row);
    }
    module.proofs.assembly_linear_disposals.sort_unstable();
    module.proofs.assembly_linear_disposals.dedup();
}
