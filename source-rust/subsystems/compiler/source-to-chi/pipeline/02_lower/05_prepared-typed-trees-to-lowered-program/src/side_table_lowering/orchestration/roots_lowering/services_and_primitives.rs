// Canonical service declarations, transitive parent closure, numeric/hosted
// primitive publication, and boundary service fixed-point propagation.

use super::*;

pub(super) fn publish_services_and_primitives(
    detached: &context::DetachedSideTableContext,
    pre: &pre_extract::PreExtractedPostElaboration,
    entry: MachineId,
    signatures: &arena::IdTable<MachineId, crate::body::Signature>,
    domains: &[access::IssuedDomain],
    mut identities: terminal_psi::TerminalIdentityTableBuilder,
    machine_envelopes: arena::IdTable<MachineId, Option<terminal_psi::TerminalMachineEnvelope>>,
    elaboration: &mut Elaboration,
) -> Checked<()> {
    // Register a canonical `ServiceDeclaration` for every `ServiceId` referenced
    // in machine ceilings, boundary ceilings, or callable envelopes so Stage 06
    // (`callable_envelopes.rs`) validates every service authority without returning
    // "unknown authority".
    let mut required_services: Vec<semantic_vocabulary::ServiceId> = elaboration
        .module
        .machines
        .iter()
        .flat_map(|machine| {
            machine
                .published_service_ceiling
                .iter()
                .chain(machine.published_synchronous_entries.iter())
                .chain(
                    machine
                        .declared_service_reach
                        .iter()
                        .flat_map(|reach| reach.iter()),
                )
                .chain(
                    machine
                        .declared_synchronous_entries
                        .iter()
                        .flat_map(|entries| entries.iter()),
                )
                .copied()
        })
        .chain(
            elaboration
                .module
                .interfaces
                .boundary_machines
                .iter()
                .flat_map(|boundary| {
                    boundary
                        .published_service_ceiling
                        .iter()
                        .chain(boundary.published_synchronous_entries.iter())
                        .copied()
                        .chain(boundary.owning_service)
                }),
        )
        .chain(
            elaboration
                .module
                .execution
                .callables
                .contracts
                .iter()
                .flat_map(|contract| contract.envelope.service_reach.iter().copied()),
        )
        .chain(
            machine_envelopes
                .values()
                .flatten()
                .flat_map(|entry| entry.envelope.service_reach.iter().copied()),
        )
        .chain(
            machine_envelopes
                .values()
                .flatten()
                .flat_map(|entry| entry.envelope.invocations.iter())
                .filter_map(|invocation| match invocation {
                    terminal_psi::TerminalCallableInvocation::Service(service_id) => {
                        Some(*service_id)
                    }
                    _ => None,
                }),
        )
        .collect();
    // An untaken readiness call or a rejected declassify under `reaches none`
    // can be the service's only use; ensure its ServiceDeclaration is emitted.
    required_services.extend(
        elaboration
            .module
            .machines
            .iter()
            .flat_map(|machine| machine.operations())
            .filter_map(|operation| match operation.kind {
                terminal_psi::OperationKind::ScalarDeclassify { service, .. } => service,
                _ => None,
            }),
    );
    required_services.extend(detached.build_selections.iter().filter_map(|selection| {
        if let terminal_check_tables::program::LoweredBuildSelection::Declaration {
            readiness_service,
            ..
        } = selection
        {
            *readiness_service
        } else {
            None
        }
    }));
    required_services.sort_unstable();
    required_services.dedup();
    let mut service_queue = required_services;
    let mut service_cursor = 0usize;
    while service_cursor < service_queue.len() {
        let service_id = service_queue[service_cursor];
        service_cursor += 1;
        if !elaboration
            .module
            .interfaces
            .services
            .iter()
            .any(|decl| decl.id == service_id)
        {
            let service_decl_info = pre
                .service_decls
                .get((service_id.get() as usize).saturating_sub(1))
                .and_then(|slot| slot.as_ref());
            let is_core_assembly_service = matches!(
                service_decl_info.map(|info| (info.name.as_ref(), info.revision_opt.is_some())),
                Some((
                    "MachineControl"
                        | "PortIo"
                        | "InterruptControl"
                        | "InterruptEntry"
                        | "RootMemoryAccess",
                    false
                ))
            );
            if let Some(info) = service_decl_info
                && (info.revision_opt.is_some() || is_core_assembly_service)
            {
                use application_identity::type_identity::encoding::{
                    CoordinateTag, atom, byte_atom, compound,
                };
                use application_identity::type_identity::vocabulary::{NameForm, OwnerForm};
                let name = info.name.as_ref();
                let app_str = terminal_psi::core_marker_service_application(name);
                let decl_str = if let Some(revision) = info.revision_opt {
                    compound(
                        NameForm::Nominal,
                        [
                            byte_atom(OwnerForm::ToolchainSource, &revision),
                            atom(CoordinateTag::Path, name),
                        ],
                    )
                } else {
                    compound(NameForm::Nominal, [atom(CoordinateTag::Path, name)])
                };
                let identity = identities.intern(&app_str);
                let declaration_id = identities.intern(&decl_str);
                let parents = info.parents.clone();
                for &parent_id in &parents {
                    if !service_queue.contains(&parent_id) {
                        service_queue.push(parent_id);
                    }
                }
                elaboration
                    .module
                    .interfaces
                    .services
                    .push(terminal_psi::ServiceDeclaration {
                        id: service_id,
                        identity,
                        parents,
                    });
                if !elaboration
                    .module
                    .interfaces
                    .service_schemas
                    .iter()
                    .any(|schema| schema.application == identity)
                {
                    let mut surface = service_surface::ServiceSurface::default();
                    let app_surface_id = surface.identities.intern(&app_str);
                    let trait_name_id = surface.identities.intern(name);
                    surface.trait_name = trait_name_id;
                    surface.receiver_applications.push(
                        service_surface::ServiceReceiverApplication {
                            application: app_surface_id,
                            trait_name: trait_name_id,
                            trait_package_identity: None,
                            argument_identities: Vec::new(),
                            lifetime_argument_identities: Vec::new(),
                            requirement_identities: Vec::new(),
                        },
                    );
                    for parent_name in &info.parent_names {
                        let parent_app_str =
                            terminal_psi::core_marker_service_application(parent_name.as_ref());
                        let parent_app_id = surface.identities.intern(&parent_app_str);
                        let parent_trait_id = surface.identities.intern(parent_name.as_ref());
                        surface.receiver_applications.push(
                            service_surface::ServiceReceiverApplication {
                                application: parent_app_id,
                                trait_name: parent_trait_id,
                                trait_package_identity: None,
                                argument_identities: Vec::new(),
                                lifetime_argument_identities: Vec::new(),
                                requirement_identities: Vec::new(),
                            },
                        );
                    }
                    elaboration.module.interfaces.service_schemas.push(
                        terminal_psi::TerminalServiceSchema {
                            declaration: declaration_id,
                            application: identity,
                            surface: std::sync::Arc::new(surface),
                        },
                    );
                }
            } else {
                let service_name = service_decl_info.map(|info| info.name.as_ref());
                let package_owner = service_decl_info.and_then(|info| info.package_owner);
                let identity = service_name
                    .map(|name| identities.intern(name))
                    .filter(|&candidate| {
                        !elaboration
                            .module
                            .interfaces
                            .services
                            .iter()
                            .any(|decl| decl.identity == candidate)
                    })
                    .unwrap_or_else(|| {
                        identities.intern(&format!("side_table::service#{}", service_id.get()))
                    });
                let parents = service_decl_info
                    .map(|info| info.parents.clone())
                    .unwrap_or_default();
                for &parent_id in &parents {
                    if !service_queue.contains(&parent_id) {
                        service_queue.push(parent_id);
                    }
                }
                elaboration
                    .module
                    .interfaces
                    .services
                    .push(terminal_psi::ServiceDeclaration {
                        id: service_id,
                        identity,
                        parents,
                    });
                let core_revision = service_decl_info.and_then(|info| info.core_revision);
                let is_build_companion = service_decl_info.is_some_and(|info| info.build_companion);
                if let Some(name) = service_name
                    && (package_owner.is_some() || core_revision.is_some() || is_build_companion)
                {
                    use application_identity::type_identity::encoding::{
                        CoordinateTag, atom, byte_atom, compound,
                    };
                    use application_identity::type_identity::vocabulary::{NameForm, OwnerForm};
                    let declaration_id = match (package_owner, core_revision) {
                        (Some(package), _) => {
                            let decl_str = compound(
                                NameForm::Nominal,
                                [
                                    byte_atom(OwnerForm::Package, &package.digest()),
                                    atom(CoordinateTag::Path, name),
                                ],
                            );
                            identities.intern(&decl_str)
                        }
                        (None, Some(digest)) => {
                            let decl_str = compound(
                                NameForm::Nominal,
                                [
                                    byte_atom(OwnerForm::ToolchainSource, &digest),
                                    atom(CoordinateTag::Path, name),
                                ],
                            );
                            identities.intern(&decl_str)
                        }
                        (None, None) => identities.intern(name),
                    };
                    let app_text = identities.text(identity).unwrap_or(name).to_owned();
                    if !elaboration
                        .module
                        .interfaces
                        .service_schemas
                        .iter()
                        .any(|schema| {
                            schema.declaration == declaration_id && schema.application == identity
                        })
                    {
                        let mut surface = service_surface::ServiceSurface::default();
                        let app_surface_id = surface.identities.intern(&app_text);
                        let trait_name_id = surface.identities.intern(name);
                        surface.trait_name = trait_name_id;
                        surface.trait_package_identity = package_owner;
                        surface.receiver_applications.push(
                            service_surface::ServiceReceiverApplication {
                                application: app_surface_id,
                                trait_name: trait_name_id,
                                trait_package_identity: package_owner,
                                argument_identities: Vec::new(),
                                lifetime_argument_identities: Vec::new(),
                                requirement_identities: Vec::new(),
                            },
                        );
                        elaboration.module.interfaces.service_schemas.push(
                            terminal_psi::TerminalServiceSchema {
                                declaration: declaration_id,
                                application: identity,
                                surface: std::sync::Arc::new(surface),
                            },
                        );
                    }
                }
            }
        }
    }
    elaboration
        .module
        .interfaces
        .services
        .sort_unstable_by_key(|decl| decl.id);
    // Close service parent lists transitively (`WallClock -> ExtendedClock -> BaseClock`)
    // so Psi foundation validation sees the complete ancestor closure.
    loop {
        let mut changed = false;
        let snapshot: Vec<(
            semantic_vocabulary::ServiceId,
            Vec<semantic_vocabulary::ServiceId>,
        )> = elaboration
            .module
            .interfaces
            .services
            .iter()
            .map(|decl| (decl.id, decl.parents.clone()))
            .collect();
        for decl in &mut elaboration.module.interfaces.services {
            let mut added = Vec::new();
            for &parent in &decl.parents {
                if let Some((_, ancestors)) = snapshot.iter().find(|(id, _)| *id == parent) {
                    for &ancestor in ancestors {
                        if ancestor != decl.id
                            && !decl.parents.contains(&ancestor)
                            && !added.contains(&ancestor)
                        {
                            added.push(ancestor);
                        }
                    }
                }
            }
            if !added.is_empty() {
                decl.parents.extend(added);
                decl.parents.sort_unstable();
                decl.parents.dedup();
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    // The callable identity includes the dispatch policy. Identify a primitive
    // by the original, authenticated declaration and its checked scalar types.
    let mut float_boundaries: Vec<(usize, numerics::intrinsics::NumericIntrinsic)> = Vec::new();
    for (index, boundary) in elaboration
        .module
        .interfaces
        .boundary_machines
        .iter()
        .enumerate()
    {
        if boundary.numeric_intrinsic.is_some() {
            continue;
        }
        let Some(source) = detached.boundaries.row(boundary.id) else {
            continue;
        };
        let Some(&(_, declaration)) = detached
            .numeric_boundaries
            .iter()
            .find(|(id, _)| *id == boundary.id)
        else {
            continue;
        };
        // The module's domain identities are not published yet. Read the
        // selected overload's policy from its resolved result type.
        let result_policy = source
            .signature
            .result
            .and_then(|result| result.qualification().policy);
        if let Some(meaning) =
            resolve_side_table_numeric_intrinsic(result_policy, declaration, boundary)
        {
            float_boundaries.push((index, meaning));
        }
    }
    for (index, meaning) in float_boundaries {
        let boundary = &mut elaboration.module.interfaces.boundary_machines[index];
        let saved_result_qualifications = match &boundary.result {
            terminal_psi::BoundaryMachineResult::Scalar(qualified) => {
                Some(qualified.qualifications)
            }
            _ => None,
        };
        if terminal_semantics::numeric_primitives::populate_canonical_boundary(
            meaning,
            boundary,
            &mut identities,
        )
        .is_ok()
            && let Some(qual) = saved_result_qualifications
            && qual != semantic_vocabulary::ScalarQualificationSetId::ZERO
            && let terminal_psi::BoundaryMachineResult::Scalar(ref mut qualified) = boundary.result
        {
            qualified.qualifications = qual;
        }
    }
    queue_checked_numeric(detached, elaboration, &mut identities)
        .map_err(|reason| Unserved::Declaration(reason).at_machine(entry))?;
    attach_side_table_hosted_process_exit_primitive(
        detached,
        &mut elaboration.module,
        &mut identities,
    );
    access::publish_conformers(
        &pre.conformers,
        &mut elaboration.module,
        &mut identities,
        domains,
    )?;
    elaboration.module.identities = identities.build();
    views::publish(
        detached,
        &pre.views,
        entry,
        signatures,
        &mut elaboration.module,
    )?;
    // The initial outcome predates assembly and boundary reach propagation.
    // Publish the final inferred entry row for closed roots. Open installation
    // dependencies retain their separate bounds.
    if let Some(terminal_psi::TargetMachineCallable::Machine(root)) = elaboration.module.entry
        && elaboration
            .module
            .interfaces
            .root_service_reach
            .installation_dependencies
            .is_empty()
        && let Some(machine_pos) = elaboration.module.machine_position(root)
        && elaboration.module.machines[machine_pos]
            .declared_service_reach
            .is_none()
    {
        elaboration
            .module
            .interfaces
            .root_service_reach
            .concrete
            .clone_from(&elaboration.module.machines[machine_pos].published_service_ceiling);
    }
    elaboration.module.execution.callables.machine_envelopes = machine_envelopes.into_values();
    publish_boundary_declaration_contracts(&mut elaboration.module)?;
    Ok(())
}

/// Boundary facts are fixed. Resolve direct edges once and propagate the two
/// independent sets to their least fixed points, preserving authored limits.
pub(in crate::side_table_lowering) fn propagate_boundary_services(
    module: &mut terminal_psi::TerminalModule,
    updated_reach: bool,
    derived_invokes: &arena::IdSet<MachineId>,
) {
    fn merge(
        target: &mut Vec<semantic_vocabulary::ServiceId>,
        source: &[semantic_vocabulary::ServiceId],
    ) -> bool {
        if source.iter().all(|service| target.contains(service)) {
            return false;
        }
        target.extend_from_slice(source);
        target.sort_unstable();
        target.dedup();
        true
    }
    let mut edges = Vec::new();
    for slot in 0..module.machines.len() {
        let machine = &module.machines[slot];
        let reach = updated_reach && machine.declared_service_reach.is_none();
        let invokes = derived_invokes.contains(machine.id);
        if !reach && !invokes {
            continue;
        }
        let mut services = Vec::new();
        let mut entries = Vec::new();
        let mut record = |callee| {
            if let Some(target) = module.machine_position(callee)
                && slot != target
            {
                edges.push((slot, target, reach, invokes));
            }
        };
        for block in &machine.blocks {
            for operation in &block.operations {
                if let Some(callee) = operation.kind.direct_callee() {
                    record(callee);
                } else if let terminal_psi::OperationKind::BoundaryCall { boundary, .. } =
                    &operation.kind
                    && let Some(row) = module.boundary_machine(*boundary)
                {
                    if reach {
                        services.extend_from_slice(&row.published_service_ceiling);
                    }
                    if invokes {
                        entries.extend_from_slice(&row.published_synchronous_entries);
                    }
                }
            }
            if let terminal_psi::Terminator::InvokeNoNormal { callee, .. } = &block.terminator {
                record(*callee);
            } else if reach
                && let terminal_psi::Terminator::ExternalCompletion { boundary, .. } =
                    &block.terminator
                && let Some(row) = module.boundary_machine(*boundary)
            {
                // External completion has no synchronous return.
                services.extend_from_slice(&row.published_service_ceiling);
            }
        }
        let machine = &mut module.machines[slot];
        merge(&mut machine.published_service_ceiling, &services);
        merge(&mut machine.published_synchronous_entries, &entries);
    }
    loop {
        let mut changed = false;
        for &(slot, target, reach, invokes) in &edges {
            let [caller, callee] = module
                .machines
                .get_disjoint_mut([slot, target])
                .expect("distinct slots in the fixed machine catalog");
            if reach {
                changed |= merge(
                    &mut caller.published_service_ceiling,
                    &callee.published_service_ceiling,
                );
            }
            if invokes {
                changed |= merge(
                    &mut caller.published_synchronous_entries,
                    &callee.published_synchronous_entries,
                );
            }
        }
        if !changed {
            break;
        }
    }
}
