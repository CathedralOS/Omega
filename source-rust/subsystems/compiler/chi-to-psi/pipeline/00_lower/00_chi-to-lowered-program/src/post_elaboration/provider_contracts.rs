// Provider contract synthesis, schema identity resolution, and calling-policy attachment.

use super::*;

pub(super) fn provider_contract(
    elaboration: &Elaboration,
    boundary_id: semantic_vocabulary::BoundaryMachineId,
) -> Result<
    (
        terminal_check_tables::contracts::CallableHeader,
        terminal_check_tables::contracts::StaticCallableEnvelope,
    ),
    &'static str,
> {
    let boundary = elaboration
        .module
        .boundary_machine(boundary_id)
        .ok_or("provider method lost its lowered boundary")?;
    let scalar_parameters: Vec<terminal_psi::ValueDeclaration> = boundary
        .scalar_parameters
        .iter()
        .enumerate()
        .map(|(index, &scalar_type)| terminal_psi::ValueDeclaration {
            id: semantic_vocabulary::ValueId::new((index as u64) + 1).expect("nonzero value id"),
            scalar_type,
            qualifications: semantic_vocabulary::ScalarQualificationSetId::ZERO,
            secrecy: boundary.scalar_parameter_secrecy(index),
        })
        .collect();
    let result = match &boundary.result {
        terminal_psi::BoundaryMachineResult::Unit => terminal_psi::TerminalMachineResult::Unit,
        terminal_psi::BoundaryMachineResult::Scalar(qualified_scalar) => {
            terminal_psi::TerminalMachineResult::Scalar(terminal_psi::ValueDeclaration {
                id: semantic_vocabulary::ValueId::new((scalar_parameters.len() as u64) + 1)
                    .expect("nonzero result value id"),
                scalar_type: qualified_scalar.scalar_type,
                qualifications: qualified_scalar.qualifications,
                secrecy: qualified_scalar.secrecy,
            })
        }
        terminal_psi::BoundaryMachineResult::Structural(structural) => {
            terminal_psi::TerminalMachineResult::Structural(
                terminal_psi::StructuralResultDeclaration {
                    place: semantic_vocabulary::PlaceId::new(
                        (boundary.structural_parameters.len() as u64) + 1,
                    )
                    .expect("nonzero result place id"),
                    structural_type: structural.structural_type,
                    multiplicity: structural.multiplicity,
                    qualifications: (structural.qualifications.clone()).into(),
                    projected_qualifications: (structural.projected_qualifications.clone()).into(),
                    reference_sources: terminal_psi::ThinList::new(),
                },
            )
        }
    };
    let mut ensures: Vec<terminal_psi::ContractClause> = boundary
        .scalar_ensures
        .iter()
        .enumerate()
        .map(|(index, proposition)| terminal_psi::ContractClause {
            obligation: semantic_vocabulary::ObligationId::new((index as u64) + 1)
                .expect("nonzero obligation id"),
            proposition: proposition.clone(),
        })
        .collect();
    for guarantee in &boundary.content_guarantees {
        if let terminal_psi::BoundaryContentGuarantee::Conservation(conservation) = guarantee {
            let next_id = (ensures.len() as u64) + 1;
            ensures.push(terminal_psi::ContractClause {
                obligation: semantic_vocabulary::ObligationId::new(next_id)
                    .expect("nonzero obligation id"),
                proposition: semantic_vocabulary::Proposition::ContentConservation(
                    conservation.conservation.clone(),
                ),
            });
        }
    }
    let proof = terminal_psi::MachineContract {
        id: semantic_vocabulary::ContractId::new(1).expect("nonzero contract id"),
        declaration: None,
        selected_application: Default::default(),
        parameters: scalar_parameters.clone(),
        parameter_order: boundary.parameter_order.clone(),
        structural_parameters: boundary.structural_parameters.clone(),
        result: result.clone(),
        result_lifetimes: None,
        entry_claims: Vec::new(),
        declared_service_reach: None,
        declared_synchronous_entries: None,
        declared_crash_routes: None,
        declared_suspension: None,
        declared_blocking: None,
        declared_must_suspend: false,
        declared_must_block: false,
        declared_must_crash: false,
        published_may_suspend: boundary
            .declaration
            .as_ref()
            .is_some_and(|decl| decl.source.published_may_suspend),
        published_may_block: boundary
            .declaration
            .as_ref()
            .is_some_and(|decl| decl.source.published_may_block),
        closed_reach_application: Default::default(),
        published_service_ceiling: boundary.published_service_ceiling.clone(),
        published_synchronous_entries: boundary.published_synchronous_entries.clone(),
        published_writes: None,
        termination: if boundary.unconditional_termination {
            semantic_vocabulary::Termination::Terminates
        } else {
            semantic_vocabulary::Termination::NoGuarantee
        },
        content_entry_claims: Vec::new(),
        crash_routes: boundary.crash_routes.clone(),
        erased_scalar_formals: Vec::new(),
        erased_proof_formals: Vec::new(),
        membership_requires: boundary.membership_requires.clone(),
        membership_ensures: boundary.membership_ensures.clone(),
        termination_premises: Vec::new(),
        requires: boundary.scalar_requires.clone(),
        source_checked_requires: Vec::new(),
        ensures,
        outcome_specific_ensures: Vec::new(),
    };
    let required = terminal_check_tables::contracts::CallableHeader {
        scalar_parameters,
        parameter_order: boundary.parameter_order.clone(),
        structural_parameters: boundary.structural_parameters.clone(),
        result,
        proof,
        crash_policy: semantic_vocabulary::CallableCrashPolicy::Closed,
    };
    let invocations = elaboration
        .module
        .execution
        .callables
        .boundary_envelope(boundary_id)
        .map(|envelope| envelope.invocations.clone())
        .unwrap_or_else(|| {
            boundary
                .published_synchronous_entries
                .iter()
                .copied()
                .map(terminal_psi::TerminalCallableInvocation::Service)
                .collect()
        });
    let envelope = terminal_check_tables::contracts::StaticCallableEnvelope {
        service_reach: terminal_check_tables::contracts::StaticServiceCeiling::Closed(
            boundary.published_service_ceiling.clone(),
        ),
        invocations,
        suspends: boundary
            .declaration
            .as_ref()
            .is_some_and(|decl| decl.source.published_may_suspend),
        blocks: boundary
            .declaration
            .as_ref()
            .is_some_and(|decl| decl.source.published_may_block),
        termination: if boundary.unconditional_termination {
            terminal_psi::TerminalCallableTermination::Terminates {
                premises: Vec::new(),
            }
        } else {
            terminal_psi::TerminalCallableTermination::NotGuaranteed
        },
    };
    Ok((required, envelope))
}

pub fn attach_provider_contracts(
    elaboration: &mut Elaboration,
    selections: &[SideTableProviderSelectionInput<'_>],
) -> Result<(), &'static str> {
    if selections.is_empty() {
        return Ok(());
    }
    let boundary_memberships: Vec<(
        semantic_vocabulary::BoundaryMachineId,
        Vec<service_surface::ServiceDomainMembership>,
    )> = elaboration
        .module
        .interfaces
        .boundary_machines
        .iter()
        .filter(|boundary| {
            !boundary.membership_requires.is_empty() || !boundary.membership_ensures.is_empty()
        })
        .filter_map(|boundary| {
            terminal_semantics::service_memberships(&elaboration.module, boundary)
                .ok()
                .map(|memberships| (boundary.id, memberships))
        })
        .collect();
    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();

    // Repeated target selections of one conformance share a declaration.
    // Different modules can also give distinct conformances the same name.
    let mut providers: Vec<_> = selections
        .iter()
        .map(|selection| (selection.provider_name, selection.conformance_symbol_id))
        .collect();
    providers.sort_unstable();
    providers.dedup();
    for selection in selections {
        if selection.schema_name.is_empty()
            || selection.provider_name.is_empty()
            || selection.methods.is_empty()
        {
            continue;
        }
        if selection.selected && selection.target_name.is_empty() {
            continue;
        }
        let (
            owning_service_text,
            schema_application_text,
            schema_application,
            existing_by_application,
            schema_declaration,
        ) = resolve_selection_schema_identities(elaboration, &mut identities, selection);
        let needs_schema = match existing_by_application {
            Some(index) => elaboration.module.interfaces.service_schemas[index]
                .surface
                .methods
                .is_empty(),
            None => !elaboration
                .module
                .interfaces
                .service_schemas
                .iter()
                .any(|row| {
                    row.declaration == schema_declaration && row.application == schema_application
                }),
        };
        if (selection.selected || selection.exported) && needs_schema {
            let mut surface = service_surface::ServiceSurface::default();
            let trait_name = surface.identities.intern(selection.schema_name);
            surface.trait_name = trait_name;
            surface.trait_package_identity = selection.package;
            for method in selection.methods {
                let req_id = surface.identities.intern(method.requirement_name);
                if surface
                    .methods
                    .iter()
                    .any(|method| method.requirement_identity == req_id)
                {
                    continue;
                }
                let parameter_type_identities: Vec<_> = method
                    .parameter_types
                    .iter()
                    .map(|param| surface.identities.intern(param))
                    .collect();
                let declared_type_signature =
                    declared_service_signature(method.parameter_types, method.result_type)?;
                let result_type_identity = method
                    .result_type
                    .map(|name| surface.identities.intern(name))
                    .unwrap_or_default();
                let matched_boundary = match method.boundary_id {
                    Some(target_boundary_id) => terminal_psi::find_boundary_machine(
                        &elaboration.module.interfaces.boundary_machines,
                        target_boundary_id,
                    ),
                    None => elaboration
                        .module
                        .interfaces
                        .boundary_machines
                        .iter()
                        .find(|row| identities.text(row.identity) == Some(method.requirement_name)),
                };
                if matched_boundary.is_none()
                    && selection
                        .methods
                        .iter()
                        .any(|method| method.boundary_id.is_some())
                {
                    continue;
                }
                let domain_memberships = matched_boundary
                    .and_then(|boundary| {
                        boundary_memberships
                            .iter()
                            .find(|(id, _)| *id == boundary.id)
                            .map(|(_, memberships)| memberships.clone())
                    })
                    .unwrap_or_default();
                let (
                    service_reach,
                    synchronous_invocations,
                    may_suspend,
                    may_block,
                    terminates_guarantee,
                    completion,
                ) = if let Some(boundary) = matched_boundary {
                    let resolve_service_name = |service_id: semantic_vocabulary::ServiceId| {
                        elaboration
                            .module
                            .service(service_id)
                            .and_then(|service| identities.text(service.identity))
                            .map(Box::<str>::from)
                    };
                    let mut reach: Vec<Box<str>> = boundary
                        .published_service_ceiling
                        .iter()
                        .copied()
                        .map(|service| {
                            resolve_service_name(service).ok_or("unknown service in provider reach")
                        })
                        .collect::<Result<_, _>>()?;
                    reach.sort_unstable();
                    let mut invokes = elaboration
                        .module
                        .execution
                        .callables
                        .boundary_envelope(boundary.id)
                        .ok_or("provider requirement has no callable envelope")?
                        .invocations
                        .iter()
                        .map(|entry| {
                            entry.try_map_service(|service| {
                                resolve_service_name(*service)
                                    .ok_or("unknown invoked service in provider requirement")
                            })
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    // Boundary envelopes are ordered by ServiceId, which need not match
                    // lexicographical service-identity order required by ServiceSurface.
                    invokes.sort_unstable();
                    invokes.dedup();
                    let suspends = boundary
                        .declaration
                        .as_ref()
                        .is_some_and(|decl| decl.source.published_may_suspend);
                    let blocks = boundary
                        .declaration
                        .as_ref()
                        .is_some_and(|decl| decl.source.published_may_block);
                    (
                        reach,
                        invokes,
                        suspends,
                        blocks,
                        boundary.unconditional_termination,
                        boundary.completion,
                    )
                } else {
                    (
                        Vec::new(),
                        Vec::new(),
                        false,
                        false,
                        false,
                        semantic_vocabulary::BoundaryCompletion::NormalReturn,
                    )
                };
                surface.methods.push(service_surface::ServiceMethod {
                    name: Box::from(method.method_name),
                    requirement_owner: Box::from(method.requirement_owner),
                    requirement_owner_package_identity: surface.trait_package_identity,
                    requirement_identity: req_id,
                    parameter_count: method.parameter_types.len(),
                    has_result: method.result_type.is_some(),
                    parameter_type_identities,
                    result_type_identity,
                    declared_type_signature,
                    domain_memberships,
                    service_reach,
                    synchronous_invocations,
                    may_suspend,
                    may_block,
                    terminates_guarantee,
                    completion,
                    ..Default::default()
                });
            }
            let mut surface = complete_receiver(surface)?;
            if let Some(root_app) = surface.receiver_applications.first_mut() {
                let receiver_app = owning_service_text
                    .as_deref()
                    .unwrap_or(&schema_application_text);
                root_app.application = surface.identities.intern(receiver_app);
            }
            if let Some(index) = existing_by_application {
                let existing_package = elaboration.module.interfaces.service_schemas[index]
                    .surface
                    .trait_package_identity;
                surface.trait_package_identity = existing_package;
                for method in &mut surface.methods {
                    method.requirement_owner_package_identity = existing_package;
                }
                for row in &mut surface.receiver_applications {
                    row.trait_package_identity = existing_package;
                }
                elaboration.module.interfaces.service_schemas[index].surface =
                    std::sync::Arc::new(surface);
            } else {
                elaboration.module.interfaces.service_schemas.push(
                    terminal_psi::TerminalServiceSchema {
                        declaration: schema_declaration,
                        application: schema_application,
                        surface: std::sync::Arc::new(surface),
                    },
                );
            }
        }

        let name = selection.provider_name;
        let first = providers.partition_point(|&(provider, _)| provider < name);
        let provider_declaration = if providers.get(first + 1).is_some_and(|row| row.0 == name) {
            identities.intern(&format!(
                "side_table::provider::{name}#{}",
                selection.conformance_symbol_id
            ))
        } else {
            identities.intern(&format!("side_table::provider::{name}"))
        };
        let provider_identity = identities.intern(selection.provider_name);
        if selection.selected
            && !elaboration
                .module
                .interfaces
                .provider_selections
                .iter()
                .any(|row| {
                    row.target.as_ref() == selection.target_name
                        && row.schema_declaration == schema_declaration
                        && row.schema_application == schema_application
                })
        {
            elaboration.module.interfaces.provider_selections.push(
                terminal_psi::TerminalProviderSelection {
                    target: selection.target_name.into(),
                    composition_mode: selection.composition_mode,
                    schema_declaration,
                    schema_application,
                    provider_declaration,
                    provider_identity,
                    provider_application: selection
                        .provider_application
                        .map(|app| identities.intern(app)),
                    provider_package: selection.package,
                    provider_custody: selection.custody,
                },
            );
        }

        if selection.exported {
            let mut members = selection
                .methods
                .iter()
                .filter_map(|method| {
                    method
                        .boundary_id
                        .map(|boundary| terminal_psi::ProviderExportMember {
                            boundary,
                            machine: method.candidate_machine,
                        })
                })
                .collect::<Vec<_>>();
            members.sort_unstable();
            let existing = elaboration
                .module
                .interfaces
                .provider_exports
                .iter()
                .find(|row| {
                    row.schema_declaration == schema_declaration
                        && row.schema_application == schema_application
                });
            if let Some(existing) = existing {
                if existing.provider_declaration != provider_declaration
                    || existing.provider_identity != provider_identity
                    || existing.members != members
                {
                    return Err("conflicting exported providers for one closed schema");
                }
            } else {
                elaboration.module.interfaces.provider_exports.push(
                    terminal_psi::TerminalProviderExport {
                        schema_declaration,
                        schema_application,
                        provider_declaration,
                        provider_identity,
                        members,
                    },
                );
                elaboration
                    .module
                    .interfaces
                    .provider_exports
                    .sort_unstable_by_key(|row| (row.schema_declaration, row.schema_application));
            }
        }

        for method in selection.methods {
            let boundary_id = if let Some(boundary_id) = method.boundary_id {
                if selection.selected
                    && let Some(entry) = method.physical_entry
                {
                    let req_identity = identities.intern(&entry.requirement);
                    if let Some(boundary) = elaboration
                        .module
                        .interfaces
                        .boundary_machines
                        .iter_mut()
                        .find(|row| row.id == boundary_id)
                    {
                        boundary.identity = req_identity;
                        if let Some(decl) = boundary.declaration.as_mut() {
                            decl.source.callable = req_identity;
                            decl.source.semantic_declaration = req_identity;
                        }
                    }
                }
                boundary_id
            } else if selection.selected
                && let Some(entry) = method.physical_entry
            {
                let Some(candidate_tm) = elaboration
                    .module
                    .machine(method.candidate_machine)
                    .cloned()
                else {
                    continue;
                };
                let service_identity = identities.intern(selection.schema_name);
                let owning_service =
                    if let Some(existing) = elaboration
                        .module
                        .interfaces
                        .services
                        .iter()
                        .find(|row| row.identity == service_identity)
                    {
                        existing.id
                    } else {
                        let next_svc = semantic_vocabulary::ServiceId::new(
                            (elaboration.module.interfaces.services.len() as u64) + 1,
                        )
                        .expect("nonzero service id");
                        elaboration.module.interfaces.services.push(
                            terminal_psi::ServiceDeclaration {
                                id: next_svc,
                                identity: service_identity,
                                parents: Vec::new(),
                            },
                        );
                        next_svc
                    };
                let next_boundary_raw = elaboration
                    .module
                    .interfaces
                    .boundary_machines
                    .iter()
                    .map(|row| row.id.get())
                    .max()
                    .unwrap_or(0)
                    + 1;
                let synth_id = semantic_vocabulary::BoundaryMachineId::new(next_boundary_raw)
                    .expect("nonzero boundary id");
                let req_identity = identities.intern(&entry.requirement);
                let owner_identity = identities.intern(selection.schema_name);
                let scalar_parameters: Vec<_> = candidate_tm
                    .parameters
                    .iter()
                    .map(|parameter| parameter.scalar_type)
                    .collect();
                let scalar_secret_parameters: Vec<u32> = candidate_tm
                    .parameters
                    .iter()
                    .enumerate()
                    .filter_map(|(index, parameter)| {
                        parameter.secrecy.is_secret().then_some(index as u32)
                    })
                    .collect();
                let result = match &candidate_tm.result {
                    terminal_psi::TerminalMachineResult::Unit => {
                        terminal_psi::BoundaryMachineResult::Unit
                    }
                    terminal_psi::TerminalMachineResult::Scalar(value) => {
                        terminal_psi::BoundaryMachineResult::Scalar(
                            semantic_vocabulary::QualifiedScalarType {
                                scalar_type: value.scalar_type,
                                qualifications: value.qualifications,
                                secrecy: value.secrecy,
                            },
                        )
                    }
                    terminal_psi::TerminalMachineResult::Structural(value) => {
                        let multiplicity = elaboration
                            .module
                            .structural_type(value.structural_type)
                            .map(|ty| ty.multiplicity)
                            .unwrap_or(terminal_psi::StructuralMultiplicity::Affine);
                        terminal_psi::BoundaryMachineResult::Structural(
                            terminal_psi::BoundaryStructuralResultDeclaration {
                                structural_type: value.structural_type,
                                multiplicity,
                                qualifications: value.qualifications.to_vec(),
                                projected_qualifications: value.projected_qualifications.to_vec(),
                            },
                        )
                    }
                };
                let declaration = candidate_tm.declaration.as_ref().map(|checked| {
                    let mut source = checked.clone();
                    source.machine = terminal_psi::NominalDeclarationIdentity::new(owner_identity);
                    source.state = terminal_psi::NominalDeclarationIdentity::new(req_identity);
                    source.callable = req_identity;
                    source.semantic_declaration = req_identity;
                    let service_declaration = source.contract;
                    terminal_psi::CheckedBoundaryCallable {
                        service_declaration,
                        execution: terminal_psi::CheckedBoundaryExecution::Provider,
                        method_arguments: Vec::new(),
                        operational_dependencies: None,
                        source,
                    }
                });
                let requires = terminal_psi::StructuralDomainRequirement::declared_roots(
                    &candidate_tm.structural_parameters,
                );
                let candidate_envelope = elaboration
                    .module
                    .execution
                    .callables
                    .machine_envelope(method.candidate_machine)
                    .cloned()
                    .unwrap_or(terminal_psi::TerminalCallableEnvelope {
                        service_reach: Vec::new(),
                        invocations: Vec::new(),
                        suspends: candidate_tm.published_may_suspend,
                        blocks: candidate_tm.published_may_block,
                        termination: terminal_psi::TerminalCallableTermination::NotGuaranteed,
                    });
                let service_reach = candidate_envelope.service_reach.clone();
                let sync_entries: Vec<_> = candidate_envelope
                    .invocations
                    .iter()
                    .filter_map(|inv| match inv {
                        terminal_psi::TerminalCallableInvocation::Service(svc) => Some(*svc),
                        _ => None,
                    })
                    .collect();
                let unconditional_termination = matches!(
                    candidate_envelope.termination,
                    terminal_psi::TerminalCallableTermination::Terminates { ref premises }
                        if premises.is_empty()
                );
                elaboration.module.interfaces.boundary_machines.push(
                    terminal_psi::BoundaryMachineDeclaration {
                        id: synth_id,
                        owner: terminal_psi::NominalDeclarationIdentity::new(owner_identity),
                        identity: req_identity,
                        owning_service: Some(owning_service),
                        kind: semantic_vocabulary::BoundaryRequirementKind::Trait,
                        role: terminal_psi::BoundaryDeclarationRole::Callable,
                        completion: semantic_vocabulary::BoundaryCompletion::NormalReturn,
                        attachment: None,
                        numeric_intrinsic: None,
                        parameter_order: candidate_tm.parameter_order.clone(),
                        scalar_parameters,
                        scalar_secret_parameters,
                        structural_parameters: candidate_tm.structural_parameters.clone(),
                        requires: requires.collect(),
                        normal_qualifications: Vec::new(),
                        scalar_requires: Vec::new(),
                        scalar_ensures: Vec::new(),
                        scalar_domain_requirements: Vec::new(),
                        membership_requires: Vec::new(),
                        membership_ensures: Vec::new(),
                        reference_outputs: Vec::new(),
                        program_local_root_introductions: Vec::new(),
                        content_guarantees: Vec::new(),
                        result,
                        result_lifetimes: Some(Vec::new()),
                        service_reach_is_installation_bound: false,
                        fixed_service_reach: service_reach.clone(),
                        published_service_ceiling: service_reach,
                        published_synchronous_entries: sync_entries,
                        crash_routes: candidate_tm.crash_routes.clone(),
                        unconditional_termination,
                        declaration,
                    },
                );
                elaboration
                    .module
                    .execution
                    .callables
                    .boundary_envelopes
                    .push(Some(terminal_psi::TerminalBoundaryEnvelope {
                        boundary: synth_id,
                        envelope: candidate_envelope,
                    }));
                synth_id
            } else {
                // A declared method can be absent from the reachable Product.
                continue;
            };
            let already_queued = elaboration.static_conformances.iter().any(|question| {
                question.implementation
                    == terminal_check_tables::contracts::StaticImplementation::Machine(
                        method.candidate_machine,
                    )
                    && question.provider.as_ref().is_some_and(|provider| {
                        provider.boundary == boundary_id
                            && provider.declaration.identity() == provider_declaration
                    })
            });
            if already_queued {
                continue;
            }
            let (required, envelope) = provider_contract(elaboration, boundary_id)?;
            let declaration_handle =
                symbols::SymbolHandle::from_parts(selection.conformance_symbol_id.max(1), 1);
            let requirement_handle =
                symbols::SymbolHandle::from_parts(selection.trait_symbol_id.max(1), 1);
            elaboration.static_conformances.push(
                terminal_check_tables::contracts::StaticConformanceQuestion {
                    declaration: declaration_handle,
                    requirement: requirement_handle,
                    application: if method.requirement_owner == selection.schema_name {
                        Box::from(schema_application_text.as_str())
                    } else {
                        Box::from(method.requirement_owner)
                    },
                    implementation: terminal_check_tables::contracts::StaticImplementation::Machine(
                        method.candidate_machine,
                    ),
                    captured_scalars: Vec::new(),
                    required,
                    envelope,
                    provider: Some(terminal_check_tables::contracts::StaticProviderCandidate {
                        boundary: boundary_id,
                        declaration: terminal_psi::NominalDeclarationIdentity::new(
                            provider_declaration,
                        ),
                        provider_identity: Box::from(selection.provider_name),
                        source_requirement: Box::from(method.requirement_name),
                        // Specialized instances share a source declaration. Monomorphic
                        // adapters are identified by their checked callable header.
                        source_candidate: elaboration
                            .module
                            .machine(method.candidate_machine)
                            .and_then(|machine| machine.declaration.as_ref())
                            .and_then(|decl| {
                                identities.text(if decl.specialization.is_some() {
                                    decl.machine.identity()
                                } else {
                                    decl.callable
                                })
                            })
                            .map(Box::from)
                            .unwrap_or_else(|| {
                                format!("{}::{}", selection.provider_name, method.method_name)
                                    .into_boxed_str()
                            }),
                        package: selection.package,
                    }),
                },
            );
        }
    }
    elaboration
        .module
        .interfaces
        .service_schemas
        .sort_unstable_by_key(|row| (row.declaration, row.application));
    elaboration.module.identities = identities.build();
    Ok(())
}

pub(super) fn resolve_selection_schema_identities(
    elaboration: &Elaboration,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
    selection: &SideTableProviderSelectionInput<'_>,
) -> (
    Option<String>,
    String,
    terminal_psi::TerminalIdentityIndex,
    Option<usize>,
    terminal_psi::TerminalIdentityIndex,
) {
    // Only inspect boundaries directly owned by this trait schema; inherited parent-trait
    // boundaries carry the parent's `owning_service` and must not overwrite a child schema's
    // application identity (otherwise selected `Calling<Policy>` requests diverge from the
    // child's `service_schema` and `provider_selection` application).
    let owning_service_text = selection
        .methods
        .iter()
        .filter(|method| method.requirement_owner == selection.schema_name)
        .find_map(|method| {
            let boundary_id = method.boundary_id?;
            let owning_service = terminal_psi::find_boundary_machine(
                &elaboration.module.interfaces.boundary_machines,
                boundary_id,
            )
            .and_then(|row| row.owning_service)?;
            elaboration
                .module
                .service(owning_service)
                .and_then(|service| identities.text(service.identity))
                .map(str::to_owned)
        });
    let schema_application_text = owning_service_text
        .as_deref()
        .or(selection.schema_application)
        .unwrap_or(selection.schema_name)
        .to_owned();
    let schema_application = identities.intern(&schema_application_text);
    let existing_by_application = elaboration
        .module
        .interfaces
        .service_schemas
        .iter()
        .position(|row| {
            row.application == schema_application
                && row.surface.identity_text(row.surface.trait_name) == selection.schema_name
        });
    let schema_declaration = existing_by_application
        .map(|index| elaboration.module.interfaces.service_schemas[index].declaration)
        .unwrap_or_else(|| identities.intern(selection.schema_name));
    (
        owning_service_text,
        schema_application_text,
        schema_application,
        existing_by_application,
        schema_declaration,
    )
}

pub fn attach_provider_policies(
    elaboration: &mut Elaboration,
    selections: &[SideTableProviderSelectionInput<'_>],
    native_boundaries: &[semantic_vocabulary::BoundaryMachineId],
) -> Result<(), &'static str> {
    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    let mut updated_calling = false;
    // Attach selected custom calling policies before default ABI fallbacks so an unselected
    // conformance appearing earlier in `selections` cannot pre-populate a default-eligible ABI
    // on a shared inherited boundary.
    for selection in selections {
        if selection.selected
            && let Some(policy_machine) = selection.calling_policy
        {
            let (_, schema_application_text, schema_application, _, _) =
                resolve_selection_schema_identities(elaboration, &mut identities, selection);
            let schema_declaration = identities.intern(selection.schema_name);
            let policy = terminal_psi::TargetMachineCallable::Machine(policy_machine);
            let policy_declaration = elaboration
                .module
                .scalars
                .scalar_applications
                .proof_scope
                .callable_declaration(policy)
                .ok_or("calling policy lost its plan proof declaration")?;
            let mut signature_ids = Vec::new();
            for method in selection.methods {
                let Some(boundary_id) = method.boundary_id else {
                    continue;
                };
                if let Some(existing) = elaboration
                    .module
                    .interfaces
                    .calling_signatures
                    .iter()
                    .find(|row| row.boundary == boundary_id)
                {
                    if let Ok(abi_id) = existing.application
                        && !signature_ids.contains(&abi_id)
                    {
                        signature_ids.push(abi_id);
                    }
                    continue;
                }
                let abi_id = semantic_vocabulary::CallingSignatureId::for_application(
                    method.requirement_name,
                    &schema_application_text,
                    std::iter::empty::<(u32, semantic_vocabulary::CallingOperandKind, &str)>(),
                );
                if !elaboration
                    .module
                    .interfaces
                    .calling_abi_signatures
                    .iter()
                    .any(|row| row.id == abi_id)
                {
                    let boundary_declaration = elaboration
                        .module
                        .boundary_machine(boundary_id)
                        .ok_or("calling policy method lost its lowered boundary")?
                        .clone();
                    let abi_storage = build_calling_abi_storage_from_boundary(
                        &mut elaboration.module,
                        &mut identities,
                        &boundary_declaration,
                    )?;
                    let requirement_identity = identities.intern(method.requirement_name);
                    elaboration.module.interfaces.calling_abi_signatures.push(
                        terminal_psi::CallingAbiDeclaration {
                            id: abi_id,
                            requirement_identity,
                            declaring_application: schema_application,
                            operands: Vec::new(),
                            formals: Vec::new(),
                            default_eligible: false,
                            physical_owner: Ok(
                                semantic_vocabulary::CallingDeclarationOwner::TopLevelRequirement,
                            ),
                            storage: Ok(abi_storage),
                        },
                    );
                }
                elaboration.module.interfaces.calling_signatures.push(
                    terminal_psi::CallingSignatureDeclaration {
                        boundary: boundary_id,
                        application: Ok(abi_id),
                    },
                );
                signature_ids.push(abi_id);
                updated_calling = true;
            }
            if !signature_ids.is_empty()
                && !elaboration
                    .calling_policy_requests
                    .iter()
                    .any(|row| row.request.declaration.as_ref().ok() == Some(&schema_declaration))
            {
                signature_ids.sort_unstable();
                signature_ids.dedup();
                elaboration.calling_policy_requests.push(
                    terminal_check_tables::program::LoweredCallingPolicyRequest {
                        origin: selection.calling_origin.clone(),
                        request: terminal_psi::CallingPolicyRequest {
                            declaration: Ok(schema_declaration),
                            display_name: selection.schema_name.into(),
                            instances: Ok(vec![terminal_psi::CallingPolicyInstance {
                                declaring_application: schema_application,
                                policy_declaration: Ok(policy_declaration),
                                policy: Ok(policy),
                                signatures: Ok(signature_ids),
                            }]),
                        },
                    },
                );
            }
        }
    }
    for selection in selections {
        if (!selection.selected
            || selection.exported
            || selection.package.is_some()
            || selection.composition_mode
                == semantic_vocabulary::source_selections::CompositionMode::Independent)
            && selection.calling_policy.is_none()
        {
            // Native publication owns its complete ABI, including static operands
            // and callback binders. Only other boundaries need the fallback.
            for method in selection.methods {
                let Some(boundary) = method
                    .boundary_id
                    .filter(|boundary| !native_boundaries.contains(boundary))
                else {
                    continue;
                };
                let owner = method
                    .physical_entry
                    .filter(|_| selection.selected)
                    .map_or_else(
                        || {
                            selection
                                .schema_application
                                .unwrap_or(selection.schema_name)
                        },
                        |entry| entry.owner.as_ref(),
                    );
                ensure_default_calling_abi(
                    &mut elaboration.module,
                    &mut identities,
                    boundary,
                    owner,
                    &mut updated_calling,
                )?;
            }
        }
    }
    if updated_calling {
        elaboration
            .module
            .interfaces
            .calling_abi_signatures
            .sort_unstable_by_key(|row| row.id);
        elaboration
            .module
            .interfaces
            .calling_signatures
            .sort_unstable_by_key(|row| row.boundary);
    }
    elaboration.module.identities = identities.build();
    Ok(())
}

pub(super) fn ensure_boundary_scalar_storage(
    module: &mut terminal_psi::TerminalModule,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
    scalar: semantic_vocabulary::ScalarType,
    missing_error: &'static str,
) -> Result<semantic_vocabulary::StructuralTypeId, &'static str> {
    let scalar_name = match scalar {
        semantic_vocabulary::ScalarType::Callable(contract_id) => {
            let identity = module
                .execution
                .callables
                .contract(contract_id)
                .ok_or(missing_error)?
                .identity;
            identities.text(identity).ok_or(missing_error)?.to_owned()
        }
        _ => terminal_semantics::calls::owned_activation::scalar_identity(scalar)
            .ok_or(missing_error)?,
    };
    Ok(chi_internal::handoff::ensure_side_table_structural_scalar(
        &mut module.types.structural_types,
        identities,
        scalar,
        &scalar_name,
    ))
}

pub fn build_calling_abi_storage_from_boundary(
    module: &mut terminal_psi::TerminalModule,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
) -> Result<terminal_psi::CallingAbiStorage, &'static str> {
    use semantic_vocabulary::NativeParameterId;
    use terminal_psi::{
        BoundaryMachineResult, BoundaryParameterKind, CallingAbiParameter, CallingAbiStorage,
        CallingRuntimeFormal, CallingSignatureTelescope, StructuralAccess,
    };
    let parameter_order = boundary.parameter_order.clone();
    let scalar_parameters = boundary.scalar_parameters.clone();
    let structural_parameters = boundary.structural_parameters.clone();
    let result = boundary.result.clone();
    let mut scalar_iter = scalar_parameters.into_iter();
    let mut structural_iter = structural_parameters.into_iter();
    let mut abi_parameters = Vec::with_capacity(parameter_order.len());
    let mut abi_formals = Vec::with_capacity(parameter_order.len());

    for (parameter_index, kind) in parameter_order.iter().enumerate() {
        match kind {
            BoundaryParameterKind::Scalar => {
                let Some(scalar) = scalar_iter.next() else {
                    return Err("native requirement lost ABI storage");
                };
                let structural_type = ensure_boundary_scalar_storage(
                    module,
                    identities,
                    scalar,
                    "missing native scalar type",
                )?;
                abi_parameters.push(CallingAbiParameter {
                    structural_type,
                    callback_backing: Some(structural_type),
                    access: StructuralAccess::Owned,
                });
            }
            BoundaryParameterKind::Structural => {
                let Some(parameter) = structural_iter.next() else {
                    return Err("native requirement lost ABI storage");
                };
                abi_parameters.push(CallingAbiParameter {
                    structural_type: parameter.structural_type,
                    callback_backing: Some(parameter.structural_type),
                    access: parameter.access,
                });
            }
        }
        abi_formals.push(CallingRuntimeFormal {
            identity: NativeParameterId::new((parameter_index as u64) + 1)
                .expect("nonzero native parameter id"),
            native_ordinal: parameter_index as u32,
        });
    }
    if scalar_iter.next().is_some() || structural_iter.next().is_some() {
        return Err("unclaimed native parameter storage");
    }
    let abi_result = match result {
        BoundaryMachineResult::Unit => None,
        BoundaryMachineResult::Scalar(qualified) => Some(ensure_boundary_scalar_storage(
            module,
            identities,
            qualified.scalar_type,
            "missing native scalar result",
        )?),
        BoundaryMachineResult::Structural(structural) => Some(structural.structural_type),
    };
    Ok(CallingAbiStorage {
        parameters: abi_parameters,
        result: abi_result,
        telescope: CallingSignatureTelescope {
            parameters: abi_formals,
            binders: Vec::new(),
            direct_callbacks: Vec::new(),
        },
    })
}

pub fn ensure_default_calling_abi(
    module: &mut terminal_psi::TerminalModule,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
    boundary: semantic_vocabulary::BoundaryMachineId,
    owner_name: &str,
    updated_calling: &mut bool,
) -> Result<(), &'static str> {
    if module
        .interfaces
        .calling_signatures
        .iter()
        .any(|row| row.boundary == boundary)
    {
        return Ok(());
    }
    let boundary_row =
        terminal_psi::find_boundary_machine(&module.interfaces.boundary_machines, boundary)
            .ok_or("default calling convention lost its boundary")?;
    let snapshot = boundary_row.clone();
    append_default_calling_abi(module, identities, &snapshot, owner_name, |module, id| {
        !module
            .interfaces
            .calling_abi_signatures
            .iter()
            .any(|row| row.id == id)
    })?;
    *updated_calling = true;
    Ok(())
}

pub(super) fn append_default_calling_abi(
    module: &mut terminal_psi::TerminalModule,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
    boundary_snapshot: &terminal_psi::BoundaryMachineDeclaration,
    owner_name: &str,
    needs_abi: impl FnOnce(
        &terminal_psi::TerminalModule,
        semantic_vocabulary::CallingSignatureId,
    ) -> bool,
) -> Result<(), &'static str> {
    let boundary = boundary_snapshot.id;
    let requirement_text = identities
        .text(boundary_snapshot.identity)
        .filter(|text| !text.is_empty())
        .ok_or("default calling convention lost its requirement identity")?
        .to_owned();
    let declaring_owner = owner_name;
    let abi_id = semantic_vocabulary::CallingSignatureId::for_application(
        &requirement_text,
        declaring_owner,
        std::iter::empty::<(u32, semantic_vocabulary::CallingOperandKind, &str)>(),
    );
    if needs_abi(module, abi_id) {
        let storage =
            build_calling_abi_storage_from_boundary(module, identities, boundary_snapshot)?;
        let requirement_identity = identities.intern(&requirement_text);
        let declaring_application = identities.intern(declaring_owner);
        module
            .interfaces
            .calling_abi_signatures
            .push(terminal_psi::CallingAbiDeclaration {
                id: abi_id,
                requirement_identity,
                declaring_application,
                operands: Vec::new(),
                formals: Vec::new(),
                default_eligible: true,
                physical_owner: Ok(
                    semantic_vocabulary::CallingDeclarationOwner::TopLevelRequirement,
                ),
                storage: Ok(storage),
            });
    }
    module
        .interfaces
        .calling_signatures
        .push(terminal_psi::CallingSignatureDeclaration {
            boundary,
            application: Ok(abi_id),
        });
    Ok(())
}
