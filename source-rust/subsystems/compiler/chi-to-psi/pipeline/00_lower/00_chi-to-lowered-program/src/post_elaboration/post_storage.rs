// Post-storage finalization: provider policies, WebAssembly providers, native
// callback conformances, static callback bounds, and closed-reach applications.

use super::*;
use semantic_vocabulary::{BoundaryMachineId, MachineId, ServiceId};
use std::collections::VecDeque;
use terminal_check_tables::Checked;
use terminal_check_tables::contracts::{
    CallableHeader, StaticCallableEnvelope, StaticConformanceQuestion, StaticImplementation,
    StaticProviderCandidate, StaticServiceCeiling,
};
use terminal_check_tables::program::Elaboration;
use terminal_psi::{
    CheckedMachineSpecialization, ClosedReachApplication, ClosedReachCall,
    ClosedReachMachineBinding, ClosedReachParameter, ContractDependency,
    NominalDeclarationIdentity,
};

pub fn assemble_post_storage(
    pre: PreExtractedPostStorageSources,
    surviving_callback_plans: &VecDeque<CallbackPlan>,
    wasm_members: Vec<WasmProviderMember>,
    provider_selections: Vec<ExtractedProviderSelection>,
    callback_dependencies: CallbackDependencies,
    policy_selections: Vec<OwnedProviderPolicySelection>,
    native_boundaries: Vec<BoundaryMachineId>,
) -> PreExtractedPostStorage {
    let mut surviving_owners = arena::IdSet::new();
    for plan in surviving_callback_plans {
        surviving_owners.insert(plan.owner_machine);
    }
    let mut static_callback_bounds = Vec::new();
    for (owner_machine, bounds) in pre.candidate_static_callback_bounds {
        if surviving_owners.contains(owner_machine) {
            static_callback_bounds.extend(bounds);
        }
    }
    static_callback_bounds.extend(pre.always_static_callback_bounds);

    let mut callback_plans = VecDeque::with_capacity(surviving_callback_plans.len());
    let mut callback_slot_ends = Vec::with_capacity(surviving_callback_plans.len());
    for (owner_machine, plan) in pre.candidate_callback_plans {
        if surviving_owners.contains(owner_machine) {
            if let Some(end) = plan.type_args_end {
                callback_slot_ends.push((owner_machine, end));
            }
            callback_plans.push_back(plan);
        }
    }
    callback_slot_ends.sort_unstable_by_key(|&(machine, _)| machine);

    PreExtractedPostStorage {
        policy_selections,
        native_boundaries,
        wasm_members,
        provider_selections,
        native_callbacks: pre.native_callbacks,
        static_callback_bounds,
        callback_plans,
        callback_slot_ends,
        callback_dependencies,
        boundary_slot_specs: pre.boundary_slot_specs,
    }
}

pub(super) fn attach_owned_provider_policies(
    elaboration: &mut Elaboration,
    selections: &[OwnedProviderPolicySelection],
    native_boundaries: &[BoundaryMachineId],
) -> Result<(), &'static str> {
    let total_methods: usize = selections.iter().map(|sel| sel.methods.len()).sum();
    let mut flat_methods: Vec<SideTableProviderMethodInput<'_>> = Vec::with_capacity(total_methods);
    let mut ranges: Vec<(usize, usize)> = Vec::with_capacity(selections.len());
    let dummy_machine = MachineId::new(1).expect("nonzero machine id");
    for selection in selections {
        let start = flat_methods.len();
        for method in &selection.methods {
            flat_methods.push(SideTableProviderMethodInput {
                physical_entry: method.physical_entry.as_ref(),
                method_name: "",
                requirement_owner: method.requirement_owner.as_ref(),
                requirement_name: method.requirement_name.as_ref(),
                candidate_machine: dummy_machine,
                boundary_id: method.boundary_id,
                parameter_types: &[],
                result_type: None,
            });
        }
        ranges.push((start, flat_methods.len()));
    }
    let borrowed: Vec<SideTableProviderSelectionInput<'_>> = selections
        .iter()
        .zip(ranges.iter())
        .map(|(sel, &(start, end))| SideTableProviderSelectionInput {
            calling_origin: sel.calling_origin.clone(),
            composition_mode: sel.composition_mode,
            target_name: "",
            schema_name: sel.schema_name.as_ref(),
            schema_application: sel.schema_application.as_deref(),
            trait_symbol_id: 0,
            provider_name: "",
            provider_application: None,
            conformance_symbol_id: 0,
            package: sel.package,
            custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody::Missing,
            calling_policy: sel.calling_policy,
            selected: sel.selected,
            exported: sel.exported,
            methods: &flat_methods[start..end],
        })
        .collect();
    attach_provider_policies(elaboration, &borrowed, native_boundaries)
}

pub(super) fn apply_post_storage(
    entry: MachineId,
    elaboration: &mut Elaboration,

    post_storage: PreExtractedPostStorage,
    roots: &SideTableLoweredRoots,
    sources: Option<&SourceOriginMap>,
) -> Checked<()> {
    let unsupported = |reason| Unserved::Declaration(reason).at_machine(entry);
    let PreExtractedPostStorage {
        policy_selections,
        native_boundaries,
        wasm_members,
        provider_selections,
        native_callbacks,
        static_callback_bounds,
        callback_plans,
        callback_slot_ends,
        callback_dependencies,
        boundary_slot_specs,
    } = post_storage;

    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    apply_pre_extracted_closed_reach_applications(
        callback_plans,
        &callback_slot_ends,
        &callback_dependencies,
        &mut elaboration.module,
        &mut identities,
    )?;
    apply_pre_extracted_boundary_slot_specs(
        &boundary_slot_specs,
        &mut elaboration.module,
        &mut identities,
    );
    elaboration.module.identities = identities.build();
    // Proof scope snapshots the exact declarations, including specialization
    // commitments. Finish both kinds of closed application before a calling
    // policy obtains a declaration ID from that scope.
    if !roots.policy_machines.is_empty() {
        populate_side_table_proof_scope(
            elaboration,
            semantic_vocabulary::compiler_evaluation::DeclarationCustody::Missing,
            sources.map(|files| (roots, files)),
        );
    }
    attach_owned_provider_policies(elaboration, &policy_selections, &native_boundaries)
        .map_err(unsupported)?;
    attach_installed_binders(&mut elaboration.module, &native_callbacks).map_err(unsupported)?;
    wasm_attach::attach(elaboration, &provider_selections, &wasm_members).map_err(unsupported)?;
    queue_pre_extracted_native_callback_conformances(elaboration, &native_callbacks)?;
    apply_pre_extracted_static_callback_bounds(elaboration, &static_callback_bounds);
    Ok(())
}

// An installation materializes static binders into private storage. Only
// the registrar's own calling policy may decide their physical placement.
fn attach_installed_binders(
    module: &mut terminal_psi::TerminalModule,
    callbacks: &[PreExtractedNativeCallback],
) -> Result<(), &'static str> {
    for entry in callbacks {
        let callback = &entry.callback;
        if callback.native_ordinal.is_some() {
            continue;
        }
        let signature = |boundary| {
            module
                .interfaces
                .calling_signatures
                .iter()
                .find(|row| row.boundary == boundary)
                .and_then(|row| row.application.as_ref().ok().copied())
                .ok_or("interrupt selection lost its calling application")
        };
        let registrar = signature(callback.registrar_boundary)?;
        let inbound = signature(callback.inbound_boundary)?;
        let inbound = module
            .interfaces
            .calling_abi_signatures
            .iter()
            .find(|row| row.id == inbound)
            .ok_or("missing installed handler ABI")?;
        let requirement_identity = module
            .boundary_machine(callback.inbound_boundary)
            .ok_or("missing installed handler requirement")?
            .identity;
        let requirement = module
            .identities
            .text(requirement_identity)
            .ok_or("missing installed handler identity")?;
        if module.identities.text(inbound.requirement_identity) != Some(requirement)
            || inbound.default_eligible
        {
            return Err("installed handler requires its own checked calling policy");
        }
        let inbound_owner = inbound.declaring_application;
        let abi = module
            .interfaces
            .calling_abi_signatures
            .iter_mut()
            .find(|row| row.id == registrar)
            .ok_or("missing interrupt registrar ABI")?;
        if abi.default_eligible {
            return Err("interrupt registrar requires an explicit calling policy");
        }
        let formal = semantic_vocabulary::CallingGenericFormal {
            ordinal: callback.generic_formal_ordinal,
            kind: semantic_vocabulary::CallingOperandKind::Machine,
            callback: Some(callback.binder_id),
        };
        let binder = terminal_psi::CallingCallbackBinder {
            binder: callback.binder_id,
            requirement: semantic_vocabulary::callback_requirement_id(requirement),
            requirement_identity,
            static_machine_ordinal: callback.static_machine_ordinal,
            invokes_synchronously: false,
        };
        let telescope = &mut abi
            .storage
            .as_mut()
            .map_err(|_| "missing registrar storage")?
            .telescope;
        if let Some(existing) = abi.formals.iter().find(|row| row.ordinal == formal.ordinal) {
            if existing != &formal || !telescope.binders.contains(&binder) {
                return Err("inconsistent registrar callback binder");
            }
        } else {
            if telescope.binders.iter().any(|row| {
                row.binder == binder.binder
                    || row.static_machine_ordinal == binder.static_machine_ordinal
            }) {
                return Err("duplicate registrar callback binder");
            }
            abi.formals.push(formal);
            telescope.binders.push(binder);
        }
        for registration in &mut module.interfaces.installed_interrupt_registrations {
            if registration.registrar_boundary != callback.registrar_boundary {
                continue;
            }
            let owner = module
                .identities
                .text(abi.declaring_application)
                .ok_or("missing registrar application")?;
            registration.registrar_application = owner.into();
            registration.registrar_declaring_application = owner.into();
            let handler = registration
                .callbacks
                .get_mut(callback.static_machine_ordinal as usize)
                .filter(|row| row.boundary == Some(callback.inbound_boundary))
                .ok_or("installed handler changed boundary")?;
            handler.calling_owner_application = module
                .identities
                .text(inbound_owner)
                .ok_or("missing handler application")?
                .into();
            handler.entry_admitted = true;
        }
    }
    Ok(())
}

fn queue_pre_extracted_native_callback_conformances(
    elaboration: &mut Elaboration,
    callbacks: &[PreExtractedNativeCallback],
) -> Checked<()> {
    if callbacks.is_empty() {
        return Ok(());
    }
    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    let mut queued_provider_conformances: arena::FlatFnvMap<(u64, u64), ()> =
        arena::FlatFnvMap::with_capacity(elaboration.static_conformances.len());
    for question in &elaboration.static_conformances {
        if let StaticImplementation::Machine(machine_id) = question.implementation
            && let Some(provider) = question.provider.as_ref()
        {
            queued_provider_conformances.insert((machine_id.get(), provider.boundary.get()), ());
        }
    }
    for entry in callbacks {
        let callback = &entry.callback;
        let boundary_id = callback.inbound_boundary;
        let Some(boundary) = elaboration.module.boundary_machine(boundary_id) else {
            continue;
        };
        let provider_declaration = identities.intern(&entry.provider_name);
        let already_queued = queued_provider_conformances
            .contains_key((callback.body_machine.get(), boundary_id.get()));
        if already_queued {
            continue;
        }
        let scalar_parameters: Vec<terminal_psi::ValueDeclaration> = boundary
            .scalar_parameters
            .iter()
            .enumerate()
            .map(|(index, &scalar_type)| terminal_psi::ValueDeclaration {
                id: semantic_vocabulary::ValueId::new((index as u64) + 1)
                    .expect("nonzero value id"),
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
                        projected_qualifications: (structural.projected_qualifications.clone())
                            .into(),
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
        let required = CallableHeader {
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
        let envelope = StaticCallableEnvelope {
            service_reach: StaticServiceCeiling::Closed(boundary.published_service_ceiling.clone()),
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
        let declaration_handle =
            symbols::SymbolHandle::from_parts(entry.conformance_symbol_id.max(1), 1);
        let requirement_handle =
            symbols::SymbolHandle::from_parts(callback.inbound_trait_symbol.max(1), 1);
        let source_requirement = format!(
            "{}::{}",
            callback.inbound_owner_name, callback.inbound_method_name
        );
        let source_candidate = format!("{}::{}", entry.provider_name, callback.inbound_method_name);
        queued_provider_conformances.insert((callback.body_machine.get(), boundary_id.get()), ());
        elaboration
            .static_conformances
            .push(StaticConformanceQuestion {
                declaration: declaration_handle,
                requirement: requirement_handle,
                application: Box::from(callback.inbound_owner_name.as_ref()),
                implementation: StaticImplementation::Machine(callback.body_machine),
                captured_scalars: Vec::new(),
                required,
                envelope,
                provider: Some(StaticProviderCandidate {
                    boundary: boundary_id,
                    declaration: NominalDeclarationIdentity::new(provider_declaration),
                    provider_identity: entry.provider_name.clone(),
                    source_requirement: source_requirement.into_boxed_str(),
                    source_candidate: source_candidate.into_boxed_str(),
                    package: entry.package,
                }),
            });
    }
    elaboration.module.identities = identities.build();
    Ok(())
}

fn apply_pre_extracted_static_callback_bounds(
    elaboration: &mut Elaboration,
    bounds: &[PreExtractedStaticCallbackBound],
) {
    let mut queued_plain_conformances: arena::FlatFnvMap<u64, ()> =
        arena::FlatFnvMap::with_capacity(elaboration.static_conformances.len());
    for question in &elaboration.static_conformances {
        if question.provider.is_none()
            && let StaticImplementation::Machine(machine_id) = question.implementation
        {
            queued_plain_conformances.insert(machine_id.get(), ());
        }
    }
    for bound in bounds {
        let Some(callee_machine) = elaboration.module.machine(bound.callee) else {
            continue;
        };
        let service_reach = if bound.service_reach_closed {
            StaticServiceCeiling::Closed(Vec::new())
        } else {
            StaticServiceCeiling::Open
        };
        let service_reach_restricted =
            bound.service_reach_closed && !callee_machine.published_service_ceiling.is_empty();
        if !bound.queue_conformance {
            if service_reach_restricted {
                elaboration.callback_bound_violations.push((
                    bound.owner_machine,
                    Some(bound.owner_span),
                    Box::from(
                        "implementation exceeds the static requirement's authored service ceiling",
                    ),
                ));
            }
            continue;
        }
        if callee_machine.blocks.is_empty()
            || (callee_machine.contract.requires.is_empty()
                && callee_machine.contract.crash_routes.is_empty()
                && !service_reach_restricted)
        {
            continue;
        }
        if service_reach_restricted {
            elaboration.callback_bound_violations.push((
                bound.owner_machine,
                Some(bound.owner_span),
                Box::from(
                    "implementation exceeds the static requirement's authored service ceiling",
                ),
            ));
        }
        if queued_plain_conformances.contains_key(bound.callee.get()) {
            continue;
        }
        let mut proof = callee_machine.contract.clone();
        proof.requires.clear();
        proof.source_checked_requires.clear();
        proof.membership_requires.clear();
        proof.ensures.clear();
        proof.outcome_specific_ensures.clear();
        proof.membership_ensures.clear();
        proof.crash_routes.clear();
        proof.declared_crash_routes = Some(Vec::new());
        let required = CallableHeader {
            parameter_order: callee_machine.parameter_order.clone(),
            scalar_parameters: callee_machine.parameters.clone(),
            structural_parameters: callee_machine.structural_parameters.clone(),
            result: callee_machine.result.clone(),
            proof,
            crash_policy: semantic_vocabulary::CallableCrashPolicy::Closed,
        };
        let envelope = StaticCallableEnvelope {
            service_reach,
            invocations: Vec::new(),
            suspends: bound.suspends,
            blocks: bound.blocks,
            termination: if bound.terminates_guarantee {
                terminal_psi::TerminalCallableTermination::Terminates {
                    premises: Vec::new(),
                }
            } else {
                terminal_psi::TerminalCallableTermination::NotGuaranteed
            },
        };
        let declaration_handle = symbols::SymbolHandle::from_parts(bound.callee.get() as u32, 1);
        let req_handle = symbols::SymbolHandle::from_parts(bound.param_index + 1, 1);
        queued_plain_conformances.insert(bound.callee.get(), ());
        elaboration
            .static_conformances
            .push(StaticConformanceQuestion {
                declaration: declaration_handle,
                requirement: req_handle,
                application: format!("{}::{}", bound.owner_name, bound.param_name).into_boxed_str(),
                implementation: StaticImplementation::Machine(bound.callee),
                captured_scalars: Vec::new(),
                required,
                envelope,
                provider: None,
            });
    }
}

fn apply_pre_extracted_closed_reach_applications(
    mut pending: VecDeque<PreExtractedCallbackPlan>,
    callback_slot_ends: &[(MachineId, usize)],
    callback_dependencies: &CallbackDependencies,
    module: &mut terminal_psi::TerminalModule,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
) -> Checked<()> {
    if pending.is_empty() {
        return Ok(());
    }

    let mut remaining = pending.len();
    let mut allow_idle = false;
    while !pending.is_empty() {
        if remaining == 0 {
            if allow_idle {
                break;
            }
            allow_idle = true;
            remaining = pending.len();
        }
        let Some(callback) = pending.pop_front() else {
            break;
        };
        remaining -= 1;
        let owner_machine = callback.owner_machine;
        let parameters = &callback.parameters;
        let mut parameter_kinds: Vec<u8> = Vec::with_capacity(parameters.len());
        let mut telescope = Vec::with_capacity(parameters.len());
        for (index, parameter) in parameters.iter().enumerate() {
            match *parameter {
                PreExtractedCallbackParameter::Machine {
                    callee: selected_id,
                    bound_suspends_blocks,
                } => {
                    let (selected, declaration) = module
                        .machine(selected_id)
                        .and_then(|machine| {
                            machine
                                .declaration
                                .as_ref()
                                .map(|declaration| (machine, declaration))
                        })
                        .ok_or_else(|| {
                            Unserved::Machine("selected callback lost its declaration")
                                .at_machine(owner_machine)
                        })?;
                    parameter_kinds.push(3);
                    telescope.push(ClosedReachParameter::Machine(ClosedReachMachineBinding {
                        nominal_requirement: None,
                        requirement_parameter_kinds: Vec::new(),
                        requirement_arguments: Vec::new(),
                        upper_bound: None,
                        upper_bound_may_suspend: bound_suspends_blocks
                            .map_or(declaration.published_may_suspend, |(suspends, _)| suspends),
                        upper_bound_may_block: bound_suspends_blocks
                            .map_or(declaration.published_may_block, |(_, blocks)| blocks),
                        upper_bound_crashes: [true, true],
                        upper_bound_terminates: false,
                        selected_may_suspend: declaration.published_may_suspend,
                        selected_may_block: declaration.published_may_block,
                        selected_crashes: terminal_semantics::static_reach::crash_flags(
                            &selected.crash_routes,
                        ),
                        selected_terminates: selected.contract.termination
                            == semantic_vocabulary::Termination::Terminates,
                        selected_identity: declaration.semantic_declaration,
                        selected_contract_commitment: declaration.contract,
                        selected_reach: selected.published_service_ceiling.clone(),
                        selected_writes: selected.contract.published_writes.clone(),
                        callee: Some(selected_id),
                        schema: None,
                    }));
                }
                PreExtractedCallbackParameter::Type => {
                    parameter_kinds.push(0);
                    telescope.push(ClosedReachParameter::Type {
                        argument: format!("arg_{index}").into(),
                    });
                }
            }
        }
        let Some(machine_index) = module.machine_position(owner_machine) else {
            continue;
        };

        let mut calls: Vec<ClosedReachCall> = Vec::new();
        let mut called_binders: Vec<u32> = Vec::new();
        let mut concrete_services: Vec<ServiceId> = Vec::new();
        for block in &module.machines[machine_index].blocks {
            for operation in &block.operations {
                let Some(callee_id) = operation.kind.direct_callee() else {
                    continue;
                };
                if let Some(binder) = operation.static_reach_binding {
                    calls.push(ClosedReachCall {
                        site: semantic_vocabulary::InvocationSite::Operation(operation.id),
                        binder,
                        application: None,
                    });
                    if !called_binders.contains(&binder) {
                        called_binders.push(binder);
                    }
                } else if callee_id != owner_machine
                    && let Some(callee) = module.machine(callee_id)
                    && callee.declaration.is_some()
                {
                    for &service_id in &callee.published_service_ceiling {
                        if !concrete_services.contains(&service_id) {
                            concrete_services.push(service_id);
                        }
                    }
                }
            }
        }

        let mut forwarded_calls = Vec::new();
        for invocation in module.machines[machine_index].module_invocations() {
            if invocation.static_reach_binding.is_some() {
                continue;
            }
            let callee = invocation.inputs.callee;
            let Some(application) = module
                .machine(callee)
                .and_then(|callee| callee.closed_reach_application.as_ref())
            else {
                continue;
            };
            let Some(target_slots_end) = callback_slot_ends
                .binary_search_by_key(&callee, |&(machine, _)| machine)
                .ok()
                .map(|idx| callback_slot_ends[idx].1)
            else {
                continue;
            };
            let Some(caller_slots_end) = callback.type_args_end else {
                continue;
            };
            let mut bindings = Vec::new();
            let mut callee_binders: Vec<u32> = application.reach_dependency.parameters.clone();
            callee_binders.extend_from_slice(&application.suspension_dependency.parameters);
            callee_binders.extend_from_slice(&application.blocking_dependency.parameters);
            callee_binders.extend_from_slice(&application.crash_dependencies[0].parameters);
            callee_binders.extend_from_slice(&application.crash_dependencies[1].parameters);
            callee_binders.extend_from_slice(&application.termination_dependency.parameters);
            callee_binders.sort_unstable();
            callee_binders.dedup();
            for binder in callee_binders {
                let Some(ClosedReachParameter::Machine(selection)) = application.parameter(binder)
                else {
                    continue;
                };
                let Some(destination) = target_slots_end
                    .checked_sub(application.telescope.len())
                    .and_then(|first| first.checked_add(binder as usize))
                else {
                    continue;
                };
                let Some(first) = caller_slots_end.checked_sub(parameters.len()) else {
                    continue;
                };
                let in_reach = application
                    .reach_dependency
                    .parameters
                    .binary_search(&binder)
                    .is_ok();
                for (owner, param) in parameters.iter().enumerate() {
                    if let PreExtractedCallbackParameter::Machine {
                        callee: selected, ..
                    } = *param
                        && Some(selected) == selection.callee
                        && callback_dependencies.forwarded_slot(first + owner, destination)
                    {
                        bindings.push((binder, owner as u32));
                        if in_reach {
                            called_binders.push(owner as u32);
                        }
                        break;
                    }
                }
            }
            if !bindings.is_empty() {
                bindings.sort_unstable_by_key(|&(callee_binder, _)| callee_binder);
                bindings.dedup_by_key(|&mut (callee_binder, _)| callee_binder);
                let site = match invocation.site {
                    semantic_vocabulary::InvocationSite::Operation(id) => {
                        terminal_psi::CallSite::Operation(id)
                    }
                    semantic_vocabulary::InvocationSite::ExternalCompletion(id)
                    | semantic_vocabulary::InvocationSite::InvokeNoNormal(id)
                    | semantic_vocabulary::InvocationSite::Cleanup { edge: id, .. } => {
                        terminal_psi::CallSite::Edge(id)
                    }
                };
                forwarded_calls.push(terminal_psi::ClosedForwardedCall {
                    site,
                    callee,
                    bindings,
                });
            }
        }
        forwarded_calls.sort_unstable_by_key(|call| call.site);

        let mut forwarded_boundary_calls = Vec::new();
        for invocation in module.machines[machine_index].boundary_invocations() {
            let Some(boundary) = module.boundary_machine(invocation.boundary) else {
                continue;
            };
            let Some(checked) = boundary.declaration.as_ref() else {
                continue;
            };
            let Some(deps) = checked.operational_dependencies.as_deref() else {
                continue;
            };
            let mut delegated_args: Vec<u32> = deps
                .iter()
                .flat_map(|dep| dep.parameters.iter().copied())
                .collect();
            delegated_args.sort_unstable();
            delegated_args.dedup();
            let mut bindings = Vec::new();
            for boundary_arg in delegated_args {
                let Some(terminal_psi::ClosedReachArgument::Machine {
                    identity: target_identity,
                    contract_commitment: target_commitment,
                }) = checked.method_arguments.get(boundary_arg as usize)
                else {
                    continue;
                };
                if let Some((owner, _)) = parameters.iter().enumerate().find(|(_, param)| {
                    matches!(
                        **param,
                        PreExtractedCallbackParameter::Machine { callee: selected_id, .. }
                            if module
                                .machine(selected_id)
                                .and_then(|machine| machine.declaration.as_ref())
                                .is_some_and(|declaration| {
                                    declaration.semantic_declaration == *target_identity
                                        && declaration.contract == *target_commitment
                                })
                    )
                }) {
                    bindings.push((boundary_arg, owner as u32));
                }
            }
            if !bindings.is_empty() {
                let site = match invocation.site {
                    semantic_vocabulary::InvocationSite::Operation(id) => {
                        terminal_psi::CallSite::Operation(id)
                    }
                    semantic_vocabulary::InvocationSite::ExternalCompletion(id)
                    | semantic_vocabulary::InvocationSite::InvokeNoNormal(id)
                    | semantic_vocabulary::InvocationSite::Cleanup { edge: id, .. } => {
                        terminal_psi::CallSite::Edge(id)
                    }
                };
                forwarded_boundary_calls.push(terminal_psi::ClosedForwardedBoundaryCall {
                    site,
                    boundary: invocation.boundary,
                    bindings,
                });
            }
        }
        forwarded_boundary_calls.sort_unstable_by_key(|call| call.site);

        if calls.is_empty()
            && forwarded_calls.is_empty()
            && forwarded_boundary_calls.is_empty()
            && !allow_idle
        {
            pending.push_back(callback);
            continue;
        }
        called_binders.sort_unstable();
        called_binders.dedup();
        concrete_services.sort_unstable();
        concrete_services.dedup();

        let mut total_reach = concrete_services.clone();
        for &binder in &called_binders {
            if let Some(ClosedReachParameter::Machine(binding)) = telescope.get(binder as usize) {
                for &service_id in &binding.selected_reach {
                    if !total_reach.contains(&service_id) {
                        total_reach.push(service_id);
                    }
                }
            }
        }
        total_reach.sort_unstable();
        total_reach.dedup();

        let existing_ceiling = &module.machines[machine_index].published_service_ceiling;
        if total_reach
            .iter()
            .any(|service| !existing_ceiling.contains(service))
        {
            for block in &mut module.machines[machine_index].blocks {
                for operation in &mut block.operations {
                    operation.static_reach_binding = None;
                }
            }
            continue;
        }
        concrete_services.extend(
            existing_ceiling
                .iter()
                .copied()
                .filter(|service| total_reach.binary_search(service).is_err()),
        );
        concrete_services.sort_unstable();

        let machine_name = callback.machine_name.as_ref();
        let template_identity = identities.intern(&format!("template::{machine_name}"));
        let template_entry_id = identities.intern(machine_name);
        let template_callable = identities.intern(&format!("callable::{machine_name}"));

        let machine = &module.machines[machine_index];
        let Some(decl) = machine.declaration.as_ref() else {
            continue;
        };
        let base_commitment = decl.contract;
        let invalid_dependency = |detail| {
            terminal_check_tables::Refusal::at(
                terminal_check_tables::RefusalReason::ForeignIdentity,
                machine.id.into(),
                detail,
            )
        };
        let [
            suspension_dependency,
            blocking_dependency,
            trap,
            abort,
            termination_dependency,
        ] = terminal_semantics::calls::operational_dependencies::direct_with_forwarded(
            module,
            machine,
            &forwarded_calls,
            &forwarded_boundary_calls,
            |position| telescope.get(position as usize),
        )
        .map_err(invalid_dependency)?;
        let crash_dependencies = [trap, abort];
        let write_frame_dependency = terminal_semantics::closed_reach::body_write_dependency(
            module,
            machine,
            &forwarded_calls,
        )
        .map_err(invalid_dependency)?;

        module.identities = std::mem::take(identities).build();
        let template_commitment = terminal_psi::closed_reach_template_commitment(
            base_commitment,
            &telescope,
            &suspension_dependency,
            &blocking_dependency,
            &crash_dependencies,
            &termination_dependency,
            &write_frame_dependency,
            |service_id| {
                module
                    .service(service_id)
                    .and_then(|service| module.identities.text(service.identity))
            },
            |formal, fields| {
                terminal_semantics::borrowed_storage::portable_write_path(
                    module,
                    &module.machines[machine_index].contract,
                    formal,
                    fields,
                )
            },
        );
        *identities = std::mem::take(&mut module.identities).into_builder();
        let Ok(template_commitment) = template_commitment else {
            continue;
        };

        let mut specialization_commitment = template_commitment;
        let raw_id = owner_machine.get().to_le_bytes();
        for byte_index in 0..8 {
            specialization_commitment[byte_index] ^= raw_id[byte_index];
        }
        specialization_commitment[31] |= 0x01;

        if let Some(decl) = module.machines[machine_index].declaration.as_mut() {
            decl.specialization = Some(CheckedMachineSpecialization {
                capture: None,
                template: NominalDeclarationIdentity::new(template_identity),
                template_entry: NominalDeclarationIdentity::new(template_entry_id),
                template_callable,
                template_semantic_declaration: template_identity,
                commitment: specialization_commitment,
            });
        }
        module.machines[machine_index].closed_reach_application =
            terminal_psi::SlabOption::some(ClosedReachApplication {
                template_identity,
                template_base_commitment: base_commitment,
                template_commitment,
                suspension_dependency,
                blocking_dependency,
                crash_dependencies,
                termination_dependency,
                write_frame_dependency,
                specialization_commitment,
                parameter_kinds,
                telescope,
                capture: None,
                reach_dependency: ContractDependency {
                    concrete: concrete_services,
                    parameters: called_binders,
                },
                calls,
                forwarded_calls,
                forwarded_boundary_calls,
            });
        if !allow_idle {
            remaining = pending.len();
        }
    }
    Ok(())
}

fn apply_pre_extracted_boundary_slot_specs(
    specs: &[PreExtractedBoundarySlotSpec],
    module: &mut terminal_psi::TerminalModule,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
) {
    if specs.is_empty() {
        return;
    }
    for spec in specs {
        let Some(machine_index) = module.machine_position(spec.machine_id) else {
            continue;
        };
        if !matches!(
            module.machines[machine_index].declaration.as_ref(),
            Some(decl) if decl.specialization.is_none()
        ) || module.machines[machine_index]
            .closed_reach_application
            .is_some()
        {
            continue;
        }
        let template_name = spec.template_name.as_ref();
        let template_identity = identities.intern(template_name);
        let template_entry_id = identities.intern(&format!("{template_name}::entry"));

        let machine = &module.machines[machine_index];
        let Some(decl) = machine.declaration.as_ref() else {
            continue;
        };
        let template_callable = decl.callable;
        let Some(callable_text) = identities.text(template_callable).map(str::to_owned) else {
            continue;
        };

        let Ok(mut app_commitment) =
            application_identity::conformance_identity::MachineApplicationCommitment::new(
                &callable_text,
            )
        else {
            continue;
        };
        let mut built_ok = true;
        for parameter in &spec.telescope {
            match parameter {
                ClosedReachParameter::Type { argument } => {
                    if app_commitment.type_argument(argument).is_err() {
                        built_ok = false;
                        break;
                    }
                }
                ClosedReachParameter::Const { argument } => {
                    if app_commitment.const_argument(argument).is_err() {
                        built_ok = false;
                        break;
                    }
                }
                ClosedReachParameter::Machine(_) | ClosedReachParameter::Proposition { .. } => {
                    built_ok = false;
                    break;
                }
            }
        }
        if !built_ok {
            continue;
        }
        let specialization_commitment = app_commitment.finish();

        let mut base_hasher = wire::crypto::blake3::Hasher::new();
        base_hasher.update(b"omega.boundary_slot_template.v1\0");
        base_hasher.update(template_name.as_bytes());
        let mut base_commitment: [u8; 32] = *base_hasher.finalize().as_bytes();
        base_commitment[31] |= 0x01;

        let published_may_suspend = decl.published_may_suspend;
        let published_may_block = decl.published_may_block;
        let published_crashes =
            terminal_semantics::static_reach::crash_flags(&machine.crash_routes);
        let published_may_diverge =
            machine.contract.termination != semantic_vocabulary::Termination::Terminates;
        let concrete_services = machine.published_service_ceiling.clone();
        let suspension_dependency = ContractDependency {
            concrete: published_may_suspend,
            parameters: Vec::new(),
        };
        let blocking_dependency = ContractDependency {
            concrete: published_may_block,
            parameters: Vec::new(),
        };
        let crash_dependencies = [
            ContractDependency {
                concrete: published_crashes[0],
                parameters: Vec::new(),
            },
            ContractDependency {
                concrete: published_crashes[1],
                parameters: Vec::new(),
            },
        ];
        let termination_dependency = ContractDependency {
            concrete: published_may_diverge,
            parameters: Vec::new(),
        };
        let Ok(write_frame_dependency) =
            terminal_semantics::closed_reach::body_write_dependency(module, machine, &[])
        else {
            continue;
        };
        module.identities = std::mem::take(identities).build();
        let template_commitment = terminal_psi::closed_reach_template_commitment(
            base_commitment,
            &spec.telescope,
            &suspension_dependency,
            &blocking_dependency,
            &crash_dependencies,
            &termination_dependency,
            &write_frame_dependency,
            |service_id| {
                module
                    .service(service_id)
                    .and_then(|service| module.identities.text(service.identity))
            },
            |formal, fields| {
                terminal_semantics::borrowed_storage::portable_write_path(
                    module,
                    &module.machines[machine_index].contract,
                    formal,
                    fields,
                )
            },
        );
        *identities = std::mem::take(&mut module.identities).into_builder();
        let Ok(template_commitment) = template_commitment else {
            continue;
        };

        if let Some(decl_mut) = module.machines[machine_index].declaration.as_mut() {
            decl_mut.specialization = Some(CheckedMachineSpecialization {
                capture: None,
                template: NominalDeclarationIdentity::new(template_identity),
                template_entry: NominalDeclarationIdentity::new(template_entry_id),
                template_callable,
                template_semantic_declaration: template_identity,
                commitment: specialization_commitment,
            });
        }
        module.machines[machine_index].closed_reach_application =
            terminal_psi::SlabOption::some(ClosedReachApplication {
                template_identity,
                template_base_commitment: base_commitment,
                template_commitment,
                suspension_dependency,
                blocking_dependency,
                crash_dependencies,
                termination_dependency,
                write_frame_dependency,
                specialization_commitment,
                parameter_kinds: spec.parameter_kinds.clone(),
                telescope: spec.telescope.clone(),
                capture: None,
                reach_dependency: ContractDependency {
                    concrete: concrete_services,
                    parameters: Vec::new(),
                },
                calls: Vec::new(),
                forwarded_calls: Vec::new(),
                forwarded_boundary_calls: Vec::new(),
            });
    }
}
