// We validate the structural foundation of a decoded `TerminalModule` during canonical
// `decode_module` admission, running in two phases:
// 1. `validate_storage_foundation` verifies structural type/referent identity uniqueness,
//    opaque representations, the acyclic `StorageTypeGraph`, target/native layouts, type
//    shapes, and intrinsic claim roots.
// 2. `validate_structural_foundation` builds on `ModuleAnalyses` and sealed obligation IDs
//    to check callable contracts and refinements, scalar predicates/applications/qualifications/
//    fields, quotients, closed reach/conformances, access plans, portable entry, callbacks,
//    installed interrupts, domains, services, external providers, boundary machines, every
//    machine body, and case-path availability.
//
// Each family of checks is delegated to its submodule (`calls`, `declarations`, `machines`,
// `scalars`), while this file orchestrates the pass order and provides shared table lookups
// and graph/uniqueness helpers.

// This module verifies wire-level structural closure, canonical ordering, and carried
// obligation consistency at ingress. It does not perform proof search, authorize a producer
// for execution, or replace stage 06's lowered-form checker verdict.

pub(crate) mod calls;
pub(crate) mod declarations;
pub(crate) mod machines;
pub(crate) mod scalars;
#[cfg(test)]
mod tests;

pub(crate) use calls::{
    call_foundations, callable_contracts, installed_interrupts, task_activation,
};
pub(crate) use declarations::{
    declaration_foundations, native_layouts, proof_scope, structural_type_foundations,
    target_layouts, unoptimized_behavior,
};
pub(crate) use machines::{
    case_path_foundations, machine_foundations, operation_validation, storage_foundations,
};
pub(crate) use scalars::{
    scalar_applications, scalar_boundary_contracts, scalar_fields, scalar_observations,
    scalar_qualifications, value_foundations,
};

use self::callable_contracts::{
    declaration_identity_references, validate_callable_contracts, validate_callable_scalar_types,
};
#[cfg(test)]
pub(crate) use self::operation_validation::validate_structural_path;
use self::operation_validation::{
    StructuralArgumentPresentation, callee_exact_payloadless_return,
    is_owned_cleanup_operation_result, structural_place_type, validate_claim_actions,
    validate_operation_foundation, validate_structural_arguments, validate_structural_parameters,
    validate_structural_qualifications,
};
pub(crate) use self::operation_validation::{
    operation_foundation_error, validate_reference_origin_family_in, validate_structural_path_in,
};

use super::wire::strictly_increasing;
use crate::codec_error::{CodecError, malformed};
use terminal_psi::TerminalIdentityIndex;

use self::call_foundations::{
    validate_boundary_call, validate_call_machine, validate_call_structural,
    validate_call_structural_scalar, validate_call_unit, validate_port_write,
    validate_register_access,
};
use semantic_vocabulary::{
    BlockId, ClaimId, IntegerCarrier, IntegerSign, PlaceId, ScalarDomainId,
    ScalarQualificationSetId, ScalarType, ServiceId, StructuralDomainId, StructuralPlaceKind,
    StructuralTypeId,
};
use terminal_psi::types::atomic_once_outcome_cases;
use terminal_psi::{
    AtomicAccessEvent, ByteSequenceCarrier, Operation, OperationKind, OperationResult,
    ReferenceOriginProjection, ScalarDomainDeclaration, StructuralAccess, StructuralArgument,
    StructuralFieldType, StructuralMultiplicity, StructuralParameterDeclaration,
    StructuralPathQualification, StructuralPathSegment, StructuralTypeShape, TerminalMachine,
    TerminalModule, TerminalRootServiceReach, Terminator, ValueDeclaration,
    call_structural_pair_pattern, field_by_identity, find_structural_case,
    structural_leaf_copy_pair_pattern,
};
use terminal_semantics::descriptor_results::terminal_payload_contract;
use terminal_semantics::{
    StructuralDeclarations, access_view_input_parameter, borrowed_primitive_projection_declaration,
    borrowed_referent_matches, boundary_buffer_capacity, bounded_byte_owner_capacity,
    byte_owned_result_predicates, byte_parameter_predicates, byte_sequence_source_predicates,
    contains_access_carrier_in_analyses, fixed_byte_array_loan, fixed_element_array_extent,
    primitive_projection_declaration, pure_byte_qualifications, qualification_path_carrier,
    reference_origin_type, runtime_structural_path_tip, shared_boundary_buffer_capacity,
    stored_view_field_presentation, structural_memberships_disjoint_from_write,
    validate_access_lifecycle_plans, validate_access_view_plans,
};

pub(crate) fn is_op_result_place(
    machine: &TerminalMachine,
    operation: &Operation,
    result: &terminal_psi::StructuralOperationResult,
) -> bool {
    matches!(
        machine.structural_place(result.place).map(|place| place.kind),
        Some(StructuralPlaceKind::OperationResult {
            producer,
            structural_type,
        }) if producer == operation.id && structural_type == result.structural_type
    )
}

pub(crate) fn has_entry_claims(machine: &TerminalMachine, place: PlaceId) -> bool {
    machine
        .entry_claims
        .iter()
        .any(|claim| claim.input == place)
        || machine
            .content_entry_claims
            .iter()
            .any(|claim| claim.input.root == place)
}

pub(crate) fn is_fixed_u64(scalar: Option<ScalarType>) -> bool {
    matches!(
        scalar,
        Some(ScalarType::Integer(integer))
            if integer.bits() == Some(64)
                && integer.sign() == IntegerSign::Unsigned
                && integer.carrier() == IntegerCarrier::Fixed
    )
}

pub(crate) fn qualification_domains(
    module: &TerminalModule,
    set: ScalarQualificationSetId,
) -> Option<&[ScalarDomainId]> {
    if set.is_empty() {
        return Some(&[]);
    }
    module
        .types
        .scalar_qualifications
        .sets
        .iter()
        .find(|row| row.id == set)
        .map(|row| row.domains.as_slice())
}

pub(crate) fn scalar_domain(
    module: &TerminalModule,
    id: ScalarDomainId,
) -> Option<&ScalarDomainDeclaration> {
    module
        .types
        .scalar_qualifications
        .domains
        .iter()
        .find(|domain| domain.id == id)
}

pub(crate) fn values(machine: &TerminalMachine) -> impl Iterator<Item = &ValueDeclaration> {
    machine
        .parameters
        .iter()
        .chain(machine.block_parameters())
        .chain(
            machine
                .operations()
                .filter_map(|operation| operation.result.scalar_ref()),
        )
}

/// Proof conditions may name the machine's ordinary scalar values and the
/// erased formals introduced by its contract or by a block.
fn proof_values(machine: &TerminalMachine) -> impl Iterator<Item = &ValueDeclaration> {
    values(machine)
        .chain(&machine.contract.erased_scalar_formals)
        .chain(
            machine
                .blocks
                .iter()
                .flat_map(|block| &block.erased_scalar_formals),
        )
}

pub(crate) fn validate_storage_foundation(module: &TerminalModule) -> Result<(), CodecError> {
    require_unique_nonempty_identities(
        &module.identities,
        module
            .types
            .structural_types
            .iter()
            .map(|declaration| declaration.identity)
            .chain(
                module
                    .types
                    .structural_referents
                    .iter()
                    .map(|referent| referent.identity),
            ),
        "structural type identity",
    )?;
    for declaration in &module.types.structural_types {
        if module
            .identities
            .text(declaration.declaration_identity)
            .is_none()
        {
            return malformed("structural type has an out-of-range source declaration identity");
        }
        for case in declaration.shape.cases() {
            if module.identities.text(case.declaration_identity).is_none() {
                return malformed(
                    "structural case has an out-of-range source declaration identity",
                );
            }
        }
        for field in declaration.shape.fields() {
            if module.identities.text(field.declaration_identity).is_none() {
                return malformed(
                    "structural field has an out-of-range source declaration identity",
                );
            }
        }
    }
    let catalog_overlap = if module.types.structural_referents.is_empty() {
        let types = &module.types.structural_types;
        if types.windows(2).all(|pair| pair[0].id < pair[1].id) {
            false
        } else {
            let mut type_ids = types
                .iter()
                .map(|declaration| declaration.id)
                .collect::<Vec<_>>();
            type_ids.sort_unstable();
            type_ids.windows(2).any(|pair| pair[0] == pair[1])
        }
    } else {
        let mut type_ids = module
            .types
            .structural_types
            .iter()
            .map(|declaration| declaration.id)
            .chain(
                module
                    .types
                    .structural_referents
                    .iter()
                    .map(|referent| referent.id),
            )
            .collect::<Vec<_>>();
        type_ids.sort_unstable();
        type_ids.windows(2).any(|pair| pair[0] == pair[1])
    };
    if catalog_overlap {
        return malformed("structural identity and storage catalogs overlap");
    }
    if module.types.structural_referents.len() == 1 {
        let referent = &module.types.structural_referents[0];
        if !module.types.structural_types.iter().any(|declaration| {
            matches!(
                declaration.shape,
                StructuralTypeShape::Reference { referent: target, .. } if target == referent.id
            )
        }) {
            return malformed("identity-only structural type is not a reference target");
        }
    } else if !module.types.structural_referents.is_empty() {
        let mut referenced_targets = module
            .types
            .structural_types
            .iter()
            .filter_map(|declaration| {
                if let StructuralTypeShape::Reference { referent, .. } = declaration.shape {
                    Some(referent)
                } else {
                    None
                }
            })
            .collect::<Vec<_>>();
        if referenced_targets.len() > 1
            && !referenced_targets.windows(2).all(|pair| pair[0] < pair[1])
        {
            if !referenced_targets.is_sorted() {
                referenced_targets.sort_unstable();
            }
            referenced_targets.dedup();
        }
        for referent in &module.types.structural_referents {
            if !contains_sorted_value(&referenced_targets, referent.id) {
                return malformed("identity-only structural type is not a reference target");
            }
        }
    }
    declaration_foundations::opaque_representations::validate(module)?;
    let storage_graph = terminal_semantics::storage::type_graph::StorageTypeGraph::new(
        &module.types.structural_types,
    )
    .map_err(storage_graph_error)?;
    declaration_foundations::opaque_representations::validate_lifecycle(module, &storage_graph)?;
    let attachment_storage = storage_graph
        .storage_reachable_from(
            module
                .machines
                .iter()
                .filter_map(|machine| machine.attachment),
        )
        .map_err(storage_graph_error)?;
    target_layouts::validate(module, &attachment_storage)?;
    native_layouts::validate(module)?;
    for declaration in &module.types.structural_types {
        structural_type_foundations::validate_type_shape(module, declaration, &attachment_storage)?;
    }
    storage_graph
        .validate_acyclic()
        .map_err(storage_graph_error)?;
    terminal_semantics::owned_structure::validate_intrinsic_claim_roots(
        &module.types.structural_types,
    )
    .map_err(CodecError::MalformedStructuralFoundation)?;
    Ok(())
}

pub(crate) fn validate_structural_foundation(
    analyses: &mut terminal_semantics::ModuleAnalyses<'_>,
    sealed: &[(
        semantic_vocabulary::MachineId,
        semantic_vocabulary::ObligationId,
    )],
) -> Result<(), CodecError> {
    let module = analyses.module();
    validate_callable_scalar_types(module)?;
    terminal_semantics::calls::callable_refinement::validate_descriptor_refinement_evidence(module)
        .map_err(CodecError::MalformedStructuralFoundation)?;
    terminal_semantics::callable_envelopes::validate_callable_operational_refinements(module)
        .map_err(CodecError::MalformedStructuralFoundation)?;
    validate_callable_contracts(analyses)?;
    terminal_semantics::calls::callable_refinement::validate_callable_result_refinements_in(
        analyses,
    )
    .map_err(|error| CodecError::MalformedCallableResult {
        machine: error.machine,
        reason: error.detail.as_ref().into(),
    })?;
    terminal_semantics::nominal_cleanup::validate_selections(module)
        .map_err(CodecError::MalformedStructuralFoundation)?;
    terminal_semantics::nominal_cleanup::validate_normal_returns(module)
        .map_err(CodecError::MalformedStructuralFoundation)?;
    for definition in &module.scalars.scalar_predicate_definitions {
        if !module
            .identities
            .text(definition.declaration)
            .is_some_and(|text| !text.is_empty())
        {
            return malformed("scalar predicate has no exact declaration identity");
        }
        // Scalar inputs are unrestricted. Never discard a qualification when
        // checking the mathematical declaration under its own parameters.
        if definition
            .parameters
            .iter()
            .any(|parameter| !parameter.qualifications.is_empty())
        {
            return malformed("qualified scalar predicate input is not supported");
        }
        let context = semantic_vocabulary::PropositionContext::from_value_types(
            definition
                .parameters
                .iter()
                .map(|parameter| (parameter.id, parameter.scalar_type)),
        )
        .map_err(CodecError::MalformedProposition)?;
        let Some(body) = definition
            .clause_body()
            .map_err(CodecError::MalformedStructuralFoundation)?
        else {
            continue;
        };
        context
            .validate(body)
            .map_err(CodecError::MalformedProposition)?;
    }
    scalar_applications::validate(analyses, sealed)?;
    task_activation::validate(module)?;
    module
        .scalars
        .folded_constants
        .validate(module)
        .map_err(CodecError::MalformedStructuralFoundation)?;
    scalar_qualifications::validate(analyses)?;
    scalar_boundary_contracts::validate_declarations(module)?;
    scalar_fields::validate(analyses)?;
    terminal_semantics::quotients::validate_quotient_catalog(module)
        .map_err(CodecError::MalformedStructuralFoundation)?;
    terminal_semantics::closed_reach::validate_closed_reach_applications(module)
        .map_err(CodecError::MalformedStructuralFoundation)?;
    terminal_semantics::closed_conformances::validate_closed_conformances(module)
        .map_err(CodecError::MalformedStructuralFoundation)?;
    for row in &module.access.access_view_inputs {
        access_view_input_parameter(module, row).map_err(CodecError::AccessViewInput)?;
    }
    validate_access_view_plans(module).map_err(CodecError::AccessViewPlan)?;
    validate_access_lifecycle_plans(module).map_err(CodecError::MalformedStructuralFoundation)?;
    validate_portable_entry(analyses)?;
    let analyses = &*analyses;
    validate_boundary_application_operations(module)?;
    validate_callback_registrars(module)?;
    installed_interrupts::validate(module)?;
    for disposal in &module.proofs.assembly_linear_disposals {
        if module.machine(disposal.machine).is_none() {
            return malformed("assembly linear disposal references an unknown machine");
        }
    }
    for domain in &module.types.structural_domains {
        if module.identities.text(domain.subject_identity).is_none() {
            return malformed("structural domain has an out-of-range subject application identity");
        }
    }
    require_unique_nonempty_identities(
        &module.identities,
        module
            .types
            .structural_domains
            .iter()
            .map(|declaration| declaration.identity),
        "structural domain identity",
    )?;
    require_unique_nonempty_identities(
        &module.identities,
        module
            .interfaces
            .services
            .iter()
            .map(|declaration| declaration.identity),
        "service identity",
    )?;
    require_unique_nonempty_identities(
        &module.identities,
        module
            .interfaces
            .boundary_machines
            .iter()
            .map(|declaration| declaration.identity),
        "boundary machine identity",
    )?;

    declaration_foundations::validate_domains(analyses)?;
    declaration_foundations::validate_services(module)?;
    if !strictly_increasing(module.interfaces.external_providers.iter()) {
        return malformed("external provider conformances must be canonical and unique");
    }
    let boundary_identities = if !module.interfaces.external_providers.is_empty()
        && !module.interfaces.boundary_machines.is_empty()
    {
        let mut indexed: Vec<_> = module
            .interfaces
            .boundary_machines
            .iter()
            .map(|boundary| (boundary.identity, boundary.numeric_intrinsic))
            .collect();
        if indexed.len() > 1 && !indexed.is_sorted_by_key(|&(identity, _)| identity) {
            indexed.sort_unstable_by_key(|&(identity, _)| identity);
        }
        indexed
    } else {
        Vec::new()
    };
    for candidate in &module.interfaces.external_providers {
        candidate
            .validate(&module.identities)
            .map_err(CodecError::MalformedStructuralFoundation)?;
        if !boundary_identities.is_empty() {
            let start = boundary_identities
                .partition_point(|&(identity, _)| identity < candidate.requirement_identity);
            for &(identity, numeric_intrinsic) in &boundary_identities[start..] {
                if identity != candidate.requirement_identity {
                    break;
                }
                if numeric_intrinsic != candidate.numeric_intrinsic {
                    return malformed("external provider disagrees with boundary numeric meaning");
                }
            }
        }
    }
    unoptimized_behavior::validate(module)?;
    declaration_foundations::validate_calling_signatures(module)?;
    for boundary in &module.interfaces.boundary_machines {
        declaration_foundations::validate_boundary_machine(analyses, boundary)?;
        terminal_semantics::content_transformations::declarations::boundary(module, boundary)
            .map_err(CodecError::MalformedStructuralFoundation)?;
    }
    for candidate in &module.interfaces.provider_candidates {
        declaration_foundations::validate_provider_candidate(module, candidate)?;
    }
    terminal_semantics::references::validate_provider_reference_outputs_in(analyses)
        .map_err(CodecError::MalformedStructuralFoundation)?;
    for row in &module.interfaces.provider_instance_requirements {
        if std::iter::once(row.template)
            .chain(
                row.required_instances
                    .iter()
                    .map(|instance| instance.requirement_identity),
            )
            .any(|identity| {
                !module
                    .identities
                    .text(identity)
                    .is_some_and(|text| !text.is_empty())
            })
        {
            return malformed(
                "provider instance requirement has an empty or unknown callable identity",
            );
        }
        if let Some(owner) = &row.selecting_declaration {
            if !module
                .identities
                .text(owner.identity())
                .is_some_and(|text| !text.is_empty())
                || !module
                    .identities
                    .text(row.source_candidate_identity)
                    .is_some_and(|text| !text.is_empty())
            {
                return malformed(
                    "provider instance obligation lost its choosing declaration or realization template",
                );
            }
        } else if !row.source_candidate_identity.is_absent() {
            return malformed(
                "requirement-only provider obligation has a realization template without a choosing owner",
            );
        }
        for instance in &row.required_instances {
            if row.selecting_declaration.is_some() {
                if !module
                    .identities
                    .text(instance.candidate_identity)
                    .is_some_and(|text| !text.is_empty())
                {
                    return malformed(
                        "checked provider obligation lost its closed realization identity",
                    );
                }
            } else if !instance.candidate_identity.is_absent() {
                return malformed(
                    "requirement-only provider obligation carries a closed realization",
                );
            }
            if (!instance.receiving_application.is_absent()
                && (!module
                    .identities
                    .text(instance.declaration_application)
                    .is_some_and(|text| !text.is_empty())
                    || !module
                        .identities
                        .text(instance.receiving_application)
                        .is_some_and(|text| !text.is_empty())))
                || instance.receiving_region_arguments.iter().any(|identity| {
                    !module
                        .identities
                        .text(*identity)
                        .is_some_and(|text| !text.is_empty())
                })
                || (instance.receiving_application.is_absent()
                    && (!instance.declaration_application.is_absent()
                        || !instance.receiving_region_arguments.is_empty()))
            {
                return malformed(
                    "provider instance obligation has an invalid receiving application or region tuple",
                );
            }
        }
    }
    let contracts = terminal_semantics::inhabitation::TerminalContracts::from_slice(
        &module.types.structural_types,
    );
    let inhabitation = terminal_semantics::inhabitation::Inhabitation::prepare(&contracts)
        .map_err(|_| {
            CodecError::MalformedStructuralFoundation(
                "no-normal validation has incomplete declared type contracts",
            )
        })?;
    let no_dynamic_calls = analyses.has_no_dynamic_calls();
    let mut transfer_roots = Vec::new();
    let mut view_roots = Vec::new();
    let mut transfer_query_counts = vec![0usize; module.machines.len()];
    for (slot, machine) in module.machines.iter().enumerate() {
        let count = machine_foundations::machine_transfer_query_count(analyses, machine);
        transfer_query_counts[slot] = count;
        if no_dynamic_calls {
            if count > 0 {
                transfer_roots.push(machine.id);
            }
            if machine_foundations::machine_needs_view_membership_analysis(machine) {
                view_roots.push(machine.id);
            }
        }
    }
    let shared_transfer_rows = if !transfer_roots.is_empty() {
        analyses
            .descriptor_closure(
                terminal_semantics::descriptor_results::DescriptorSlotKind::BorrowedStorage,
                transfer_roots.clone(),
            )
            .ok()
    } else {
        None
    };
    let shared_views_rows = if !view_roots.is_empty() {
        analyses
            .descriptor_closure(
                terminal_semantics::descriptor_results::DescriptorSlotKind::Views,
                view_roots.clone(),
            )
            .ok()
    } else {
        None
    };
    let workers = std::thread::available_parallelism()
        .map_err(|_| {
            CodecError::MalformedStructuralFoundation("machine validation worker count unavailable")
        })?
        .get()
        .min(8);
    if module.machines.len() < 128 || workers <= 1 {
        let mut shared_transfer_analysis = shared_transfer_rows.as_ref().map(|rows| {
            analyses.analysis(
                terminal_semantics::descriptor_results::DescriptorSlotKind::BorrowedStorage,
                rows,
            )
        });
        let mut shared_views_analysis = shared_views_rows.as_ref().map(|rows| {
            analyses.analysis(
                terminal_semantics::descriptor_results::DescriptorSlotKind::Views,
                rows,
            )
        });
        let reference_memberships =
            terminal_semantics::ReferenceResultMemberships::new_in(analyses);
        for (slot, machine) in module.machines.iter().enumerate() {
            let shared_transfer = match (
                shared_transfer_rows.as_ref(),
                shared_transfer_analysis.as_mut(),
            ) {
                (Some(rows), Some(analysis)) => Some((rows, analysis)),
                _ => None,
            };
            let shared_views = match (shared_views_rows.as_ref(), shared_views_analysis.as_mut()) {
                (Some(rows), Some(analysis)) => Some((rows, analysis)),
                _ => None,
            };
            machine_foundations::validate_machine(
                analyses,
                machine,
                &inhabitation,
                transfer_query_counts[slot],
                shared_transfer,
                shared_views,
                &reference_memberships,
            )?;
        }
    } else {
        // Independent machine bodies share the frozen analyses. Stripe adjacent
        // machines across workers to distribute large bodies, but always return
        // the earliest refusal in wire order, regardless of completion order.
        let shared_transfer_rows_ref = shared_transfer_rows.as_ref();
        let shared_views_rows_ref = shared_views_rows.as_ref();
        let transfer_counts_ref = &transfer_query_counts;
        std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(workers);
            for lane in 0..workers {
                let mut assigned = module
                    .machines
                    .iter()
                    .enumerate()
                    .skip(lane)
                    .step_by(workers);
                let inhabitation = &inhabitation;
                handles.push(
                    std::thread::Builder::new()
                        .spawn_scoped(scope, move || {
                            let mut shared_transfer_analysis =
                                shared_transfer_rows_ref.map(|rows| {
                                    analyses.analysis(
                                        terminal_semantics::descriptor_results::DescriptorSlotKind::BorrowedStorage,
                                        rows,
                                    )
                                });
                            let mut shared_views_analysis = shared_views_rows_ref.map(|rows| {
                                analyses.analysis(
                                    terminal_semantics::descriptor_results::DescriptorSlotKind::Views,
                                    rows,
                                )
                            });
                            let reference_memberships =
                                terminal_semantics::ReferenceResultMemberships::new_in(analyses);
                            assigned.find_map(|(slot, machine)| {
                                let shared_transfer = match (
                                    shared_transfer_rows_ref,
                                    shared_transfer_analysis.as_mut(),
                                ) {
                                    (Some(rows), Some(analysis)) => Some((rows, analysis)),
                                    _ => None,
                                };
                                let shared_views = match (
                                    shared_views_rows_ref,
                                    shared_views_analysis.as_mut(),
                                ) {
                                    (Some(rows), Some(analysis)) => Some((rows, analysis)),
                                    _ => None,
                                };
                                machine_foundations::validate_machine(
                                    analyses,
                                    machine,
                                    inhabitation,
                                    transfer_counts_ref[slot],
                                    shared_transfer,
                                    shared_views,
                                    &reference_memberships,
                                )
                                .err()
                                .map(|error| (slot, error))
                            })
                        })
                        .map_err(|_| {
                            CodecError::MalformedStructuralFoundation(
                                "cannot start machine validation worker",
                            )
                        })?,
                );
            }
            let mut failures = Vec::new();
            for handle in handles {
                if let Some(failure) = handle.join().map_err(|_| {
                    CodecError::MalformedStructuralFoundation("machine validation worker failed")
                })? {
                    failures.push(failure);
                }
            }
            if let Some((_, error)) = failures.into_iter().min_by_key(|(index, _)| *index) {
                return Err(error);
            }
            Ok(())
        })?;
    }
    terminal_semantics::content_transformations::verify_module(analyses)
        .map_err(CodecError::MalformedStructuralFoundation)?;
    case_path_foundations::validate(analyses, &contracts, &inhabitation)?;
    terminal_semantics::activation_storage::validate_module(module)
        .map_err(CodecError::MalformedStructuralFoundation)?;
    terminal_semantics::calls::evidence_calls::validate_runtime_evidence_inputs_with_analyses(
        analyses,
    )
    .map_err(CodecError::MalformedStructuralFoundation)?;
    Ok(())
}

// Fast-path the sorted endpoints before binary-searching the interior slice so out-of-range
// probes and single-element tables skip the search loop.
fn contains_sorted_value<T: Copy + Ord>(values: &[T], target: T) -> bool {
    let Some(&first) = values.first() else {
        return false;
    };
    if target < first {
        return false;
    }
    if target == first {
        return true;
    }
    let last_index = values.len() - 1;
    let last = values[last_index];
    if target > last {
        return false;
    }
    if target == last {
        return true;
    }
    if last_index <= 1 {
        return false;
    }
    values[1..last_index].binary_search(&target).is_ok()
}

fn validate_boundary_application_operations(module: &TerminalModule) -> Result<(), CodecError> {
    let demands = &module.interfaces.boundary_application_demands;
    let Some(first_demand) = demands.first() else {
        return Ok(());
    };
    let first_op = first_demand.terminal_operation();
    let last_index = demands.len() - 1;
    let last_op = demands[last_index].terminal_operation();
    let mut found = vec![false; demands.len()];
    for operation in module.operations() {
        let op_id = operation.id;
        if op_id < first_op || op_id > last_op {
            continue;
        }
        let ordinal = if op_id == first_op {
            Some(0)
        } else if op_id == last_op {
            Some(last_index)
        } else if last_index <= 1 {
            None
        } else {
            demands[1..last_index]
                .binary_search_by_key(&op_id, |demand| demand.terminal_operation())
                .ok()
                .map(|offset| 1 + offset)
        };
        if let Some(ordinal) = ordinal {
            if found[ordinal] {
                return malformed("boundary application names a repeated operation");
            }
            found[ordinal] = true;
        }
    }
    if found.iter().any(|found| !found) {
        return malformed("boundary application names an absent operation");
    }
    Ok(())
}

fn validate_callback_registrars(module: &TerminalModule) -> Result<(), CodecError> {
    if module.interfaces.callback_applications.is_empty()
        && module
            .interfaces
            .installed_interrupt_registrations
            .is_empty()
    {
        return Ok(());
    }
    let mut registrars = module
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
        .map(|application| (application.registrar_machine, application.registrar))
        .collect::<Vec<_>>();
    if registrars.is_empty() {
        return Ok(());
    }
    if registrars.len() > 1 && !registrars.windows(2).all(|pair| pair[0] < pair[1]) {
        if !registrars.is_sorted() {
            registrars.sort_unstable();
        }
        registrars.dedup();
    }
    let first_registrar = registrars[0];
    let last_index = registrars.len() - 1;
    let last_registrar = registrars[last_index];
    let mut matched = vec![false; registrars.len()];
    let mut remaining = registrars.len();
    'machines: for machine in &module.machines {
        if machine.id < first_registrar.0 || machine.id > last_registrar.0 {
            continue;
        }
        for operation in machine.operations() {
            if !matches!(operation.kind, OperationKind::BoundaryCall { .. }) {
                continue;
            }
            let key = (machine.id, operation.id);
            if key < first_registrar || key > last_registrar {
                continue;
            }
            let index = if key == first_registrar {
                Some(0)
            } else if key == last_registrar {
                Some(last_index)
            } else if last_index <= 1 {
                None
            } else {
                registrars[1..last_index]
                    .binary_search(&key)
                    .ok()
                    .map(|offset| 1 + offset)
            };
            if let Some(index) = index
                && !matched[index]
            {
                matched[index] = true;
                remaining -= 1;
                if remaining == 0 {
                    break 'machines;
                }
            }
        }
    }
    if remaining != 0 {
        return malformed("callback registrar is not a boundary call");
    }
    Ok(())
}

fn validate_portable_entry(
    analyses: &mut terminal_semantics::ModuleAnalyses<'_>,
) -> Result<(), CodecError> {
    let module = analyses.module();
    match module.entry {
        None if module.interfaces.root_service_reach == TerminalRootServiceReach::default() => {}
        Some(terminal_psi::TargetMachineCallable::Machine(machine))
            if module.machine(machine).is_some() => {}
        _ => return malformed("portable entry has no retained executable machine"),
    }
    terminal_semantics::borrowed_storage::validate_write_frames_with_analyses(analyses)
        .map_err(|error| CodecError::MalformedWriteFrame(error.to_string().into()))?;
    Ok(())
}

fn validate_provider_attachment_foundation(
    _module: &TerminalModule,
    machine: &TerminalMachine,
) -> Result<(), CodecError> {
    if machine
        .structural_places
        .iter()
        .any(|place| matches!(place.kind, StructuralPlaceKind::ProviderAttachment { .. }))
    {
        return malformed("provider-backed attachment specialization is incomplete");
    }
    Ok(())
}

fn has_structural_type(module: &TerminalModule, id: StructuralTypeId) -> bool {
    module.structural_type(id).is_some()
}

fn storage_graph_error(
    error: terminal_semantics::storage::type_graph::StorageGraphError,
) -> CodecError {
    use terminal_semantics::storage::type_graph::StorageGraphError;
    CodecError::MalformedStructuralFoundation(match error {
        StorageGraphError::MissingType(_) => {
            "structural type graph references a missing declaration"
        }
        StorageGraphError::DuplicateType(_) => "structural type graph repeats an identity",
        StorageGraphError::Cycle(_) => "structural type graph contains a by-value cycle",
    })
}

#[cfg(test)]
fn validate_structural_type_graph(
    declarations: &[terminal_psi::StructuralTypeDeclaration],
) -> Result<(), CodecError> {
    terminal_semantics::storage::type_graph::StorageTypeGraph::new(declarations)
        .and_then(|graph| graph.validate_acyclic())
        .map_err(storage_graph_error)?;
    terminal_semantics::owned_structure::validate_intrinsic_claim_roots(declarations)
        .map_err(CodecError::MalformedStructuralFoundation)
}

#[test]
fn shared_storage_graph_preserves_codec_cycle_rejection() {
    let id = StructuralTypeId::new(29).unwrap();
    let declaration = terminal_psi::StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        id,
        identity: terminal_psi::TerminalIdentityIndex(1),
        requires: Vec::new(),
        quotient_carrier: None,
        owns_linear_claim: false,
        no_code_affine_cleanup: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
        shape: StructuralTypeShape::FixedArray {
            element: id,
            length: terminal_psi::ArrayExtent::Literal(1),
        },
    };
    assert_eq!(
        validate_structural_type_graph(&[declaration]),
        Err(CodecError::MalformedStructuralFoundation(
            "structural type graph contains a by-value cycle"
        ))
    );
}

// Service IDs are usually dense and 1-based, so probe `id - 1` in O(1) before falling back
// to endpoint checks and binary search for sparse ID tables.
fn find_service_slot(service_ids: &[ServiceId], id: ServiceId) -> usize {
    if let Some(slot) = id
        .get()
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && service_ids.get(slot) == Some(&id)
    {
        return slot;
    }
    if service_ids.first() == Some(&id) {
        return 0;
    }
    let last_index = service_ids.len() - 1;
    if service_ids[last_index] == id {
        return last_index;
    }
    1 + service_ids[1..last_index]
        .binary_search(&id)
        .expect("service parent targets were validated before graph traversal")
}

fn check_service_cycles(module: &TerminalModule) -> Result<(), CodecError> {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Visit {
        Unseen,
        Active,
        Finished,
    }

    let mut service_ids = module
        .interfaces
        .services
        .iter()
        .map(|declaration| declaration.id)
        .collect::<Vec<_>>();
    if !service_ids.is_sorted() {
        service_ids.sort_unstable();
    }
    let mut states = vec![Visit::Unseen; service_ids.len()];
    // Keep one parent iterator per active service. The depth of an incoming
    // graph must not determine how much of the thread stack receipt uses.
    let mut stack = Vec::new();
    for declaration in &module.interfaces.services {
        let root = find_service_slot(&service_ids, declaration.id);
        if states[root] == Visit::Finished {
            continue;
        }
        states[root] = Visit::Active;
        stack.push((root, declaration.parents.iter()));
        while let Some((slot, parents)) = stack.last_mut() {
            let Some(&parent) = parents.next() else {
                states[*slot] = Visit::Finished;
                stack.pop();
                continue;
            };
            let parent_slot = find_service_slot(&service_ids, parent);
            match states[parent_slot] {
                Visit::Active => return malformed("service parent graph contains a cycle"),
                Visit::Finished => continue,
                Visit::Unseen => {
                    let parent = module
                        .service(parent)
                        .expect("service parent targets were validated before graph traversal");
                    states[parent_slot] = Visit::Active;
                    stack.push((parent_slot, parent.parents.iter()));
                }
            }
        }
    }
    Ok(())
}

fn validate_service_parent_graph(module: &TerminalModule) -> Result<(), CodecError> {
    let mut descending = true;
    for service in &module.interfaces.services {
        for &parent in &service.parents {
            if parent == service.id || !has_service(module, parent) {
                return malformed("service references itself or an unknown parent");
            }
            descending &= parent < service.id;
        }
    }
    // Strictly decreasing service IDs prove acyclicity, including for
    // sparse IDs. Every nonempty row still needs the ancestor check.
    if !descending {
        check_service_cycles(module)?;
    }
    for declaration in &module.interfaces.services {
        if declaration.parents.is_empty() {
            continue;
        }
        let sorted_parents = declaration.parents.is_sorted();
        for parent in &declaration.parents {
            let parent = module
                .service(*parent)
                .expect("service parent targets were validated before closure validation");
            if parent.parents.is_empty() {
                continue;
            }
            let missing_ancestor = if sorted_parents {
                parent
                    .parents
                    .iter()
                    .any(|&ancestor| !contains_sorted_value(&declaration.parents, ancestor))
            } else {
                parent
                    .parents
                    .iter()
                    .any(|ancestor| !declaration.parents.contains(ancestor))
            };
            if missing_ancestor {
                return malformed("service parent closure is incomplete");
            }
        }
    }
    Ok(())
}

fn has_service(module: &TerminalModule, id: ServiceId) -> bool {
    module.service(id).is_some()
}

fn require_known_services(
    module: &TerminalModule,
    services: &[ServiceId],
) -> Result<(), CodecError> {
    if services.is_empty() {
        return Ok(());
    }
    if services
        .iter()
        .any(|service| !has_service(module, *service))
    {
        return malformed("published service row references an unknown service");
    }
    Ok(())
}

fn require_unique_nonempty_identities(
    table: &terminal_psi::TerminalIdentityTable,
    identities: impl Iterator<Item = TerminalIdentityIndex> + Clone,
    label: &'static str,
) -> Result<(), CodecError> {
    // As in Omega's foundation validator, ordered rows need only the previous
    // index. A declaration can legitimately reuse an earlier interned name.
    let mut previous = TerminalIdentityIndex::ABSENT;
    let mut ordered = true;
    for identity in identities.clone() {
        if identity.is_absent() || identity == previous || table.text(identity).is_none() {
            return malformed(label);
        }
        ordered &= previous < identity;
        previous = identity;
    }
    if !ordered {
        let mut seen: Vec<_> = identities.collect();
        seen.sort_unstable();
        if seen.windows(2).any(|pair| pair[0] == pair[1]) {
            return malformed(label);
        }
    }
    Ok(())
}
