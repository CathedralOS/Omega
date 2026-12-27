// Validates callable scalar types, machine and boundary callable envelopes, declaration identity
// references, and bodyless vs. body-owned callable contracts.

use super::super::*;

pub(in crate::foundation_validation) fn validate_callable_scalar_types(
    module: &TerminalModule,
) -> Result<(), CodecError> {
    use terminal_psi::{BoundaryMachineResult, StructuralTypeShape};
    let check = |scalar| {
        module
            .execution
            .callables
            .validate_scalar_type(scalar)
            .map_err(CodecError::MalformedStructuralFoundation)
    };
    let boundary_result = |result: &BoundaryMachineResult| {
        if let BoundaryMachineResult::Scalar(result) = result {
            check(result.scalar_type)?;
        }
        Ok::<(), CodecError>(())
    };
    let field = |field: &terminal_psi::StructuralFieldDeclaration| {
        if let Some(scalar) = field
            .field_type
            .scalar_type()
            .or_else(|| field.field_type.atomic_scalar_type())
        {
            check(scalar)?;
        }
        if let Some(stored) = field
            .storage
            .as_ref()
            .and_then(|storage| storage.stored_scalar())
        {
            check(stored)?;
        }
        Ok::<(), CodecError>(())
    };
    for declaration in &module.types.structural_types {
        if let Some(restriction) = &declaration.scalar_restriction
            && let Some(scalar) = restriction
                .scalar_type()
                .or_else(|| restriction.atomic_scalar_type())
        {
            check(scalar)?;
        }
        if let StructuralTypeShape::PrimitiveScalar(scalar) = &declaration.shape {
            check(*scalar)?;
        } else {
            for value in declaration.shape.fields() {
                field(value)?;
            }
        }
    }
    for machine in &module.machines {
        for value in proof_values(machine).chain(machine.result.scalar_ref()) {
            check(value.scalar_type)?;
        }
    }
    for contract in &module.execution.declaration_contracts {
        for formal in contract
            .parameters
            .iter()
            .chain(&contract.erased_scalar_formals)
            .chain(contract.result.scalar_ref())
        {
            check(formal.scalar_type)?;
        }
    }
    for boundary in &module.interfaces.boundary_machines {
        for scalar in &boundary.scalar_parameters {
            check(*scalar)?;
        }
        boundary_result(&boundary.result)?;
    }
    for (ordinal, contract) in module.execution.callables.contracts.iter().enumerate() {
        if usize::try_from(contract.id.get() - 1).ok() != Some(ordinal)
            || contract.requirement.is_some_and(|requirement| {
                !module
                    .identities
                    .text(requirement)
                    .is_some_and(|text| !text.is_empty())
            })
            || !module
                .identities
                .text(contract.identity)
                .is_some_and(|text| !text.is_empty())
        {
            return malformed(
                "callable contract catalog has a stale coordinate or missing identity",
            );
        }
        for value in contract
            .scalar_parameters
            .iter()
            .chain(&contract.proof.erased_scalar_formals)
            .chain(contract.proof_result.scalar_ref())
        {
            check(value.scalar_type)?;
        }
        boundary_result(&contract.result)?;
    }
    for (ordinal, row) in module
        .execution
        .callables
        .machine_envelopes
        .iter()
        .enumerate()
    {
        if let Some(row) = row
            && (usize::try_from(row.machine.get() - 1).ok() != Some(ordinal)
                || !module
                    .machine(row.machine)
                    .is_some_and(|machine| machine.declaration.is_some()))
        {
            return malformed("named callable envelope has no exact checked machine declaration");
        }
    }
    let raw_boundaries = &module.interfaces.boundary_machines;
    let boundaries_strict = raw_boundaries
        .windows(2)
        .all(|pair| pair[0].id < pair[1].id);
    let deduped_boundaries = (!boundaries_strict).then(|| {
        let mut boundaries: Vec<_> = raw_boundaries
            .iter()
            .map(|boundary| (boundary.id, boundary))
            .collect();
        if !boundaries.is_sorted_by_key(|&(id, _)| id) {
            boundaries.sort_by_key(|&(id, _)| id);
        }
        // Preserve last-wins semantics if duplicate IDs appear in an untrusted wire module.
        if boundaries.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            let mut write = 0usize;
            for read in 0..boundaries.len() {
                if write > 0 && boundaries[write - 1].0 == boundaries[read].0 {
                    boundaries[write - 1] = boundaries[read];
                } else {
                    boundaries[write] = boundaries[read];
                    write += 1;
                }
            }
            boundaries.truncate(write);
        }
        boundaries
    });
    let mut boundary_cursor = 0usize;
    for (ordinal, row) in module
        .execution
        .callables
        .boundary_envelopes
        .iter()
        .enumerate()
    {
        let Some(row) = row else {
            continue;
        };
        if usize::try_from(row.boundary.get() - 1).ok() != Some(ordinal) {
            return malformed("boundary callable envelope has a stale catalog coordinate");
        }
        let boundary = match &deduped_boundaries {
            Some(boundaries) => {
                let Some(slot) =
                    find_by_key_from(boundaries, boundary_cursor, row.boundary, |&(id, _)| id)
                else {
                    return malformed(
                        "boundary callable envelope has no exact boundary declaration",
                    );
                };
                boundary_cursor = slot + 1;
                boundaries[slot].1
            }
            None => {
                let Some(slot) =
                    find_by_key_from(raw_boundaries, boundary_cursor, row.boundary, |boundary| {
                        boundary.id
                    })
                else {
                    return malformed(
                        "boundary callable envelope has no exact boundary declaration",
                    );
                };
                boundary_cursor = slot + 1;
                &raw_boundaries[slot]
            }
        };
        let Some(declaration) = boundary.declaration.as_ref() else {
            return malformed("boundary callable envelope has no checked source declaration");
        };
        let entries_match = row
            .envelope
            .invocations
            .iter()
            .filter_map(|entry| match entry {
                terminal_psi::TerminalCallableInvocation::Service(service) => Some(*service),
                terminal_psi::TerminalCallableInvocation::Parameter(_)
                | terminal_psi::TerminalCallableInvocation::ProjectedParameter { .. } => None,
            })
            .eq(boundary.published_synchronous_entries.iter().copied());
        let unconditional_termination = matches!(
            &row.envelope.termination,
            terminal_psi::TerminalCallableTermination::Terminates { premises } if premises.is_empty()
        );
        if row.envelope.service_reach != boundary.published_service_ceiling
            || !entries_match
            || row.envelope.suspends != declaration.source.published_may_suspend
            || row.envelope.blocks != declaration.source.published_may_block
            || unconditional_termination != boundary.unconditional_termination
        {
            return malformed("boundary callable envelope differs from its checked publication");
        }
    }
    let check_boundary_has_envelope = |boundary: &terminal_psi::BoundaryMachineDeclaration| {
        if boundary.declaration.is_some()
            && module
                .execution
                .callables
                .boundary_envelope(boundary.id)
                .is_none()
        {
            return malformed("checked boundary declaration has no complete callable envelope");
        }
        Ok(())
    };
    match &deduped_boundaries {
        Some(boundaries) => {
            for &(_, boundary) in boundaries {
                check_boundary_has_envelope(boundary)?;
            }
        }
        None => {
            for boundary in raw_boundaries {
                check_boundary_has_envelope(boundary)?;
            }
        }
    }
    for domain in &module.types.scalar_qualifications.domains {
        check(domain.carrier)?;
    }
    for application in module.scalars.scalar_applications.declarations() {
        if let Some(scalar) = application.scalar_type() {
            check(scalar)?;
        }
    }
    Ok(())
}

// Declaration identities keep the same full reference walk wherever the
// declaration is received. Each receiving context keeps its own diagnostic.
pub(in crate::foundation_validation) fn declaration_identity_references(
    declaration: &terminal_psi::CheckedMachineDeclaration,
) -> impl Iterator<Item = terminal_psi::TerminalIdentityIndex> + '_ {
    [
        declaration.machine.identity(),
        declaration.state.identity(),
        declaration.semantic_declaration,
        declaration.callable,
        declaration.result_type,
    ]
    .into_iter()
    .chain(declaration.parameter_types.iter().copied())
    .chain(
        declaration
            .specialization
            .iter()
            .flat_map(|specialization| {
                [
                    specialization.template.identity(),
                    specialization.template_entry.identity(),
                    specialization.template_callable,
                    specialization.template_semantic_declaration,
                ]
                .into_iter()
                .chain(
                    specialization
                        .capture
                        .iter()
                        .map(|capture| capture.template_identity),
                )
            }),
    )
}

// A received callable promise may name its inputs and result, regardless of
// whether the module also contains its body. In particular, an entry-time
// field read needs an actual input; a result has no invocation-entry value.
fn validate_contract_formals(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    owner: Option<semantic_vocabulary::MachineId>,
    contract: &terminal_psi::MachineContract,
    has_content_projections: bool,
) -> Result<(), CodecError> {
    let module = analyses.module();
    use semantic_vocabulary::{PropositionContext, StructuralPlaceKind};
    use terminal_psi::TerminalMachineResult;

    let has_crash_predicates = contract
        .crash_routes
        .iter()
        .chain(contract.declared_crash_routes.iter().flatten())
        .any(|bucket| {
            bucket
                .alternatives
                .iter()
                .any(|guard| matches!(guard, terminal_psi::CrashRouteGuard::Predicate(_)))
        });
    let has_input_clauses = !contract.requires.is_empty()
        || !contract.source_checked_requires.is_empty()
        || has_crash_predicates;
    let has_ensure_clauses =
        !contract.ensures.is_empty() || !contract.outcome_specific_ensures.is_empty();
    let has_result_binding = contract.result.scalar_ref().is_some()
        || matches!(contract.result, TerminalMachineResult::Structural(_));
    let places_iter = || {
        contract.structural_parameters.iter().map(|parameter| {
            (
                parameter.place,
                StructuralPlaceKind::Parameter {
                    position: parameter.position,
                },
            )
        })
    };
    let requires = if has_input_clauses {
        Some(
            PropositionContext::from_value_types_and_places(
                contract
                    .parameters
                    .iter()
                    .chain(&contract.erased_scalar_formals)
                    .map(|formal| (formal.id, formal.scalar_type)),
                places_iter(),
            )
            .map_err(CodecError::MalformedProposition)?,
        )
    } else {
        None
    };
    let input_root = |place| {
        terminal_psi::StructuralParameterDeclaration::find_by_place(
            &contract.structural_parameters,
            place,
        )
        .filter(|parameter| parameter.access != StructuralAccess::WriteOnlyBorrow)
        .map(|parameter| parameter.structural_type)
    };
    let input_value = |id| {
        contract
            .parameters
            .iter()
            .chain(&contract.erased_scalar_formals)
            .find(|parameter| parameter.id == id)
            .map(|parameter| parameter.scalar_type)
    };
    let validate_input = |proposition: &semantic_vocabulary::Proposition| {
        requires
            .as_ref()
            .expect("input context built when input clauses exist")
            .validate(proposition)
            .map_err(CodecError::MalformedProposition)?;
        scalar_observations::validate(analyses, owner, proposition, &input_root, &input_value)
    };
    for proposition in contract
        .requires
        .iter()
        .chain(&contract.source_checked_requires)
    {
        validate_input(proposition)?;
    }
    let result_place = match &contract.result {
        TerminalMachineResult::Structural(result) => {
            if analyses
                .types()
                .find_declaration(result.structural_type)
                .is_none()
            {
                return malformed("public contract result references an unknown type");
            }
            validate_structural_qualifications(
                analyses,
                result.structural_type,
                &result.qualifications,
                &result.projected_qualifications,
            )?;
            Some((result.place, result.structural_type))
        }
        TerminalMachineResult::Unit | TerminalMachineResult::Scalar(_) => None,
    };
    if has_ensure_clauses {
        let ensures_owned = if has_result_binding || requires.is_none() {
            Some(
                PropositionContext::from_value_types_and_places(
                    contract
                        .parameters
                        .iter()
                        .chain(&contract.erased_scalar_formals)
                        .chain(contract.result.scalar_ref())
                        .map(|formal| (formal.id, formal.scalar_type)),
                    places_iter()
                        .chain(result_place.map(|(place, _)| (place, StructuralPlaceKind::Result))),
                )
                .map_err(CodecError::MalformedProposition)?,
            )
        } else {
            None
        };
        let ensures = ensures_owned
            .as_ref()
            .or(requires.as_ref())
            .expect("ensures context available");
        for (proposition, normal_return) in contract
            .ensures
            .iter()
            .map(|clause| (&clause.proposition, true))
            .chain(
                contract
                    .outcome_specific_ensures
                    .iter()
                    .map(|clause| (&clause.proposition, false)),
            )
        {
            ensures
                .validate(proposition)
                .map_err(CodecError::MalformedProposition)?;
            scalar_observations::validate_with_returned_stores(
                analyses,
                owner,
                proposition,
                (normal_return && owner.is_some() && contract.selected_application.is_none())
                    .then_some(contract),
                &|place| {
                    input_root(place).or_else(|| {
                        result_place
                            .filter(|(id, _)| *id == place)
                            .map(|(_, ty)| ty)
                    })
                },
                &|id| {
                    input_value(id).or_else(|| {
                        contract
                            .result
                            .scalar_ref()
                            .filter(|result| result.id == id)
                            .map(|result| result.scalar_type)
                    })
                },
            )?;
        }
    }
    if has_crash_predicates {
        for bucket in contract
            .crash_routes
            .iter()
            .chain(contract.declared_crash_routes.iter().flatten())
        {
            for guard in &bucket.alternatives {
                if let terminal_psi::CrashRouteGuard::Predicate(predicate) = guard {
                    validate_input(predicate.proposition())?;
                }
            }
        }
    }
    for claim in &contract.entry_claims {
        let parameter = terminal_psi::StructuralParameterDeclaration::find_by_place(
            &contract.structural_parameters,
            claim.input,
        )
        .ok_or(CodecError::MalformedStructuralFoundation(
            "public contract claim has no structural formal",
        ))?;
        if parameter.multiplicity == StructuralMultiplicity::Unrestricted {
            return malformed("public contract claim cannot bind an unrestricted formal");
        }
        validate_structural_path_in(analyses, parameter.structural_type, &claim.path)?;
    }
    if has_content_projections {
        terminal_semantics::content_transformations::entry_claims::validate_declared_entry_contents(
            &module.types.structural_types,
            &module.types.structural_domains,
            &module.identities,
            contract,
        )
        .map_err(CodecError::MalformedStructuralFoundation)?;
    } else if contract.content_entry_claims.iter().any(|binding| {
        contract
            .entry_claims
            .binary_search_by_key(&binding.claim, |entry| entry.claim)
            .is_ok()
    }) {
        return malformed(
            "entry content differs from its owned structural claim and qualification",
        );
    }
    Ok(())
}

// Bodyless declarations retain descriptive source identities. Their absence
// of code adds no trust to the promises shared with executable contracts.
pub(in crate::foundation_validation) fn validate_callable_contracts(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
) -> Result<(), CodecError> {
    let module = analyses.module();
    if module
        .machines
        .iter()
        .any(|machine| machine.contract.selected_application.is_some())
    {
        return malformed("a physical body contract carries an invocation-specific selection");
    }
    // Existing bodies are addressed by MachineId, even when an older producer
    // reused a contract coordinate. A new declaration-only coordinate must
    // never alias one of those body-owned contracts.
    if !module.execution.declaration_contracts.is_empty() && !module.machines.is_empty() {
        let mut body_contracts = module
            .machines
            .iter()
            .map(|machine| machine.contract.id)
            .collect::<Vec<_>>();
        if !body_contracts.is_sorted() {
            body_contracts.sort_unstable();
        }
        for contract in &module.execution.declaration_contracts {
            if contains_sorted_key(&body_contracts, contract.id) {
                return malformed("bodyless contract aliases a body-owned contract identity");
            }
        }
    }
    let has_content_projections =
        terminal_semantics::content_transformations::entry_claims::has_content_projection_domains(
            &module.types.structural_domains,
        );
    let mut known_services: Vec<semantic_vocabulary::ServiceId> = module
        .interfaces
        .services
        .iter()
        .map(|service| service.id)
        .collect();
    if known_services.len() > 1 && !known_services.is_sorted() {
        known_services.sort_unstable();
    }
    let check_services = |services: &[semantic_vocabulary::ServiceId]| -> Result<(), CodecError> {
        if services.is_empty() {
            return Ok(());
        }
        if services
            .iter()
            .any(|service| !contains_sorted_key(&known_services, *service))
        {
            return malformed("published service row references an unknown service");
        }
        Ok(())
    };
    let machine_slots = analyses.machine_slots();
    for (contract, application, owner, owner_machine) in module
        .execution
        .declaration_contracts
        .iter()
        .map(|contract| {
            let owner = contract
                .selected_application
                .as_ref()
                .map(|selected| selected.realization);
            let owner_machine = owner
                .and_then(|id| machine_slots.slot(id))
                .map(|slot| &module.machines[slot]);
            (contract, None, owner, owner_machine)
        })
        .chain(module.machines.iter().map(|machine| {
            (
                &machine.contract,
                machine.closed_reach_application.as_ref(),
                Some(machine.id),
                Some(machine),
            )
        }))
    {
        let [suspension, blocking] =
            terminal_semantics::calls::operational_dependencies::fixed_ceilings(
                contract,
                application,
            );
        if contract
            .declared_service_reach
            .as_ref()
            .is_some_and(|row| row != &contract.published_service_ceiling)
            || contract
                .declared_synchronous_entries
                .as_ref()
                .is_some_and(|row| row != &contract.published_synchronous_entries)
            || !terminal_semantics::calls::operational_dependencies::declared_crash_routes_match_in_module(
                module,
                contract,
                application.and(owner_machine),
            )
            || suspension.is_some_and(|allowed| allowed != contract.published_may_suspend)
            || blocking.is_some_and(|allowed| allowed != contract.published_may_block)
        {
            return malformed("authored callable effects differ from their published promises");
        }
        check_services(
            contract
                .declared_service_reach
                .as_deref()
                .unwrap_or_default(),
        )?;
        check_services(
            contract
                .declared_synchronous_entries
                .as_deref()
                .unwrap_or_default(),
        )?;
        validate_contract_formals(analyses, owner, contract, has_content_projections)?;
    }
    for contract in &module.execution.declaration_contracts {
        contract
            .validate_parameter_order()
            .map_err(CodecError::MalformedStructuralFoundation)?;
        let declaration =
            contract
                .declaration
                .as_ref()
                .ok_or(CodecError::MalformedStructuralFoundation(
                    "public contract has no source declaration",
                ))?;
        if declaration.contract == [0; 32] {
            return malformed("public contract has no source commitment");
        }
        if declaration.published_may_suspend != contract.published_may_suspend
            || declaration.published_may_block != contract.published_may_block
        {
            return malformed("public operational contract differs from its source declaration");
        }
        for identity in declaration_identity_references(declaration) {
            if !module
                .identities
                .text(identity)
                .is_some_and(|text| !text.is_empty())
            {
                return malformed("public contract lost an exact source identity");
            }
        }
        if declaration.parameter_types.len()
            != contract.parameter_order.len()
                + contract.erased_scalar_formals.len()
                + contract
                    .erased_proof_formals
                    .iter()
                    .filter(|formal| {
                        matches!(
                            formal.source,
                            terminal_psi::ProofFormalSource::ValueParameter(_)
                        )
                    })
                    .count()
        {
            return malformed("public contract source signature has another formal roster");
        }
        validate_structural_parameters(analyses, &contract.structural_parameters)?;
        check_services(&contract.published_service_ceiling)?;
        check_services(&contract.published_synchronous_entries)?;
        for formal in contract
            .parameters
            .iter()
            .chain(&contract.erased_scalar_formals)
            .chain(contract.result.scalar_ref())
        {
            if qualification_domains(module, formal.qualifications).is_none() {
                return malformed("public contract scalar formal has unknown qualifications");
            }
        }
    }
    Ok(())
}

fn find_by_key_from<T, K: Copy + Ord>(
    items: &[T],
    start: usize,
    target: K,
    key: impl Fn(&T) -> K,
) -> Option<usize> {
    let tail = items.get(start..)?;
    let (first, rest) = tail.split_first()?;
    match key(first).cmp(&target) {
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Equal => return Some(start),
        std::cmp::Ordering::Less => {}
    }
    let (last, middle) = rest.split_last()?;
    match key(last).cmp(&target) {
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Equal => return Some(items.len() - 1),
        std::cmp::Ordering::Greater => {}
    }
    middle
        .binary_search_by_key(&target, key)
        .ok()
        .map(|offset| start + 1 + offset)
}

fn contains_sorted_key<T: Copy + Ord>(values: &[T], target: T) -> bool {
    let Some((&first, rest)) = values.split_first() else {
        return false;
    };
    match target.cmp(&first) {
        std::cmp::Ordering::Less => return false,
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Greater => {}
    }
    let Some((&last, middle)) = rest.split_last() else {
        return false;
    };
    match target.cmp(&last) {
        std::cmp::Ordering::Greater => return false,
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Less => {}
    }
    middle.binary_search(&target).is_ok()
}
