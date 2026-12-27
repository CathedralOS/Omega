// Validates call operations, `InvokeNoNormal` and `ExternalCompletion` terminators,
// `BoundaryCall`, port/register access, and guarded outcome subjects against declared contracts.

use super::super::super::wire::strictly_increasing;
use super::super::{
    StructuralArgumentPresentation, callee_exact_payloadless_return, has_service,
    validate_claim_actions, validate_structural_arguments, validate_structural_path_in,
    validate_structural_qualifications,
};
use crate::codec_error::{CodecError, malformed};
use semantic_vocabulary::{ClaimId, IntegerValue, ScalarTerm, ScalarType, ValueId};
use terminal_psi::{
    Block, BoundaryDeclarationRole, BoundaryMachineResult, ClaimTransfer, ModuleInvocationInputs,
    Operation, OperationKind, OperationResult, RegisterCarrier, StructuralAccess,
    StructuralArgument, StructuralMultiplicity, StructuralOperationResult,
    StructuralParameterDeclaration, StructuralPathSegment, StructuralResultClaimBinding,
    TerminalMachine, TerminalMachineResult, TerminalModule, Terminator,
    call_structural_pair_pattern, find_boundary_machine, structural_type_has_borrowed_storage_by,
};
use terminal_semantics::StructuralDeclarations;

// Avoid allocating a sort buffer for typical small argument/obligation lists (<= 16 entries).
fn all_distinct_by<T, K: Copy + Ord>(items: &[T], key: impl Fn(&T) -> K) -> bool {
    if items.len() <= 16 {
        for (index, left) in items.iter().enumerate() {
            let left_key = key(left);
            if items[index + 1..]
                .iter()
                .any(|right| key(right) == left_key)
            {
                return false;
            }
        }
        return true;
    }
    let mut keys: Vec<K> = items.iter().map(key).collect();
    keys.sort_unstable();
    keys.windows(2).all(|pair| pair[0] != pair[1])
}

fn validate_claim_paths<'path>(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    structural_parameters: &[StructuralParameterDeclaration],
    items: impl IntoIterator<Item = (u32, &'path [StructuralPathSegment])>,
    missing_reason: &'static str,
) -> Result<(), CodecError> {
    for (argument_index, path) in items {
        let parameter = structural_parameters
            .get(argument_index as usize)
            .ok_or(CodecError::MalformedStructuralFoundation(missing_reason))?;
        validate_structural_path_in(analyses, parameter.structural_type, path)?;
    }
    Ok(())
}

fn validate_call_tail(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    structural_arguments: &[StructuralArgument],
    structural_parameters: &[StructuralParameterDeclaration],
    claim_transfers: &[ClaimTransfer],
    op_claims: &std::cell::OnceCell<Vec<ClaimId>>,
    canonical_ids: bool,
) -> Result<(), CodecError> {
    validate_structural_arguments(
        analyses,
        machine,
        structural_arguments,
        structural_parameters,
        StructuralArgumentPresentation::Ordinary,
        canonical_ids,
    )?;
    validate_claim_actions(
        machine,
        structural_arguments,
        claim_transfers
            .iter()
            .map(|transfer| (transfer.claim, transfer.argument_index)),
        op_claims,
    )?;
    validate_claim_paths(
        analyses,
        structural_parameters,
        claim_transfers
            .iter()
            .map(|transfer| (transfer.argument_index, transfer.path.as_slice())),
        "claim transfer has no formal parameter",
    )
}

fn validate_scalar_and_erased_arguments(
    scalar_index: &terminal_semantics::MachineScalarIndex<'_>,
    arguments: &[ValueId],
    parameters: &[terminal_psi::ValueDeclaration],
    erased_arguments: &[ScalarTerm],
    erased_formals: &[terminal_psi::ValueDeclaration],
    scalar_reason: &'static str,
    erased_reason: &'static str,
) -> Result<(), CodecError> {
    for (actual, formal) in arguments.iter().zip(parameters) {
        if terminal_semantics::ValueTypes::value_type(scalar_index, *actual)
            != Some(formal.scalar_type)
        {
            return malformed(scalar_reason);
        }
    }
    for (actual, formal) in erased_arguments.iter().zip(erased_formals) {
        if actual.scalar_type() != formal.scalar_type {
            return malformed(erased_reason);
        }
    }
    Ok(())
}

fn validate_aggregate_proofs(
    module: &TerminalModule,
    machine: &TerminalMachine,
    formals: &[terminal_psi::ErasedProofFormal],
    actuals: &[semantic_vocabulary::ProofTerm],
) -> Result<(), CodecError> {
    for (formal, actual) in formals.iter().zip(actuals) {
        if matches!(
            formal.source,
            terminal_psi::ProofFormalSource::ValueParameter(_)
        ) && !terminal_semantics::aggregate_proof_matches(module, machine.id, formal, actual)
        {
            return malformed("erased aggregate argument does not match its declared type");
        }
    }
    Ok(())
}

pub(crate) fn validate_module_invocation_entry(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    invocation: ModuleInvocationInputs<'_>,
    scalar_index: &terminal_semantics::MachineScalarIndex<'_>,
    op_claims: &std::cell::OnceCell<Vec<ClaimId>>,
    canonical_ids: bool,
) -> Result<(), CodecError> {
    let module = analyses.module();
    let callee = module
        .invocation_machine_contract(invocation.callee, invocation.required_contract)
        .ok_or(CodecError::MalformedStructuralFoundation(
            "module invocation references an unknown callee",
        ))?;
    if invocation.arguments.len() != callee.parameters.len()
        || invocation.erased_arguments.len() != callee.erased_scalar_formals.len()
        || invocation.erased_proof_arguments.len() != callee.erased_proof_formals.len()
        || invocation.structural_arguments.len() != callee.structural_parameters.len()
        || invocation.requirement_obligations.len() != callee.requires.len()
    {
        return malformed("module invocation has the wrong entry or obligation arity");
    }
    validate_aggregate_proofs(
        module,
        machine,
        &callee.erased_proof_formals,
        invocation.erased_proof_arguments,
    )?;
    validate_scalar_and_erased_arguments(
        scalar_index,
        invocation.arguments,
        &callee.parameters,
        invocation.erased_arguments,
        &callee.erased_scalar_formals,
        "module invocation argument has no exact scalar declaration",
        "module invocation erased argument has the wrong carrier",
    )?;
    if !all_distinct_by(invocation.requirement_obligations, |id| *id) {
        return malformed("module invocation repeats an entry obligation identity");
    }
    validate_call_tail(
        analyses,
        machine,
        invocation.structural_arguments,
        &callee.structural_parameters,
        invocation.claim_transfers,
        op_claims,
        canonical_ids,
    )
}

pub(crate) fn validate_no_normal_invocation(
    module: &TerminalModule,
    block: &Block,
    inhabitation: &terminal_semantics::inhabitation::Inhabitation,
    scalar_index: &terminal_semantics::MachineScalarIndex<'_>,
    sources: &terminal_semantics::normal_completion::ReturnSources<'_>,
) -> Result<(), CodecError> {
    let Terminator::InvokeNoNormal {
        callee,
        required_contract,
        arguments,
        erased_arguments,
        ..
    } = &block.terminator
    else {
        return Ok(());
    };
    let contract = module
        .invocation_machine_contract(*callee, *required_contract)
        .ok_or(CodecError::MalformedStructuralFoundation(
            "no-normal invocation has no exact declared callee contract",
        ))?;
    // A genuinely empty declared result excludes normal completion even
    // when the body syntactically returns an impossible input. The visible
    // invocation contract, including a selected requirement, is the owner
    // of this promise; a private implementation cannot replace it.
    if let TerminalMachineResult::Structural(result) = &contract.result
        && inhabitation.status(result.structural_type)
            == terminal_semantics::inhabitation::Status::ProvedEmpty
    {
        return Ok(());
    }
    if published_postcondition_is_false(
        contract,
        arguments,
        erased_arguments,
        scalar_index,
        sources,
    )? {
        return Ok(());
    }
    if required_contract.is_some() {
        return malformed("no-normal invocation has no published return exclusion");
    }
    match terminal_semantics::control_graph::normal_completion_possible(module, *callee) {
        Ok(false) => Ok(()),
        Ok(true) => malformed("no-normal invocation callee has a normal return"),
        Err(_) => malformed("no-normal invocation has no exact closed callee control graph"),
    }
}

fn scalar_actual(
    value: ValueId,
    scalar_index: &terminal_semantics::MachineScalarIndex<'_>,
    sources: &terminal_semantics::normal_completion::ReturnSources<'_>,
) -> Option<(ScalarType, IntegerValue)> {
    let expected = sources.scalar_type(value)?;
    let known = scalar_index.constant_value(value)?;
    (known.0 == expected).then_some(known)
}

fn published_postcondition_is_false(
    contract: &terminal_psi::MachineContract,
    arguments: &[ValueId],
    erased_arguments: &[ScalarTerm],
    scalar_index: &terminal_semantics::MachineScalarIndex<'_>,
    sources: &terminal_semantics::normal_completion::ReturnSources<'_>,
) -> Result<bool, CodecError> {
    use terminal_semantics::inhabitation::{known_scalar_value_with, predicates_are_false_with};

    if contract.parameters.len() != arguments.len()
        || contract.erased_scalar_formals.len() != erased_arguments.len()
    {
        return malformed("no-normal invocation has the wrong scalar argument arity");
    }
    // Only genuine parameters of this visible contract name actuals.
    // Looking a callee result/foreign ID up directly in the caller's
    // constant index would let coincident numeric IDs invent a promise.
    // Bind once, then borrow each retained clause without copying trees.
    if arguments.is_empty() && erased_arguments.is_empty() {
        return Ok(contract.ensures.iter().any(|clause| {
            predicates_are_false_with(std::slice::from_ref(&clause.proposition), |_| None)
        }));
    }
    let mut known_actuals = Vec::with_capacity(arguments.len() + erased_arguments.len());
    for (formal, actual) in contract.parameters.iter().zip(arguments) {
        if sources.scalar_type(*actual) != Some(formal.scalar_type) {
            return malformed("no-normal invocation has no exact scalar argument source");
        }
        let known = scalar_actual(*actual, scalar_index, sources);
        known_actuals.push((formal.id, known));
    }
    for (formal, actual) in contract.erased_scalar_formals.iter().zip(erased_arguments) {
        if actual.scalar_type() != formal.scalar_type {
            return malformed("no-normal invocation erased argument has the wrong carrier");
        }
        let known =
            known_scalar_value_with(actual, |value| scalar_actual(value, scalar_index, sources));
        known_actuals.push((formal.id, known));
    }
    if known_actuals.len() > 1 {
        if !known_actuals.windows(2).all(|pair| pair[0].0 <= pair[1].0) {
            known_actuals.sort_unstable_by_key(|(formal, _)| *formal);
        }
        if known_actuals.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return malformed("no-normal invocation repeats a scalar formal identity");
        }
    }
    Ok(contract.ensures.iter().any(|clause| {
        predicates_are_false_with(std::slice::from_ref(&clause.proposition), |value| {
            if contract
                .result
                .scalar_ref()
                .is_some_and(|result| result.id == value)
            {
                None
            } else {
                lookup_sorted_by(&known_actuals, |(formal, _)| formal.cmp(&value))
                    .and_then(|&(_, actual)| actual)
            }
        })
    }))
}

fn lookup_sorted_by<T>(items: &[T], compare: impl Fn(&T) -> std::cmp::Ordering) -> Option<&T> {
    let (first, rest) = items.split_first()?;
    match compare(first) {
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Equal => return Some(first),
        std::cmp::Ordering::Less => {}
    }
    let (last, middle) = rest.split_last()?;
    match compare(last) {
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Equal => return Some(last),
        std::cmp::Ordering::Greater => {}
    }
    middle
        .binary_search_by(compare)
        .ok()
        .map(|offset| &middle[offset])
}

fn contains_sorted_ref<T: Ord>(items: &[T], target: &T) -> bool {
    lookup_sorted_by(items, |item| item.cmp(target)).is_some()
}

fn return_structural_claims(
    machine: &TerminalMachine,
) -> impl Iterator<Item = &[StructuralResultClaimBinding]> {
    machine.blocks.iter().filter_map(|block| {
        if let Terminator::ReturnStructural {
            returned_claims, ..
        } = &block.terminator
        {
            Some(returned_claims.as_slice())
        } else {
            None
        }
    })
}

pub(crate) fn validate_call_unit(
    module: &TerminalModule,
    operation: &Operation,
) -> Result<(), CodecError> {
    let OperationKind::CallUnit {
        callee,
        structural_arguments,
        ..
    } = &operation.kind
    else {
        return malformed("unit call validator received another operation");
    };
    if operation.result != OperationResult::Unit {
        return malformed("unit call declares a scalar result");
    }
    let Some(callee) = module.machine(*callee) else {
        return malformed("unit call references an unknown callee");
    };
    if callee.result != TerminalMachineResult::Unit
        || structural_arguments.len() != callee.structural_parameters.len()
    {
        return malformed("unit call has the wrong callee result or structural arity");
    }
    Ok(())
}

pub(crate) fn validate_call_machine(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    packages: &terminal_semantics::packages::CheckedPackageSites,
    scalar_index: &terminal_semantics::MachineScalarIndex<'_>,
    op_claims: &std::cell::OnceCell<Vec<ClaimId>>,
    canonical_ids: bool,
) -> Result<(), CodecError> {
    let module = analyses.module();
    let OperationKind::CallMachine {
        callee,
        contract,
        arguments,
        erased_arguments,
        erased_proof_arguments,
        structural_arguments,
        claim_transfers,
        requirement_obligations,
        ..
    } = &operation.kind
    else {
        return malformed("machine call validator received another operation");
    };
    let contract = module.execution.callables.contract(*contract).ok_or(
        CodecError::MalformedStructuralFoundation("machine call names an absent callable contract"),
    )?;
    if terminal_semantics::ValueTypes::value_type(scalar_index, *callee)
        != Some(semantic_vocabulary::ScalarType::Callable(contract.id))
    {
        return malformed("machine call operand has no exact callable carrier declaration");
    }
    if !contract.result.matches_operation_result(&operation.result)
        || arguments.len() != contract.scalar_parameters.len()
        || erased_arguments.len() != contract.proof.erased_scalar_formals.len()
        || erased_proof_arguments.len() != contract.proof.erased_proof_formals.len()
        || structural_arguments.len() != contract.structural_parameters.len()
        || requirement_obligations.len() != contract.proof.requires.len()
    {
        return malformed("machine call disagrees with its retained contract shape");
    }
    validate_aggregate_proofs(
        module,
        machine,
        &contract.proof.erased_proof_formals,
        erased_proof_arguments,
    )?;
    validate_scalar_and_erased_arguments(
        scalar_index,
        arguments,
        &contract.scalar_parameters,
        erased_arguments,
        &contract.proof.erased_scalar_formals,
        "machine call argument has no exact scalar carrier declaration",
        "machine call erased argument changes its carrier",
    )?;
    if !all_distinct_by(requirement_obligations, |id| *id) {
        return malformed("machine call repeats an entry obligation identity");
    }
    for transfer in claim_transfers {
        if !contract
            .entry_claim_paths
            .iter()
            .any(|path| path.root == transfer.argument_index && path.path == transfer.path)
        {
            return malformed("machine call claim transfer changes the retained owned path");
        }
    }
    let bindings = if let Some(result) = operation.result.structural() {
        validate_structural_call_result_declaration(analyses, machine, operation, result)?;
        validate_result_claim_shape(analyses, result, std::iter::empty())?;
        result.claims.as_slice()
    } else {
        &[]
    };
    let expected = &contract.result_claim_paths;
    if !strictly_increasing(expected.iter())
        || bindings.len() != expected.len()
        || bindings
            .iter()
            .any(|binding| !contains_sorted_ref(expected, &binding.path))
    {
        return malformed("machine call result changes the retained owned paths");
    }
    let mut parameters = std::borrow::Cow::Borrowed(contract.structural_parameters.as_slice());
    if packages
        .invocation_contract(machine.id, operation.id)
        .is_some()
    {
        for parameter_index in 0..contract.structural_parameters.len() {
            if let Some(published) =
                packages.borrowed_argument(machine.id, operation.id, parameter_index)
            {
                parameters.to_mut()[parameter_index].structural_type = published;
            }
        }
    }
    validate_call_tail(
        analyses,
        machine,
        structural_arguments,
        &parameters,
        claim_transfers,
        op_claims,
        canonical_ids,
    )
}

pub(crate) fn validate_call_structural_scalar(
    module: &TerminalModule,
    operation: &Operation,
) -> Result<(), CodecError> {
    let OperationKind::CallStructuralScalar {
        callee,
        arguments,
        structural_arguments,
        ..
    } = &operation.kind
    else {
        return malformed("structural scalar call validator received another operation");
    };
    let Some(callee) = module.machine(*callee) else {
        return malformed("structural scalar call references an unknown callee");
    };
    if arguments.len() != callee.parameters.len()
        || operation.result.scalar().map(|result| result.scalar_type)
            != callee.result.scalar().map(|result| result.scalar_type)
        || operation.result == OperationResult::Unit
        || structural_arguments.len() != callee.structural_parameters.len()
    {
        return malformed(
            "structural scalar call has the wrong callee signature or structural arity",
        );
    }
    Ok(())
}

pub(crate) fn validate_call_structural(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    reference_memberships: &terminal_semantics::ReferenceResultMemberships<'_, '_>,
) -> Result<(), CodecError> {
    let module = analyses.module();
    let (call_structural_pair_pattern!(
        callee,
        structural_arguments,
        claim_transfers,
        requirement_obligations,
        crash_continuations,
        selected_evidence,
        ..
    )) = &operation.kind
    else {
        return malformed("structural call validator received another operation");
    };
    let arguments = if let OperationKind::CallStructuralWithScalarArguments { arguments, .. } =
        &operation.kind
    {
        arguments.as_slice()
    } else {
        &[]
    };
    let selected_evidence = selected_evidence.as_slice();
    let Some(callee) = module.machine(*callee) else {
        return malformed("structural call references an unknown callee");
    };
    let Some(expected_result) = callee.result.structural() else {
        return malformed("structural call references a non-structural-result callee");
    };
    let Some(actual_result) = operation.result.structural() else {
        return malformed("structural call has no structural operation result");
    };
    let is_exact_payloadless =
        || {
            callee.structural_parameters.iter().all(|parameter| {
                parameter.access == StructuralAccess::Owned
                    && parameter.multiplicity == StructuralMultiplicity::Unrestricted
                    && parameter.qualifications.is_empty()
                    && parameter.projected_qualifications.is_empty()
                    && !structural_type_has_borrowed_storage_by(
                        |id| module.structural_type(id),
                        parameter.structural_type,
                    )
            }) && callee.entry_claims.is_empty()
                && callee.content_entry_claims.is_empty()
                && callee.contract.requires.is_empty()
                && callee.contract.ensures.is_empty()
                && callee.contract.crash_routes.is_empty()
                && module.proofs.evidence_contract_lanes.iter().all(|lane| {
                    lane.owner != terminal_psi::EvidenceCallableOwner::Machine(callee.id)
                })
                && claim_transfers.is_empty()
                && requirement_obligations.is_empty()
                && crash_continuations.is_empty()
                && actual_result.multiplicity == StructuralMultiplicity::Unrestricted
                && expected_result.multiplicity == StructuralMultiplicity::Unrestricted
                && actual_result.qualifications.is_empty()
                && expected_result.qualifications.is_empty()
                && actual_result.claims.is_empty()
                && callee_exact_payloadless_return(callee)
        };
    if arguments.len() != callee.parameters.len()
        || structural_arguments.len() != callee.structural_parameters.len()
        || actual_result.structural_type != expected_result.structural_type
        || actual_result.multiplicity != expected_result.multiplicity
        || actual_result.qualifications != expected_result.qualifications
        || !expected_result
            .projected_qualifications
            .iter()
            .all(|row| actual_result.projected_qualifications.contains(row))
        || (!selected_evidence.is_empty() && !is_exact_payloadless())
    {
        return malformed("structural call has the wrong callee signature or structural arity");
    }
    if selected_evidence.iter().any(|binding| {
        !callee.contract.outcome_specific_ensures.iter().any(|row| {
            row.guard == binding.guard
                && row.position == binding.position
                && row.obligation == binding.callee_obligation
                && row.proposition
                    == semantic_vocabulary::Proposition::Atom(binding.callee_proposition)
                && row.evidence.as_ref().is_some_and(|evidence| {
                    evidence.term == binding.callee_term
                        && evidence.output_field == binding.output_field
                        && evidence.argument_subjects == binding.argument_substitutions
                })
        })
    }) {
        return malformed(
            "guarded call argument substitution disagrees with its callee declaration",
        );
    }
    if actual_result
        .projected_qualifications
        .iter()
        .any(|row| !expected_result.projected_qualifications.contains(row))
    {
        let preserved = reference_memberships
            .for_operation(machine, operation)
            .map_err(CodecError::MalformedStructuralFoundation)?;
        let unpreserved: Vec<_> = actual_result
            .projected_qualifications
            .iter()
            .filter(|row| {
                !expected_result.projected_qualifications.contains(row) && !preserved.contains(row)
            })
            .collect();
        if !unpreserved.is_empty() {
            return Err(CodecError::MalformedStructuralOperation {
                machine: format!("{:?}", machine.id).into(),
                operation: operation.id,
                reason: format!(
                    "structural call adds an unpreserved caller membership: callee {:?} {:?}, extra {unpreserved:?}, declared {:?}, preserved {preserved:?}",
                    callee.id,
                    callee.declaration.as_ref().and_then(|declaration| module
                        .identities
                        .text(declaration.machine.identity())),
                    expected_result.projected_qualifications,
                )
                .into(),
            });
        }
    }
    validate_structural_call_result_declaration(analyses, machine, operation, actual_result)?;
    if requirement_obligations.len() != callee.contract.requires.len() && !is_exact_payloadless() {
        return malformed("structural call obligations disagree with its callee contract");
    }
    validate_result_claim_shape(analyses, actual_result, return_structural_claims(callee))?;
    Ok(())
}

fn validate_structural_call_result_declaration(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    actual_result: &StructuralOperationResult,
) -> Result<(), CodecError> {
    if !super::super::is_op_result_place(machine, operation, actual_result) {
        return malformed("structural call result place disagrees with its producer");
    }
    if analyses
        .types()
        .find_declaration(actual_result.structural_type)
        .is_none()
    {
        return malformed("structural call result has an unknown structural type");
    }
    validate_structural_qualifications(
        analyses,
        actual_result.structural_type,
        &actual_result.qualifications,
        &actual_result.projected_qualifications,
    )
}

fn validate_result_claim_shape<'returns>(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    actual_result: &StructuralOperationResult,
    returns: impl IntoIterator<Item = &'returns [StructuralResultClaimBinding]>,
) -> Result<(), CodecError> {
    let types = analyses.types();
    for binding in &actual_result.claims {
        validate_structural_path_in(analyses, actual_result.structural_type, &binding.path)?;
    }
    terminal_semantics::validate_result_claim_catalog_in(
        analyses,
        actual_result.structural_type,
        &actual_result.claims,
        returns,
    )
    .map_err(|error| {
        CodecError::MalformedStructuralFoundation(match error {
            terminal_semantics::ResultClaimCatalogError::NonStaticOwnedPath => {
                "structural call result claim is not static owned storage"
            }
            terminal_semantics::ResultClaimCatalogError::OverlappingPaths => {
                "structural call result has overlapping claim paths"
            }
            terminal_semantics::ResultClaimCatalogError::ReturnPathMismatch => {
                "structural callee return disagrees with the caller's result claims"
            }
            terminal_semantics::ResultClaimCatalogError::TypedFrontierMismatch => {
                "structural call result omits or replaces its typed claim frontier"
            }
        })
    })?;
    let declaration = types
        .find_declaration(actual_result.structural_type)
        .ok_or(CodecError::MalformedStructuralFoundation(
            "structural call result type is absent",
        ))?;
    let whole_root_claim =
        matches!(actual_result.claims.as_slice(), [binding] if binding.path.is_empty());
    if !all_distinct_by(&actual_result.claims, |binding| binding.claim)
        || (declaration.owns_linear_claim && !whole_root_claim)
        || (!declaration.owns_linear_claim
            && actual_result
                .claims
                .iter()
                .any(|binding| binding.path.is_empty()))
        || (actual_result.multiplicity == StructuralMultiplicity::Unrestricted
            && !actual_result.claims.is_empty())
    {
        return malformed("structural call result claims disagree with its multiplicity");
    }
    Ok(())
}

pub(crate) fn validate_external_completion(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    scalars: &terminal_semantics::MachineScalarIndex<'_>,
    block: &Block,
    inhabitation: &terminal_semantics::inhabitation::Inhabitation,
    canonical_ids: bool,
) -> Result<(), CodecError> {
    let module = analyses.module();
    let Terminator::ExternalCompletion {
        boundary,
        kind,
        arguments,
        structural_arguments,
        requirement_obligations,
        ..
    } = &block.terminator
    else {
        return Ok(());
    };
    let Some(declaration) = find_boundary_machine(&module.interfaces.boundary_machines, *boundary)
    else {
        return malformed("external completion references an unknown boundary");
    };
    if declaration.role != BoundaryDeclarationRole::Callable
        || declaration.completion != terminal_psi::BoundaryCompletion::External(*kind)
        || !match &declaration.result {
            BoundaryMachineResult::Unit => true,
            BoundaryMachineResult::Structural(result) => {
                inhabitation.status(result.structural_type)
                    == terminal_semantics::inhabitation::Status::ProvedEmpty
            }
            BoundaryMachineResult::Scalar(_) => false,
        }
        || declaration.scalar_parameters.len() != 1
        || !matches!(declaration.scalar_parameters.first(),
            Some(semantic_vocabulary::ScalarType::Integer(integer))
                if integer.sign() == semantic_vocabulary::IntegerSign::Signed
                    && integer.bits() == Some(32) && !integer.is_address())
        || !declaration.structural_parameters.is_empty()
    {
        return malformed(
            "external completion disagrees with the canonical process-exit signature",
        );
    }
    if arguments.len() != declaration.scalar_parameters.len()
        || structural_arguments.len() != declaration.structural_parameters.len()
        || requirement_obligations.len() != declaration.scalar_requires.len()
    {
        return malformed("external completion has the wrong argument or obligation arity");
    }
    super::super::scalar_boundary_contracts::validate_arguments(
        module,
        scalars.machine(),
        declaration,
        arguments,
    )?;
    for (argument, expected) in arguments.iter().zip(&declaration.scalar_parameters) {
        if scalars.scalar_type_at_block_end(*argument, block.id) != Some(*expected) {
            return malformed("external completion status has no exact runtime scalar declaration");
        }
    }
    validate_structural_arguments(
        analyses,
        scalars.machine(),
        structural_arguments,
        &declaration.structural_parameters,
        StructuralArgumentPresentation::Boundary,
        canonical_ids,
    )
}

pub(crate) fn validate_boundary_call(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    op_claims: &std::cell::OnceCell<Vec<ClaimId>>,
    canonical_ids: bool,
) -> Result<(), CodecError> {
    let module = analyses.module();
    let OperationKind::BoundaryCall {
        boundary,
        arguments,
        structural_arguments,
        completion_receipts,
        requirement_obligations,
    } = &operation.kind
    else {
        return malformed("boundary call validator received another operation");
    };
    let Some(boundary) = find_boundary_machine(&module.interfaces.boundary_machines, *boundary)
    else {
        return malformed("boundary call references an unknown boundary");
    };
    if boundary.completion != semantic_vocabulary::BoundaryCompletion::NormalReturn {
        return malformed("external completion requires a closed terminal invocation");
    }
    if boundary.role != BoundaryDeclarationRole::Callable {
        return malformed("boundary call references contract evidence rather than a callable");
    }
    let result_matches = match (&operation.result, &boundary.result) {
        (OperationResult::Unit, BoundaryMachineResult::Unit) => true,
        (OperationResult::Scalar(actual), BoundaryMachineResult::Scalar(expected)) => {
            actual.value_type() == *expected
        }
        (OperationResult::Structural(actual), BoundaryMachineResult::Structural(expected)) => {
            validate_result_claim_shape(analyses, actual, std::iter::empty())?;
            actual.structural_type == expected.structural_type
                && actual.multiplicity == expected.multiplicity
                && actual.qualifications == expected.qualifications
                && actual.projected_qualifications == expected.projected_qualifications
        }
        (OperationResult::Structural(actual), _) => {
            validate_result_claim_shape(analyses, actual, std::iter::empty())?;
            false
        }
        _ => false,
    };
    if !result_matches {
        return malformed("boundary call result disagrees with its declaration");
    }
    if let OperationResult::Structural(result) = &operation.result {
        for candidate in module
            .interfaces
            .provider_candidates
            .iter()
            .filter(|candidate| candidate.boundary == boundary.id)
        {
            let Some(provider) = module.machine(candidate.candidate) else {
                return malformed("boundary result provider has no machine");
            };
            if !terminal_semantics::result_claim_bindings_match_returns(
                &result.claims,
                return_structural_claims(provider),
            ) {
                return malformed("boundary provider return claims disagree with its result paths");
            }
        }
    }
    if arguments.len() != boundary.scalar_parameters.len() {
        return malformed("boundary call has the wrong scalar arity");
    }
    super::super::scalar_boundary_contracts::validate_arguments(
        module, machine, boundary, arguments,
    )?;
    if structural_arguments.len() != boundary.structural_parameters.len() {
        return malformed("boundary call has the wrong structural arity");
    }
    if requirement_obligations.len() != boundary.scalar_requires.len() {
        return malformed("boundary call has the wrong requirement obligation arity");
    }
    validate_structural_arguments(
        analyses,
        machine,
        structural_arguments,
        &boundary.structural_parameters,
        StructuralArgumentPresentation::Boundary,
        canonical_ids,
    )?;
    validate_claim_actions(
        machine,
        structural_arguments,
        completion_receipts
            .iter()
            .map(|settlement| (settlement.claim, settlement.argument_index)),
        op_claims,
    )?;
    validate_claim_paths(
        analyses,
        &boundary.structural_parameters,
        completion_receipts
            .iter()
            .map(|receipt| (receipt.argument_index, receipt.path.as_slice())),
        "completion receipt has no structural formal",
    )
}

pub(crate) fn validate_port_write(
    module: &TerminalModule,
    operation: &Operation,
) -> Result<(), CodecError> {
    let OperationKind::PortWrite { service, .. } = &operation.kind else {
        return malformed("port write validator received another operation");
    };
    if operation.result != OperationResult::Unit {
        return malformed("port write declares a scalar result");
    }
    if !has_service(module, *service) {
        return malformed("port write references an unknown service");
    }
    Ok(())
}

pub(crate) fn validate_register_access(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
    scalar_index: &terminal_semantics::MachineScalarIndex<'_>,
) -> Result<(), CodecError> {
    let OperationKind::RegisterAccess { service, event } = &operation.kind else {
        return malformed("register validator received another operation");
    };
    if !event.operation().is_admitted()
        || service.is_some() != event.operation().requires_service_authority()
        || service.is_some_and(|service| !has_service(module, service))
    {
        return malformed("register access disagrees with its catalog service authority");
    }
    let matches_carrier = |scalar, carrier: RegisterCarrier| {
        matches!(scalar, semantic_vocabulary::ScalarType::Integer(integer)
            if !integer.is_address() && integer.bits() == Some(carrier.bits())
                && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned)
    };
    let signature = event.operation();
    let result_matches = match (signature.result_carrier(), operation.result.scalar()) {
        (None, None) => operation.result == OperationResult::Unit,
        (Some(carrier), Some(result)) => matches_carrier(result.scalar_type, carrier),
        _ => false,
    };
    let scalar_type = |value| {
        terminal_semantics::ValueTypes::value_type(scalar_index, value).or_else(|| {
            machine
                .result
                .scalar_ref()
                .filter(|result| result.id == value)
                .map(|result| result.scalar_type)
        })
    };
    if !result_matches
        || event
            .inputs()
            .zip(signature.input_carriers())
            .any(|(value, carrier)| {
                !scalar_type(*value).is_some_and(|scalar| matches_carrier(scalar, *carrier))
            })
    {
        return malformed("register access disagrees with its exact scalar signature");
    }
    if let terminal_psi::RegisterAccessEvent::PrefetchRead { source, .. } = event
        && !machine
            .structural_place_type(*source)
            .and_then(|ty| module.structural_type(ty))
            .is_some_and(|ty| {
                matches!(ty.shape, terminal_psi::StructuralTypeShape::ByteSequence(_))
            })
    {
        return malformed("prefetch requires a declared byte-sequence place");
    }
    if let terminal_psi::RegisterAccessEvent::ModelSpecificEntryWrite { target, .. } = event
        && module.machine(*target).is_none()
    {
        return malformed("sealed MSR entry write names no machine in the module");
    }
    Ok(())
}

pub(crate) fn validate_outcome_subjects(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
) -> Result<(), CodecError> {
    let module = analyses.module();
    let types = analyses.types();
    for row in &machine.contract.outcome_specific_ensures {
        let Some(evidence) = &row.evidence else {
            continue;
        };
        let semantic_vocabulary::Proposition::Atom(proposition) = row.proposition else {
            return malformed("guarded evidence subjects require a nominal proposition");
        };
        let Some(application) = module
            .proofs
            .proposition_applications
            .iter()
            .find(|application| application.id == proposition)
        else {
            return malformed("guarded evidence subjects have no proposition application");
        };
        let mut previous = None;
        for subject in &evidence.argument_subjects {
            if previous.is_some_and(|position| position >= subject.argument_position)
                || !usize::try_from(subject.argument_position)
                    .ok()
                    .is_some_and(|position| position < application.arguments.len())
            {
                return malformed(
                    "guarded evidence subjects repeat or exceed their proposition argument positions",
                );
            }
            previous = Some(subject.argument_position);
            let valid = match &subject.structural_path {
                None => usize::try_from(subject.parameter_position)
                    .ok()
                    .is_some_and(|position| position < machine.parameters.len()),
                Some(path) => usize::try_from(subject.parameter_position)
                    .ok()
                    .and_then(|position| machine.structural_parameters.get(position))
                    .is_some_and(|parameter| {
                        !path.is_empty()
                            && path
                                .iter()
                                .all(|step| matches!(step, StructuralPathSegment::Field(_)))
                            && terminal_semantics::primitive_read_projection_type(
                                types,
                                parameter.structural_type,
                                path,
                            )
                            .is_some()
                    }),
            };
            if !valid {
                return malformed(
                    "guarded evidence subject has no exact formal parameter projection",
                );
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod no_normal_result_tests {
    use super::*;
    use semantic_vocabulary::{
        ContractId, EdgeId, MachineId, ObligationId, OperationId, Proposition, StructuralPlaceKind,
    };
    use terminal_psi::{
        BoundaryParameterKind, ContractClause, MachineContract, StructuralPlaceDeclaration,
        StructuralRecordStorage, StructuralResultDeclaration, StructuralTypeDeclaration,
        StructuralTypeShape, TerminalIdentityIndex, ValueDeclaration,
    };
    use terminal_semantics::inhabitation::{Inhabitation, TerminalContracts};

    fn invocation(required_contract: Option<ContractId>) -> Block {
        let mut block =
            crate::semantic_module::entry_tests::unit_machine(MachineId::new(2).unwrap())
                .blocks
                .remove(0);
        block.terminator = Terminator::InvokeNoNormal {
            edge: EdgeId::new(1).unwrap(),
            static_reach_binding: None,
            required_contract,
            callee: MachineId::new(1).unwrap(),
            arguments: Vec::new(),
            erased_arguments: Vec::new(),
            erased_proof_arguments: Vec::new(),
            structural_arguments: Vec::new(),
            claim_transfers: Vec::new(),
            requirement_obligations: Vec::new(),
            crash_continuations: Vec::new(),
        };
        block
    }

    fn validate_caller(
        module: &TerminalModule,
        caller: &TerminalMachine,
        query: &Inhabitation,
    ) -> Result<(), CodecError> {
        let index = terminal_semantics::MachineScalarIndex::new(caller);
        let sources = terminal_semantics::normal_completion::ReturnSources::new(caller)
            .map_err(CodecError::MalformedStructuralFoundation)?;
        super::validate_no_normal_invocation(module, &caller.blocks[0], query, &index, &sources)
    }

    fn validate_no_normal_invocation(
        module: &TerminalModule,
        block: &Block,
        query: &Inhabitation,
    ) -> Result<(), CodecError> {
        let mut caller =
            crate::semantic_module::entry_tests::unit_machine(MachineId::new(2).unwrap());
        caller.blocks[0] = block.clone();
        validate_caller(module, &caller, query)
    }

    fn selected_contract(callee: &TerminalMachine) -> MachineContract {
        let mut public = callee.contract.clone();
        public.id = ContractId::new(2).unwrap();
        public.selected_application = Some(terminal_psi::StaticRequirementDispatch {
            conformance_application_report_fingerprint: 0,
            conformance_application_commitment: Default::default(),
            public_requirement_identity: Default::default(),
            declaring_trait_identity: Default::default(),
            requirement_identity: Default::default(),
            realization_identity: Default::default(),
            realization_callable_identity: Default::default(),
            realization: callee.id,
        });
        public
    }

    fn boolean(raw: u64) -> ValueDeclaration {
        ValueDeclaration {
            id: ValueId::new(raw).unwrap(),
            scalar_type: ScalarType::Boolean,
            qualifications: Default::default(),
        }
    }

    fn boolean_term(raw: u64) -> ScalarTerm {
        ScalarTerm::Value {
            id: ValueId::new(raw).unwrap(),
            scalar_type: ScalarType::Boolean,
        }
    }

    fn clause(proposition: Proposition) -> ContractClause {
        ContractClause {
            obligation: ObligationId::new(1).unwrap(),
            proposition,
        }
    }

    fn published(proposition: Proposition) -> (TerminalModule, TerminalMachine) {
        let mut module = TerminalModule::declarations();
        let mut callee =
            crate::semantic_module::entry_tests::unit_machine(MachineId::new(1).unwrap());
        callee.result = TerminalMachineResult::Scalar(boolean(42));
        let mut contract = selected_contract(&callee);
        contract.ensures.push(clause(proposition));
        module.execution.declaration_contracts.push(contract);
        module.machines.push(callee);
        let mut caller =
            crate::semantic_module::entry_tests::unit_machine(MachineId::new(2).unwrap());
        caller.blocks[0] = invocation(Some(ContractId::new(2).unwrap()));
        (module, caller)
    }

    fn constant(caller: &mut TerminalMachine, raw: u64, value: bool) {
        caller.blocks[0].operations.push(Operation::unsuspended(
            OperationId::new(raw).unwrap(),
            OperationResult::Scalar(boolean(raw)),
            OperationKind::BooleanConstant { value },
        ));
    }

    #[test]
    fn an_inhabited_normal_result_does_not_justify_a_forged_no_normal_call() {
        let mut module = TerminalModule::declarations();
        module
            .machines
            .push(crate::semantic_module::entry_tests::unit_machine(
                MachineId::new(1).unwrap(),
            ));
        let query = Inhabitation::prepare(&TerminalContracts::new([])).unwrap();
        assert_eq!(
            validate_no_normal_invocation(&module, &invocation(None), &query),
            malformed("no-normal invocation callee has a normal return"),
        );
    }

    #[test]
    fn a_selected_returning_contract_does_not_inherit_a_private_infinite_loop() {
        let mut module = TerminalModule::declarations();
        let mut callee =
            crate::semantic_module::entry_tests::unit_machine(MachineId::new(1).unwrap());
        callee.blocks[0].terminator = Terminator::Jump {
            edge: EdgeId::new(1).unwrap(),
            target: callee.entry,
            arguments: Vec::new(),
            erased_arguments: Vec::new(),
            erased_proof_arguments: Vec::new(),
            structural_arguments: Vec::new(),
            cleanup_actions: Vec::new(),
        };
        let public = selected_contract(&callee);
        module.execution.declaration_contracts.push(public);
        module.machines.push(callee);
        let query = Inhabitation::prepare(&TerminalContracts::new([])).unwrap();
        // The local graph is valid evidence at an ordinary local call.
        validate_no_normal_invocation(&module, &invocation(None), &query).unwrap();
        // A selected public Unit result carries no such promise. This
        // tests the guard separately from conformance metadata admission.
        assert_eq!(
            validate_no_normal_invocation(
                &module,
                &invocation(Some(ContractId::new(2).unwrap())),
                &query,
            ),
            malformed("no-normal invocation has no published return exclusion"),
        );
    }

    #[test]
    fn only_the_visible_false_postcondition_excludes_normal_return() {
        let query = Inhabitation::prepare(&TerminalContracts::new([])).unwrap();
        let (mut module, caller) = published(Proposition::Falsehood);
        validate_caller(&module, &caller, &query).unwrap();
        // These guard fixtures isolate contract visibility from the
        // separate conformance/evidence checks on a complete artifact.
        module.execution.declaration_contracts[0].ensures[0].proposition = Proposition::Truth;
        module.machines[0]
            .ensures
            .push(clause(Proposition::Falsehood));
        assert!(validate_caller(&module, &caller, &query).is_err());
    }

    fn invoke_no_normal_mut(
        caller: &mut TerminalMachine,
    ) -> (
        &mut Vec<ValueId>,
        &mut Vec<ScalarTerm>,
        &mut Vec<StructuralArgument>,
    ) {
        let Terminator::InvokeNoNormal {
            arguments,
            erased_arguments,
            structural_arguments,
            ..
        } = &mut caller.blocks[0].terminator
        else {
            panic!("expected InvokeNoNormal terminator");
        };
        (arguments, erased_arguments, structural_arguments)
    }

    #[test]
    fn published_boolean_parameters_use_exact_typed_actuals() {
        let query = Inhabitation::prepare(&TerminalContracts::new([])).unwrap();
        let (mut module, mut caller) = published(Proposition::Equal(
            boolean_term(7),
            ScalarTerm::Boolean(false),
        ));
        module.execution.declaration_contracts[0]
            .parameters
            .push(boolean(7));
        invoke_no_normal_mut(&mut caller)
            .0
            .push(ValueId::new(9).unwrap());
        constant(&mut caller, 9, true);
        validate_caller(&module, &caller, &query).unwrap();
        let mut wrong = boolean(9);
        wrong.scalar_type = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
                .unwrap(),
        );
        caller.blocks[0].operations[0].result = OperationResult::Scalar(wrong);
        assert!(validate_caller(&module, &caller, &query).is_err());
        caller.blocks[0].operations[0].result = OperationResult::Scalar(boolean(9));
        caller.blocks[0].operations[0].kind = OperationKind::BooleanConstant { value: false };
        assert!(validate_caller(&module, &caller, &query).is_err());
        caller.blocks[0].operations.clear();
        caller.parameters.push(boolean(9));
        assert!(validate_caller(&module, &caller, &query).is_err());
        caller.parameters.clear();
        caller.result = TerminalMachineResult::Scalar(boolean(9));
        assert!(validate_caller(&module, &caller, &query).is_err());
        invoke_no_normal_mut(&mut caller).0.clear();
        assert!(validate_caller(&module, &caller, &query).is_err());
    }

    #[test]
    fn erased_actuals_use_the_shared_caller_scoped_term_evaluator() {
        let query = Inhabitation::prepare(&TerminalContracts::new([])).unwrap();
        let (mut module, mut caller) = published(Proposition::Equal(
            boolean_term(7),
            ScalarTerm::Boolean(false),
        ));
        module.execution.declaration_contracts[0]
            .erased_scalar_formals
            .push(boolean(7));
        constant(&mut caller, 9, false);
        invoke_no_normal_mut(&mut caller)
            .1
            .push(ScalarTerm::BooleanNot {
                operand: Box::new(boolean_term(9)),
            });
        validate_caller(&module, &caller, &query).unwrap();
        invoke_no_normal_mut(&mut caller).1[0] = ScalarTerm::Boolean(false);
        assert!(validate_caller(&module, &caller, &query).is_err());
        invoke_no_normal_mut(&mut caller).1[0] = ScalarTerm::StructuralRead {
            root: semantic_vocabulary::PlaceId::new(1).unwrap(),
            path: Vec::new(),
            scalar_type: ScalarType::Boolean,
        };
        assert!(validate_caller(&module, &caller, &query).is_err());
        invoke_no_normal_mut(&mut caller).1[0] = ScalarTerm::BooleanNot {
            operand: Box::new(boolean_term(42)),
        };
        caller.result = TerminalMachineResult::Scalar(boolean(42));
        assert!(validate_caller(&module, &caller, &query).is_err());
    }

    #[test]
    fn coincident_caller_constants_do_not_bind_result_or_foreign_contract_ids() {
        let query = Inhabitation::prepare(&TerminalContracts::new([])).unwrap();
        for unbound in [42, 99] {
            let (module, mut caller) = published(Proposition::Equal(
                boolean_term(unbound),
                ScalarTerm::Boolean(false),
            ));
            constant(&mut caller, unbound, true);
            assert!(validate_caller(&module, &caller, &query).is_err());
        }
    }

    #[test]
    fn an_empty_result_excludes_completion_despite_a_physical_structural_return() {
        use semantic_vocabulary::{PlaceId, StructuralTypeId};

        let mut module = TerminalModule::declarations();
        let structural_type = StructuralTypeId::new(1).unwrap();
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                id: structural_type,
                identity: TerminalIdentityIndex::ABSENT,
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: Vec::new(),
                    storage: StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: vec![Proposition::Falsehood],
            });
        let parameter = StructuralParameterDeclaration {
            place: PlaceId::new(1).unwrap(),
            position: 0,
            structural_type,
            access: StructuralAccess::Owned,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
        };
        let input = StructuralPlaceDeclaration {
            id: parameter.place,
            kind: StructuralPlaceKind::Parameter { position: 0 },
        };
        let mut callee =
            crate::semantic_module::entry_tests::unit_machine(MachineId::new(1).unwrap());
        callee
            .parameter_order
            .push(BoundaryParameterKind::Structural);
        callee.structural_parameters.push(parameter.clone());
        callee.structural_places.push(input);
        callee.result = TerminalMachineResult::Structural(StructuralResultDeclaration {
            place: PlaceId::new(2).unwrap(),
            structural_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            reference_sources: Vec::new(),
        });
        callee.structural_places.push(StructuralPlaceDeclaration {
            id: PlaceId::new(2).unwrap(),
            kind: StructuralPlaceKind::Result,
        });
        callee.blocks[0].terminator = Terminator::ReturnStructural {
            edge: EdgeId::new(1).unwrap(),
            source: parameter.place,
            returned_claims: Vec::new(),
            cleanup_actions: Vec::new(),
        };
        let callee_id = callee.id;
        module.machines.push(callee);
        let mut caller =
            crate::semantic_module::entry_tests::unit_machine(MachineId::new(2).unwrap());
        caller
            .parameter_order
            .push(BoundaryParameterKind::Structural);
        caller.structural_parameters.push(parameter);
        caller.structural_places.push(input);
        caller.blocks[0] = invocation(None);
        invoke_no_normal_mut(&mut caller)
            .2
            .push(StructuralArgument::whole(
                PlaceId::new(1).unwrap(),
                StructuralAccess::Owned,
            ));
        assert!(
            terminal_semantics::control_graph::normal_completion_possible(&module, callee_id)
                .unwrap()
        );
        let query = Inhabitation::prepare(&TerminalContracts::new(
            module.types.structural_types.iter(),
        ))
        .unwrap();
        // This tests the raw type/physical-graph admission boundary. No
        // source acceptance or proof receipt is manufactured for the call.
        validate_caller(&module, &caller, &query).unwrap();
        module.types.structural_types[0].requires[0] = Proposition::Truth;
        let query = Inhabitation::prepare(&TerminalContracts::new(
            module.types.structural_types.iter(),
        ))
        .unwrap();
        assert_eq!(
            validate_caller(&module, &caller, &query),
            malformed("no-normal invocation callee has a normal return")
        );
    }
}
