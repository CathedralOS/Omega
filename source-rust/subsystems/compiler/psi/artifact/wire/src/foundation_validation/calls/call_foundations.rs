use super::super::super::wire::strictly_increasing;
use super::super::{
    StructuralArgumentPresentation, callee_exact_payloadless_return, has_service,
    has_structural_type, validate_claim_actions, validate_structural_arguments,
    validate_structural_path, validate_structural_qualifications,
};
use crate::codec_error::{CodecError, malformed};
use semantic_vocabulary::{IntegerValue, ScalarTerm, ScalarType, ValueId};
use std::collections::BTreeSet;
use terminal_psi::{
    Block, BoundaryDeclarationRole, BoundaryMachineResult, BoundaryStructuralResultDeclaration,
    ClaimTransfer, ModuleInvocationInputs, Operation, OperationKind, OperationResult,
    RegisterCarrier, StructuralAccess, StructuralArgument, StructuralMultiplicity,
    StructuralOperationResult, StructuralParameterDeclaration, StructuralPathSegment,
    StructuralResultClaimBinding, TerminalDynamicClaimPath, TerminalMachine, TerminalMachineResult,
    TerminalModule, Terminator, call_structural_pair_pattern, find_boundary_machine,
    structural_type_has_borrowed_storage_by,
};

fn validate_call_tail(
    module: &TerminalModule,
    machine: &TerminalMachine,
    structural_arguments: &[StructuralArgument],
    structural_parameters: &[StructuralParameterDeclaration],
    claim_transfers: &[ClaimTransfer],
) -> Result<(), CodecError> {
    validate_structural_arguments(
        module,
        machine,
        structural_arguments,
        structural_parameters,
        StructuralArgumentPresentation::Ordinary,
    )?;
    validate_claim_actions(
        machine,
        structural_arguments,
        claim_transfers
            .iter()
            .map(|transfer| (transfer.claim, transfer.argument_index)),
    )?;
    for transfer in claim_transfers {
        let parameter = structural_parameters
            .get(transfer.argument_index as usize)
            .ok_or(CodecError::MalformedStructuralFoundation(
                "claim transfer has no formal parameter",
            ))?;
        validate_structural_path(module, parameter.structural_type, &transfer.path)?;
    }
    Ok(())
}

pub(crate) fn validate_module_invocation_entry(
    module: &TerminalModule,
    machine: &TerminalMachine,
    invocation: ModuleInvocationInputs<'_>,
) -> Result<(), CodecError> {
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
    for (actual, formal) in invocation.arguments.iter().zip(&callee.parameters) {
        if super::super::unique_scalar_decl(machine, *actual)
            .is_none_or(|declaration| declaration.scalar_type != formal.scalar_type)
        {
            return malformed("module invocation argument has no exact scalar declaration");
        }
    }
    for (actual, formal) in invocation
        .erased_arguments
        .iter()
        .zip(&callee.erased_scalar_formals)
    {
        if actual.scalar_type() != formal.scalar_type {
            return malformed("module invocation erased argument has the wrong carrier");
        }
    }
    if invocation
        .requirement_obligations
        .iter()
        .copied()
        .collect::<BTreeSet<_>>()
        .len()
        != invocation.requirement_obligations.len()
    {
        return malformed("module invocation repeats an entry obligation identity");
    }
    validate_call_tail(
        module,
        machine,
        invocation.structural_arguments,
        &callee.structural_parameters,
        invocation.claim_transfers,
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
    known_actuals.sort_unstable_by_key(|(formal, _)| *formal);
    if known_actuals.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return malformed("no-normal invocation repeats a scalar formal identity");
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
                known_actuals
                    .binary_search_by_key(&value, |(formal, _)| *formal)
                    .ok()
                    .and_then(|index| known_actuals[index].1)
            }
        })
    }))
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
        unreachable!("dispatched validate_call_unit")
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
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
    packages: &terminal_semantics::packages::CheckedPackageSites,
) -> Result<(), CodecError> {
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
        unreachable!("dispatched validate_call_machine")
    };
    let contract = module.execution.callables.contract(*contract).ok_or(
        CodecError::MalformedStructuralFoundation("machine call names an absent callable contract"),
    )?;
    if super::super::unique_scalar_decl(machine, *callee).map(|value| value.scalar_type)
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
    for (actual, formal) in arguments.iter().zip(&contract.scalar_parameters) {
        if super::super::unique_scalar_decl(machine, *actual).map(|value| value.scalar_type)
            != Some(formal.scalar_type)
        {
            return malformed("machine call argument has no exact scalar carrier declaration");
        }
    }
    for (actual, formal) in erased_arguments
        .iter()
        .zip(&contract.proof.erased_scalar_formals)
    {
        if actual.scalar_type() != formal.scalar_type {
            return malformed("machine call erased argument changes its carrier");
        }
    }
    if requirement_obligations
        .iter()
        .copied()
        .collect::<BTreeSet<_>>()
        .len()
        != requirement_obligations.len()
    {
        return malformed("machine call repeats an entry obligation identity");
    }
    for transfer in claim_transfers {
        if !contract.entry_claim_paths.iter().any(|path| {
            path.argument_index == transfer.argument_index && path.path == transfer.path
        }) {
            return malformed("machine call claim transfer changes the retained owned path");
        }
    }
    let bindings = if let Some(result) = operation.result.structural() {
        validate_structural_call_result_declaration(module, machine, operation, result)?;
        validate_result_claim_shape(module, result, std::iter::empty())?;
        result.claims.as_slice()
    } else {
        &[]
    };
    let expected = &contract.result_claim_paths;
    if !strictly_increasing(expected.iter())
        || bindings.len() != expected.len()
        || bindings
            .iter()
            .any(|binding| expected.binary_search(&binding.path).is_err())
    {
        return malformed("machine call result changes the retained owned paths");
    }
    let mut parameters = std::borrow::Cow::Borrowed(contract.structural_parameters.as_slice());
    if packages
        .invocation_contract(machine.id, operation.id)
        .is_some()
    {
        for (i, formal) in parameters.to_mut().iter_mut().enumerate() {
            if let Some(published) = packages.borrowed_argument(machine.id, operation.id, i) {
                formal.structural_type = published;
            }
        }
    }
    validate_call_tail(
        module,
        machine,
        structural_arguments,
        &parameters,
        claim_transfers,
    )
}

pub(crate) fn validate_call_dynamic(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    let OperationKind::CallDynamic {
        interface,
        slot,
        arguments,
        family_actuals,
        structural_arguments,
        claim_transfers,
        ..
    } = &operation.kind
    else {
        unreachable!("dispatched validate_call_dynamic")
    };
    let Some(interface_slots) = module
        .execution
        .dynamic_dispatch
        .interface(*interface)
        .map(|interface| interface.slots.as_slice())
    else {
        return malformed("dynamic call names an unknown interface slot");
    };
    let Some(shape) = usize::try_from(*slot)
        .ok()
        .and_then(|index| interface_slots.get(index))
    else {
        return malformed("dynamic call names an unknown interface slot");
    };
    if !family_actuals.is_empty() {
        let mut roster = Vec::new();
        for candidate in interface_slots
            .iter()
            .skip(usize::try_from(*slot).unwrap_or(usize::MAX))
        {
            if candidate.family_tuple.is_empty()
                || candidate.requirement_identity != shape.requirement_identity
            {
                break;
            }
            roster.push(&candidate.family_tuple);
        }
        if roster.is_empty()
            || roster
                .iter()
                .any(|tuple| tuple.len() != family_actuals.len())
            || {
                let mut ordered = roster.clone();
                ordered.sort();
                ordered.windows(2).any(|pair| pair[0] >= pair[1])
            }
        {
            return malformed("dynamic family call disagrees with its slot roster");
        }
    } else if !shape.family_tuple.is_empty() {
        return malformed("dynamic family call carries no family actuals");
    }
    if !shape.matches_operation_result(&operation.result)
        || arguments.len() != shape.scalar_parameters.len()
        || structural_arguments.len() != shape.structural_parameters.len()
    {
        return malformed("dynamic call disagrees with its slot's call shape");
    }
    if !strictly_increasing(shape.result_claim_paths.iter()) {
        return malformed("dynamic result claim paths are not canonical");
    }
    if let Some(result) = operation.result.structural() {
        validate_structural_call_result_declaration(module, machine, operation, result)?;
        validate_result_claim_shape(module, result, std::iter::empty())?;
    }
    if !strictly_increasing(shape.entry_claim_paths.iter()) {
        return malformed("dynamic slot claim paths are not canonical");
    }
    for (position, expected) in shape.entry_claim_paths.iter().enumerate() {
        let Some(formal) = shape
            .structural_parameters
            .get(expected.argument_index as usize)
        else {
            return malformed("dynamic slot claim has no structural formal");
        };
        if formal.access != StructuralAccess::Owned
            || formal.multiplicity == StructuralMultiplicity::Unrestricted
            || (expected.path.is_empty() && formal.multiplicity != StructuralMultiplicity::Linear)
            || expected.path.iter().any(|segment| {
                !matches!(
                    segment,
                    StructuralPathSegment::Field(_)
                        | StructuralPathSegment::Case(_)
                        | StructuralPathSegment::FixedIndex(_)
                )
            })
            || shape.entry_claim_paths[..position].iter().any(|prior| {
                prior.argument_index == expected.argument_index
                    && expected.path.starts_with(&prior.path)
            })
        {
            return malformed("dynamic slot claim is not an independent owned path");
        }
        validate_structural_path(module, formal.structural_type, &expected.path)?;
    }
    if shape
        .structural_parameters
        .iter()
        .enumerate()
        .any(|(argument_index, formal)| {
            formal.access == StructuralAccess::Owned
                && formal.multiplicity == StructuralMultiplicity::Linear
                && !shape
                    .entry_claim_paths
                    .iter()
                    .any(|claim| claim.argument_index as usize == argument_index)
        })
    {
        return malformed("dynamic slot linear formal has no entry claim path");
    }
    for transfer in claim_transfers {
        if !shape.entry_claim_paths.iter().any(|expected| {
            expected.argument_index == transfer.argument_index && expected.path == transfer.path
        }) {
            return malformed("dynamic call claim path disagrees with its slot");
        }
    }
    for row in module
        .execution
        .dynamic_dispatch
        .tables
        .iter()
        .filter(|table| table.interface == *interface)
        .filter_map(|table| table.rows.get(*slot as usize).copied().flatten())
    {
        let Some(callee) = module.machine(row) else {
            return malformed("dynamic table row references an unknown machine");
        };
        if !shape.result.matches_machine_result(&callee.result) {
            return malformed("dynamic row result disagrees with its slot");
        }
        if let Some(result) = callee.result.structural() {
            if !terminal_semantics::reference_result_refines_regions(
                module.types.structural_types.iter(),
                &callee.structural_parameters,
                result,
                &shape.result_reference_regions,
            ) {
                return malformed("dynamic row returned origins exceed its public input regions");
            }
            if !terminal_semantics::result_claim_paths_match_returns(
                &shape.result_claim_paths,
                callee
                    .blocks
                    .iter()
                    .filter_map(|block| match &block.terminator {
                        Terminator::ReturnStructural {
                            returned_claims, ..
                        } => Some(returned_claims.as_slice()),
                        _ => None,
                    }),
            ) {
                return malformed("dynamic row return claims disagree with its slot");
            }
        }
        let mut entry_claim_paths = callee
            .entry_claims
            .iter()
            .map(|claim| {
                Some(TerminalDynamicClaimPath {
                    argument_index: u32::try_from(
                        callee
                            .structural_parameters
                            .iter()
                            .position(|parameter| parameter.place == claim.input)?,
                    )
                    .ok()?,
                    path: claim.path.clone(),
                })
            })
            .collect::<Option<Vec<_>>>()
            .ok_or(CodecError::MalformedStructuralFoundation(
                "dynamic row entry claim has no parameter",
            ))?;
        entry_claim_paths.sort();
        if entry_claim_paths != shape.entry_claim_paths {
            return malformed("dynamic row claim frontier disagrees with its slot");
        }
        validate_structural_arguments(
            module,
            machine,
            structural_arguments,
            &callee.structural_parameters,
            StructuralArgumentPresentation::Ordinary,
        )?;
    }
    validate_claim_actions(
        machine,
        structural_arguments,
        claim_transfers
            .iter()
            .map(|transfer| (transfer.claim, transfer.argument_index)),
    )?;
    Ok(())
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
        unreachable!("dispatched validate_call_structural_scalar")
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
) -> Result<(), CodecError> {
    let module = analyses.module();
    let (call_structural_pair_pattern!(
        callee,
        structural_arguments,
        claim_transfers,
        requirement_obligations,
        crash_continuations,
        ..
    )) = &operation.kind
    else {
        unreachable!("dispatched validate_call_structural")
    };
    let arguments = match &operation.kind {
        OperationKind::CallStructuralWithScalarArguments { arguments, .. } => arguments.as_slice(),
        _ => &[],
    };
    let selected_evidence = match &operation.kind {
        call_structural_pair_pattern!(selected_evidence, ..) => selected_evidence.as_slice(),
        _ => &[],
    };
    let Some(callee) = module.machine(*callee) else {
        return malformed("structural call references an unknown callee");
    };
    let Some(expected_result) = callee.result.structural() else {
        return malformed("structural call references a non-structural-result callee");
    };
    let Some(actual_result) = operation.result.structural() else {
        return malformed("structural call has no structural operation result");
    };
    let exact_payloadless = callee.structural_parameters.iter().all(|parameter| {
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
        && module
            .proofs
            .evidence_contract_lanes
            .iter()
            .all(|lane| lane.owner != terminal_psi::EvidenceCallableOwner::Machine(callee.id))
        && claim_transfers.is_empty()
        && requirement_obligations.is_empty()
        && crash_continuations.is_empty()
        && actual_result.multiplicity == StructuralMultiplicity::Unrestricted
        && expected_result.multiplicity == StructuralMultiplicity::Unrestricted
        && actual_result.qualifications.is_empty()
        && expected_result.qualifications.is_empty()
        && actual_result.claims.is_empty()
        && callee_exact_payloadless_return(callee);
    if arguments.len() != callee.parameters.len()
        || structural_arguments.len() != callee.structural_parameters.len()
        || (!selected_evidence.is_empty() && !exact_payloadless)
        || actual_result.structural_type != expected_result.structural_type
        || actual_result.multiplicity != expected_result.multiplicity
        || actual_result.qualifications != expected_result.qualifications
        || !expected_result
            .projected_qualifications
            .iter()
            .all(|row| actual_result.projected_qualifications.contains(row))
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
        let preserved = terminal_semantics::ReferenceResultMemberships::new_in(analyses)
            .for_operation(machine, operation)
            .map_err(CodecError::MalformedStructuralFoundation)?;
        let unpreserved = actual_result
            .projected_qualifications
            .iter()
            .filter(|row| {
                !expected_result.projected_qualifications.contains(row) && !preserved.contains(row)
            })
            .collect::<Vec<_>>();
        if !unpreserved.is_empty() {
            return Err(CodecError::MalformedStructuralOperation {
                machine: format!("{:?}", machine.id),
                operation: operation.id,
                reason: format!(
                    "structural call adds an unpreserved caller membership: callee {:?} {:?}, extra {unpreserved:?}, declared {:?}, preserved {preserved:?}",
                    callee.id,
                    callee.declaration.as_ref().and_then(|declaration| module
                        .identities
                        .text(declaration.machine.identity())),
                    expected_result.projected_qualifications,
                ),
            });
        }
    }
    validate_structural_call_result_declaration(module, machine, operation, actual_result)?;
    if !exact_payloadless && requirement_obligations.len() != callee.contract.requires.len() {
        return malformed("structural call obligations disagree with its callee contract");
    }
    validate_result_claim_shape(
        module,
        actual_result,
        callee
            .blocks
            .iter()
            .filter_map(|block| match &block.terminator {
                Terminator::ReturnStructural {
                    returned_claims, ..
                } => Some(returned_claims.as_slice()),
                _ => None,
            }),
    )?;
    if exact_payloadless {
        return Ok(());
    }
    Ok(())
}

fn validate_structural_call_result_declaration(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
    actual_result: &StructuralOperationResult,
) -> Result<(), CodecError> {
    if !super::super::is_op_result_place(machine, operation, actual_result) {
        return malformed("structural call result place disagrees with its producer");
    }
    if !has_structural_type(module, actual_result.structural_type) {
        return malformed("structural call result has an unknown structural type");
    }
    validate_structural_qualifications(
        module,
        actual_result.structural_type,
        &actual_result.qualifications,
        &actual_result.projected_qualifications,
    )
}

fn validate_result_claim_shape<'returns>(
    module: &TerminalModule,
    actual_result: &StructuralOperationResult,
    returns: impl IntoIterator<Item = &'returns [StructuralResultClaimBinding]>,
) -> Result<(), CodecError> {
    for binding in &actual_result.claims {
        validate_structural_path(module, actual_result.structural_type, &binding.path)?;
    }
    terminal_semantics::validate_result_claim_catalog(
        module.types.structural_types.iter(),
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
    let caller_result_claims = actual_result
        .claims
        .iter()
        .map(|binding| binding.claim)
        .collect::<BTreeSet<_>>();
    let declaration = module
        .structural_type(actual_result.structural_type)
        .ok_or(CodecError::MalformedStructuralFoundation(
            "structural call result type is absent",
        ))?;
    let whole_root_claim =
        matches!(actual_result.claims.as_slice(), [binding] if binding.path.is_empty());
    if caller_result_claims.len() != actual_result.claims.len()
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
    module: &TerminalModule,
    scalars: &terminal_semantics::MachineScalarIndex<'_>,
    block: &Block,
    inhabitation: &terminal_semantics::inhabitation::Inhabitation,
) -> Result<(), CodecError> {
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
        module,
        scalars.machine(),
        structural_arguments,
        &declaration.structural_parameters,
        StructuralArgumentPresentation::Boundary,
    )
}

pub(crate) fn validate_boundary_call(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    let OperationKind::BoundaryCall {
        boundary,
        arguments,
        structural_arguments,
        completion_receipts,
        requirement_obligations,
    } = &operation.kind
    else {
        unreachable!("dispatched validate_boundary_call")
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
    let actual_result = match &operation.result {
        OperationResult::Unit => Some(BoundaryMachineResult::Unit),
        OperationResult::Scalar(result) => Some(BoundaryMachineResult::Scalar(result.value_type())),
        OperationResult::Structural(result) => {
            validate_result_claim_shape(module, result, std::iter::empty())?;
            Some(BoundaryMachineResult::Structural(
                BoundaryStructuralResultDeclaration {
                    structural_type: result.structural_type,
                    multiplicity: result.multiplicity,
                    qualifications: result.qualifications.clone(),
                    projected_qualifications: result.projected_qualifications.clone(),
                },
            ))
        }
    };
    if actual_result.as_ref() != Some(&boundary.result) {
        return malformed("boundary call result disagrees with its declaration");
    }
    if let OperationResult::Structural(result) = &operation.result {
        let paths = result
            .claims
            .iter()
            .map(|row| row.path.clone())
            .collect::<Vec<_>>();
        for candidate in module
            .interfaces
            .provider_candidates
            .iter()
            .filter(|candidate| candidate.boundary == boundary.id)
        {
            let Some(provider) = module.machine(candidate.candidate) else {
                return malformed("boundary result provider has no machine");
            };
            if !terminal_semantics::result_claim_paths_match_returns(
                &paths,
                provider
                    .blocks
                    .iter()
                    .filter_map(|block| match &block.terminator {
                        Terminator::ReturnStructural {
                            returned_claims, ..
                        } => Some(returned_claims.as_slice()),
                        _ => None,
                    }),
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
        module,
        machine,
        structural_arguments,
        &boundary.structural_parameters,
        StructuralArgumentPresentation::Boundary,
    )?;
    validate_claim_actions(
        machine,
        structural_arguments,
        completion_receipts
            .iter()
            .map(|settlement| (settlement.claim, settlement.argument_index)),
    )?;
    for receipt in completion_receipts {
        let parameter = boundary
            .structural_parameters
            .get(receipt.argument_index as usize)
            .ok_or(CodecError::MalformedStructuralFoundation(
                "completion receipt has no structural formal",
            ))?;
        validate_structural_path(module, parameter.structural_type, &receipt.path)?;
    }
    Ok(())
}

pub(crate) fn validate_port_write(
    module: &TerminalModule,
    operation: &Operation,
) -> Result<(), CodecError> {
    let OperationKind::PortWrite { service, .. } = &operation.kind else {
        unreachable!("dispatched validate_port_write")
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
    if !result_matches
        || event
            .inputs()
            .zip(signature.input_carriers())
            .any(|(value, carrier)| {
                super::super::declared_scalar_type(machine, *value)
                    .is_none_or(|scalar| !matches_carrier(scalar, *carrier))
            })
    {
        return malformed("register access disagrees with its exact scalar signature");
    }
    Ok(())
}

pub(crate) fn validate_outcome_subjects(
    module: &TerminalModule,
    machine: &TerminalMachine,
) -> Result<(), CodecError> {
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
                || usize::try_from(subject.argument_position)
                    .ok()
                    .is_none_or(|position| position >= application.arguments.len())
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
                                module.types.structural_types.iter(),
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
        let Terminator::InvokeNoNormal { arguments, .. } = &mut caller.blocks[0].terminator else {
            unreachable!()
        };
        arguments.push(ValueId::new(9).unwrap());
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
        let Terminator::InvokeNoNormal { arguments, .. } = &mut caller.blocks[0].terminator else {
            unreachable!()
        };
        arguments.clear();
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
        let Terminator::InvokeNoNormal {
            erased_arguments, ..
        } = &mut caller.blocks[0].terminator
        else {
            unreachable!()
        };
        erased_arguments.push(ScalarTerm::BooleanNot {
            operand: Box::new(boolean_term(9)),
        });
        validate_caller(&module, &caller, &query).unwrap();
        let Terminator::InvokeNoNormal {
            erased_arguments, ..
        } = &mut caller.blocks[0].terminator
        else {
            unreachable!()
        };
        erased_arguments[0] = ScalarTerm::Boolean(false);
        assert!(validate_caller(&module, &caller, &query).is_err());
        let Terminator::InvokeNoNormal {
            erased_arguments, ..
        } = &mut caller.blocks[0].terminator
        else {
            unreachable!()
        };
        erased_arguments[0] = ScalarTerm::StructuralRead {
            root: semantic_vocabulary::PlaceId::new(1).unwrap(),
            path: Vec::new(),
            scalar_type: ScalarType::Boolean,
        };
        assert!(validate_caller(&module, &caller, &query).is_err());
        let Terminator::InvokeNoNormal {
            erased_arguments, ..
        } = &mut caller.blocks[0].terminator
        else {
            unreachable!()
        };
        erased_arguments[0] = ScalarTerm::BooleanNot {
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
        let Terminator::InvokeNoNormal {
            structural_arguments,
            ..
        } = &mut caller.blocks[0].terminator
        else {
            unreachable!()
        };
        structural_arguments.push(StructuralArgument::whole(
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
