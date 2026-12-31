// Validates strict canonical ordering and uniqueness across every table, contract, and proposition list in a `TerminalModule`.

use psi_declaration_encoding::crash_routes::{
    crash_routes_are_canonical, validate_crash_route_predicates,
};
use psi_declaration_encoding::terms::order::CanonicalOrderScratch;

use semantic_vocabulary::Proposition;
use terminal_psi::{
    BoundaryApplication, BoundaryApplicationArgument, BoundaryMachineResult,
    ContentIdentityReshuffle, CrashRouteBucket, OperationKind, ProofPropositionId, ProofValueId,
    StructuralFieldType, StructuralParameterDeclaration, StructuralTypeShape,
    TerminalAffineCleanupAction, TerminalModule, Terminator, call_structural_pair_pattern,
};

use super::CodecError;
use super::wire::{require_increasing, strictly_increasing};
pub use psi_declaration_encoding::terms::proposition::canonical_proposition_order_key;
pub use psi_declaration_encoding::terms::scalar::canonical_scalar_term_order_key;

macro_rules! noncanonical {
    ($reason:expr) => {
        CodecError::NonCanonicalOrder($reason)
    };
}

fn check_crash_routes(routes: &[CrashRouteBucket], reason: &'static str) -> Result<(), CodecError> {
    if !crash_routes_are_canonical(routes) {
        return Err(noncanonical!(reason));
    }
    validate_crash_route_predicates(routes)
}

fn check_propositions(
    propositions: &[Proposition],
    reason: &'static str,
    scratch: &mut CanonicalOrderScratch,
) -> Result<(), CodecError> {
    if propositions.is_empty() {
        return Ok(());
    }
    for proposition in propositions {
        scratch.validate_proposition(proposition)?;
    }
    if propositions.len() > 1 && !scratch.propositions_strictly_increase(propositions)? {
        return Err(noncanonical!(reason));
    }
    Ok(())
}

macro_rules! check_order {
    (routes $routes:expr, $reason:expr) => {
        check_crash_routes($routes, $reason)?
    };
    (props $props:expr, $reason:expr, $scratch:expr) => {
        check_propositions($props, $reason, $scratch)?
    };
    (all $slice:expr, |$item:ident| $iter:expr, $reason:expr) => {
        $slice
            .iter()
            .try_for_each(|$item| require_increasing($iter, $reason))?
    };
    ($values:expr, $reason:expr) => {
        require_increasing($values, $reason)?
    };
}

pub(crate) fn validate_canonical_order(module: &TerminalModule) -> Result<(), CodecError> {
    let mut scratch = CanonicalOrderScratch::default();
    let (types, interfaces, proofs, execution, scalars) = (
        &module.types,
        &module.interfaces,
        &module.proofs,
        &module.execution,
        &module.scalars,
    );
    let id_text = |index| module.identities.text(index).unwrap_or_default();
    check_order!(
        types.structural_referents.iter().map(|row| row.id),
        "structural referent identities"
    );
    check_order!(
        interfaces
            .callback_applications
            .iter()
            .map(|row| row.application_index),
        "callback applications"
    );
    for application in interfaces.callback_applications.iter().chain(
        interfaces
            .installed_interrupt_registrations
            .iter()
            .flat_map(|registration| &registration.callbacks),
    ) {
        let exact_inbound = match application.boundary {
            Some(inbound) => module.boundary_machine(inbound).is_some_and(|boundary| {
                module.identities.text(boundary.identity) == Some(application.requirement.as_ref())
            }),
            None => !application.entry_admitted,
        };
        if !exact_inbound {
            return Err(CodecError::MalformedStructuralFoundation(
                "callback application lost its exact inbound requirement",
            ));
        }
        if application.requirement.is_empty()
            || application.calling_owner_application.is_empty()
            || application.published_contract == [0; 32]
            || application.body.contract == [0; 32]
        {
            return Err(CodecError::MalformedStructuralFoundation(
                "callback application lacks its requirement or contract",
            ));
        }
    }
    check_order!(
        interfaces.boundary_application_candidates.iter(),
        "boundary application candidates"
    );
    let packages = &execution.packages;
    check_order!(
        packages.schemas.iter().map(|schema| schema.record),
        "package schemas"
    );
    check_order!(
        packages
            .sites
            .iter()
            .map(|site| (site.machine, site.operation)),
        "package operation sites"
    );
    let demands = &execution.task_activation_demands;
    check_order!(
        demands.iter().map(|demand| (
            demand.report_fingerprint,
            demand.machine_callable_identity,
            demand.entry
        )),
        "task activation demands by report fingerprint, machine, and entry"
    );
    for demand in demands {
        check_order!(
            demand.frames.iter().map(|frame| frame.identity),
            "task activation frames"
        );
        check_order!(
            demand.crossings.iter().map(|crossing| crossing.identity),
            "task activation crossings"
        );
        for crossing in &demand.crossings {
            check_order!(all crossing.live_carry, |live| live.claims.iter().copied(), "task activation live carry claims");
        }
    }
    check_order!(
        interfaces
            .boundary_application_demands
            .iter()
            .map(|demand| demand.terminal_operation()),
        "boundary application demands by operation"
    );
    for candidate in &interfaces.boundary_application_candidates {
        if candidate.selection_identity.is_absent()
            || candidate.target.as_deref().is_some_and(str::is_empty)
            || candidate.body.contract == [0; 32]
            || candidate
                .body
                .specialization
                .as_ref()
                .is_some_and(|row| row.commitment == [0; 32])
        {
            return Err(CodecError::MalformedStructuralFoundation(
                "empty boundary candidate identity or commitment",
            ));
        }
    }
    for application in interfaces
        .boundary_application_demands
        .iter()
        .map(|demand| demand.application())
        .chain(
            interfaces
                .boundary_application_candidates
                .iter()
                .map(|candidate| &candidate.application),
        )
    {
        if let BoundaryApplication::Exact(arguments) = application {
            if arguments.is_empty() {
                return Err(CodecError::MalformedStructuralFoundation(
                    "nonempty boundary application has no arguments",
                ));
            }
            for (ordinal, argument) in arguments.iter().enumerate() {
                if usize::try_from(argument.binder_ordinal()).ok() != Some(ordinal) {
                    return Err(noncanonical!("boundary application binders"));
                }
                if let BoundaryApplicationArgument::Const {
                    value_type,
                    value_encoding,
                    ..
                } = argument
                    && (value_type.is_empty() || value_encoding.is_empty())
                {
                    return Err(CodecError::MalformedStructuralFoundation(
                        "boundary const application has an empty canonical value identity",
                    ));
                }
            }
        }
    }
    check_order!(
        proofs
            .scalar_block_invariants
            .iter()
            .map(|row| (row.machine, row.header)),
        "scalar blocks? invariants by machine and header"
    );
    check_order!(
        proofs
            .theorem_parameters
            .iter()
            .map(|row| (row.machine, row.proof_position)),
        "logical parameters by machine and header position"
    );
    check_order!(
        proofs
            .theorem_applications
            .iter()
            .map(|row| (row.machine, row.edge)),
        "logical applications by machine and edge"
    );
    check_order!(
        proofs
            .theorem_citations
            .iter()
            .map(|row| (row.machine, row.site, row.proof_position)),
        "logical supplies by machine, site and header position"
    );
    for invariant in &proofs.scalar_block_invariants {
        scratch.validate_proposition(&invariant.predicate)?;
        check_order!(
            invariant.arrivals.iter().map(|arrival| arrival.edge),
            "scalar block invariant arrivals by EdgeId"
        );
    }
    check_order!(
        proofs
            .operation_crash_contracts
            .iter()
            .map(|row| (row.machine, row.operation)),
        "operation crash contracts by machine and operation"
    );
    check_order!(
        proofs
            .assembly_linear_disposals
            .iter()
            .map(|row| (row.machine, row.parameter)),
        "assembly linear disposals by machine and parameter"
    );
    for contract in &proofs.operation_crash_contracts {
        if contract.published_routes.is_empty() {
            return Err(noncanonical!(
                "operation crash contract published route buckets"
            ));
        }
        check_order!(
            routes & contract.published_routes,
            "operation crash contract published route buckets"
        );
        check_order!(
            routes & contract.crash_continuations,
            "operation crash contract continuation buckets"
        );
    }
    check_order!(
        execution
            .suspension_call_sites
            .iter()
            .map(|site| (site.operation, site.crossing)),
        "suspension call sites by operation and crossing"
    );
    check_order!(
        execution
            .suspension_call_plans
            .iter()
            .map(|plan| (plan.operation, plan.crossing)),
        "suspension call plans by operation and crossing"
    );
    for plan in &execution.suspension_call_plans {
        if !plan
            .live_values
            .iter()
            .map(|live| (&live.place, live.storage, live.value_type))
            .is_sorted()
        {
            return Err(noncanonical!(
                "suspension live values by place, storage, and type"
            ));
        }
        check_order!(all plan.live_values, |live| live.claims.iter().copied(), "suspension live claims by ClaimId");
    }
    check_order!(
        types.structural_types.iter().map(|decl| decl.id),
        "structural types by StructuralTypeId"
    );
    for declaration in &types.structural_types {
        if let StructuralTypeShape::Record {
            fields,
            storage: terminal_psi::StructuralRecordStorage::FiniteFamily,
        } = &declaration.shape
            && (!declaration.requires.is_empty()
                || fields.is_empty()
                || fields.iter().any(|field| {
                    field.relevance.is_erased()
                        || !matches!(
                            field.field_type,
                            StructuralFieldType::Scalar(semantic_vocabulary::ScalarType::Callable(
                                _
                            ))
                        )
                }))
        {
            return Err(CodecError::MalformedStructuralFoundation(
                "finite family requires callable rows",
            ));
        }
    }
    check_order!(
        proofs
            .proof_output_calls
            .iter()
            .map(|row| (row.caller, row.ordinal)),
        "evidence package invocations by caller and ordinal"
    );
    check_order!(
        proofs.closed_conformance_applications.iter().map(|row| (
            row.owner,
            id_text(row.declaration_identity),
            row.report_fingerprint
        )),
        "closed conformance applications by owner, declaration, and fingerprint"
    );
    for invocation in &proofs.proof_output_calls {
        if invocation
            .outputs
            .iter()
            .enumerate()
            .any(|(position, output)| u32::try_from(position).ok() != Some(output.output_position))
        {
            return Err(noncanonical!("evidence package outputs by position"));
        }
    }
    for declaration in &types.structural_types {
        validate_structural_type_order(declaration, &mut scratch)?;
    }
    check_order!(
        types.structural_domains.iter().map(|domain| domain.id),
        "structural domains by StructuralDomainId"
    );
    check_order!(
        types.structural_qualification_changes.iter().map(|row| (
            row.machine,
            row.edge,
            row.argument_ordinal
        )),
        "structural qualification changes by machine, edge and argument"
    );
    check_order!(all types.structural_qualification_changes, |change| change.establishments.iter().map(|establishment| establishment.domain), "structural qualification change establishments by StructuralDomainId");
    check_order!(
        interfaces.services.iter().map(|service| service.id),
        "services by ServiceId"
    );
    check_order!(all interfaces.services, |service| service.parents.iter().copied(), "service parents by ServiceId");
    check_order!(
        interfaces.root_service_reach.concrete.iter().copied(),
        "concrete root service reach by ServiceId"
    );
    check_order!(
        interfaces
            .root_service_reach
            .installation_dependencies
            .iter()
            .map(|dep| id_text(dep.requirement_identity)),
        "installation reach dependencies by requirement identity"
    );
    check_order!(all interfaces.root_service_reach.installation_dependencies, |dep| dep.upper_bound.iter().copied(), "installation reach upper bounds by ServiceId");
    if scalars
        .float_meaning_equalities
        .iter()
        .enumerate()
        .any(|(index, prop)| {
            u32::try_from(index).ok().map(ProofPropositionId) != Some(prop.id)
                || prop.left > prop.right
        })
    {
        return Err(noncanonical!(
            "float-meaning equalities by dense proposition ID and ordered operands"
        ));
    }
    check_order!(
        interfaces.boundary_machines.iter().map(|decl| decl.id),
        "boundary machines by BoundaryMachineId"
    );
    for declaration in &interfaces.boundary_machines {
        validate_boundary_machine_order(declaration, &mut scratch)?;
    }
    check_order!(
        interfaces
            .provider_exports
            .iter()
            .map(|row| (row.schema_declaration, row.schema_application)),
        "provider exports by exact schema"
    );
    check_order!(
        interfaces.provider_candidates.iter().map(|candidate| (
            candidate.boundary,
            id_text(candidate.provider_identity),
            id_text(candidate.provider_declaration.identity()),
            id_text(candidate.candidate_identity),
            candidate.candidate,
        )),
        "provider candidates by exact conformance identity"
    );
    check_order!(
        interfaces.provider_instance_requirements.iter().map(|req| (
            req.template,
            req.package,
            &req.selecting_declaration,
            req.source_candidate_identity
        )),
        "provider instance requirement templates by callable and package"
    );
    for row in &interfaces.provider_instance_requirements {
        check_order!(
            row.required_instances.iter(),
            "closed provider requirement identities"
        );
    }
    for (index, projection) in scalars.float_meaning_projections.iter().enumerate() {
        if u32::try_from(index).ok().map(ProofValueId) != Some(projection.result.id) {
            return Err(noncanonical!(
                "float-meaning projections by dense proof value IDs"
            ));
        }
    }
    check_order!(
        scalars
            .scalar_predicate_definitions
            .iter()
            .map(|declaration| declaration.declaration),
        "scalar predicate definitions by declaration identity"
    );
    for definition in &scalars.scalar_predicate_definitions {
        check_order!(
            definition.parameters.iter().map(|parameter| parameter.id),
            "scalar predicate inputs by ValueId"
        );
        if let Some(body) = definition
            .clause_body()
            .map_err(CodecError::MalformedStructuralFoundation)?
        {
            scratch.validate_proposition(body)?;
        }
    }
    check_order!(
        proofs.proposition_declarations.iter().map(|declaration| (
            &declaration.name,
            &declaration.binders,
            &declaration.parameter_types,
            &declaration.evidence
        )),
        "proposition declarations by semantic identity"
    );
    check_order!(
        proofs
            .proposition_declarations
            .iter()
            .map(|declaration| declaration.id),
        "proposition declarations by PropositionId"
    );
    check_order!(
        proofs.proposition_applications.iter().map(|application| (
            application.declaration,
            &application.binder_arguments,
            &application.arguments,
            &application.evidence_interface
        )),
        "proposition applications by semantic identity"
    );
    check_order!(
        proofs
            .proposition_applications
            .iter()
            .map(|application| application.id),
        "proposition applications by PropositionId"
    );
    check_order!(
        proofs
            .evidence_terms
            .iter()
            .map(|term| (term.proposition, &term.interface, term.id)),
        "evidence terms by proposition and EvidenceTermId"
    );
    check_order!(
        proofs.evidence_terms.iter().map(|term| term.id),
        "evidence terms by EvidenceTermId"
    );
    check_order!(
        proofs
            .evidence_contract_lanes
            .iter()
            .map(|lane| (lane.owner, lane.kind, lane.position)),
        "evidence contract lanes by machine, kind, and position"
    );
    check_order!(
        execution
            .declaration_contracts
            .iter()
            .map(|contract| contract.id),
        "declaration contracts by ContractId"
    );
    for contract in &execution.declaration_contracts {
        validate_contract_order(contract, &mut scratch)?;
    }
    check_order!(
        module.machines.iter().map(|machine| machine.id),
        "machines by MachineId"
    );
    for (slot, machine) in module.machines.iter().enumerate() {
        validate_machine_order(machine, module.machine_body(slot), &mut scratch)?;
    }
    Ok(())
}

fn validate_structural_type_order(
    declaration: &terminal_psi::StructuralTypeDeclaration,
    scratch: &mut CanonicalOrderScratch,
) -> Result<(), CodecError> {
    if let Some(StructuralFieldType::RefinedScalar(refinement)) = &declaration.scalar_restriction {
        scratch.validate_proposition(refinement.predicate())?;
    }
    // Authored order is the clauses' identity (a `DataDomain`
    // obligation names its clause by position), so only each
    // clause's own form is canonical, not their order.
    for clause in &declaration.requires {
        scratch.validate_proposition(clause)?;
    }
    for field in declaration.shape.fields() {
        if let StructuralFieldType::RefinedScalar(refinement) = &field.field_type {
            scratch.validate_proposition(refinement.predicate())?;
        }
    }
    match &declaration.shape {
        StructuralTypeShape::Record { fields, .. } => {
            check_order!(
                fields.iter().map(|field| field.id),
                "structural fields by StructuralFieldId"
            );
        }
        StructuralTypeShape::Sum { cases } => {
            check_order!(
                cases.iter().map(|case| case.id),
                "structural cases by StructuralCaseId"
            );
            check_order!(all cases, |case| case.fields.iter().map(|field| field.id), "structural case fields by StructuralFieldId");
        }
        StructuralTypeShape::Mixed { fields, cases }
        | StructuralTypeShape::TargetSum { fields, cases, .. } => {
            check_order!(
                fields.iter().map(|field| field.id),
                "mixed structural fields by StructuralFieldId"
            );
            check_order!(
                cases.iter().map(|case| case.id),
                "mixed structural cases by StructuralCaseId"
            );
            check_order!(all cases, |case| case.fields.iter().map(|field| field.id), "mixed structural case fields by StructuralFieldId");
        }
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => {}
    }
    Ok(())
}

fn validate_boundary_machine_order(
    declaration: &terminal_psi::BoundaryMachineDeclaration,
    scratch: &mut CanonicalOrderScratch,
) -> Result<(), CodecError> {
    if let BoundaryMachineResult::Structural(result) = &declaration.result {
        check_order!(
            result.qualifications.iter().copied(),
            "boundary result qualifications by StructuralDomainId"
        );
        check_order!(
            result.projected_qualifications.iter(),
            "boundary result projected qualifications by path and domain"
        );
    }
    check_order!(
        routes & declaration.crash_routes,
        "boundary crash route buckets"
    );
    validate_parameter_order(&declaration.structural_parameters)?;
    check_order!(
        declaration.requires.iter(),
        "boundary requirements by argument index, path and domain"
    );
    check_order!(
        declaration.normal_qualifications.iter(),
        "boundary normal parameter qualifications"
    );
    check_order!(
        declaration.scalar_domain_requirements.iter().copied(),
        "boundary scalar domain requirements by argument index and domain"
    );
    check_order!(
        props & declaration.scalar_requires,
        "boundary scalar requires propositions",
        scratch
    );
    check_order!(
        props & declaration.scalar_ensures,
        "boundary scalar ensures propositions",
        scratch
    );
    check_order!(
        declaration.published_service_ceiling.iter().copied(),
        "boundary published service ceiling by ServiceId"
    );
    check_order!(
        declaration.published_synchronous_entries.iter().copied(),
        "boundary published synchronous entries by ServiceId"
    );
    check_order!(
        declaration.fixed_service_reach.iter().copied(),
        "boundary fixed service reach by ServiceId"
    );
    Ok(())
}

fn validate_block_terminator_order(
    terminator: &Terminator,
    structural_parameters: &[terminal_psi::StructuralParameterDeclaration],
) -> Result<(), CodecError> {
    for (_, actions) in terminator.cleanup_rosters() {
        for action in actions {
            if let TerminalAffineCleanupAction::InvokeOwned(cleanup) = action {
                check_order!(
                    cleanup.claim_transfers.iter(),
                    "cleanup claim transfers by claim and argument index"
                );
            }
        }
    }
    if let Some(invocation) = terminator.module_invocation() {
        check_order!(
            invocation.claim_transfers.iter(),
            "invocation claim transfers by claim and argument index"
        );
        check_order!(routes invocation.crash_continuations, "invocation crash continuation buckets");
    }
    if let Terminator::ExternalCompletion {
        frontier_lower_bound,
        ..
    } = terminator
    {
        check_order!(
            frontier_lower_bound.iter().copied(),
            "external completion frontier lower bound by ClaimId"
        );
    }
    validate_parameter_order(structural_parameters)
}

fn validate_operation_order(
    structural_result: Option<&terminal_psi::StructuralOperationResult>,
    kind: &OperationKind,
) -> Result<(), CodecError> {
    if let Some(result) = structural_result {
        validate_input_observation_order(
            &result.qualifications,
            &result.projected_qualifications,
            &result.additional_input_qualifications,
        )?;
        check_order!(
            result.qualifications.iter().copied(),
            "structural operation result qualifications by StructuralDomainId"
        );
        check_order!(
            result.claims.iter().map(|binding| binding.claim),
            "structural operation result claims by ClaimId"
        );
    }
    if let OperationKind::Call {
        crash_continuations,
        ..
    } = kind
    {
        check_order!(routes crash_continuations, "call crash continuation buckets");
    } else if let OperationKind::CallUnit {
        crash_continuations,
        claim_transfers,
        ..
    }
    | OperationKind::CallMachine {
        crash_continuations,
        claim_transfers,
        ..
    }
    | OperationKind::CallStructuralScalar {
        crash_continuations,
        claim_transfers,
        ..
    }
    | OperationKind::CallStructural {
        crash_continuations,
        claim_transfers,
        ..
    }
    | OperationKind::CallStructuralWithScalarArguments {
        crash_continuations,
        claim_transfers,
        ..
    } = kind
    {
        check_order!(routes crash_continuations, "call crash continuation buckets");
        check_order!(
            claim_transfers.iter(),
            "call claim transfers by claim and argument index"
        );
    }
    if let call_structural_pair_pattern!(selected_evidence, ..) = kind
        && (!strictly_increasing(selected_evidence.iter().map(|binding| {
            (
                binding.guard,
                binding.position,
                binding.output_field.as_ref(),
                binding.output,
            )
        })) || selected_evidence.iter().any(|binding| {
            !strictly_increasing(binding.argument_substitutions.iter())
                || !strictly_increasing(binding.validity.proposition_dependencies.iter().copied())
                || !strictly_increasing(binding.validity.interface_dependencies.iter().copied())
                || !strictly_increasing(binding.uses.iter())
        }))
    {
        return Err(noncanonical!(
            "guarded-call selections or validity dependency roots"
        ));
    }
    if let OperationKind::BoundaryCall {
        completion_receipts,
        ..
    } = kind
    {
        check_order!(
            completion_receipts.iter(),
            "boundary claim settlements by claim and argument index"
        );
    }
    Ok(())
}

fn validate_terminator_guards_and_discards(
    terminator: &Terminator,
    scratch: &mut CanonicalOrderScratch,
) -> Result<(), CodecError> {
    if let Terminator::Crash { site_guard, .. } = terminator {
        for predicate in site_guard {
            scratch.validate_proposition(predicate.proposition())?;
        }
    }
    for (_, cleanup_actions) in terminator.cleanup_rosters() {
        // Typical cleanup rosters have only a few entries, so scan pairwise
        // to avoid heap allocation; switch to sort-and-window above 16 to avoid O(N^2).
        let has_duplicate = if cleanup_actions.len() <= 16 {
            cleanup_actions.iter().enumerate().any(|(index, action)| {
                let TerminalAffineCleanupAction::DiscardResidual(left) = action else {
                    return false;
                };
                cleanup_actions[index + 1..].iter().any(|other| {
                    matches!(
                        other,
                        TerminalAffineCleanupAction::DiscardResidual(right)
                            if right.place == left.place && right.path == left.path
                    )
                })
            })
        } else {
            let mut places_and_paths: Vec<_> = cleanup_actions
                .iter()
                .filter_map(|action| {
                    if let TerminalAffineCleanupAction::DiscardResidual(discard) = action {
                        Some((discard.place, discard.path.as_slice()))
                    } else {
                        None
                    }
                })
                .collect();
            places_and_paths.sort_unstable();
            places_and_paths.windows(2).any(|pair| pair[0] == pair[1])
        };
        if has_duplicate {
            return Err(noncanonical!("partial affine residual discards are unique"));
        }
    }
    Ok(())
}

fn validate_machine_order(
    machine: &terminal_psi::TerminalMachine,
    body: Option<(
        &terminal_psi::machines::body_slab::WaveBodySlab,
        terminal_psi::machines::body_slab::MachineBodySpan,
    )>,
    scratch: &mut CanonicalOrderScratch,
) -> Result<(), CodecError> {
    validate_contract_order(&machine.contract, scratch)?;
    check_order!(
        machine
            .call_formations
            .iter()
            .map(|formation| formation.site),
        "call acknowledgements by canonical call site"
    );
    if let Some((slab, span)) = body {
        for (position, row) in slab.blocks(span).iter().enumerate() {
            let fields = slab.block_fields(span, position);
            let terminator = slab.terminator(row).decode_terminator(slab);
            validate_block_terminator_order(&terminator, fields.structural_parameters)?;
        }
    } else {
        for block in &machine.blocks {
            validate_block_terminator_order(&block.terminator, &block.structural_parameters)?;
        }
    }
    check_order!(
        machine.block_entry_claims.iter().map(|entry| entry.claim),
        "block entry claims by ClaimId"
    );
    check_order!(
        machine.loan_completions.iter().map(|completion| (
            completion.operation,
            completion.place,
            &completion.path
        )),
        "loan completions by call and owned region"
    );
    for completion in &machine.loan_completions {
        check_order!(
            completion.claims.iter().map(|entry| entry.claim),
            "loan completion claims by ClaimId"
        );
    }
    if let Some((slab, span)) = body {
        check_order!(
            (0..slab.blocks(span).len()).map(|position| slab.block_fields(span, position).id),
            "blocks by BlockId"
        );
        for op in slab.ops(span) {
            let header = op.header(slab);
            let kind = op.decode_kind(slab);
            let structural_result = match &header.result {
                terminal_psi::machines::body_slab::ResultFields::Structural(result) => {
                    Some(result.as_ref())
                }
                terminal_psi::machines::body_slab::ResultFields::Unit
                | terminal_psi::machines::body_slab::ResultFields::Scalar(_) => None,
            };
            validate_operation_order(structural_result, &kind)?;
        }
        for row in slab.blocks(span) {
            let terminator = slab.terminator(row).decode_terminator(slab);
            validate_terminator_guards_and_discards(&terminator, scratch)?;
        }
    } else {
        check_order!(
            machine.blocks.iter().map(|block| block.id),
            "blocks by BlockId"
        );
        for operation in machine.operations() {
            validate_operation_order(operation.result.as_structural(), &operation.kind)?;
        }
        for block in &machine.blocks {
            validate_terminator_guards_and_discards(&block.terminator, scratch)?;
        }
    }
    check_order!(
        machine.structural_places.iter().map(|place| place.id),
        "structural places by PlaceId"
    );
    validate_identity_reshuffles(&machine.content_identity_reshuffles)?;
    check_order!(
        machine.content_partition_compositions.iter(),
        "content partition compositions"
    );
    for composition in &machine.content_partition_compositions {
        check_order!(
            composition
                .source_structural_places
                .iter()
                .map(|place| place.id),
            "partition source structural places by PlaceId"
        );
        check_order!(
            composition.input_claims.iter().copied(),
            "partition input claims by ClaimId"
        );
        check_order!(
            composition.substitutions.iter(),
            "partition place substitutions"
        );
    }
    Ok(())
}

// A requirement and a body publish the same formal and obligation
// language. Canonical ordering must not depend on whether code exists.
fn validate_contract_order(
    contract: &terminal_psi::MachineContract,
    scratch: &mut CanonicalOrderScratch,
) -> Result<(), CodecError> {
    validate_parameter_order(&contract.structural_parameters)?;
    for row in [
        contract.declared_service_reach.as_deref(),
        contract.declared_synchronous_entries.as_deref(),
    ]
    .into_iter()
    .flatten()
    {
        check_order!(row.iter().copied(), "authored effect ceiling by ServiceId");
    }
    if let Some(routes) = &contract.declared_crash_routes {
        check_order!(routes routes, "authored crash route buckets");
    }
    check_order!(
        contract.entry_claims.iter().map(|entry| entry.claim),
        "entry claims by ClaimId"
    );
    check_order!(
        contract.published_service_ceiling.iter().copied(),
        "machine published service ceiling by ServiceId"
    );
    check_order!(
        contract.published_synchronous_entries.iter().copied(),
        "machine published synchronous entries by ServiceId"
    );
    check_order!(routes & contract.crash_routes, "crash route buckets");
    check_order!(
        contract
            .content_entry_claims
            .iter()
            .map(|entry| entry.claim),
        "content entry claims by ClaimId"
    );
    check_order!(all contract.content_entry_claims, |entry| entry.projections.iter(), "entry-claim content projections by identity and algebra");
    check_order!(
        contract.ensures.iter().map(|clause| clause.obligation),
        "ensures by ObligationId"
    );
    for clause in &contract.ensures {
        scratch.validate_proposition(&clause.proposition)?;
    }
    check_order!(props & contract.requires, "requires propositions", scratch);
    check_order!(
        props & contract.source_checked_requires,
        "source-checked requires propositions",
        scratch
    );
    Ok(())
}

fn sorted_contains<T: Ord>(items: &[T], target: &T) -> bool {
    if items.len() <= 8 {
        items.contains(target)
    } else {
        items.binary_search(target).is_ok()
    }
}

fn validate_input_observation_order(
    whole: &[semantic_vocabulary::StructuralDomainId],
    projected: &[terminal_psi::StructuralPathQualification],
    observations: &[terminal_psi::StructuralPathQualification],
) -> Result<(), CodecError> {
    if observations.is_empty() {
        return Ok(());
    }
    if !strictly_increasing(observations.iter())
        || observations.iter().any(|row| {
            if row.path.is_empty() {
                !sorted_contains(whole, &row.domain)
            } else {
                !sorted_contains(projected, row)
            }
        })
    {
        return Err(noncanonical!(
            "input observations by exact qualification subject"
        ));
    }
    Ok(())
}

fn validate_parameter_order(
    parameters: &[StructuralParameterDeclaration],
) -> Result<(), CodecError> {
    if parameters
        .iter()
        .enumerate()
        .any(|(index, parameter)| parameter.position != index as u32)
    {
        return Err(noncanonical!("structural parameters by dense position"));
    }
    check_order!(all parameters, |parameter| parameter.qualifications.iter().copied(), "structural parameter qualifications by StructuralDomainId");
    check_order!(all parameters, |parameter| parameter.projected_qualifications.iter(), "projected structural qualifications by path and StructuralDomainId");
    for parameter in parameters {
        validate_input_observation_order(
            &parameter.qualifications,
            &parameter.projected_qualifications,
            &parameter.additional_input_qualifications,
        )?;
    }
    Ok(())
}

// A single claim may appear in multiple reshuffle rows only when all rows for that
// claim share the exact same input and projections and land in mutually exclusive sum cases.
fn validate_identity_reshuffles(rows: &[ContentIdentityReshuffle]) -> Result<(), CodecError> {
    if !strictly_increasing(rows.iter().map(|row| (row.claim, &row.output))) {
        return Err(noncanonical!(
            "content identity reshuffles by claim and exclusive output case"
        ));
    }
    let mut claim_run_start = 0;
    for (position, row) in rows.iter().enumerate() {
        if position > 0 && rows[position - 1].claim != row.claim {
            claim_run_start = position;
        }
        if rows[claim_run_start..position].iter().any(|previous| {
            previous.input != row.input
                || previous.projections != row.projections
                || !previous.output.is_case_alternative(&row.output)
        }) {
            return Err(noncanonical!(
                "content identity reshuffles by claim and exclusive output case"
            ));
        }
    }
    check_order!(all rows, |row| row.projections.iter(), "claim content projections by identity and algebra");
    Ok(())
}

#[cfg(test)]
mod content_identity_tests {
    use super::*;
    use semantic_vocabulary::{
        ClaimId, ContentPlaceSegment, ContentPlaceVersion, ContentStructuralPlace, PlaceId,
    };
    use terminal_psi::ContentIdentityReshuffle;

    fn alternative_rows() -> Vec<ContentIdentityReshuffle> {
        ["Accepted", "Rejected"]
            .into_iter()
            .map(|case| ContentIdentityReshuffle {
                claim: ClaimId::new(1).unwrap(),
                input: ContentStructuralPlace {
                    root: PlaceId::new(1).unwrap(),
                    version: ContentPlaceVersion::Entry,
                    segments: vec![],
                },
                output: ContentStructuralPlace {
                    root: PlaceId::new(2).unwrap(),
                    version: ContentPlaceVersion::Current,
                    segments: vec![
                        ContentPlaceSegment::Case(case.into()),
                        ContentPlaceSegment::Field("capacity".into()),
                    ],
                },
                projections: vec![],
            })
            .collect()
    }

    #[test]
    fn one_claim_can_return_through_exclusive_cases() {
        assert_eq!(validate_identity_reshuffles(&alternative_rows()), Ok(()));
    }

    #[test]
    fn coexisting_claim_destinations_and_substituted_inputs_refuse() {
        let mut rows = alternative_rows();
        rows[0].output.segments = vec![ContentPlaceSegment::Field("left".into())];
        rows[1].output.segments = vec![ContentPlaceSegment::Field("right".into())];
        assert!(validate_identity_reshuffles(&rows).is_err());
        let mut rows = alternative_rows();
        rows[1].input.root = PlaceId::new(3).unwrap();
        assert!(validate_identity_reshuffles(&rows).is_err());
        let mut rows = alternative_rows();
        rows.swap(0, 1);
        assert!(validate_identity_reshuffles(&rows).is_err());
        let mut rows = alternative_rows();
        rows[1] = rows[0].clone();
        assert!(validate_identity_reshuffles(&rows).is_err());
    }

    #[test]
    fn rejects_unordered_call_structural_evidence_and_duplicate_return_discards() {
        use crate::semantic_module::entry_tests::unit_machine;
        use semantic_vocabulary::{EdgeId, MachineId, OperationId, StructuralTypeId};
        use terminal_psi::{
            Operation, OperationKind, OperationResult, StructuralAffineDiscard,
            TerminalAffineCleanupAction, TerminalModule, Terminator,
        };

        let mut module = TerminalModule::declarations();
        let mut machine = unit_machine(MachineId::new(1).unwrap());
        let discard = TerminalAffineCleanupAction::DiscardResidual(StructuralAffineDiscard {
            place: PlaceId::new(1).unwrap(),
            path: Vec::new(),
            structural_type: StructuralTypeId::new(1).unwrap(),
        });
        machine.blocks[0].terminator = Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: vec![discard.clone(), discard].into(),
        };
        module.machines.push(machine);
        assert_eq!(
            validate_canonical_order(&module),
            Err(CodecError::NonCanonicalOrder(
                "partial affine residual discards are unique"
            ))
        );

        let mut evidence_module = TerminalModule::declarations();
        let mut caller = unit_machine(MachineId::new(1).unwrap());
        let binding = |position| terminal_psi::OutcomeSpecificCallEvidence {
            guard: terminal_psi::OutcomeSpecificGuard {
                result_type: StructuralTypeId::new(1).unwrap(),
                result_case: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
            },
            position,
            callee_obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
            callee_term: semantic_vocabulary::EvidenceTermId::new(1).unwrap(),
            output_field: "".into(),
            callee_proposition: semantic_vocabulary::PropositionId::new(1).unwrap(),
            instantiated_proposition: semantic_vocabulary::PropositionId::new(1).unwrap(),
            output: semantic_vocabulary::EvidenceTermId::new(1).unwrap(),
            argument_substitutions: Vec::new(),
            result_substitution: None,
            validity: terminal_psi::OutcomeSpecificCallEvidenceValidity {
                result: PlaceId::new(1).unwrap(),
                proposition_dependencies: Vec::new(),
                evidence_interface: terminal_psi::EvidenceInterfaceIdentity {
                    trait_identity: terminal_psi::TerminalIdentityIndex(1),
                    arguments: Vec::new(),
                    requirements: Vec::new(),
                },
                interface_dependencies: Vec::new(),
            },
            expected_use_count: 0,
            uses: Vec::new(),
        };
        caller.blocks[0].operations.push(Operation {
            id: OperationId::new(1).unwrap(),
            static_reach_binding: None,
            required_contract: None,
            suspension_crossing: None,
            kind: OperationKind::CallStructural {
                callee: MachineId::new(1).unwrap(),
                structural_arguments: Vec::new().into(),
                claim_transfers: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
                crash_continuations: Vec::new().into(),
                selected_evidence: vec![binding(2), binding(1)].into(),
            },
            result: OperationResult::Unit,
        });
        evidence_module.machines.push(caller);
        assert_eq!(
            validate_canonical_order(&evidence_module),
            Err(CodecError::NonCanonicalOrder(
                "guarded-call selections or validity dependency roots"
            ))
        );
    }
}
