// Call checks must match the shared module's declarations after source trees
// are dropped. Record that mapping here before checking; publishing it does
// not establish an input fact or select a provider.

use super::{identity, identity_at};
use crate::source_state::TypedTrees;
use proof_applications::{ProofApplicationCall, ProofApplicationMachine, ProofCallMachine};
use semantic_vocabulary::MachineId;
use semantic_vocabulary::compiler_evaluation::{
    CompilerEvaluationDeclaration, CompilerEvaluationEffects,
};
use terminal_check_tables::{Checked, Construct};
use terminal_psi::{
    OperationKind, ProofApplicationScope, ProofCallableAssociation, ProofCallableHeader,
    ProofDeclarationId, ProofScopeDeclaration, TargetMachineCallable, TerminalAffineCleanupAction,
    Terminator,
};

use crate::{Elaboration, Unserved, refuse};

fn non_callable_source(
    typed: &TypedTrees,
    elaboration: &Elaboration,
    machine: &terminal_psi::TerminalMachine,
    logical_requirements: &[MachineId],
) -> Checked<Option<&'static str>> {
    let symbol = *terminal_check_tables::row(
        &elaboration.machines,
        machine.id,
        machine.id,
        Construct::Machine,
    )?;
    if !typed.symbols.symbols().nodes().is_valid(symbol) {
        return Err(identity(
            machine.id,
            "proof source frame has a stale declaration owner",
        ));
    }
    if logical_requirements.binary_search(&machine.id).is_ok() {
        if !machine.blocks.is_empty() || machine.declaration.is_some() {
            return Err(identity(
                machine.id,
                "logical proof requirement supplies an executable declaration or body",
            ));
        }
        return Ok(Some("a logical requirement has no executable source body"));
    }
    // Open generic templates have checking contracts, but compile-time evaluation
    // requires an executable declaration with a closed call graph.
    if machine.declaration.is_none()
        && elaboration
            .generic_callable_declarations
            .binary_search_by_key(&machine.id, |declaration| declaration.machine)
            .is_ok()
    {
        return Ok(Some(
            "an open generic template has no executable declaration",
        ));
    }
    if machine.declaration.is_none()
        && typed.machine_by_symbol(symbol).is_none()
        && (typed.trait_machine_signature(symbol).is_some()
            || typed.closed_requirement_application(symbol).is_some()
            || typed.retained_static_machine_contract(symbol).is_some()
            || typed.domain_definition(symbol).is_some())
        && elaboration
            .undeclared
            .iter()
            .any(|(owner, _)| *owner == machine.id)
        && elaboration
            .check_form_envelopes
            .iter()
            .any(|row| row.machine == machine.id)
    {
        return Ok(Some(
            "a synthetic refinement frame is not a source-callable body",
        ));
    }
    Ok(None)
}

pub(crate) fn declare(
    typed: &TypedTrees,
    elaboration: &mut Elaboration,
    selected_calls: &[crate::compilation::SelectedSourceCall<'_>],
) -> Checked<()> {
    let selection_requests = selection_requests(typed, elaboration, selected_calls)?;
    let logical_requirements: std::borrow::Cow<'_, [MachineId]> =
        if elaboration.requirements.len() <= 1 || elaboration.requirements.is_sorted() {
            std::borrow::Cow::Borrowed(&elaboration.requirements)
        } else {
            let mut sorted = elaboration.requirements.clone();
            sorted.sort_unstable();
            std::borrow::Cow::Owned(sorted)
        };
    let mut scope = ProofApplicationScope::default();
    let mut declarations = Vec::with_capacity(elaboration.module.machines.len());
    for machine in &elaboration.module.machines {
        let id = u32::try_from(declarations.len())
            .ok()
            .and_then(|position| position.checked_add(1))
            .map(ProofDeclarationId)
            .ok_or_else(|| identity(machine.id, "proof declaration coordinate overflow"))?;
        if let Some(reason) =
            non_callable_source(typed, elaboration, machine, &logical_requirements)?
        {
            scope
                .declarations
                .insert(ProofScopeDeclaration::Unavailable(reason.into()));
            declarations.push((machine.id, id));
            continue;
        }
        let declaration = machine.declaration.clone().ok_or_else(|| {
            let reason = elaboration
                .undeclared
                .iter()
                .find_map(|(owner, reason)| (*owner == machine.id).then_some(*reason))
                .unwrap_or("proof scope without an exact machine declaration");
            let mut refusal = refuse(
                machine.id,
                Construct::Machine,
                Unserved::Declaration(reason),
            );
            if let Some(&symbol) = elaboration.machines.get(machine.id)
                && typed.symbols.symbols().nodes().is_valid(symbol)
            {
                refusal.detail.push_str(&format!(
                    " while publishing the declaration of `{}`",
                    typed.symbols.display_path(symbol, "::"),
                ));
                refusal.source_span = typed
                    .symbols
                    .symbol_provenance_source_span(symbol)
                    .filter(|span| *span != source_text::SourceSpan::default());
            }
            refusal
        })?;
        scope
            .declarations
            .insert(ProofScopeDeclaration::Callable(declaration));
        declarations.push((machine.id, id));
    }
    if declarations.len() > 1 && !declarations.is_sorted_by_key(|(machine, _)| *machine) {
        declarations.sort_unstable_by_key(|(machine, _)| *machine);
    }
    let context = elaboration
        .module
        .machines
        .first()
        .map(|machine| machine.id)
        .unwrap_or_else(|| MachineId::new(1).expect("1 is nonzero"));
    let candidate_associations = elaboration
        .provider_candidate_intents
        .iter()
        .map(|candidate| (candidate.boundary, candidate.candidate))
        .chain(
            elaboration
                .static_conformances
                .iter()
                .filter_map(|question| {
                    let provider = question.provider.as_ref()?;
                    match question.implementation {
                        terminal_check_tables::contracts::StaticImplementation::Machine(
                            machine,
                        ) => Some((provider.boundary, machine)),
                        terminal_check_tables::contracts::StaticImplementation::Parameter(_)
                        | terminal_check_tables::contracts::StaticImplementation::Requirement(_)
                        | terminal_check_tables::contracts::StaticImplementation::Native {
                            ..
                        } => None,
                    }
                }),
        )
        .collect::<Vec<_>>();
    let mut candidate_boundaries: Vec<_> = candidate_associations
        .iter()
        .map(|(boundary, _)| *boundary)
        .collect();
    if candidate_boundaries.len() > 1 && !candidate_boundaries.windows(2).all(|w| w[0] < w[1]) {
        candidate_boundaries.sort_unstable();
        candidate_boundaries.dedup();
    }
    let access_view_boundaries: Vec<semantic_vocabulary::BoundaryMachineId> =
        if elaboration.module.access.access_view_plans.is_empty()
            || !elaboration
                .module
                .interfaces
                .boundary_machines
                .iter()
                .any(|boundary| {
                    boundary.declaration.is_none()
                        && boundary.kind != semantic_vocabulary::BoundaryRequirementKind::Operator
                })
        {
            Vec::new()
        } else {
            let mut boundaries: Vec<_> = elaboration
                .module
                .access
                .access_view_plans
                .iter()
                .flat_map(|plan| {
                    plan.fields.iter().flat_map(|field| {
                        field.operations.iter().map(|operation| operation.boundary)
                    })
                })
                .collect();
            if boundaries.len() > 1 {
                if !boundaries.is_sorted() {
                    boundaries.sort_unstable();
                }
                boundaries.dedup();
            }
            boundaries
        };
    let mut boundary_declarations =
        Vec::with_capacity(elaboration.module.interfaces.boundary_machines.len());
    let mut boundary_headers =
        Vec::with_capacity(elaboration.module.interfaces.boundary_machines.len());
    for boundary in &elaboration.module.interfaces.boundary_machines {
        let foreign = |reason| identity(context, reason);
        let declaration = match &boundary.declaration {
            Some(declaration) => ProofScopeDeclaration::Callable(declaration.source.clone()),
            None if boundary.kind == semantic_vocabulary::BoundaryRequirementKind::Operator => {
                let symbol = elaboration.boundaries.get(boundary.id).ok_or_else(|| {
                    foreign("proof operator requirement lost its exact source owner")
                })?;
                let overload = elaboration
                    .module
                    .identities
                    .text(boundary.identity)
                    .filter(|identity| !identity.is_empty())
                    .ok_or_else(|| foreign("proof operator requirement lost its exact overload"))?;
                ProofScopeDeclaration::Operator(
                    terminal_psi::BoundaryOperatorRequirement::new(
                        boundary.owner.clone(),
                        overload.to_owned(),
                        typed.symbols.symbol_package_identity(*symbol),
                    )
                    .map_err(foreign)?,
                )
            }
            None if access_view_boundaries.binary_search(&boundary.id).is_ok() => {
                ProofScopeDeclaration::Nominal(boundary.identity)
            }
            None => {
                return Err(foreign(
                    "proof boundary requirement has no exact checked declaration",
                ));
            }
        };
        let id = u32::try_from(scope.declarations.len())
            .ok()
            .and_then(|position| position.checked_add(1))
            .map(ProofDeclarationId)
            .ok_or_else(|| foreign("proof declaration coordinate overflow"))?;
        scope.declarations.insert(declaration);
        scope.callables.insert(ProofCallableAssociation::Callable {
            declaration: id,
            callable: TargetMachineCallable::Boundary(boundary.id),
        });
        // A boundary supplies only a declaration, not a body or entry point.
        // Call edges below activate only the implementation chosen for it.
        let executable = if let Some(callable) = &boundary.declaration {
            let symbol = *elaboration
                .boundaries
                .get(boundary.id)
                .ok_or_else(|| foreign("proof boundary lost its exact source association"))?;
            let header =
                boundary_header(typed, &elaboration.module, id, boundary, callable, symbol)
                    .map_err(foreign)?;
            let executable = header.compiler_evaluation.as_ref().is_ok_and(|facts| {
                facts.invocation_refusal.is_none()
                    || (callable.execution == terminal_psi::CheckedBoundaryExecution::Provider
                        && candidate_boundaries.binary_search(&boundary.id).is_ok())
            });
            boundary_headers.push(header);
            executable
        } else {
            let package = if boundary.kind == semantic_vocabulary::BoundaryRequirementKind::Operator
            {
                let symbol = elaboration.boundaries.get(boundary.id).ok_or_else(|| {
                    foreign("proof operator requirement lost its exact source owner")
                })?;
                typed.symbols.symbol_package_identity(*symbol)
            } else {
                None
            };
            boundary_headers.push(ProofCallableHeader {
                declaration: id,
                callable: Ok(boundary.identity),
                package,
                ..ProofCallableHeader::default()
            });
            false
        };
        boundary_declarations.push((boundary.id, (id, executable)));
    }
    if boundary_declarations.len() > 1
        && !boundary_declarations.is_sorted_by_key(|(boundary, _)| *boundary)
    {
        boundary_declarations.sort_unstable_by_key(|(boundary, _)| *boundary);
    }
    let declaration_for = |machine: MachineId| -> Result<ProofDeclarationId, String> {
        let probe = (machine.get() as usize).saturating_sub(1);
        if let Some(&(candidate, id)) = declarations.get(probe)
            && candidate == machine
        {
            return Ok(id);
        }
        let position = declarations
            .binary_search_by_key(&machine, |(machine, _)| *machine)
            .map_err(|_| "proof call has no exact emitted declaration")?;
        Ok(declarations[position].1)
    };
    let boundary_declaration_for =
        |boundary: semantic_vocabulary::BoundaryMachineId| -> Result<(ProofDeclarationId, bool), &'static str> {
            let probe = (boundary.get() as usize).saturating_sub(1);
            if let Some(&(candidate, pair)) = boundary_declarations.get(probe)
                && candidate == boundary
            {
                return Ok(pair);
            }
            let position = boundary_declarations
                .binary_search_by_key(&boundary, |(boundary, _)| *boundary)
                .map_err(|_| "proof call has no exact emitted boundary declaration")?;
            Ok(boundary_declarations[position].1)
        };
    for (boundary, candidate) in candidate_associations {
        let requirement = boundary_declaration_for(boundary);
        let realization = declaration_for(candidate);
        let (Ok((requirement, _)), Ok(realization)) = (requirement, realization) else {
            return Err(identity(
                candidate,
                "provider candidate without its proof declarations",
            ));
        };
        if !matches!(
            scope.declaration(realization),
            Some(ProofScopeDeclaration::Callable(_))
        ) {
            return Err(identity(
                candidate,
                "provider candidate has no executable proof declaration",
            ));
        }
        scope
            .plan
            .provider_candidates
            .insert((requirement, realization));
    }
    for machine in &elaboration.module.machines {
        let id = declaration_for(machine.id)
            .map_err(|_| identity(machine.id, "proof machine lost its declaration"))?;
        if matches!(
            scope.declaration(id),
            Some(ProofScopeDeclaration::Unavailable(_))
        ) {
            continue;
        }
        let symbol = *terminal_check_tables::row(
            &elaboration.machines,
            machine.id,
            machine.id,
            Construct::Machine,
        )?;
        let source = typed
            .machine_by_symbol(symbol)
            .ok_or_else(|| identity(machine.id, "proof machine lost its exact typed owner"))?;
        let saved = machine
            .declaration
            .as_ref()
            .expect("declarations were checked above");
        let mut calls = Vec::new();
        // Append boundary calls after direct calls so each direct call keeps its
        // original index in the machine summary.
        let mut boundary_calls = Vec::new();
        let mut cleanup = Vec::new();
        let mut unavailable = None;
        let mut invocation_refusal = None;
        for block in &machine.blocks {
            for operation in &block.operations {
                if let Some(callee) = operation.kind.direct_callee() {
                    match declaration_for(callee) {
                        Ok(callee) => {
                            if let Some(ProofScopeDeclaration::Unavailable(reason)) =
                                scope.declaration(callee)
                            {
                                unavailable = Some(reason.clone());
                            }
                            calls.push(ProofApplicationCall {
                                callee,
                                ..ProofApplicationCall::default()
                            });
                        }
                        Err(reason) => unavailable = Some(reason),
                    }
                }
                if let OperationKind::BoundaryCall { boundary, .. } = &operation.kind {
                    let (callee, executable) =
                        boundary_declaration_for(*boundary).map_err(|reason| {
                            identity_at(machine.id, Construct::Operation(operation.id), reason)
                        })?;
                    boundary_calls.push(ProofApplicationCall {
                        callee,
                        ..ProofApplicationCall::default()
                    });
                    // Keep the call edge for ownership tracking even when this
                    // declaration is a built-in compiler observation.
                    if !executable {
                        invocation_refusal.get_or_insert_with(|| {
                            "compiler evaluation needs admitted boundary execution".into()
                        });
                    }
                }
            }
            match &block.terminator {
                Terminator::InvokeNoNormal { callee, .. } => match declaration_for(*callee) {
                    Ok(callee) => {
                        if let Some(ProofScopeDeclaration::Unavailable(reason)) =
                            scope.declaration(callee)
                        {
                            unavailable = Some(reason.clone());
                        }
                        calls.push(ProofApplicationCall {
                            callee,
                            ..ProofApplicationCall::default()
                        });
                    }
                    Err(reason) => unavailable = Some(reason),
                },
                Terminator::ExternalCompletion { boundary, .. } => {
                    let (callee, _) = boundary_declaration_for(*boundary).map_err(|reason| {
                        identity_at(machine.id, Construct::Block(block.id), reason)
                    })?;
                    boundary_calls.push(ProofApplicationCall {
                        callee,
                        ..ProofApplicationCall::default()
                    });
                    invocation_refusal.get_or_insert_with(|| {
                        "compiler evaluation needs admitted external completion".into()
                    });
                }
                _ => {}
            }
            for (_, actions) in block.terminator.cleanup_rosters() {
                for action in actions {
                    if let TerminalAffineCleanupAction::InvokeOwned(action) = action {
                        match declaration_for(action.cleanup_machine) {
                            Ok(target) => {
                                if let Some(ProofScopeDeclaration::Unavailable(reason)) =
                                    scope.declaration(target)
                                {
                                    unavailable = Some(reason.clone());
                                }
                                cleanup.push(target);
                            }
                            Err(reason) => unavailable = Some(reason),
                        }
                    }
                }
            }
        }
        calls.extend(boundary_calls);
        let package = typed.symbols.symbol_package_identity(symbol);
        let custody = crate::publication::selection_questions::declaration_custody(typed, symbol)
            .map_err(|reason| terminal_check_tables::Refusal {
            source_span: None,
            reason: terminal_check_tables::RefusalReason::Unsupported,
            site: terminal_check_tables::RefusalSite::Machine(machine.id, Construct::Machine),
            detail: reason.to_string(),
            obligation: None,
        })?;
        let evaluation = (|| {
            if let Some(reason) = unavailable {
                return Err(reason);
            }
            if machine
                .declared_service_reach
                .as_ref()
                .is_some_and(|reach| !reach.is_empty())
                || !machine.published_service_ceiling.is_empty()
                || machine
                    .closed_reach_application
                    .as_ref()
                    .is_some_and(|application| {
                        !application.suspension_dependency.parameters.is_empty()
                            || !application.blocking_dependency.parameters.is_empty()
                            // Closed direct callbacks already record their reach
                            // and callee above. Schema dispatch still needs its
                            // proof mapping.
                            || application.parameters().any(|parameter| {
                                matches!(parameter, terminal_psi::ClosedReachParameter::Machine(binding)
                                    if binding.callee.is_none() || binding.schema.is_some())
                            })
                    })
            {
                invocation_refusal.get_or_insert_with(|| {
                    "proof scope needs the complete service reach correspondence".into()
                });
            }
            let local_terminates =
                terminal_semantics::control_graph::control_cycle_members(machine)
                    .map_err(|reason| {
                        format!("proof scope has an invalid control graph: {reason:?}")
                    })?
                    .is_empty();
            let mut linear_carrier = None;
            for identity in machine
                .structural_parameters
                .iter()
                .map(|parameter| parameter.structural_type)
                .chain(
                    machine
                        .structural_places
                        .iter()
                        .filter_map(|place| place.kind.produced_structural_type()),
                )
                .chain(
                    machine
                        .result
                        .structural()
                        .map(|result| result.structural_type),
                )
            {
                let position = usize::try_from(identity.get() - 1)
                    .map_err(|_| "proof storage type coordinate is out of range")?;
                let row = elaboration
                    .module
                    .types
                    .structural_types
                    .get(position)
                    .filter(|row| row.id == identity)
                    .ok_or("proof storage has no exact structural type declaration")?;
                if !row.no_code_affine_cleanup || !row.descriptor_cleanup || row.owns_linear_claim {
                    linear_carrier.get_or_insert_with(|| {
                        "compiler evaluation retains a runtime carrier or cleanup duty".to_owned()
                    });
                }
            }
            let name = elaboration
                .module
                .identities
                .text(saved.callable)
                .filter(|identity| !identity.is_empty())
                .ok_or("proof machine has no exact callable identity")?
                .to_owned();
            Ok(CompilerEvaluationDeclaration {
                name,
                custody,
                effects: CompilerEvaluationEffects {
                    services: published_services(
                        &elaboration.module,
                        &machine.published_service_ceiling,
                    )?,
                    may_suspend: saved.published_may_suspend,
                    may_block: saved.published_may_block,
                },
                local_terminates,
                entry_requires: !machine.contract.requires.is_empty()
                    || !machine.contract.source_checked_requires.is_empty(),
                linear_carrier,
                invocation_refusal,
                selections: selection_requests
                    .get(machine.id)
                    .ok_or("proof selection requests lost their emitted caller")?
                    .clone(),
            })
        })();
        scope.callable_headers.insert(ProofCallableHeader {
            declaration: id,
            callable: Ok(saved.callable),
            package,
            product_eligible: true,
            // Mark the body unchecked here; the checker sets this only
            // after verifying the body.
            supplies_checked_body: false,
            type_parameter_count: typed.machine_type_parameters(source).len(),
            compiler_evaluation: evaluation,
            // No `invokes` clause means an empty list. An explicit clause names
            // requirements this header cannot resolve yet, so leave it unavailable.
            synchronous_invocations: if source.invokes.is_empty() {
                Ok(Vec::new())
            } else {
                Err("proof scope needs complete synchronous invocation declarations".into())
            },
        });
        scope.callables.insert(ProofCallableAssociation::Callable {
            declaration: id,
            callable: TargetMachineCallable::Machine(machine.id),
        });
        scope.plan.machines.insert(ProofApplicationMachine {
            machine: id,
            product_selected: true,
            ..ProofApplicationMachine::default()
        });
        let calls = scope.calls.calls.insert_many(calls);
        let cleanup = scope.calls.cleanup.insert_many(cleanup);
        scope.calls.insert_machine(ProofCallMachine {
            machine: id,
            calls,
            cleanup,
        });
    }
    for header in boundary_headers {
        scope.callable_headers.insert(header);
    }
    scope.calls.index_machines();
    scope.plan.declarations = scope.plan.symbols.insert_many(
        declarations
            .iter()
            .map(|(_, declaration)| *declaration)
            .chain(
                boundary_declarations
                    .iter()
                    .map(|(_, (declaration, _))| *declaration),
            ),
    );
    scope.plan.obligation_owners = scope
        .plan
        .symbols
        .insert_many(declarations.iter().filter_map(|(machine, declaration)| {
            elaboration
                .tables
                .machines
                .get(*machine)
                .filter(|table| !table.obligations.is_empty())
                .map(|_| *declaration)
        }));
    scope.plan.has_obligations = !scope.plan.obligation_owners.is_empty();
    if elaboration.module.scalars.scalar_applications.proof_scope
        != ProofApplicationScope::default()
    {
        let machine = elaboration
            .module
            .machines
            .first()
            .map(|machine| machine.id)
            .unwrap_or_else(|| MachineId::new(1).expect("1 is nonzero"));
        return Err(identity(machine, "competing proof-scope publication"));
    }
    for request in &mut elaboration.module.interfaces.calling_policy_requests {
        if let Ok(instances) = &mut request.instances {
            for instance in instances {
                let declaration = instance
                    .policy
                    .as_ref()
                    .map_err(Clone::clone)
                    .and_then(|policy| {
                        scope.callable_declaration(*policy).ok_or_else(|| {
                            "calling policy lost its checked proof declaration".into()
                        })
                    })
                    .map_err(|reason| identity(MachineId::new(1).expect("1 is nonzero"), reason))?;
                instance.policy_declaration = Ok(declaration);
            }
        }
    }
    elaboration.module.scalars.scalar_applications.proof_scope = scope;
    Ok(())
}

// Keep a checked requirement's ownership alongside the caller's,
// and leave execution to the installed provider.
fn boundary_header(
    typed: &TypedTrees,
    module: &terminal_psi::TerminalModule,
    declaration: ProofDeclarationId,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
    callable: &terminal_psi::CheckedBoundaryCallable,
    symbol: symbols::SymbolHandle,
) -> Result<ProofCallableHeader, &'static str> {
    let type_parameter_count = typed
        .trait_machine_signature(symbol)
        .map(|(_, signature)| signature.type_parameters.len())
        .or_else(|| {
            typed
                .machine_by_symbol(symbol)
                .map(|machine| typed.machine_type_parameters(machine).len())
        })
        .or_else(|| {
            typed
                .operator_definition_by_symbol(symbol)
                .filter(|operator| operator.is_boundary && operator.symbol == symbol)
                .map(|operator| typed.operator_type_parameters(operator).len())
        })
        .ok_or("proof boundary has no exact source parameter roster")?;
    let evaluation = (|| {
        Ok(CompilerEvaluationDeclaration {
            name: typed.symbols.name(symbol).to_owned(),
            custody: typed.symbols.declaration_custody(symbol),
            effects: CompilerEvaluationEffects {
                services: published_services(module, &boundary.published_service_ceiling)?,
                may_suspend: callable.source.published_may_suspend,
                may_block: callable.source.published_may_block,
            },
            local_terminates: boundary.unconditional_termination,
            entry_requires: !boundary.requires.is_empty()
                || !boundary.scalar_requires.is_empty()
                || !boundary.scalar_domain_requirements.is_empty(),
            linear_carrier: None,
            invocation_refusal: if callable.execution
                == terminal_psi::CheckedBoundaryExecution::LayoutTargetFacts
            {
                terminal_semantics::calls::layout_target::snapshot_fields(module, boundary)?;
                None
            } else {
                Some("a checked boundary declaration has no body to evaluate".into())
            },
            selections: Ok(Vec::new()),
        })
    })();
    Ok(ProofCallableHeader {
        declaration,
        callable: Ok(callable.source.callable),
        package: typed.symbols.symbol_package_identity(symbol),
        type_parameter_count,
        compiler_evaluation: evaluation,
        ..ProofCallableHeader::default()
    })
}

fn published_services(
    module: &terminal_psi::TerminalModule,
    reach: &[semantic_vocabulary::ServiceId],
) -> Result<Vec<String>, String> {
    reach
        .iter()
        .map(|service| {
            module
                .interfaces
                .services
                .binary_search_by_key(service, |row| row.id)
                .ok()
                .and_then(|position| {
                    module
                        .identities
                        .text(module.interfaces.services[position].identity)
                })
                .filter(|identity| !identity.is_empty())
                .map(str::to_owned)
                .ok_or_else(|| "proof scope lost an exact published service".into())
        })
        .collect()
}

fn selection_requests(
    typed: &TypedTrees,
    elaboration: &Elaboration,
    calls: &[crate::compilation::SelectedSourceCall<'_>],
) -> Checked<
    arena::IdTable<
        MachineId,
        Result<Vec<semantic_vocabulary::compiler_evaluation::DeclarationAuthorityRequest>, String>,
    >,
> {
    use semantic_vocabulary::compiler_evaluation::DeclarationAuthorityRequest;
    let mut requests = arena::IdTable::default();
    for _ in &elaboration.module.machines {
        requests.push(Ok(Vec::<DeclarationAuthorityRequest>::new()));
    }
    for selected in calls {
        let result = (|| {
            let (member, required, body) = selected.key;
            let owner = *elaboration
                .machines
                .get(member)
                .ok_or("selected proof call lost its source member")?;
            let header = elaboration
                .module
                .invocation_machine_contract(body, Some(required))
                .ok_or("selected proof call lost its exact public contract and implementation")?;
            if header.selected_application.is_none() {
                return Err("selected proof call has no complete closed application".to_owned());
            }
            let (operand, supplier) = typed.source_call_selected_operand(owner, selected.call)?;
            let conformance = typed
                .conformance_by_symbol(operand.symbol)
                .ok_or("selected proof call lost its implementation declaration")?;
            let mut references = SelectionReferences::new(typed, supplier);
            // The caller supplied this operand, while the implementation chose its
            // trait and trait arguments. Keep the caller's package edge separate.
            crate::source_state::references::visit_static_argument(
                typed,
                &mut references,
                &operand,
            );
            references.finish()?;
            let implementation = *elaboration
                .machines
                .get(body)
                .ok_or("selected call lost its source implementation declaration")?;
            let mut declared = SelectionReferences::new(typed, conformance.symbol);
            declared.extend([conformance.trait_symbol, implementation]);
            for argument in typed
                .type_reference_table
                .type_reference_handles(conformance.arguments)
            {
                crate::source_state::references::visit_type_reference(
                    typed,
                    &mut declared,
                    *argument,
                );
            }
            let mut method = SelectionReferences::new(typed, {
                let actual = selected.call.lexical_owner(typed);
                if actual.is_valid() { actual } else { owner }
            });
            for argument in selected.call.arguments(typed) {
                crate::source_state::references::visit_static_argument(
                    typed,
                    &mut method,
                    argument,
                );
            }
            let mut all = references.requests;
            declared.finish()?;
            method.finish()?;
            all.extend(declared.requests);
            all.extend(method.requests);
            Ok(all)
        })();
        let target = requests.get_mut(selected.emitted_caller).ok_or_else(|| {
            identity(
                selected.emitted_caller,
                "selected call has no emitted proof-scope caller",
            )
        })?;
        match (target, result) {
            (Ok(known), Ok(incoming)) => known.extend(incoming),
            (target @ Ok(_), Err(reason)) => *target = Err(reason),
            (Err(_), _) => {}
        }
    }
    for machine in &elaboration.module.machines {
        let result = requests.get_mut(machine.id).ok_or_else(|| {
            identity(
                machine.id,
                "proof selection requests lost their emitted caller",
            )
        })?;
        if let Ok(requests) = result
            && requests.len() > 1
        {
            if !requests.is_sorted_by_key(|request| (request.requester, request.owner)) {
                requests.sort_unstable_by_key(|request| (request.requester, request.owner));
            }
            requests.dedup();
        }
    }
    Ok(requests)
}

#[derive(Default)]
struct VisitedTypeReferences {
    entries: Vec<(u32, u32)>,
    slots: Vec<Option<usize>>,
}

impl VisitedTypeReferences {
    const INLINE_LIMIT: usize = 16;

    fn key_hash(key: (u32, u32)) -> usize {
        let arena_bits = u64::from(key.0);
        let generation_bits = u64::from(key.1);
        let mut mixed = arena_bits ^ (generation_bits << 17) ^ (generation_bits >> 11);
        mixed ^= mixed >> 30;
        mixed ^= (mixed & 0xFFFF_FFFF) << 27;
        mixed ^= mixed >> 31;
        mixed as usize
    }

    fn rebuild_slots(&mut self, slot_capacity: usize) {
        let mut next_slots = vec![None; slot_capacity];
        let slot_mask = slot_capacity - 1;
        for (entry_index, &entry_key) in self.entries.iter().enumerate() {
            let mut slot_index = Self::key_hash(entry_key) & slot_mask;
            while next_slots[slot_index].is_some() {
                slot_index = (slot_index + 1) & slot_mask;
            }
            next_slots[slot_index] = Some(entry_index);
        }
        self.slots = next_slots;
    }

    fn insert(&mut self, key: (u32, u32)) -> bool {
        if self.slots.is_empty() {
            if self.entries.contains(&key) {
                return false;
            }
            self.entries.push(key);
            if self.entries.len() > Self::INLINE_LIMIT {
                self.rebuild_slots(64);
            }
            return true;
        }
        if (self.entries.len() + 1) * 10 >= self.slots.len() * 7 {
            self.rebuild_slots(self.slots.len() * 2);
        }
        let slot_mask = self.slots.len() - 1;
        let mut slot_index = Self::key_hash(key) & slot_mask;
        loop {
            match self.slots[slot_index] {
                Some(entry_index) => {
                    if self.entries[entry_index] == key {
                        return false;
                    }
                    slot_index = (slot_index + 1) & slot_mask;
                }
                None => {
                    let entry_index = self.entries.len();
                    self.entries.push(key);
                    self.slots[slot_index] = Some(entry_index);
                    return true;
                }
            }
        }
    }
}

/// Walks source references for an operand's chosen declarations.
/// Aliases keep their written name and arguments; their expanded type
/// is a semantic dependency, not a new caller choice.
struct SelectionReferences<'source> {
    typed: &'source TypedTrees,
    supplier_custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody,
    requests: Vec<semantic_vocabulary::compiler_evaluation::DeclarationAuthorityRequest>,
    visited: VisitedTypeReferences,
    failed: Option<String>,
}

impl<'source> SelectionReferences<'source> {
    fn new(typed: &'source TypedTrees, supplier: symbols::SymbolHandle) -> Self {
        let supplier_custody = typed.symbols.declaration_custody(supplier);
        Self {
            typed,
            supplier_custody,
            requests: Vec::new(),
            visited: VisitedTypeReferences::default(),
            failed: None,
        }
    }
    fn finish(&self) -> Result<(), String> {
        self.failed
            .as_ref()
            .map_or(Ok(()), |reason| Err(reason.clone()))
    }
}

impl Extend<symbols::SymbolHandle> for SelectionReferences<'_> {
    fn extend<T: IntoIterator<Item = symbols::SymbolHandle>>(&mut self, symbols: T) {
        use semantic_vocabulary::compiler_evaluation::declaration_authority_request;
        for symbol in symbols {
            if self.failed.is_some() {
                return;
            }
            match declaration_authority_request(
                self.supplier_custody,
                self.typed.symbols.declaration_custody(symbol),
            ) {
                Ok(Some(request)) => self.requests.push(request),
                Ok(None) => {}
                Err(reason) => self.failed = Some(reason.to_owned()),
            }
        }
    }
}

impl crate::source_state::references::TypedReferences for SelectionReferences<'_> {
    fn type_reference(
        &mut self,
        reference: crate::source_state::types::TypeReferenceHandle,
    ) -> bool {
        if self.failed.is_some() {
            return false;
        }
        if !self
            .typed
            .type_reference_table
            .contains_type_reference(reference)
        {
            self.failed = Some("selected application has a stale argument type".to_owned());
            return false;
        }
        let key = (reference.arena_index(), reference.generation());
        if !self.visited.insert(key) {
            return false;
        }
        if self
            .typed
            .static_const_literal_from_type_reference(reference)
            .is_some()
        {
            return false;
        }
        let mut aliases = self
            .typed
            .type_reference_table
            .type_alias_applications(reference)
            .peekable();
        if aliases.peek().is_some() {
            let aliases = aliases.cloned().collect::<Vec<_>>();
            for alias in aliases {
                self.extend([alias.declaration]);
                for argument in self
                    .typed
                    .type_reference_table
                    .type_reference_handles(alias.arguments)
                {
                    crate::source_state::references::visit_type_reference(
                        self.typed, self, *argument,
                    );
                }
            }
            return false;
        }
        true
    }
    fn expression(
        &mut self,
        expression: crate::source_state::expression::ExpressionHandle,
    ) -> bool {
        if self.typed.expression_table.expression_is_valid(expression) {
            return self.failed.is_none();
        }
        self.failed = Some("selected application has a stale argument expression".to_owned());
        false
    }
    fn declaration_description_dependency(&mut self, symbol: symbols::SymbolHandle) {
        self.extend([symbol]);
    }
}

#[cfg(test)]
mod tests {
    use super::VisitedTypeReferences;

    #[test]
    fn visited_type_references_handles_inline_and_open_table_spill() {
        let mut visited = VisitedTypeReferences::default();
        assert!(visited.insert((10, 1)));
        assert!(visited.insert((30, 1)));
        assert!(!visited.insert((30, 1)));
        assert!(visited.insert((20, 1)));
        assert!(!visited.insert((20, 1)));
        assert!(visited.slots.is_empty());

        // Spill past 16 entries in descending order and trigger open-table growth.
        for arena_index in (100u32..=180u32).rev() {
            assert!(visited.insert((arena_index, 1)));
        }
        assert!(!visited.slots.is_empty());
        assert_eq!(visited.entries.len(), 84);

        // Re-inserting inline and spilled keys returns false; distinct generation returns true.
        assert!(!visited.insert((10, 1)));
        assert!(!visited.insert((142, 1)));
        assert!(visited.insert((142, 2)));
        assert!(!visited.insert((142, 2)));
        assert_eq!(visited.entries.len(), 85);
    }
}
