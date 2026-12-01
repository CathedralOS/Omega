// Calling admission must follow the code and declarations in the shared
// module after source is released. Retain that correspondence here, before
// judgment; publishing it does not establish an input premise or a provider.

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
    let unavailable = |reason| {
        refuse(
            machine.id,
            Construct::Machine,
            Unserved::Declaration(reason),
        )
    };
    let symbol = *terminal_check_tables::row(
        &elaboration.machines,
        machine.id,
        machine.id,
        Construct::Machine,
    )?;
    if !typed.symbols.symbols().nodes().is_valid(symbol) {
        return Err(unavailable(
            "proof source frame has a stale declaration owner",
        ));
    }
    if logical_requirements.binary_search(&machine.id).is_ok() {
        if !machine.blocks.is_empty() || machine.declaration.is_some() {
            return Err(unavailable(
                "logical proof requirement supplies an executable declaration or body",
            ));
        }
        return Ok(Some("a logical requirement has no executable source body"));
    }
    // An open template has a checking contract, while compiler evaluation
    // requires an executable source declaration with a closed call graph.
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
    let mut logical_requirements = elaboration.requirements.clone();
    logical_requirements.sort_unstable();
    let mut scope = ProofApplicationScope::default();
    let mut declarations = Vec::with_capacity(elaboration.module.machines.len());
    for machine in &elaboration.module.machines {
        let id = u32::try_from(declarations.len())
            .ok()
            .and_then(|position| position.checked_add(1))
            .map(ProofDeclarationId)
            .ok_or_else(|| {
                refuse(
                    machine.id,
                    Construct::Machine,
                    Unserved::Declaration("proof declaration coordinate overflow"),
                )
            })?;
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
    declarations.sort_unstable_by_key(|(machine, _)| *machine);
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
                        | terminal_check_tables::contracts::StaticImplementation::Native {
                            ..
                        } => None,
                    }
                }),
        )
        .collect::<Vec<_>>();
    let candidate_boundaries: std::collections::BTreeSet<_> = candidate_associations
        .iter()
        .map(|(boundary, _)| *boundary)
        .collect();
    let mut boundary_declarations =
        Vec::with_capacity(elaboration.module.interfaces.boundary_machines.len());
    let mut boundary_headers =
        Vec::with_capacity(elaboration.module.interfaces.boundary_machines.len());
    for boundary in &elaboration.module.interfaces.boundary_machines {
        let unavailable =
            |reason| refuse(context, Construct::Machine, Unserved::Declaration(reason));
        let declaration = match &boundary.declaration {
            Some(declaration) => ProofScopeDeclaration::Callable(declaration.source.clone()),
            None if boundary.kind == semantic_vocabulary::BoundaryRequirementKind::Operator => {
                let symbol = elaboration.boundaries.get(boundary.id).ok_or_else(|| {
                    unavailable("proof operator requirement lost its exact source owner")
                })?;
                let overload = elaboration
                    .module
                    .identities
                    .text(boundary.identity)
                    .filter(|identity| !identity.is_empty())
                    .ok_or_else(|| {
                        unavailable("proof operator requirement lost its exact overload")
                    })?;
                ProofScopeDeclaration::Operator(
                    terminal_psi::BoundaryOperatorRequirement::new(
                        boundary.owner.clone(),
                        overload.to_owned(),
                        typed.symbols.symbol_package_identity(*symbol),
                    )
                    .map_err(unavailable)?,
                )
            }
            None if elaboration
                .module
                .access
                .access_view_plans
                .iter()
                .any(|plan| {
                    plan.fields.iter().any(|field| {
                        field
                            .operations
                            .iter()
                            .any(|operation| operation.boundary == boundary.id)
                    })
                }) =>
            {
                ProofScopeDeclaration::Nominal(boundary.identity)
            }
            None => {
                return Err(unavailable(
                    "proof boundary requirement has no exact checked declaration",
                ));
            }
        };
        let id = u32::try_from(scope.declarations.len())
            .ok()
            .and_then(|position| position.checked_add(1))
            .map(ProofDeclarationId)
            .ok_or_else(|| unavailable("proof declaration coordinate overflow"))?;
        scope.declarations.insert(declaration);
        scope.callables.insert(ProofCallableAssociation::Callable {
            declaration: id,
            callable: TargetMachineCallable::Boundary(boundary.id),
        });
        // A boundary contributes its declaration, never an executable body
        // or an invocation root. Actual call edges below activate only the
        // realization selected for this exact requirement.
        let executable = if let Some(callable) = &boundary.declaration {
            let symbol = *elaboration
                .boundaries
                .get(boundary.id)
                .ok_or_else(|| unavailable("proof boundary lost its exact source association"))?;
            let header =
                boundary_header(typed, &elaboration.module, id, boundary, callable, symbol)
                    .map_err(unavailable)?;
            let executable = header.compiler_evaluation.as_ref().is_ok_and(|facts| {
                facts.invocation_refusal.is_none()
                    || (callable.execution == terminal_psi::CheckedBoundaryExecution::Provider
                        && candidate_boundaries.contains(&boundary.id))
            });
            boundary_headers.push(header);
            executable
        } else {
            let package = if boundary.kind == semantic_vocabulary::BoundaryRequirementKind::Operator
            {
                let symbol = elaboration.boundaries.get(boundary.id).ok_or_else(|| {
                    unavailable("proof operator requirement lost its exact source owner")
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
    boundary_declarations.sort_unstable_by_key(|(boundary, _)| *boundary);
    let declaration_for = |machine: MachineId| -> Result<ProofDeclarationId, String> {
        let position = declarations
            .binary_search_by_key(&machine, |(machine, _)| *machine)
            .map_err(|_| "proof call has no exact emitted declaration")?;
        Ok(declarations[position].1)
    };
    let boundary_declaration_for = |boundary| -> Result<(ProofDeclarationId, bool), &'static str> {
        let position = boundary_declarations
            .binary_search_by_key(&boundary, |(boundary, _)| *boundary)
            .map_err(|_| "proof call has no exact emitted boundary declaration")?;
        Ok(boundary_declarations[position].1)
    };
    for (boundary, candidate) in candidate_associations {
        let requirement = boundary_declaration_for(boundary);
        let realization = declaration_for(candidate);
        let (Ok((requirement, _)), Ok(realization)) = (requirement, realization) else {
            return Err(refuse(
                candidate,
                Construct::Machine,
                Unserved::Declaration("provider candidate without its proof declarations"),
            ));
        };
        if !matches!(
            scope.declaration(realization),
            Some(ProofScopeDeclaration::Callable(_))
        ) {
            return Err(refuse(
                candidate,
                Construct::Machine,
                Unserved::Declaration("provider candidate has no executable proof declaration"),
            ));
        }
        scope
            .plan
            .provider_candidates
            .insert((requirement, realization));
    }
    for machine in &elaboration.module.machines {
        let id = declaration_for(machine.id).map_err(|_| {
            refuse(
                machine.id,
                Construct::Machine,
                Unserved::Declaration("proof machine lost its declaration"),
            )
        })?;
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
        let source = typed.machine_by_symbol(symbol).ok_or_else(|| {
            refuse(
                machine.id,
                Construct::Machine,
                Unserved::Declaration("proof machine lost its exact typed owner"),
            )
        })?;
        let saved = machine
            .declaration
            .as_ref()
            .expect("declarations were checked above");
        let mut calls = Vec::new();
        // Boundary calls follow the direct calls, so the ordinal of a direct
        // call in the summary is its ordinal among the machine's direct calls.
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
                            refuse(
                                machine.id,
                                Construct::Operation(operation.id),
                                Unserved::Declaration(reason),
                            )
                        })?;
                    boundary_calls.push(ProofApplicationCall {
                        callee,
                        ..ProofApplicationCall::default()
                    });
                    // Keep the call edge for custody even when this exact
                    // declaration supplies an intrinsic compiler observation.
                    if !executable {
                        invocation_refusal.get_or_insert_with(|| {
                            "compiler evaluation needs admitted boundary execution".into()
                        });
                    }
                }
                if matches!(operation.kind, OperationKind::CallDynamic { .. }) {
                    unavailable = Some(
                        "proof scope needs the actual selected boundary correspondence".into(),
                    );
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
                        refuse(
                            machine.id,
                            Construct::Block(block.id),
                            Unserved::Declaration(reason),
                        )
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
                            // A closed direct callback already contributes its
                            // admitted reach and its callee above. Schema
                            // dispatch still needs its proof correspondence.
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
                    linear_carrier = Some(
                        "compiler evaluation retains a runtime carrier or cleanup duty".to_owned(),
                    );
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
            // The declaration has been read, not accepted yet. The accepted
            // closure marks only its exact discharged body as accepted.
            supplies_checked_body: false,
            type_parameter_count: typed.machine_type_parameters(source).len(),
            compiler_evaluation: evaluation,
            // A machine with no `invokes` clause declares the empty list. A
            // written clause names requirement identities, which this header
            // has no complete declaration for, so it is unavailable here.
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
        return Err(refuse(
            machine,
            Construct::Machine,
            Unserved::Declaration("competing proof-scope publication"),
        ));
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
                    .map_err(|reason| {
                        let mut refused = refuse(
                            MachineId::new(1).expect("1 is nonzero"),
                            Construct::Machine,
                            Unserved::Declaration(
                                "calling policy proof declaration is unavailable",
                            ),
                        );
                        refused.detail = reason;
                        refused
                    })?;
                instance.policy_declaration = Ok(declaration);
            }
        }
    }
    elaboration.module.scalars.scalar_applications.proof_scope = scope;
    Ok(())
}

// A checked requirement is itself a source selection. Retain its custody
// alongside the caller's, but leave execution to the installed provider.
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
            // The caller supplied this operand. The implementation declaration,
            // separately, selected its trait and that trait's explicit arguments.
            // Its source scope cannot replace the original caller's package edge.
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
            refuse(
                selected.emitted_caller,
                Construct::Machine,
                Unserved::Declaration("selected call has no emitted proof-scope caller"),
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
            refuse(
                machine.id,
                Construct::Machine,
                Unserved::Declaration("proof selection requests lost their emitted caller"),
            )
        })?;
        if let Ok(requests) = result {
            requests.sort_unstable_by_key(|request| (request.requester, request.owner));
            requests.dedup();
        }
    }
    Ok(requests)
}

/// Use the existing source-reference walker for the operand's declaration
/// choices. An alias retains its authored selection and arguments; its
/// expanded carrier is a semantic dependency, not a new caller selection.
struct SelectionReferences<'source> {
    typed: &'source TypedTrees,
    supplier: symbols::SymbolHandle,
    requests: Vec<semantic_vocabulary::compiler_evaluation::DeclarationAuthorityRequest>,
    visited: Vec<(u32, u32)>,
    failed: Option<String>,
}

impl<'source> SelectionReferences<'source> {
    fn new(typed: &'source TypedTrees, supplier: symbols::SymbolHandle) -> Self {
        Self {
            typed,
            supplier,
            requests: Vec::new(),
            visited: Vec::new(),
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
                self.typed.symbols.declaration_custody(self.supplier),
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
        match self.visited.binary_search(&key) {
            Ok(_) => return false,
            Err(position) => self.visited.insert(position, key),
        }
        if self
            .typed
            .static_const_literal_from_type_reference(reference)
            .is_some()
        {
            return false;
        }
        let aliases = self
            .typed
            .type_reference_table
            .type_alias_applications(reference)
            .cloned()
            .collect::<Vec<_>>();
        if !aliases.is_empty() {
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
