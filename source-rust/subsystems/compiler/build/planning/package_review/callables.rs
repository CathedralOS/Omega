// Joins reviewed callable source signatures to the checked effects, write frames, and crash routes of their Terminal Psi bodies.
use super::{declarations::unavailable, services::ReviewedService};
use diagnostics::Diagnostic;
use review_evidence::record::*;
use semantic_vocabulary::{MachineId, ServiceId, TargetMachineCallable};
use source_compiler::compile_product::PackageDeclarations;
use source_compiler::representations::source_inputs::SourceMap;
use terminal_psi::{CrashRouteGuard, MachineContract, TerminalModule};

fn reviewed_services(
    services: &[ReviewedService],
    ids: &[ServiceId],
) -> Result<Vec<PackageReviewServiceIdentity>, Vec<Diagnostic>> {
    let mut names = ids
        .iter()
        .map(|&id| {
            services
                .iter()
                .find(|service| service.id == id)
                .map(|service| service.identity.clone())
                .ok_or_else(|| unavailable("a checked service declaration"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    names.sort();
    names.dedup();
    Ok(names)
}

pub(super) struct Inventory<'a> {
    pub declarations: &'a PackageDeclarations,
    pub files: &'a SourceMap,
    pub module: &'a TerminalModule,
    pub services: &'a [ReviewedService], // Empty when reviewing a Build program's own machine.
}

impl Inventory<'_> {
    pub(super) fn callable(
        &self,
        machine: &syntax_trees::item::Machine,
        identity: PackageReviewNominalIdentity,
        role: PackagePolicyCallableRole,
        entry: MachineId,
    ) -> Result<PackagePolicyCallable, Vec<Diagnostic>> {
        let syntax = &self.declarations.syntax.ast;
        let module = self.module;
        let service_names = self.services;
        let body = module
            .machine(entry)
            .ok_or_else(|| unavailable("the checked callable body"))?;
        let header = &body.contract;
        let state = syntax
            .items
            .state_handles(machine.states)
            .first()
            .map(|&handle| syntax.items.state(handle))
            .ok_or_else(|| unavailable("the callable entry state"))?;
        let source_parameters = syntax.items.state_parameters(state.parameters);
        let incomplete = || unavailable(format!("the complete contract of {}", identity.path));
        if !machine.type_parameters.is_empty()
            || !machine.conformance_bounds.is_empty()
            || !header.outcome_specific_ensures.is_empty()
            || header.parameter_order.len() != source_parameters.len()
        {
            return Err(incomplete());
        }
        let authored = !machine.contracts.is_empty() || !state.contracts.is_empty();
        // Without an authored clause, every checked header proposition must
        // come from something else this record already retains.
        let mut derived_ensures = None;
        if role == PackagePolicyCallableRole::Build || !authored {
            let signature_requires = role != PackagePolicyCallableRole::Build
                && source_parameters.iter().any(|&handle| {
                    constrained(syntax, syntax.items.state_parameter(handle).type_reference)
                });
            if (!header.requires.is_empty() || !header.source_checked_requires.is_empty())
                && !signature_requires
            {
                return Err(incomplete());
            }
            if !header.ensures.is_empty() {
                let signature_ensures = role != PackagePolicyCallableRole::Build
                    && state.return_type.is_valid()
                    && constrained(syntax, state.return_type);
                if !signature_ensures {
                    derived_ensures = Some(
                        synthesized_private_result(
                            role,
                            self.declarations,
                            self.files,
                            module,
                            state,
                            header,
                        )
                        .ok_or_else(incomplete)?,
                    );
                }
            }
        }
        let mut lifetimes = SignatureRegions {
            names: &machine.lifetime_parameters,
            count: machine.lifetime_parameters.len(),
            public_owner: machine.is_public.then_some(identity.path.as_str()),
        };
        let mut contracts =
            super::contracts::clauses(self.declarations, self.files, machine, state, header)?;
        if let Some(expr) = derived_ensures {
            contracts.push(PackageReviewCallableContract {
                kind: PackageReviewContractKind::Ensures,
                result_case: None,
                binding: None,
                fact: PackageReviewContractFact::Expression(expr),
            });
            contracts.sort();
            contracts.dedup();
        }
        let parameters = source_parameters
            .iter()
            .map(|&handle| {
                let parameter = syntax.items.state_parameter(handle);
                let canonical =
                    self.signature_type(parameter.type_reference, &mut lifetimes, false, 0)?;
                Ok(PackageReviewSignatureParameter {
                    name: parameter.name.as_str(syntax).to_owned(),
                    type_identity: PackageReviewTypeIdentity { canonical },
                    is_const: parameter.is_const,
                    is_mutable: parameter.is_mutable,
                })
            })
            .collect::<Result<Vec<_>, Vec<Diagnostic>>>()?;
        let return_type = state
            .return_type
            .is_valid()
            .then(|| {
                let canonical = self.signature_type(state.return_type, &mut lifetimes, true, 0)?;
                Ok::<_, Vec<Diagnostic>>(PackageReviewTypeIdentity { canonical })
            })
            .transpose()?;
        let original = module
            .unoptimized_machine_behavior(body.id)
            .ok_or_else(|| unavailable("the original checked body"))?;
        let ([reach, entries], [checked_may_suspend, checked_may_block]) =
            body_effects(module, body, original)?;
        let realized_reach = reviewed_services(service_names, &reach)?;
        let realized_entries = reviewed_services(service_names, &entries)?
            .into_iter()
            .map(PackageReviewSynchronousInvocation::Service)
            .collect();
        let declared_service_reach = header
            .declared_service_reach
            .as_deref()
            .map(|row| reviewed_services(service_names, row))
            .transpose()?;
        let declared_synchronous_invocations = header
            .declared_synchronous_entries
            .as_deref()
            .map(|row| {
                reviewed_services(service_names, row).map(|row| {
                    row.into_iter()
                        .map(PackageReviewSynchronousInvocation::Service)
                        .collect()
                })
            })
            .transpose()?;
        let declared_termination =
            machine
                .terminates_guarantee
                .then(|| PackagePolicyTermination::Terminates {
                    premises: Vec::new(),
                });
        let mut requirement_realizations = Vec::new();
        for clause in syntax.items.satisfies_clauses(machine.satisfies) {
            if !clause.lifetime_arguments.is_empty()
                || !clause.arguments.is_empty()
                || clause.via.is_some()
                || clause.via_expression.is_valid()
            {
                return Err(incomplete());
            }
            let Some(req_ident) = clause.requirement.as_ref() else {
                return Err(incomplete());
            };
            let clause_span = clause.trait_name.source_span();
            let Some(trait_symbol) = self
                .declarations
                .syntax
                .resolved
                .satisfied_traits
                .iter()
                .find_map(|&(span, symbol)| (span == clause_span).then_some(symbol))
            else {
                return Err(incomplete());
            };
            let mut owners = syntax
                .root_item_handles()
                .iter()
                .copied()
                .filter(|&handle| {
                    self.declarations
                        .syntax
                        .resolved
                        .item_symbol(&self.declarations.syntax.dense_index, handle)
                        == Some(trait_symbol)
                });
            let (Some(handle), None) = (owners.next(), owners.next()) else {
                return Err(incomplete());
            };
            let syntax_trees::item::Item::Trait(trait_def) = syntax.root_item(handle) else {
                return Err(incomplete());
            };
            let req_name = req_ident.as_str(syntax);
            if !syntax
                .items
                .state_signatures(trait_def.machines)
                .iter()
                .any(|&sig| syntax.items.state_signature(sig).name.as_str(syntax) == req_name)
            {
                return Err(incomplete());
            }
            let trait_file = self
                .files
                .file_at(trait_def.name.source_span())
                .filter(|file| self.files.source_is_selected(file.source_id))
                .ok_or_else(incomplete)?;
            if machine.is_public && !trait_def.is_public && !trait_file.origin.is_toolchain() {
                return Err(unavailable(format!(
                    "private declaration `{}` in the public contract of `{}`",
                    trait_def.name.as_str(syntax),
                    identity.path
                )));
            }
            let req_path = format!(
                "{}::{}::{req_name}",
                trait_file.logical_filename().map_err(unavailable)?,
                trait_def.name.as_str(syntax)
            );
            let req_identity = super::declarations::nominal_identity_from_parts(
                trait_file,
                &req_path,
                self.files
                    .toolchain_source_identities()
                    .map_err(unavailable)?,
            )?;
            let alias = clause
                .alias
                .as_ref()
                .map(|ident| ident.as_str(syntax).to_owned());
            requirement_realizations.push(
                review_evidence::record::PackageReviewRequirementRealization::new(
                    req_identity,
                    alias,
                ),
            );
        }
        requirement_realizations.sort();
        requirement_realizations.dedup();
        let lifetime_parameter_count = lifetimes.count;
        Ok(PackagePolicyCallable {
            target_context: PackagePolicyTargetContext::TargetIndependent,
            role,
            identity,
            supply: PackageReviewCallableSupply::CheckedBody,
            spelling: machine.spelling,
            lifetime_parameter_count,
            type_parameters: Vec::new(),
            conformance_bounds: Vec::new(),
            parameters,
            native_callback_parameters: Vec::new(),
            return_type,
            conformances: Vec::new(),
            operator_realizations: Vec::new(),
            requirement_realizations,
            contracts,
            declared_service_reach,
            service_reach_dependency: PackagePolicyServiceReachDependency {
                concrete: realized_reach.clone(),
                parameters: Vec::new(),
                members: Vec::new(),
            },
            checked_service_reach: PackageReviewCheckedServiceReach::CheckedBody {
                realized: realized_reach.clone(),
                concrete: realized_reach,
            },
            unresolved_installation_reaches: Vec::new(),
            declared_synchronous_invocations: if role == PackagePolicyCallableRole::Build {
                declared_synchronous_invocations
            } else {
                Some(
                    reviewed_services(service_names, &header.published_synchronous_entries)?
                        .into_iter()
                        .map(PackageReviewSynchronousInvocation::Service)
                        .collect(),
                )
            },
            realized_synchronous_invocations: realized_entries,
            capability_flows: Vec::new(),
            reachable_capability_flows: Vec::new(),
            checked_may_suspend,
            checked_may_block,
            declared_may_suspend: if role == PackagePolicyCallableRole::Build {
                header.declared_suspension
            } else {
                Some(header.published_may_suspend)
            },
            declared_may_block: if role == PackagePolicyCallableRole::Build {
                header.declared_blocking
            } else {
                Some(header.published_may_block)
            },
            declared_termination,
            checked_termination: match header.termination {
                semantic_vocabulary::Termination::NoGuarantee => {
                    PackagePolicyTermination::NoGuarantee
                }
                semantic_vocabulary::Termination::Terminates => {
                    PackagePolicyTermination::Terminates {
                        premises: Vec::new(),
                    }
                }
            },
            checked_crash: crashes(header, || {
                super::contracts::crash_routes(self.declarations, self.files, machine, state)
            })?,
            mutation: mutation(module, header)?,
        })
    }

    pub(super) fn public_generic_callable(
        &self,
        machine: &syntax_trees::item::Machine,
        identity: PackageReviewNominalIdentity,
    ) -> Result<PackagePolicyCallable, Vec<Diagnostic>> {
        use syntax_trees::item::TypeParameterKind;
        let syntax = &self.declarations.syntax.ast;
        let state = syntax
            .items
            .state_handles(machine.states)
            .first()
            .map(|&handle| syntax.items.state(handle))
            .ok_or_else(|| unavailable("the callable entry state"))?;
        let incomplete = || unavailable(format!("the complete contract of {}", identity.path));
        if !machine.is_public
            || machine.type_parameters.is_empty()
            || !machine.conformance_bounds.is_empty()
            || !machine.satisfies.is_empty()
            || !machine.invokes.is_empty()
            || machine.admitted_same_stack_bytes != 0
            || machine.service_reach_is_installation_bound
            || (machine.suspends
                && machine.suspend_modality != language_core::OperationalModality::May)
            || (machine.blocks && machine.block_modality != language_core::OperationalModality::May)
        {
            return Err(incomplete());
        }
        let raw_type_parameters = syntax.items.type_parameters(machine.type_parameters);
        let mut type_parameters = Vec::with_capacity(raw_type_parameters.len());
        for parameter in raw_type_parameters {
            let kind = match parameter.kind {
                TypeParameterKind::Type => PackagePolicyTypeParameterKind::Type,
                TypeParameterKind::Const { type_reference } => {
                    let canonical = declared_type(
                        self.declarations,
                        self.files,
                        type_reference,
                        Some(&identity.path),
                    )?;
                    PackagePolicyTypeParameterKind::Const(PackageReviewTypeIdentity { canonical })
                }
                _ => return Err(incomplete()),
            };
            type_parameters.push(PackagePolicyTypeParameter {
                kind,
                bounds: PackageReviewDataProperties {
                    multiplicity: parameter.bounds.multiplicity,
                },
            });
        }
        let mut lifetimes = super::traits::TraitRegions {
            names: &machine.lifetime_parameters,
            count: machine.lifetime_parameters.len(),
        };
        let parameters = syntax
            .items
            .state_parameters(state.parameters)
            .iter()
            .map(|&handle| {
                let parameter = syntax.items.state_parameter(handle);
                let canonical = super::traits::trait_member_type(
                    self.declarations,
                    self.files,
                    &[],
                    raw_type_parameters,
                    parameter.type_reference,
                    &identity.path,
                    &mut lifetimes,
                    false,
                    0,
                )?;
                Ok(PackageReviewSignatureParameter {
                    name: parameter.name.as_str(syntax).to_owned(),
                    type_identity: PackageReviewTypeIdentity { canonical },
                    is_const: parameter.is_const,
                    is_mutable: parameter.is_mutable,
                })
            })
            .collect::<Result<Vec<_>, Vec<Diagnostic>>>()?;
        let return_type = state
            .return_type
            .is_valid()
            .then(|| {
                let canonical = super::traits::trait_member_type(
                    self.declarations,
                    self.files,
                    &[],
                    raw_type_parameters,
                    state.return_type,
                    &identity.path,
                    &mut lifetimes,
                    true,
                    0,
                )?;
                Ok::<_, Vec<Diagnostic>>(PackageReviewTypeIdentity { canonical })
            })
            .transpose()?;
        let contracts =
            super::contracts::generic_clauses(self.declarations, self.files, machine, state)?;
        let mut reaches = Vec::new();
        for &reach_ref in syntax
            .type_references
            .type_reference_handles(machine.service_reaches)
        {
            reaches.push(super::traits::resolved_public_service_reach(
                self.declarations,
                self.files,
                reach_ref,
                &identity.path,
            )?);
        }
        reaches.sort();
        reaches.dedup();
        let published_crash =
            super::contracts::crash_routes(self.declarations, self.files, machine, state)?;
        let termination = if machine.terminates_guarantee {
            PackagePolicyTermination::Terminates {
                premises: Vec::new(),
            }
        } else {
            PackagePolicyTermination::NoGuarantee
        };
        Ok(PackagePolicyCallable {
            target_context: PackagePolicyTargetContext::TargetIndependent,
            role: PackagePolicyCallableRole::Public,
            identity,
            supply: PackageReviewCallableSupply::CheckedBody,
            spelling: machine.spelling,
            lifetime_parameter_count: lifetimes.count,
            type_parameters,
            conformance_bounds: Vec::new(),
            parameters,
            native_callback_parameters: Vec::new(),
            return_type,
            conformances: Vec::new(),
            operator_realizations: Vec::new(),
            requirement_realizations: Vec::new(),
            contracts,
            declared_service_reach: Some(reaches.clone()),
            service_reach_dependency: PackagePolicyServiceReachDependency {
                concrete: reaches.clone(),
                parameters: Vec::new(),
                members: Vec::new(),
            },
            checked_service_reach: PackageReviewCheckedServiceReach::CheckedBody {
                realized: reaches.clone(),
                concrete: reaches,
            },
            unresolved_installation_reaches: Vec::new(),
            declared_synchronous_invocations: Some(Vec::new()),
            realized_synchronous_invocations: Vec::new(),
            capability_flows: Vec::new(),
            reachable_capability_flows: Vec::new(),
            checked_may_suspend: machine.suspends,
            checked_may_block: machine.blocks,
            declared_may_suspend: Some(machine.suspends),
            declared_may_block: Some(machine.blocks),
            declared_termination: machine.terminates_guarantee.then(|| {
                PackagePolicyTermination::Terminates {
                    premises: Vec::new(),
                }
            }),
            checked_termination: termination,
            checked_crash: PackagePolicyCrash {
                interface: PackageReviewCrashInterface::PublishedCeiling,
                published: published_crash,
                structural_runtime_requirements: None,
                inferred: PackagePolicyInferredCrash::Unknown,
            },
            mutation: PackagePolicyMutation {
                completeness: PackageReviewWriteFrameCompleteness::Opaque,
                paths: Vec::new(),
            },
        })
    }
}
/// A domain-constrained signature type carries its membership in the
/// reviewed type identity, so the checked header may expand it into
/// requires (parameters) or ensures (result) without an authored clause.
fn constrained(
    syntax: &syntax_trees::SyntaxTrees,
    reference: syntax_trees::types::TypeReferenceHandle,
) -> bool {
    use syntax_trees::types::TypeReferenceNode;
    match syntax.type_references.type_reference(reference) {
        TypeReferenceNode::Constrained { .. } => true,
        TypeReferenceNode::Reference { referee, .. } => matches!(
            syntax.type_references.type_reference(*referee),
            TypeReferenceNode::Constrained { .. }
        ),
        _ => false,
    }
}

/// Lowering publishes `ensures result == <literal>` for a private helper
/// whose body is exactly a Boolean literal. The callers' proofs depend on
/// it, so review records it as the clause it is. Any other unauthored
/// ensures, or this shape on a public callable, stays incomplete.
fn synthesized_private_result(
    role: PackagePolicyCallableRole,
    declarations: &PackageDeclarations,
    files: &SourceMap,
    module: &TerminalModule,
    state: &syntax_trees::item::State,
    header: &MachineContract,
) -> Option<PackageReviewContractExpression> {
    use semantic_vocabulary::{Proposition, ScalarTerm, ScalarType};
    if role != PackagePolicyCallableRole::PrivateChecked {
        return None;
    }
    let [clause] = header.ensures.as_slice() else {
        return None;
    };
    if let Some(result) = header.result.scalar()
        && result.scalar_type == ScalarType::Boolean
    {
        let is_result = |term: &ScalarTerm| match term {
            ScalarTerm::Value { id, scalar_type } => {
                *id == result.id && *scalar_type == ScalarType::Boolean
            }
            _ => false,
        };
        let literal = match &clause.proposition {
            Proposition::Equal(left, ScalarTerm::Boolean(literal)) if is_result(left) => *literal,
            Proposition::Equal(ScalarTerm::Boolean(literal), right) if is_result(right) => *literal,
            _ => return None,
        };
        return Some(PackageReviewContractExpression::Binary {
            meaning: PackageReviewContractOperatorMeaning::Builtin,
            operator: PackageReviewContractBinaryOperator::Equal,
            left: Box::new(PackageReviewContractExpression::Result),
            right: Box::new(PackageReviewContractExpression::Boolean(literal)),
        });
    }
    if let Proposition::StructuralCaseMembership { subject, case } = &clause.proposition
        && subject.path().is_empty()
        && let Some(result) = header.result.structural()
        && result.place == subject.root()
    {
        let decl = module.structural_type(result.structural_type)?;
        let terminal_psi::StructuralTypeShape::Sum { cases } = &decl.shape else {
            return None;
        };
        let case_decl = cases.iter().find(|candidate| candidate.id == *case)?;
        let case_name = module.identities.text(case_decl.identity)?;
        let syntax = &declarations.syntax;
        let ast = &syntax.ast;
        let symbol = syntax
            .resolved
            .type_symbol(&syntax.dense_index, state.return_type)?;
        let mut owners =
            ast.root_item_handles().iter().copied().filter(|&item| {
                syntax.resolved.item_symbol(&syntax.dense_index, item) == Some(symbol)
            });
        let (Some(item_handle), None) = (owners.next(), owners.next()) else {
            return None;
        };
        let syntax_trees::item::Item::Data(data) = ast.root_item(item_handle) else {
            return None;
        };
        let data_file = files
            .file_at(data.name.source_span())
            .filter(|file| files.source_is_selected(file.source_id))?;
        let data_path = format!(
            "{}::{}",
            data_file.logical_filename().ok()?,
            data.name.as_str(ast)
        );
        let mut case_identity = super::declarations::nominal_identity_from_parts(
            data_file,
            &data_path,
            files.toolchain_source_identities().ok()?,
        )
        .ok()?;
        case_identity.path.push_str("::");
        case_identity.path.push_str(case_name);
        return Some(PackageReviewContractExpression::CaseMembership {
            subject: Box::new(PackageReviewContractExpression::Result),
            case: case_identity,
        });
    }
    None
}

fn instruction_services(
    original: &terminal_psi::UnoptimizedMachineBehavior,
) -> impl Iterator<Item = ServiceId> + '_ {
    original
        .operations
        .iter()
        .filter_map(|operation| match *operation {
            terminal_psi::UnoptimizedBehaviorOperation::InstructionService { service, .. } => {
                Some(service)
            }
            _ => None,
        })
}

/// Every instruction service must have checked body evidence in this review.
/// The original inventory retains effects even when optimization removed code.
pub(super) fn validate_body_effect_inventory(
    module: &TerminalModule,
    retained: impl Fn(MachineId) -> bool,
) -> Result<(), Vec<Diagnostic>> {
    for body in &module.execution.unoptimized_behavior {
        if instruction_services(body).next().is_some() && !retained(body.machine) {
            return Err(unavailable("the accepted module's instruction authority"));
        }
    }
    for body in &module.machines {
        for operation in body.operations() {
            if let Some(terminal_psi::ExternalReach::InstructionService(Some(service))) =
                operation.kind.external_reach()
                && !(retained(body.id)
                    && module
                        .unoptimized_machine_behavior(body.id)
                        .is_some_and(|original| {
                            instruction_services(original).any(|named| named == service)
                        }))
            {
                return Err(unavailable(
                    "instruction authority without its original checked body",
                ));
            }
        }
    }
    Ok(())
}

pub(in crate::planning::package_review) fn body_effects(
    module: &TerminalModule,
    body: &terminal_psi::TerminalMachine,
    original: &terminal_psi::UnoptimizedMachineBehavior,
) -> Result<([Vec<ServiceId>; 2], [bool; 2]), Vec<Diagnostic>> {
    // Instructions reach their service and its parents without making a
    // synchronous entry. Keep the original checked effects through optimization.
    let mut instruction_reach: Vec<ServiceId> = Vec::new();
    let mut pending: Vec<_> = instruction_services(original).collect();
    while let Some(service) = pending.pop() {
        let Err(position) = instruction_reach.binary_search(&service) else {
            continue;
        };
        let declaration = module
            .service(service)
            .ok_or_else(|| unavailable("an instruction's exact service declaration"))?;
        if position == instruction_reach.len() {
            instruction_reach.push(service);
        } else {
            instruction_reach.insert(position, service);
        }
        pending.extend_from_slice(&declaration.parents);
    }
    let calls_parameterized_helper = body
        .module_invocations()
        .map(|call| call.inputs.callee)
        .chain(body.call_formations.iter().filter_map(|f| f.tail_callee))
        .any(|callee| {
            module
                .execution
                .callables
                .machine_envelope(callee)
                .is_some_and(|envelope| {
                    envelope
                        .invocations
                        .iter()
                        .any(|entry| entry.parameter().is_some())
                })
        });
    if (body.callable_invocations().next().is_some() || calls_parameterized_helper)
        && let Some(envelope) = module.execution.callables.machine_envelope(body.id)
    {
        let mut reach = envelope.service_reach.clone();
        reach.extend(instruction_reach);
        let mut entries = envelope
            .invocations
            .iter()
            .filter_map(|invocation| invocation.service().copied())
            .collect::<Vec<_>>();
        if reach.len() > 1 {
            if !reach.is_sorted() {
                reach.sort_unstable();
            }
            reach.dedup();
        }
        if entries.len() > 1 {
            if !entries.is_sorted() {
                entries.sort_unstable();
            }
            entries.dedup();
        }
        return Ok(([reach, entries], [envelope.suspends, envelope.blocks]));
    }
    let mut rows = [instruction_reach, Vec::new()];
    let mut operational = [false; 2];
    for call in body.callable_invocations() {
        let envelope = &module
            .execution
            .callables
            .contract(call.inputs.contract)
            .ok_or_else(|| unavailable("the indirect call effects"))?
            .envelope;
        rows[0].extend_from_slice(&envelope.service_reach);
        for invocation in &envelope.invocations {
            if let Some(service) = invocation.service() {
                rows[1].push(*service);
            }
        }
        operational[0] |= envelope.suspends;
        operational[1] |= envelope.blocks;
    }
    let mut include = |callee, required| -> Result<(), Vec<Diagnostic>> {
        let ([reach, entries], [may_suspend, may_block]) = contribution(module, callee, required)?;
        rows[0].extend_from_slice(reach);
        rows[1].extend_from_slice(entries);
        operational[0] |= may_suspend;
        operational[1] |= may_block;
        Ok(())
    };
    for block in &body.blocks {
        for call in block
            .operations
            .iter()
            .filter_map(terminal_psi::Operation::declared_invocation)
        {
            include(call.callee, call.required_contract)?;
        }
        if let Some((_, call)) = block.terminator.declared_invocation() {
            include(call.callee, call.required_contract)?;
        }
    }
    // Edge cleanup calls and recursive frame reuse retain their calls apart
    // from explicit invocation rows. Their public contributions still apply.
    for operation in &original.operations {
        if let terminal_psi::UnoptimizedBehaviorOperation::NominalCleanup { callee, .. } = operation
        {
            include((*callee).into(), None)?;
        }
    }
    for formation in &body.call_formations {
        if let Some(callee) = formation.tail_callee {
            include(callee.into(), None)?;
        }
    }
    for row in &mut rows {
        if row.len() > 1 {
            if !row.is_sorted() {
                row.sort_unstable();
            }
            row.dedup();
        }
    }
    Ok((rows, operational))
}

fn contribution(
    module: &TerminalModule,
    callee: TargetMachineCallable,
    required: Option<semantic_vocabulary::ContractId>,
) -> Result<([&[ServiceId]; 2], [bool; 2]), Vec<Diagnostic>> {
    match callee {
        TargetMachineCallable::Machine(machine) => {
            let header = module
                .invocation_machine_contract(machine, required)
                .ok_or_else(|| unavailable("a call's exact public contract"))?;
            Ok((
                [
                    &header.published_service_ceiling,
                    &header.published_synchronous_entries,
                ],
                [header.published_may_suspend, header.published_may_block],
            ))
        }
        TargetMachineCallable::Boundary(boundary) => {
            if required.is_some() {
                return Err(unavailable("a selected boundary call's public association"));
            }
            let header = module
                .boundary_machine(boundary)
                .ok_or_else(|| unavailable("a call's boundary contract"))?;
            let operational = match &header.declaration {
                Some(declaration) => [
                    declaration.source.published_may_suspend,
                    declaration.source.published_may_block,
                ],
                // A generated field accessor (`layout::read`, `write`,
                // `take`, `swap` on a placed view) has no source
                // declaration. It runs directly and neither suspends nor
                // blocks: the rule the accepted operational judgment
                // applies to the same call (`static_reach`).
                None if terminal_semantics::static_reach::is_generated_accessor_boundary(
                    module, boundary,
                ) =>
                {
                    [false, false]
                }
                None => return Err(unavailable("the checked boundary operational contract")),
            };
            // A boundary contributes its public rows, not its owning trait
            // name. This is the same rule as the accepted ceiling judgment.
            Ok((
                [
                    &header.published_service_ceiling,
                    &header.published_synchronous_entries,
                ],
                operational,
            ))
        }
    }
}

/// Write frames use module-local field numbers; we translate them via
/// `portable_write_frame` into framed parameter and nominal field identities
/// so policy baselines do not depend on module-local numbering.
fn mutation(
    module: &TerminalModule,
    header: &MachineContract,
) -> Result<PackagePolicyMutation, Vec<Diagnostic>> {
    let Some(portable) = terminal_semantics::borrowed_storage::portable_write_frame(module, header)
        .map_err(unavailable)?
    else {
        return Ok(PackagePolicyMutation {
            completeness: PackageReviewWriteFrameCompleteness::Opaque,
            paths: Vec::new(),
        });
    };
    let mut paths = Vec::with_capacity(portable.len());
    for entry in portable {
        let mut path = String::new();
        match entry {
            terminal_psi::PortableWriteEntry::NativeAddress { authored_parameter } => {
                review_evidence::record::write_framed_identity(
                    &mut path,
                    "parameter",
                    [authored_parameter.to_string().as_str()],
                )
                .map_err(|_| unavailable("a write frame's parameter identity"))?;
                review_evidence::record::write_framed_identity(&mut path, "native-address", [])
                    .map_err(|_| unavailable("a native write frame's target identity"))?;
            }
            terminal_psi::PortableWriteEntry::Structural {
                authored_parameter,
                fields,
            } => {
                review_evidence::record::write_framed_identity(
                    &mut path,
                    "parameter",
                    [authored_parameter.to_string().as_str()],
                )
                .map_err(|_| unavailable("a write frame's parameter identity"))?;
                for (owner_identity, field_identity) in &fields {
                    review_evidence::record::write_framed_identity(
                        &mut path,
                        "field",
                        [owner_identity.as_str(), field_identity.as_str()],
                    )
                    .map_err(|_| unavailable("a write frame's field identity"))?;
                }
            }
        }
        paths.push(path);
    }
    paths.sort();
    paths.dedup();
    Ok(PackagePolicyMutation {
        completeness: PackageReviewWriteFrameCompleteness::Complete,
        paths,
    })
}

fn crashes(
    header: &MachineContract,
    source: impl FnOnce() -> Result<Vec<PackagePolicyCrashRoute>, Vec<Diagnostic>>,
) -> Result<PackagePolicyCrash, Vec<Diagnostic>> {
    let Some(declared) = &header.declared_crash_routes else {
        let mut causes: Vec<_> = header
            .crash_routes
            .iter()
            .map(|route| reviewed_crash_cause(route.cause))
            .collect();
        causes.sort();
        causes.dedup();
        return Ok(PackagePolicyCrash {
            interface: PackageReviewCrashInterface::InternalInferred,
            published: Vec::new(),
            structural_runtime_requirements: None,
            inferred: PackagePolicyInferredCrash::Complete { causes },
        });
    };
    Ok(PackagePolicyCrash {
        interface: PackageReviewCrashInterface::PublishedCeiling,
        published: published_source_crash_routes(declared, source)?,
        structural_runtime_requirements: None,
        inferred: PackagePolicyInferredCrash::Unknown,
    })
}

fn reviewed_crash_cause(cause: semantic_vocabulary::CrashCause) -> PackageReviewCrashCause {
    match cause {
        semantic_vocabulary::CrashCause::Trap => PackageReviewCrashCause::Trap,
        semantic_vocabulary::CrashCause::Abort => PackageReviewCrashCause::Abort,
    }
}

pub(in crate::planning::package_review) fn published_crash_routes(
    declared: &[terminal_psi::CrashRouteBucket],
) -> Result<Vec<PackagePolicyCrashRoute>, Vec<Diagnostic>> {
    let mut published = Vec::new();
    for route in declared {
        if route.alternatives.as_slice() != [CrashRouteGuard::Truth] {
            return Err(unavailable(
                "the callable's conditional exported crash guards",
            ));
        }
        published.push(PackagePolicyCrashRoute {
            cause: reviewed_crash_cause(route.cause),
            alternative_guards: vec![PackagePolicyCrashGuard::Truth],
        });
    }
    published.sort_by_key(|route| route.cause);
    Ok(published)
}

/// A guarded route is reviewed from its source clause, which states the guard
/// over the callable's parameter positions. The checked buckets still decide
/// which causes are guarded, so the two readings must agree on both.
pub(in crate::planning::package_review) fn published_source_crash_routes(
    checked: &[terminal_psi::CrashRouteBucket],
    source: impl FnOnce() -> Result<Vec<PackagePolicyCrashRoute>, Vec<Diagnostic>>,
) -> Result<Vec<PackagePolicyCrashRoute>, Vec<Diagnostic>> {
    if checked
        .iter()
        .all(|route| route.alternatives.as_slice() == [CrashRouteGuard::Truth])
    {
        return published_crash_routes(checked);
    }
    let reviewed = source()?;
    let mut causes: Vec<_> = checked
        .iter()
        .map(|route| {
            (
                reviewed_crash_cause(route.cause),
                route.alternatives.contains(&CrashRouteGuard::Truth),
            )
        })
        .collect();
    causes.sort();
    causes.dedup();
    if !causes.iter().copied().eq(reviewed.iter().map(|route| {
        (
            route.cause,
            route.alternative_guards == [PackagePolicyCrashGuard::Truth],
        )
    })) {
        return Err(unavailable(
            "the callable's exported crash guards matching its checked routes",
        ));
    }
    Ok(reviewed)
}

struct SignatureRegions<'a> {
    names: &'a [syntax_trees::identifier::Identifier], // Explicitly declared lifetime parameters in declaration order.
    count: usize, // Total regions assigned so far (explicit plus elided input borrows).
    public_owner: Option<&'a str>, // Some(path) when reviewing a public callable; triggers private-type leakage rejection.
}

impl Inventory<'_> {
    fn signature_type(
        &self,
        reference: syntax_trees::types::TypeReferenceHandle,
        regions: &mut SignatureRegions<'_>,
        result: bool,
        depth: usize,
    ) -> Result<String, Vec<Diagnostic>> {
        use application_identity::type_identity::{
            encoding::{atom, compound},
            schema_region,
            vocabulary::{ArrayLengthForm, TypeForm},
        };
        use syntax_trees::types::{FixedArrayLength, TypeReferenceNode};
        let syntax = &self.declarations.syntax;
        // Cap recursion at 64 so malformed or deeply nested type trees fail closed instead of overflowing the stack.
        if depth > 64 || syntax.type_reference_type(reference).is_none() {
            return Err(unavailable("a checked signature type"));
        }
        match syntax.ast.type_references.type_reference(reference) {
            TypeReferenceNode::Reference {
                access,
                referee,
                lifetime,
            } => {
                let ordinal = match lifetime {
                    Some(name) => regions
                        .names
                        .iter()
                        .position(|declared| {
                            declared.as_str(&syntax.ast) == name.as_str(&syntax.ast)
                        })
                        .ok_or_else(|| unavailable("a declared parameter lifetime"))?,
                    None if !result => {
                        let ordinal = regions.count;
                        regions.count += 1;
                        ordinal
                    }
                    None if regions.count == 1 => 0,
                    None => {
                        return Err(unavailable(
                            "a unique input lifetime for the returned borrow",
                        ));
                    }
                };
                let form = match access {
                    language_core::ReferenceAccess::Mutable => TypeForm::MutableReference,
                    language_core::ReferenceAccess::WriteOnly => TypeForm::WriteOnlyReference,
                    language_core::ReferenceAccess::Shared => TypeForm::Reference,
                };
                Ok(compound(
                    form,
                    [
                        self.signature_type(*referee, regions, result, depth + 1)?,
                        schema_region(ordinal),
                    ],
                ))
            }
            TypeReferenceNode::FixedArray {
                element_type,
                length: FixedArrayLength::Literal(length),
            } => Ok(compound(
                TypeForm::Array,
                [
                    self.signature_type(*element_type, regions, result, depth + 1)?,
                    atom(ArrayLengthForm::Literal, &length.to_string()),
                ],
            )),
            TypeReferenceNode::Slice { element_type } => Ok(compound(
                TypeForm::Slice,
                [self.signature_type(*element_type, regions, result, depth + 1)?],
            )),
            TypeReferenceNode::Generic {
                lifetime_arguments,
                arguments,
                ..
            } => {
                use application_identity::type_identity::vocabulary::{Label, NameForm};
                use syntax_trees::item::{Item, TypeParameterKind};
                if let Some(builtin_name) = self.declarations.builtin_generic_constructor(reference)
                {
                    match builtin_name {
                        "Atomic" | "Type" => {
                            let [argument] = syntax
                                .ast
                                .type_references
                                .type_reference_handles(*arguments)
                            else {
                                return Err(unavailable("the signature constructor arguments"));
                            };
                            if !lifetime_arguments.is_empty() {
                                return Err(unavailable("the signature constructor arguments"));
                            }
                            let nominal =
                                compound(NameForm::CompilerType, [atom(Label::Atom, builtin_name)]);
                            return Ok(compound(
                                TypeForm::Generic,
                                [
                                    atom(Label::Name, &nominal),
                                    self.signature_type(*argument, regions, result, depth + 1)?,
                                ],
                            ));
                        }
                        "u" | "i" => {
                            return declared_type(
                                self.declarations,
                                self.files,
                                reference,
                                regions.public_owner,
                            );
                        }
                        _ => {}
                    }
                }
                let symbol = syntax
                    .resolved
                    .type_symbol(&syntax.dense_index, reference)
                    .ok_or_else(|| unavailable("a resolved signature constructor"))?;
                let mut owners = syntax
                    .ast
                    .root_item_handles()
                    .iter()
                    .copied()
                    .filter(|&handle| {
                        syntax.resolved.item_symbol(&syntax.dense_index, handle) == Some(symbol)
                    });
                let (Some(handle), None) = (owners.next(), owners.next()) else {
                    return Err(unavailable("one signature constructor"));
                };
                if let Item::Data(data) = syntax.ast.root_item(handle)
                    && data.generic_instance.is_none()
                    && syntax
                        .ast
                        .items
                        .type_parameters(data.type_parameters)
                        .iter()
                        .all(|parameter| matches!(parameter.kind, TypeParameterKind::Type))
                {
                    let arguments = syntax
                        .ast
                        .type_references
                        .type_reference_handles(*arguments);
                    if data.lifetime_parameters.len() != lifetime_arguments.len()
                        || syntax.ast.items.type_parameters(data.type_parameters).len()
                            != arguments.len()
                    {
                        return Err(unavailable("the signature constructor arguments"));
                    }
                    let nominal = signature_nominal(
                        self.declarations,
                        self.files,
                        &data.name,
                        data.is_public,
                        regions.public_owner,
                    )?;
                    let mut parts = vec![atom(
                        application_identity::type_identity::vocabulary::Label::Name,
                        &nominal,
                    )];
                    for name in lifetime_arguments {
                        let ordinal = regions
                            .names
                            .iter()
                            .position(|declared| {
                                declared.as_str(&syntax.ast) == name.as_str(&syntax.ast)
                            })
                            .ok_or_else(|| unavailable("a declared parameter lifetime"))?;
                        parts.push(schema_region(ordinal));
                    }
                    for &argument in arguments {
                        parts.push(self.signature_type(argument, regions, result, depth + 1)?);
                    }
                    Ok(compound(TypeForm::Generic, parts))
                } else {
                    declared_type(
                        self.declarations,
                        self.files,
                        reference,
                        regions.public_owner,
                    )
                }
            }
            _ => declared_type(
                self.declarations,
                self.files,
                reference,
                regions.public_owner,
            ),
        }
    }
}

// Source qualification is retained even when the lowered representation
// erases names (for example a checked Build parameter named "param_0").
pub(super) fn declared_type(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    reference: syntax_trees::types::TypeReferenceHandle,
    public_owner: Option<&str>,
) -> Result<String, Vec<Diagnostic>> {
    use application_identity::type_identity::{
        encoding::{atom, compound},
        vocabulary::{Label, TypeForm},
    };
    use syntax_trees::item::Item;
    let syntax = &declarations.syntax;
    if syntax.type_reference_type(reference).is_none() {
        return Err(unavailable("a typed signature occurrence"));
    }
    if let syntax_trees::types::TypeReferenceNode::ConstExpression(expr_handle) =
        syntax.ast.type_references.type_reference(reference)
        && let syntax_trees::expression::ExpressionNode::Call(call) =
            syntax.ast.expressions.expression(*expr_handle)
        && let [target_expr] = syntax.ast.expressions.expression_handles(call.arguments)
        && let Some(target_symbol) = syntax
            .resolved
            .expression_symbol(&syntax.dense_index, *target_expr)
    {
        use application_identity::const_value::{CanonicalConstValue, DecodedCanonicalConstValue};
        let decoded = if let Some((trait_symbol, ordinal)) =
            syntax.resolved.trait_method(target_symbol)
        {
            let mut matches = syntax
                .ast
                .root_item_handles()
                .iter()
                .copied()
                .filter(|&handle| {
                    syntax.resolved.item_symbol(&syntax.dense_index, handle) == Some(trait_symbol)
                });
            let (Some(handle), None) = (matches.next(), matches.next()) else {
                return Err(unavailable("one resolved callable requirement trait"));
            };
            let Item::Trait(trait_def) = syntax.ast.root_item(handle) else {
                return Err(unavailable("a resolved callable requirement trait"));
            };
            let Some(&sig_handle) = syntax
                .ast
                .items
                .state_signatures(trait_def.machines)
                .get(ordinal as usize)
            else {
                return Err(unavailable("a resolved callable requirement signature"));
            };
            let nominal = signature_nominal(
                declarations,
                files,
                &trait_def.name,
                trait_def.is_public,
                public_owner,
            )?;
            let requirement = syntax
                .ast
                .items
                .state_signature(sig_handle)
                .name
                .as_str(&syntax.ast)
                .to_owned();
            Some(DecodedCanonicalConstValue::StaticCallable {
                declaration: nominal,
                application: None,
                requirement: Some(requirement),
            })
        } else {
            let mut matches = syntax
                .ast
                .root_item_handles()
                .iter()
                .copied()
                .filter(|&handle| {
                    syntax.resolved.item_symbol(&syntax.dense_index, handle) == Some(target_symbol)
                });
            match (matches.next(), matches.next()) {
                (Some(handle), None) => match syntax.ast.root_item(handle) {
                    Item::Machine(machine) => {
                        let nominal = signature_nominal(
                            declarations,
                            files,
                            &machine.name,
                            machine.is_public,
                            public_owner,
                        )?;
                        Some(DecodedCanonicalConstValue::StaticCallable {
                            declaration: nominal,
                            application: None,
                            requirement: None,
                        })
                    }
                    _ => None,
                },
                _ => None,
            }
        };
        if let Some(decoded) = decoded {
            let encoded = CanonicalConstValue::from_decoded_in_type("CallableInfo", &decoded, "")
                .and_then(|value| value.application_identity())
                .ok_or_else(|| unavailable("a canonical callable reflection value"))?;
            return Ok(encoded);
        }
    }
    if let syntax_trees::types::TypeReferenceNode::Named(_) =
        syntax.ast.type_references.type_reference(reference)
        && let Some(symbol) = syntax.resolved.type_symbol(&syntax.dense_index, reference)
    {
        let mut matches = syntax
            .ast
            .root_item_handles()
            .iter()
            .copied()
            .filter(|&handle| {
                syntax.resolved.item_symbol(&syntax.dense_index, handle) == Some(symbol)
            });
        if let Some(handle) = matches.next() {
            if matches.next().is_some() {
                return Err(unavailable("one resolved type owner"));
            }
            let (name, public) = match syntax.ast.root_item(handle) {
                Item::Data(data)
                    if data.generic_instance.is_none() && data.type_parameters.is_empty() =>
                {
                    (&data.name, data.is_public)
                }
                Item::Trait(trait_def) if trait_def.type_parameters.is_empty() => {
                    (&trait_def.name, trait_def.is_public)
                }
                Item::Conformance(conformance) if conformance.type_parameters.is_empty() => {
                    let Some(alias) = &conformance.alias else {
                        return Err(unavailable("the applied signature type"));
                    };
                    (alias, conformance.is_public)
                }
                Item::TypeAlias(alias) => {
                    if !alias.is_public
                        && let Some(owner) = public_owner
                    {
                        return Err(unavailable(format!(
                            "private declaration `{}` in the public type of `{owner}`",
                            alias.name.as_str(&syntax.ast)
                        )));
                    }
                    return declarations
                        .signature_type(files, reference)
                        .map_err(unavailable);
                }
                _ => return Err(unavailable("the applied signature type")),
            };
            let nominal = signature_nominal(declarations, files, name, public, public_owner)?;
            return Ok(compound(TypeForm::Named, [atom(Label::Name, &nominal)]));
        }
    }
    if let Some(owner) = public_owner {
        let mut constrained = reference;
        while let syntax_trees::types::TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } = syntax.ast.type_references.type_reference(constrained)
        {
            for ordinal in 0..syntax.ast.type_references.constraints(*constraints).len() {
                let symbol = syntax
                    .resolved
                    .constraint_domain(&syntax.dense_index, constrained, ordinal)
                    .ok_or_else(|| unavailable("a resolved domain constraint"))?;
                let mut owners = syntax
                    .ast
                    .root_item_handles()
                    .iter()
                    .copied()
                    .filter(|&handle| {
                        syntax.resolved.item_symbol(&syntax.dense_index, handle) == Some(symbol)
                    });
                let (Some(handle), None) = (owners.next(), owners.next()) else {
                    return Err(unavailable("one resolved domain owner"));
                };
                let Item::Domain(domain) = syntax.ast.root_item(handle) else {
                    return Err(unavailable("a declared domain constraint"));
                };
                let file = files
                    .file_at(domain.name.source_span())
                    .filter(|file| files.source_is_selected(file.source_id))
                    .ok_or_else(|| unavailable("the selected domain source"))?;
                if !domain.is_public && !file.origin.is_toolchain() {
                    return Err(unavailable(format!(
                        "private declaration `{}` in the public type of `{owner}`",
                        domain.name.as_str(&syntax.ast)
                    )));
                }
            }
            constrained = *base_type;
        }
    }
    declarations
        .signature_type(files, reference)
        .map_err(unavailable)
}

fn signature_nominal(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    name: &syntax_trees::identifier::Identifier,
    public: bool,
    public_owner: Option<&str>,
) -> Result<String, Vec<Diagnostic>> {
    use application_identity::type_identity::{
        encoding::{atom, byte_atom, compound},
        vocabulary::{Label, NameForm, OwnerForm},
    };
    let syntax = &declarations.syntax;
    let file = files
        .file_at(name.source_span())
        .filter(|file| files.source_is_selected(file.source_id))
        .ok_or_else(|| unavailable("the selected type source"))?;
    let local = name.as_str(&syntax.ast);
    if let Some(owner) = public_owner
        && !public
        && !file.origin.is_toolchain()
    {
        return Err(unavailable(format!(
            "private declaration `{local}` in the public type of `{owner}`"
        )));
    }
    let owner = if let Some(package) = file.package_identity {
        byte_atom(OwnerForm::Package, &package.digest())
    } else if file.origin.is_toolchain() {
        let digest = files
            .toolchain_source_identity_digest(file.source_id)
            .map_err(unavailable)?;
        byte_atom(OwnerForm::ToolchainSource, &digest)
    } else {
        return Err(unavailable("the signature's nominal owner"));
    };
    let path = match file.origin {
        source_admission::SourceOrigin::Toolchain
        | source_admission::SourceOrigin::ToolchainContract => local.to_owned(),
        _ => format!("{}::{local}", file.logical_filename().map_err(unavailable)?),
    };
    Ok(compound(
        NameForm::Nominal,
        [owner, atom(Label::Path, &path)],
    ))
}
