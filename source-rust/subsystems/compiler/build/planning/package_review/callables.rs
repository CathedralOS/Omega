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
        owner_lifetimes: &[syntax_trees::identifier::Identifier],
        inherited_requirement: Option<(
            &[syntax_trees::item::TypeParameter],
            &syntax_trees::item::StateSignature,
            Option<&str>,
            &[syntax_trees::types::TypeReferenceHandle],
        )>,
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
        let runtime_parameter_count = source_parameters
            .iter()
            .filter(|&&handle| {
                syntax.items.state_parameter(handle).relevance
                    != language_core::BindingRelevance::Erased
            })
            .count();
        let incomplete = || unavailable(format!("the complete contract of {}", identity.path));
        if !machine.type_parameters.is_empty()
            || !machine.conformance_bounds.is_empty()
            || !header.outcome_specific_ensures.is_empty()
            || header.parameter_order.len() != runtime_parameter_count
        {
            return Err(incomplete());
        }
        let inherited_requires: Vec<PackageReviewCallableContract> =
            if let Some((owner_params, requirement_sig, requirement_owner, owner_args)) =
                inherited_requirement
                && !requirement_sig.contracts.is_empty()
            {
                super::contracts::inherited_requirement_clauses(
                    self.declarations,
                    self.files,
                    owner_params,
                    owner_args,
                    requirement_sig,
                    state,
                    requirement_owner,
                )?
                .into_iter()
                .filter(|clause| clause.kind == PackageReviewContractKind::Requires)
                .collect()
            } else {
                Vec::new()
            };
        let authored = !machine.contracts.is_empty() || !state.contracts.is_empty();
        // Without an authored clause, every checked header proposition must
        // come from something else this record already retains.
        let mut derived_ensures = Vec::new();
        if role == PackagePolicyCallableRole::Build || !authored {
            let signature_requires = role != PackagePolicyCallableRole::Build
                && (!inherited_requires.is_empty()
                    || source_parameters.iter().any(|&handle| {
                        constrained(syntax, syntax.items.state_parameter(handle).type_reference)
                    }));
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
                    derived_ensures = synthesized_private_result(
                        role,
                        self.declarations,
                        self.files,
                        module,
                        state,
                        header,
                    )
                    .ok_or_else(incomplete)?;
                }
            }
        }
        let mut combined_lifetimes: Vec<syntax_trees::identifier::Identifier> =
            Vec::with_capacity(owner_lifetimes.len() + machine.lifetime_parameters.len());
        combined_lifetimes.extend_from_slice(owner_lifetimes);
        combined_lifetimes.extend_from_slice(&machine.lifetime_parameters);
        let mut lifetimes = SignatureRegions {
            names: &combined_lifetimes,
            count: combined_lifetimes.len(),
            public_owner: machine.is_public.then_some(identity.path.as_str()),
        };
        let mut contracts =
            super::contracts::clauses(self.declarations, self.files, machine, state, header)?;
        if !inherited_requires.is_empty() || !derived_ensures.is_empty() {
            contracts.extend(inherited_requires);
            for expression in derived_ensures {
                contracts.push(PackageReviewCallableContract {
                    kind: PackageReviewContractKind::Ensures,
                    result_case: None,
                    binding: None,
                    fact: PackageReviewContractFact::Expression(expression),
                });
            }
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

    fn machine_parameter_contract(
        &self,
        mut reference: syntax_trees::types::TypeReferenceHandle,
        owner_parameters: &[syntax_trees::item::TypeParameter],
        owner_path: &str,
    ) -> Result<
        Option<review_evidence::record::PackagePolicyMachineParameterContract>,
        Vec<Diagnostic>,
    > {
        use review_evidence::record::{
            PackagePolicyMachineParameterContract, PackagePolicyMachineParameterSignature,
            PackagePolicyTermination,
        };
        use syntax_trees::types::TypeReferenceNode;
        let syntax = &self.declarations.syntax;
        let ast = &syntax.ast;
        let mut signature_handle = None;
        for _ in 0..16 {
            match ast.type_references.type_reference(reference) {
                TypeReferenceNode::Callable { signature } => {
                    signature_handle = Some(*signature);
                    break;
                }
                TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::Constrained { .. }
                | TypeReferenceNode::FixedArray { .. }
                | TypeReferenceNode::Slice { .. }
                | TypeReferenceNode::Generic { .. }
                | TypeReferenceNode::StaticSelection(_)
                | TypeReferenceNode::ConstructorCarrier(_)
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::Named(_)
                | TypeReferenceNode::SomeOpening(_)
                | TypeReferenceNode::Unit => {
                    let Some(symbol) = syntax.resolved.type_symbol(&syntax.dense_index, reference)
                    else {
                        break;
                    };
                    let mut owners = ast.root_item_handles().iter().copied().filter(|&item| {
                        syntax.resolved.item_symbol(&syntax.dense_index, item) == Some(symbol)
                    });
                    let (Some(item_handle), None) = (owners.next(), owners.next()) else {
                        break;
                    };
                    if let syntax_trees::item::Item::TypeAlias(alias) = ast.root_item(item_handle) {
                        reference = alias.expansion;
                        continue;
                    }
                    break;
                }
            }
        }
        let Some(signature_handle) = signature_handle else {
            return Ok(None);
        };
        let sig = ast.items.state_signature(signature_handle);
        let mut lifetimes = super::traits::TraitRegions {
            names: &sig.lifetime_parameters,
            count: sig.lifetime_parameters.len(),
        };
        let signature_type_parameters = ast.items.type_parameters(sig.type_parameters);
        let type_ctx = super::traits::TraitMemberTypeContext {
            declarations: self.declarations,
            files: self.files,
            owner_parameters,
            signature_parameters: signature_type_parameters,
            owner_path,
        };
        let parameters = ast
            .items
            .state_parameters(sig.parameters)
            .iter()
            .map(|&handle| {
                let param = ast.items.state_parameter(handle);
                let canonical = super::traits::trait_member_type(
                    type_ctx,
                    param.type_reference,
                    &mut lifetimes,
                    false,
                    0,
                )?;
                Ok(PackageReviewSignatureParameter {
                    name: param.name.as_str(ast).to_owned(),
                    type_identity: PackageReviewTypeIdentity { canonical },
                    is_const: param.is_const,
                    is_mutable: param.is_mutable,
                })
            })
            .collect::<Result<Vec<_>, Vec<Diagnostic>>>()?;
        let return_type = sig
            .return_type
            .is_valid()
            .then(|| {
                let canonical = super::traits::trait_member_type(
                    type_ctx,
                    sig.return_type,
                    &mut lifetimes,
                    true,
                    0,
                )?;
                Ok::<_, Vec<Diagnostic>>(PackageReviewTypeIdentity { canonical })
            })
            .transpose()?;
        let service_reach = if sig.contract_axes.reaches.is_open() {
            None
        } else {
            let mut reaches = Vec::new();
            for &reach_ref in ast
                .type_references
                .type_reference_handles(sig.service_reaches)
            {
                reaches.push(super::traits::resolved_service_reach_in_scope(
                    self.declarations,
                    self.files,
                    owner_parameters,
                    signature_type_parameters,
                    reach_ref,
                    owner_path,
                    true,
                )?);
            }
            reaches.sort();
            reaches.dedup();
            Some(reaches)
        };
        Ok(Some(PackagePolicyMachineParameterContract::Structural(
            PackagePolicyMachineParameterSignature {
                lifetime_parameter_count: lifetimes.count,
                type_parameters: Vec::new(),
                conformance_bounds: Vec::new(),
                parameters,
                return_type,
                contracts: Vec::new(),
                published_crash: None,
                service_reach,
                service_reach_is_installation_bound: false,
                synchronous_invocations: Vec::new(),
                suspends: false,
                blocks: false,
                termination: PackagePolicyTermination::NoGuarantee,
            },
        )))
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
        let type_ctx = super::traits::TraitMemberTypeContext {
            declarations: self.declarations,
            files: self.files,
            owner_parameters: &[],
            signature_parameters: raw_type_parameters,
            owner_path: &identity.path,
        };
        let mut type_parameters = Vec::with_capacity(raw_type_parameters.len());
        for parameter in raw_type_parameters {
            let kind = match parameter.kind {
                TypeParameterKind::Type => PackagePolicyTypeParameterKind::Type,
                TypeParameterKind::Const { type_reference } => {
                    if let Some(machine_contract) = self.machine_parameter_contract(
                        type_reference,
                        raw_type_parameters,
                        &identity.path,
                    )? {
                        PackagePolicyTypeParameterKind::Machine(machine_contract)
                    } else {
                        // A static provider can depend on the enclosing machine's
                        // type parameters. Keep those arguments as ordinal binders.
                        let canonical = super::traits::trait_member_type(
                            type_ctx,
                            type_reference,
                            &mut super::traits::TraitRegions {
                                names: &[],
                                count: 0,
                            },
                            false,
                            0,
                        )?;
                        PackagePolicyTypeParameterKind::Const(PackageReviewTypeIdentity {
                            canonical,
                        })
                    }
                }
                TypeParameterKind::Value { type_reference } => {
                    let canonical = declared_type(
                        self.declarations,
                        self.files,
                        type_reference,
                        Some(&identity.path),
                    )?;
                    PackagePolicyTypeParameterKind::Value(PackageReviewTypeIdentity { canonical })
                }
                TypeParameterKind::Implementation
                | TypeParameterKind::Proof { .. }
                | TypeParameterKind::Machine { .. }
                | TypeParameterKind::Proposition { .. }
                | TypeParameterKind::SomeType => return Err(incomplete()),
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
                    type_ctx,
                    parameter.type_reference,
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
                    type_ctx,
                    state.return_type,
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
            reaches.push(super::traits::resolved_service_reach_in_scope(
                self.declarations,
                self.files,
                &[],
                raw_type_parameters,
                reach_ref,
                &identity.path,
                false,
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
            checked_service_reach: {
                let realized =
                    generic_body_service_reach(self.declarations, self.files, machine, &reaches);
                PackageReviewCheckedServiceReach::CheckedBody {
                    realized: realized.clone(),
                    concrete: realized,
                }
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
        TypeReferenceNode::FixedArray { .. }
        | TypeReferenceNode::Slice { .. }
        | TypeReferenceNode::Generic { .. }
        | TypeReferenceNode::StaticSelection(_)
        | TypeReferenceNode::ConstructorCarrier(_)
        | TypeReferenceNode::Callable { .. }
        | TypeReferenceNode::ConstExpression(_)
        | TypeReferenceNode::Named(_)
        | TypeReferenceNode::SomeOpening(_)
        | TypeReferenceNode::Unit => false,
    }
}

/// Lowering publishes `ensures result == <literal>` for a private helper
/// whose body is exactly a Boolean literal. The callers' proofs depend on
/// it, so review records it as the clause it is. Any other unauthored
/// ensures, or this shape on a public callable, stays incomplete.
fn generic_body_service_reach(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    machine: &syntax_trees::item::Machine,
    declared: &[PackageReviewServiceIdentity],
) -> Vec<PackageReviewServiceIdentity> {
    if declared.is_empty() {
        return Vec::new();
    }
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let mut visited_machines = Vec::new();
    let mut called_trait_symbols: Vec<u32> = Vec::new();
    collect_called_boundary_traits(
        declarations,
        machine,
        &mut visited_machines,
        &mut called_trait_symbols,
    );
    let mut realized = Vec::new();
    for &trait_raw in &called_trait_symbols {
        let Some(handle) = ast.root_item_handles().iter().copied().find(|&handle| {
            syntax
                .resolved
                .item_symbol(&syntax.dense_index, handle)
                .map(|sym| sym.raw())
                == Some(trait_raw)
        }) else {
            continue;
        };
        let syntax_trees::item::Item::Trait(trait_def) = ast.root_item(handle) else {
            continue;
        };
        if !trait_def.is_boundary {
            continue;
        }
        let Some(file) = files
            .file_at(trait_def.name.source_span())
            .filter(|file| files.source_is_selected(file.source_id))
        else {
            continue;
        };
        let Ok(path) = (if file.origin.is_toolchain() {
            Ok(trait_def.name.as_str(ast).to_owned())
        } else {
            file.logical_filename()
                .map(|filename| format!("{filename}::{}", trait_def.name.as_str(ast)))
        }) else {
            continue;
        };
        let Ok(toolchain) = files.toolchain_source_identities() else {
            continue;
        };
        let Ok(declaration) =
            super::declarations::nominal_identity_from_parts(file, &path, toolchain)
        else {
            continue;
        };
        let service = PackageReviewServiceIdentity {
            declaration,
            application: None,
        };
        if declared.contains(&service) && !realized.contains(&service) {
            realized.push(service);
        }
    }
    realized.sort();
    realized.dedup();
    realized
}

fn collect_called_boundary_traits(
    declarations: &PackageDeclarations,
    machine: &syntax_trees::item::Machine,
    visited: &mut Vec<usize>,
    out_traits: &mut Vec<u32>,
) {
    let machine_address = machine as *const syntax_trees::item::Machine as usize;
    if visited.contains(&machine_address) {
        return;
    }
    visited.push(machine_address);
    let ast = &declarations.syntax.ast;
    for &state_handle in ast.items.state_handles(machine.states) {
        let state = ast.items.state(state_handle);
        for &stmt_handle in ast.items.statements(state.statements) {
            collect_traits_in_statement(declarations, stmt_handle, visited, out_traits);
        }
    }
}

fn collect_traits_in_statement(
    declarations: &PackageDeclarations,
    handle: syntax_trees::statement::StatementHandle,
    visited: &mut Vec<usize>,
    out_traits: &mut Vec<u32>,
) {
    use syntax_trees::statement::StatementNode;
    if !handle.is_valid() {
        return;
    }
    let ast = &declarations.syntax.ast;
    match ast.statements.statement(handle) {
        StatementNode::Assignment(assign) => {
            collect_traits_in_expression(declarations, assign.target, visited, out_traits);
            collect_traits_in_expression(declarations, assign.value, visited, out_traits);
        }
        StatementNode::Call(call) => {
            collect_traits_in_expression(declarations, call.expression, visited, out_traits);
        }
        StatementNode::ProofOutputBindingStatement(stmt) => {
            collect_traits_in_expression(declarations, stmt.call, visited, out_traits);
        }
        StatementNode::Expression(expr) => {
            collect_traits_in_expression(declarations, *expr, visited, out_traits);
        }
        StatementNode::LocalData(local_handle) => {
            let local = ast.statements.local_data(*local_handle);
            collect_traits_in_expression(declarations, local.initial_value, visited, out_traits);
        }
        StatementNode::Dispatch(dispatch_handle) => {
            let dispatch = ast.statements.dispatch(*dispatch_handle);
            for &subject in ast.expressions.expression_handles(dispatch.subjects) {
                collect_traits_in_expression(declarations, subject, visited, out_traits);
            }
            for arm in dispatch.arms.iter() {
                if let syntax_trees::statement::TransitionGuardNode::When(cond) = arm.guard {
                    collect_traits_in_expression(declarations, cond, visited, out_traits);
                }
                if arm.target.is_valid()
                    && let Some(expr) = ast.statements.transition_target(arm.target).expression()
                {
                    collect_traits_in_expression(declarations, expr, visited, out_traits);
                }
            }
        }
        StatementNode::Transition(transition_handle) => {
            let transition = ast.statements.transition(*transition_handle);
            if let syntax_trees::statement::TransitionGuardNode::When(cond) = transition.guard {
                collect_traits_in_expression(declarations, cond, visited, out_traits);
            }
            if transition.target.is_valid()
                && let Some(expr) = ast
                    .statements
                    .transition_target(transition.target)
                    .expression()
            {
                collect_traits_in_expression(declarations, expr, visited, out_traits);
            }
        }
        StatementNode::RootBinding(binding_handle) => {
            let binding = ast.statements.root_binding(*binding_handle);
            collect_traits_in_expression(declarations, binding.receiver, visited, out_traits);
            collect_traits_in_expression(
                declarations,
                binding.implementation_operand,
                visited,
                out_traits,
            );
        }
        StatementNode::Assembly(_)
        | StatementNode::AssemblyFact(_)
        | StatementNode::AuthoredAssembly(_) => {}
    }
}

fn record_boundary_trait_for_symbol(
    declarations: &PackageDeclarations,
    symbol_raw: u32,
    visited: &mut Vec<usize>,
    out_traits: &mut Vec<u32>,
) {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    for &item_handle in ast.root_item_handles() {
        let Some(item_sym) = syntax
            .resolved
            .item_symbol(&syntax.dense_index, item_handle)
        else {
            continue;
        };
        match ast.root_item(item_handle) {
            syntax_trees::item::Item::Trait(trait_def) if trait_def.is_boundary => {
                let matches_owner = item_sym.raw() == symbol_raw
                    || ast
                        .items
                        .state_signatures(trait_def.machines)
                        .iter()
                        .any(|&sig| {
                            syntax.resolved.boundary_member(sig).map(|sym| sym.raw())
                                == Some(symbol_raw)
                        });
                if matches_owner && !out_traits.contains(&item_sym.raw()) {
                    out_traits.push(item_sym.raw());
                }
            }
            syntax_trees::item::Item::Machine(callee_machine) if item_sym.raw() == symbol_raw => {
                collect_called_boundary_traits(declarations, callee_machine, visited, out_traits);
            }
            syntax_trees::item::Item::Trait(_)
            | syntax_trees::item::Item::Machine(_)
            | syntax_trees::item::Item::Data(_)
            | syntax_trees::item::Item::TypeAlias(_)
            | syntax_trees::item::Item::Domain(_)
            | syntax_trees::item::Item::Conformance(_)
            | syntax_trees::item::Item::Const(_)
            | syntax_trees::item::Item::Capability(_)
            | syntax_trees::item::Item::Measure(_)
            | syntax_trees::item::Item::Use(_)
            | syntax_trees::item::Item::Package(_) => {}
        }
    }
}

fn collect_traits_in_expression(
    declarations: &PackageDeclarations,
    handle: syntax_trees::expression::ExpressionHandle,
    visited: &mut Vec<usize>,
    out_traits: &mut Vec<u32>,
) {
    use syntax_trees::expression::ExpressionNode;
    if !handle.is_valid() {
        return;
    }
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    match ast.expressions.expression(handle) {
        ExpressionNode::Call(call) => {
            collect_traits_in_expression(declarations, call.receiver, visited, out_traits);
            collect_traits_in_expression(declarations, call.callee, visited, out_traits);
            for &arg in ast.expressions.expression_handles(call.arguments) {
                collect_traits_in_expression(declarations, arg, visited, out_traits);
            }
            for expression in [call.callee, call.receiver] {
                if expression.is_valid()
                    && let Some(sym) = syntax
                        .resolved
                        .expression_symbol(&syntax.dense_index, expression)
                {
                    record_boundary_trait_for_symbol(declarations, sym.raw(), visited, out_traits);
                }
            }
        }
        ExpressionNode::Binary(binary) => {
            collect_traits_in_expression(declarations, binary.left, visited, out_traits);
            collect_traits_in_expression(declarations, binary.right, visited, out_traits);
        }
        ExpressionNode::Unary(unary) => {
            collect_traits_in_expression(declarations, unary.operand, visited, out_traits);
        }
        ExpressionNode::Borrow(borrow) => {
            collect_traits_in_expression(declarations, borrow.target, visited, out_traits);
        }
        ExpressionNode::Cast(cast_handle) => {
            let cast = ast.expressions.cast(*cast_handle);
            collect_traits_in_expression(declarations, cast.value, visited, out_traits);
        }
        ExpressionNode::Member(member_handle) => {
            let member = ast.expressions.member(*member_handle);
            collect_traits_in_expression(declarations, member.receiver, visited, out_traits);
        }
        ExpressionNode::Indexed(indexed) => {
            collect_traits_in_expression(declarations, indexed.collection, visited, out_traits);
            collect_traits_in_expression(declarations, indexed.index, visited, out_traits);
        }
        ExpressionNode::Range(range) => {
            collect_traits_in_expression(declarations, range.start, visited, out_traits);
            collect_traits_in_expression(declarations, range.end, visited, out_traits);
        }
        ExpressionNode::Membership(membership_handle) => {
            let membership = ast.expressions.membership(*membership_handle);
            collect_traits_in_expression(declarations, membership.value, visited, out_traits);
        }
        ExpressionNode::Atomic(atomic) => {
            collect_traits_in_expression(declarations, atomic.value, visited, out_traits);
            collect_traits_in_expression(declarations, atomic.result, visited, out_traits);
        }
        ExpressionNode::ArrayLiteral(elements) => {
            for &el in ast.expressions.expression_handles(*elements) {
                collect_traits_in_expression(declarations, el, visited, out_traits);
            }
        }
        ExpressionNode::StructLiteral(literal_handle) => {
            let literal = ast.expressions.struct_literal(*literal_handle);
            for field in ast.expressions.struct_fields(literal.fields) {
                collect_traits_in_expression(declarations, field.value, visited, out_traits);
            }
        }
        ExpressionNode::Block(block) => {
            for &statement in ast.statements.block_statements(block.statements) {
                collect_traits_in_statement(declarations, statement, visited, out_traits);
            }
            collect_traits_in_expression(declarations, block.tail, visited, out_traits);
        }
        ExpressionNode::Match(match_expr) => {
            for &subject in ast.expressions.match_captures(*match_expr) {
                collect_traits_in_expression(
                    declarations,
                    ast.expressions.match_subject(subject).subject,
                    visited,
                    out_traits,
                );
            }
            for arm in ast.expressions.match_arms(match_expr.arms) {
                collect_traits_in_expression(declarations, arm.guard, visited, out_traits);
                collect_traits_in_expression(declarations, arm.value, visited, out_traits);
            }
        }
        ExpressionNode::SavedSubject(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::Name { .. }
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::String(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => {}
    }
}

fn synthesized_private_result(
    role: PackagePolicyCallableRole,
    declarations: &PackageDeclarations,
    files: &SourceMap,
    module: &TerminalModule,
    state: &syntax_trees::item::State,
    header: &MachineContract,
) -> Option<Vec<PackageReviewContractExpression>> {
    if role != PackagePolicyCallableRole::PrivateChecked || header.ensures.is_empty() {
        return None;
    }
    let mut expressions = Vec::with_capacity(header.ensures.len());
    for clause in &header.ensures {
        expressions.push(project_synthesized_proposition(
            declarations,
            files,
            module,
            state,
            header,
            &clause.proposition,
            0,
        )?);
    }
    Some(expressions)
}

fn project_synthesized_proposition(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    module: &TerminalModule,
    state: &syntax_trees::item::State,
    header: &MachineContract,
    proposition: &semantic_vocabulary::Proposition,
    depth: usize,
) -> Option<PackageReviewContractExpression> {
    use review_evidence::record::PackageReviewContractUnaryOperator;
    use semantic_vocabulary::Proposition;
    if depth > 64 {
        return None;
    }
    match proposition {
        Proposition::Truth => Some(PackageReviewContractExpression::Boolean(true)),
        Proposition::Falsehood => Some(PackageReviewContractExpression::Boolean(false)),
        Proposition::Conjunction(parts) => {
            let mut iter = parts.iter();
            let mut current = project_synthesized_proposition(
                declarations,
                files,
                module,
                state,
                header,
                iter.next()?,
                depth + 1,
            )?;
            for part in iter {
                let right = project_synthesized_proposition(
                    declarations,
                    files,
                    module,
                    state,
                    header,
                    part,
                    depth + 1,
                )?;
                current = PackageReviewContractExpression::Binary {
                    meaning: PackageReviewContractOperatorMeaning::Builtin,
                    operator: PackageReviewContractBinaryOperator::And,
                    left: Box::new(current),
                    right: Box::new(right),
                };
            }
            Some(current)
        }
        Proposition::Disjunction(parts) => {
            let mut iter = parts.iter();
            let mut current = project_synthesized_proposition(
                declarations,
                files,
                module,
                state,
                header,
                iter.next()?,
                depth + 1,
            )?;
            for part in iter {
                let right = project_synthesized_proposition(
                    declarations,
                    files,
                    module,
                    state,
                    header,
                    part,
                    depth + 1,
                )?;
                current = PackageReviewContractExpression::Binary {
                    meaning: PackageReviewContractOperatorMeaning::Builtin,
                    operator: PackageReviewContractBinaryOperator::Or,
                    left: Box::new(current),
                    right: Box::new(right),
                };
            }
            Some(current)
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            let premise_expression = project_synthesized_proposition(
                declarations,
                files,
                module,
                state,
                header,
                premise,
                depth + 1,
            )?;
            let negated = PackageReviewContractExpression::Unary {
                operator: PackageReviewContractUnaryOperator::LogicalNot,
                operand: Box::new(premise_expression),
            };
            if matches!(conclusion.as_ref(), Proposition::Falsehood) {
                return Some(negated);
            }
            let conclusion_expression = project_synthesized_proposition(
                declarations,
                files,
                module,
                state,
                header,
                conclusion,
                depth + 1,
            )?;
            Some(PackageReviewContractExpression::Binary {
                meaning: PackageReviewContractOperatorMeaning::Builtin,
                operator: PackageReviewContractBinaryOperator::Or,
                left: Box::new(negated),
                right: Box::new(conclusion_expression),
            })
        }
        Proposition::Equal(left, right)
        | Proposition::LessThan(left, right)
        | Proposition::LessOrEqual(left, right) => {
            let operator = match proposition {
                Proposition::Equal(..) => PackageReviewContractBinaryOperator::Equal,
                Proposition::LessThan(..) => PackageReviewContractBinaryOperator::Less,
                Proposition::LessOrEqual(..) => PackageReviewContractBinaryOperator::LessOrEqual,
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::Conjunction(_)
                | Proposition::Disjunction(_)
                | Proposition::Implication { .. }
                | Proposition::ContentConservation(_)
                | Proposition::FloatIntegerConversion(_)
                | Proposition::IeeeFloatIntegerExact { .. }
                | Proposition::IntegerIeeeFloatExact { .. }
                | Proposition::DeclarationIdentity(_)
                | Proposition::IsMere(_)
                | Proposition::Squash(_)
                | Proposition::Boxed(_)
                | Proposition::Universal { .. }
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => unreachable!(),
            };
            let left_expression = project_synthesized_scalar(
                declarations,
                files,
                module,
                state,
                header,
                left,
                depth + 1,
            )?;
            let right_expression = project_synthesized_scalar(
                declarations,
                files,
                module,
                state,
                header,
                right,
                depth + 1,
            )?;
            Some(PackageReviewContractExpression::Binary {
                meaning: PackageReviewContractOperatorMeaning::Builtin,
                operator,
                left: Box::new(left_expression),
                right: Box::new(right_expression),
            })
        }
        Proposition::StructuralCaseMembership { subject, case } => {
            let (subject_expr, st_id, ast_ref) = project_synthesized_place(
                declarations,
                files,
                module,
                state,
                header,
                subject.root(),
                subject.path(),
            )?;
            let declaration = module.structural_type(st_id)?;
            let cases = match &declaration.shape {
                terminal_psi::StructuralTypeShape::Sum { cases }
                | terminal_psi::StructuralTypeShape::Mixed { cases, .. }
                | terminal_psi::StructuralTypeShape::TargetSum { cases, .. } => cases.as_slice(),
                terminal_psi::StructuralTypeShape::Opaque
                | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
                | terminal_psi::StructuralTypeShape::Reference { .. }
                | terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
                | terminal_psi::StructuralTypeShape::ByteSequence(_)
                | terminal_psi::StructuralTypeShape::ElementView { .. }
                | terminal_psi::StructuralTypeShape::Record { .. }
                | terminal_psi::StructuralTypeShape::FixedArray { .. }
                | terminal_psi::StructuralTypeShape::AtomicCell(_)
                | terminal_psi::StructuralTypeShape::TypeParameter => return None,
            };
            let case_declaration = cases.iter().find(|candidate| candidate.id == *case)?;
            let case_name = module.identities.text(case_declaration.identity)?;
            let (data, _) = resolve_synthesized_data(declarations, ast_ref)?;
            let ast = &declarations.syntax.ast;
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
            Some(PackageReviewContractExpression::CaseMembership {
                subject: Box::new(subject_expr),
                case: case_identity,
            })
        }
        Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => None,
    }
}

fn runtime_to_source_parameter_index(
    syntax: &syntax_trees::SyntaxTrees,
    state: &syntax_trees::item::State,
    runtime_ordinal: usize,
) -> Option<u32> {
    let mut seen_runtime = 0usize;
    for (source_index, &handle) in syntax
        .items
        .state_parameters(state.parameters)
        .iter()
        .enumerate()
    {
        if syntax.items.state_parameter(handle).relevance != language_core::BindingRelevance::Erased
        {
            if seen_runtime == runtime_ordinal {
                return u32::try_from(source_index).ok();
            }
            seen_runtime += 1;
        }
    }
    None
}

fn project_synthesized_scalar(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    module: &TerminalModule,
    state: &syntax_trees::item::State,
    header: &MachineContract,
    term: &semantic_vocabulary::ScalarTerm,
    depth: usize,
) -> Option<PackageReviewContractExpression> {
    use review_evidence::record::PackageReviewContractUnaryOperator;
    use semantic_vocabulary::ScalarTerm;
    if depth > 64 {
        return None;
    }
    let ast = &declarations.syntax.ast;
    match term {
        ScalarTerm::Boolean(value) => Some(PackageReviewContractExpression::Boolean(*value)),
        ScalarTerm::Integer { value, .. } => {
            let text = match value {
                semantic_vocabulary::IntegerValue::Signed(number) => number.to_string(),
                semantic_vocabulary::IntegerValue::Unsigned(number) => number.to_string(),
            };
            Some(PackageReviewContractExpression::Integer(text))
        }
        ScalarTerm::Value { id, .. } => {
            if header
                .result
                .scalar()
                .is_some_and(|result| result.id == *id)
            {
                return Some(PackageReviewContractExpression::Result);
            }
            let scalar_index = header.parameters.iter().position(|param| param.id == *id)?;
            let mut seen_scalar = 0usize;
            for (runtime_ordinal, kind) in header.parameter_order.iter().enumerate() {
                if *kind == terminal_psi::BoundaryParameterKind::Scalar {
                    if seen_scalar == scalar_index {
                        let source_index =
                            runtime_to_source_parameter_index(ast, state, runtime_ordinal)?;
                        return Some(PackageReviewContractExpression::Parameter(source_index));
                    }
                    seen_scalar += 1;
                }
            }
            None
        }
        ScalarTerm::BooleanField { root, path, .. }
        | ScalarTerm::IntegerField { root, path, .. }
        | ScalarTerm::IeeeFloatField { root, path, .. } => {
            let (expr, _, _) =
                project_synthesized_place(declarations, files, module, state, header, *root, path)?;
            Some(expr)
        }
        ScalarTerm::BooleanNot { operand } => Some(PackageReviewContractExpression::Unary {
            operator: PackageReviewContractUnaryOperator::LogicalNot,
            operand: Box::new(project_synthesized_scalar(
                declarations,
                files,
                module,
                state,
                header,
                operand,
                depth + 1,
            )?),
        }),
        ScalarTerm::IntegerBitwiseNot { operand, .. } => {
            Some(PackageReviewContractExpression::Unary {
                operator: PackageReviewContractUnaryOperator::BitwiseNot,
                operand: Box::new(project_synthesized_scalar(
                    declarations,
                    files,
                    module,
                    state,
                    header,
                    operand,
                    depth + 1,
                )?),
            })
        }
        ScalarTerm::BooleanEqual { left, right }
        | ScalarTerm::IntegerEqual { left, right, .. }
        | ScalarTerm::IntegerLessThan { left, right, .. }
        | ScalarTerm::IntegerLessOrEqual { left, right, .. }
        | ScalarTerm::IntegerBitwiseAnd { left, right, .. }
        | ScalarTerm::IntegerBitwiseOr { left, right, .. }
        | ScalarTerm::IntegerBitwiseXor { left, right, .. } => {
            let operator = match term {
                ScalarTerm::BooleanEqual { .. } | ScalarTerm::IntegerEqual { .. } => {
                    PackageReviewContractBinaryOperator::Equal
                }
                ScalarTerm::IntegerLessThan { .. } => PackageReviewContractBinaryOperator::Less,
                ScalarTerm::IntegerLessOrEqual { .. } => {
                    PackageReviewContractBinaryOperator::LessOrEqual
                }
                ScalarTerm::IntegerBitwiseAnd { .. } => {
                    PackageReviewContractBinaryOperator::BitwiseAnd
                }
                ScalarTerm::IntegerBitwiseOr { .. } => {
                    PackageReviewContractBinaryOperator::BitwiseOr
                }
                ScalarTerm::IntegerBitwiseXor { .. } => {
                    PackageReviewContractBinaryOperator::BitwiseXor
                }
                ScalarTerm::DeclarationApplication { .. }
                | ScalarTerm::Application { .. }
                | ScalarTerm::StructuralRead { .. }
                | ScalarTerm::IeeeFloatLiteral(_)
                | ScalarTerm::Value { .. }
                | ScalarTerm::BooleanField { .. }
                | ScalarTerm::IntegerField { .. }
                | ScalarTerm::IeeeFloatField { .. }
                | ScalarTerm::ViewExtent { .. }
                | ScalarTerm::Boolean(_)
                | ScalarTerm::BooleanNot { .. }
                | ScalarTerm::IntegerBitwiseNot { .. }
                | ScalarTerm::IntegerWiden { .. }
                | ScalarTerm::IntegerExactCast { .. }
                | ScalarTerm::WrappingIntegerShiftLeft { .. }
                | ScalarTerm::WrappingIntegerShiftRight { .. }
                | ScalarTerm::ExactIntegerShiftLeft { .. }
                | ScalarTerm::ExactIntegerShiftRight { .. }
                | ScalarTerm::ExactIntegerAdd { .. }
                | ScalarTerm::ExactIntegerSubtract { .. }
                | ScalarTerm::ExactIntegerMultiply { .. }
                | ScalarTerm::ExactIntegerDivide { .. }
                | ScalarTerm::ExactIntegerRemainder { .. }
                | ScalarTerm::WrappingIntegerDivide { .. }
                | ScalarTerm::WrappingIntegerRemainder { .. }
                | ScalarTerm::SaturatingIntegerDivide { .. }
                | ScalarTerm::SaturatingIntegerRemainder { .. }
                | ScalarTerm::Integer { .. }
                | ScalarTerm::WrappingIntegerAdd { .. }
                | ScalarTerm::SaturatingIntegerAdd { .. }
                | ScalarTerm::WrappingIntegerSubtract { .. }
                | ScalarTerm::SaturatingIntegerSubtract { .. }
                | ScalarTerm::WrappingIntegerMultiply { .. }
                | ScalarTerm::SaturatingIntegerMultiply { .. }
                | ScalarTerm::ByteSequencePredicate { .. }
                | ScalarTerm::WideInteger { .. }
                | ScalarTerm::IeeeFloatBits { .. } => unreachable!(),
            };
            Some(PackageReviewContractExpression::Binary {
                meaning: PackageReviewContractOperatorMeaning::Builtin,
                operator,
                left: Box::new(project_synthesized_scalar(
                    declarations,
                    files,
                    module,
                    state,
                    header,
                    left,
                    depth + 1,
                )?),
                right: Box::new(project_synthesized_scalar(
                    declarations,
                    files,
                    module,
                    state,
                    header,
                    right,
                    depth + 1,
                )?),
            })
        }
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::IntegerWiden { .. }
        | ScalarTerm::IntegerExactCast { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerShiftLeft { .. }
        | ScalarTerm::ExactIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerAdd { .. }
        | ScalarTerm::ExactIntegerSubtract { .. }
        | ScalarTerm::ExactIntegerMultiply { .. }
        | ScalarTerm::ExactIntegerDivide { .. }
        | ScalarTerm::ExactIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerDivide { .. }
        | ScalarTerm::WrappingIntegerRemainder { .. }
        | ScalarTerm::SaturatingIntegerDivide { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => None,
    }
}

fn resolve_synthesized_data(
    declarations: &PackageDeclarations,
    mut reference: syntax_trees::types::TypeReferenceHandle,
) -> Option<(
    &syntax_trees::item::DataDefinition,
    Vec<syntax_trees::types::TypeReferenceHandle>,
)> {
    use syntax_trees::types::TypeReferenceNode;
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    for _ in 0..16 {
        match ast.type_references.type_reference(reference) {
            TypeReferenceNode::Constrained { base_type, .. } => {
                reference = *base_type;
                continue;
            }
            TypeReferenceNode::Reference { referee, .. } => {
                reference = *referee;
                continue;
            }
            TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::Generic { .. }
            | TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::Named(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => {}
        }
        let type_arguments = match ast.type_references.type_reference(reference) {
            TypeReferenceNode::Generic { arguments, .. } => ast
                .type_references
                .type_reference_handles(*arguments)
                .to_vec(),
            TypeReferenceNode::Reference { .. }
            | TypeReferenceNode::Constrained { .. }
            | TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::Named(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => Vec::new(),
        };
        let symbol = syntax
            .resolved
            .type_symbol(&syntax.dense_index, reference)?;
        let mut owners =
            ast.root_item_handles().iter().copied().filter(|&item| {
                syntax.resolved.item_symbol(&syntax.dense_index, item) == Some(symbol)
            });
        let (Some(item_handle), None) = (owners.next(), owners.next()) else {
            return None;
        };
        match ast.root_item(item_handle) {
            syntax_trees::item::Item::TypeAlias(alias) => {
                reference = alias.expansion;
                continue;
            }
            syntax_trees::item::Item::Data(data) => return Some((data, type_arguments)),
            syntax_trees::item::Item::Capability(_)
            | syntax_trees::item::Item::Conformance(_)
            | syntax_trees::item::Item::Const(_)
            | syntax_trees::item::Item::Domain(_)
            | syntax_trees::item::Item::Measure(_)
            | syntax_trees::item::Item::Package(_)
            | syntax_trees::item::Item::Use(_)
            | syntax_trees::item::Item::Machine(_)
            | syntax_trees::item::Item::Trait(_) => return None,
        }
    }
    None
}

fn project_synthesized_place(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    module: &TerminalModule,
    state: &syntax_trees::item::State,
    header: &MachineContract,
    root: semantic_vocabulary::PlaceId,
    path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
) -> Option<(
    PackageReviewContractExpression,
    semantic_vocabulary::StructuralTypeId,
    syntax_trees::types::TypeReferenceHandle,
)> {
    use semantic_vocabulary::CanonicalStructuralPathSegment;
    use syntax_trees::item::DataMember;
    use syntax_trees::types::TypeReferenceNode;
    let ast = &declarations.syntax.ast;
    let (mut current_expr, mut current_st_id, mut current_ast_ref) = if let Some(result) =
        header.result.structural()
        && result.place == root
    {
        (
            PackageReviewContractExpression::Result,
            result.structural_type,
            state.return_type,
        )
    } else {
        let struct_index = header
            .structural_parameters
            .iter()
            .position(|param| param.place == root)?;
        let mut seen_structural = 0usize;
        let mut found = None;
        for (runtime_ordinal, kind) in header.parameter_order.iter().enumerate() {
            if *kind == terminal_psi::BoundaryParameterKind::Structural {
                if seen_structural == struct_index {
                    let source_index =
                        runtime_to_source_parameter_index(ast, state, runtime_ordinal)?;
                    let parameter_handle = *ast
                        .items
                        .state_parameters(state.parameters)
                        .get(source_index as usize)?;
                    let param = ast.items.state_parameter(parameter_handle);
                    found = Some((
                        PackageReviewContractExpression::Parameter(source_index),
                        header.structural_parameters[struct_index].structural_type,
                        param.type_reference,
                    ));
                    break;
                }
                seen_structural += 1;
            }
        }
        found?
    };
    let mut pending_case: Option<(
        PackageReviewNominalIdentity,
        &[terminal_psi::StructuralFieldDeclaration],
        &syntax_trees::item::DataVariant,
        Vec<(String, syntax_trees::types::TypeReferenceHandle)>,
    )> = None;
    for segment in path {
        match segment {
            CanonicalStructuralPathSegment::Case(case_id) => {
                let decl = module.structural_type(current_st_id)?;
                let cases = match &decl.shape {
                    terminal_psi::StructuralTypeShape::Sum { cases }
                    | terminal_psi::StructuralTypeShape::Mixed { cases, .. }
                    | terminal_psi::StructuralTypeShape::TargetSum { cases, .. } => {
                        cases.as_slice()
                    }
                    terminal_psi::StructuralTypeShape::Opaque
                    | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
                    | terminal_psi::StructuralTypeShape::Reference { .. }
                    | terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
                    | terminal_psi::StructuralTypeShape::ByteSequence(_)
                    | terminal_psi::StructuralTypeShape::ElementView { .. }
                    | terminal_psi::StructuralTypeShape::Record { .. }
                    | terminal_psi::StructuralTypeShape::FixedArray { .. }
                    | terminal_psi::StructuralTypeShape::AtomicCell(_)
                    | terminal_psi::StructuralTypeShape::TypeParameter => return None,
                };
                let case_declaration = cases.iter().find(|candidate| candidate.id == *case_id)?;
                let case_name = module.identities.text(case_declaration.identity)?;
                let (data, type_arguments) =
                    resolve_synthesized_data(declarations, current_ast_ref)?;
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
                let variant = ast
                    .items
                    .data_members(data.members)
                    .iter()
                    .find_map(|member| match member {
                        DataMember::Variant(variant) if variant.name.as_str(ast) == case_name => {
                            Some(variant)
                        }
                        DataMember::Field(_) | DataMember::Variant(_) | DataMember::Retired(_) => {
                            None
                        }
                    })?;
                let subst = ast
                    .items
                    .type_parameters(data.type_parameters)
                    .iter()
                    .zip(type_arguments.iter())
                    .map(|(tp, &arg)| (tp.name.as_str(ast).to_owned(), arg))
                    .collect();
                pending_case = Some((
                    case_identity,
                    case_declaration.fields.as_slice(),
                    variant,
                    subst,
                ));
            }
            CanonicalStructuralPathSegment::Field(field_id) => {
                if let Some((case_identity, case_fields, variant, subst)) = pending_case.take() {
                    let field_declaration =
                        case_fields.iter().find(|field| field.id == *field_id)?;
                    let field_name = module.identities.text(field_declaration.identity)?;
                    let ast_field = ast
                        .items
                        .data_payload_fields(variant.payload)
                        .iter()
                        .find(|field| field.name.as_str(ast) == field_name)?;
                    let mut member = case_identity.clone();
                    member.path.push_str("::");
                    member.path.push_str(field_name);
                    current_expr = PackageReviewContractExpression::Member {
                        receiver: Box::new(current_expr),
                        member,
                        case_variant: Some(case_identity),
                    };
                    if let terminal_psi::StructuralFieldType::Structural(next_st) =
                        field_declaration.field_type
                    {
                        current_st_id = next_st;
                    }
                    let mut next_ref = ast_field.type_reference;
                    if let TypeReferenceNode::Named(ident) =
                        ast.type_references.type_reference(next_ref)
                        && let Some((_, substituted)) =
                            subst.iter().find(|(name, _)| name == ident.as_str(ast))
                    {
                        next_ref = *substituted;
                    }
                    current_ast_ref = next_ref;
                } else {
                    let decl = module.structural_type(current_st_id)?;
                    let fields = match &decl.shape {
                        terminal_psi::StructuralTypeShape::Record { fields, .. }
                        | terminal_psi::StructuralTypeShape::Mixed { fields, .. }
                        | terminal_psi::StructuralTypeShape::TargetSum { fields, .. } => {
                            fields.as_slice()
                        }
                        terminal_psi::StructuralTypeShape::Opaque
                        | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
                        | terminal_psi::StructuralTypeShape::Reference { .. }
                        | terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
                        | terminal_psi::StructuralTypeShape::ByteSequence(_)
                        | terminal_psi::StructuralTypeShape::ElementView { .. }
                        | terminal_psi::StructuralTypeShape::FixedArray { .. }
                        | terminal_psi::StructuralTypeShape::Sum { .. }
                        | terminal_psi::StructuralTypeShape::AtomicCell(_)
                        | terminal_psi::StructuralTypeShape::TypeParameter => return None,
                    };
                    let field_declaration = fields.iter().find(|field| field.id == *field_id)?;
                    let field_name = module.identities.text(field_declaration.identity)?;
                    let (data, type_arguments) =
                        resolve_synthesized_data(declarations, current_ast_ref)?;
                    let data_file = files
                        .file_at(data.name.source_span())
                        .filter(|file| files.source_is_selected(file.source_id))?;
                    let member_path = format!(
                        "{}::{}::{field_name}",
                        data_file.logical_filename().ok()?,
                        data.name.as_str(ast)
                    );
                    let member = super::declarations::nominal_identity_from_parts(
                        data_file,
                        &member_path,
                        files.toolchain_source_identities().ok()?,
                    )
                    .ok()?;
                    let ast_field = ast.items.data_members(data.members).iter().find_map(
                        |member| match member {
                            DataMember::Field(field) if field.name.as_str(ast) == field_name => {
                                Some(field)
                            }
                            DataMember::Field(_)
                            | DataMember::Variant(_)
                            | DataMember::Retired(_) => None,
                        },
                    )?;
                    current_expr = PackageReviewContractExpression::Member {
                        receiver: Box::new(current_expr),
                        member,
                        case_variant: None,
                    };
                    if let terminal_psi::StructuralFieldType::Structural(next_st) =
                        field_declaration.field_type
                    {
                        current_st_id = next_st;
                    }
                    let mut next_ref = ast_field.type_reference;
                    if let TypeReferenceNode::Named(ident) =
                        ast.type_references.type_reference(next_ref)
                    {
                        for (tp, &arg) in ast
                            .items
                            .type_parameters(data.type_parameters)
                            .iter()
                            .zip(type_arguments.iter())
                        {
                            if tp.name.as_str(ast) == ident.as_str(ast) {
                                next_ref = arg;
                                break;
                            }
                        }
                    }
                    current_ast_ref = next_ref;
                }
            }
            CanonicalStructuralPathSegment::FixedIndex(_)
            | CanonicalStructuralPathSegment::Referent => return None,
        }
    }
    if pending_case.is_some() {
        return None;
    }
    Some((current_expr, current_st_id, current_ast_ref))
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
            terminal_psi::UnoptimizedBehaviorOperation::Invocation { .. }
            | terminal_psi::UnoptimizedBehaviorOperation::BoundaryInvocation { .. }
            | terminal_psi::UnoptimizedBehaviorOperation::Crash { .. }
            | terminal_psi::UnoptimizedBehaviorOperation::NominalCleanup { .. } => None,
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
        .chain(
            body.call_formations
                .iter()
                .filter_map(|formation| formation.tail_callee),
        )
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
                        [owner_identity.as_ref(), field_identity.as_ref()],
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
                    None if regions.count == 0 => {
                        let ordinal = regions.count;
                        regions.count += 1;
                        ordinal
                    }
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
                // A closed bool<N> has the same scalar identity as boolN.
                // Its width is already checked, with no nominal owner to resolve.
                if syntax
                    .type_reference_type(reference)
                    .and_then(|ty| syntax.typed.type_pool.row(ty))
                    .and_then(|row| row.boolean_width())
                    .is_some()
                {
                    return declared_type(
                        self.declarations,
                        self.files,
                        reference,
                        regions.public_owner,
                    );
                }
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
                        .all(|parameter| {
                            matches!(
                                parameter.kind,
                                TypeParameterKind::Type | TypeParameterKind::SomeType
                            )
                        })
                {
                    let data_params = syntax.ast.items.type_parameters(data.type_parameters);
                    let arguments = syntax
                        .ast
                        .type_references
                        .type_reference_handles(*arguments);
                    let public_param_count = data_params
                        .iter()
                        .filter(|parameter| !matches!(parameter.kind, TypeParameterKind::SomeType))
                        .count();
                    let includes_some_openings = arguments.len() == data_params.len();
                    let omits_some_openings = arguments.len() == public_param_count;
                    if (!lifetime_arguments.is_empty()
                        && data.lifetime_parameters.len() != lifetime_arguments.len())
                        || (!includes_some_openings && !omits_some_openings)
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
                    let mut argument_cursor = 0usize;
                    for parameter in data_params {
                        match parameter.kind {
                            TypeParameterKind::SomeType => {
                                if includes_some_openings {
                                    let argument = arguments[argument_cursor];
                                    argument_cursor += 1;
                                    if !matches!(
                                        syntax.ast.type_references.type_reference(argument),
                                        TypeReferenceNode::SomeOpening(_)
                                    ) {
                                        return Err(unavailable(
                                            "the signature constructor arguments",
                                        ));
                                    }
                                }
                            }
                            TypeParameterKind::Type => {
                                let argument = arguments[argument_cursor];
                                argument_cursor += 1;
                                if matches!(
                                    syntax.ast.type_references.type_reference(argument),
                                    TypeReferenceNode::SomeOpening(_)
                                ) {
                                    return Err(unavailable("the signature constructor arguments"));
                                }
                                parts.push(self.signature_type(
                                    argument,
                                    regions,
                                    result,
                                    depth + 1,
                                )?);
                            }
                            TypeParameterKind::Const { .. }
                            | TypeParameterKind::Value { .. }
                            | TypeParameterKind::Implementation
                            | TypeParameterKind::Proof { .. }
                            | TypeParameterKind::Machine { .. }
                            | TypeParameterKind::Proposition { .. } => {
                                return Err(unavailable("the signature constructor arguments"));
                            }
                        }
                    }
                    if parts.len() == 1 {
                        Ok(compound(TypeForm::Named, parts))
                    } else {
                        Ok(compound(TypeForm::Generic, parts))
                    }
                } else {
                    declared_type(
                        self.declarations,
                        self.files,
                        reference,
                        regions.public_owner,
                    )
                }
            }
            TypeReferenceNode::Constrained { .. }
            | TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::Named(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => declared_type(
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
            let requirement = Box::from(
                syntax
                    .ast
                    .items
                    .state_signature(sig_handle)
                    .name
                    .as_str(&syntax.ast),
            );
            Some(DecodedCanonicalConstValue::StaticCallable {
                declaration: nominal.into(),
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
                            declaration: nominal.into(),
                            application: None,
                            requirement: None,
                        })
                    }
                    Item::Capability(_)
                    | Item::Conformance(_)
                    | Item::Const(_)
                    | Item::Data(_)
                    | Item::Domain(_)
                    | Item::Measure(_)
                    | Item::Package(_)
                    | Item::Use(_)
                    | Item::Trait(_)
                    | Item::TypeAlias(_) => None,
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
                    if data.generic_instance.is_none()
                        && syntax
                            .ast
                            .items
                            .type_parameters(data.type_parameters)
                            .iter()
                            .all(|param| {
                                matches!(
                                    param.kind,
                                    syntax_trees::item::TypeParameterKind::SomeType
                                )
                            }) =>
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
                Item::Capability(_)
                | Item::Conformance(_)
                | Item::Const(_)
                | Item::Data(_)
                | Item::Domain(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Use(_)
                | Item::Machine(_)
                | Item::Trait(_) => return Err(unavailable("the applied signature type")),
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
            for (ordinal, constraint) in syntax
                .ast
                .type_references
                .constraints(*constraints)
                .iter()
                .enumerate()
            {
                let symbol = if let Some(symbol) =
                    syntax
                        .resolved
                        .constraint_domain(&syntax.dense_index, constrained, ordinal)
                {
                    symbol
                } else {
                    let peel_ref_handle = |mut handle: syntax_trees::types::TypeReferenceHandle| {
                        while let syntax_trees::types::TypeReferenceNode::Reference {
                            referee,
                            ..
                        } = syntax.ast.type_references.type_reference(handle)
                        {
                            handle = *referee;
                        }
                        handle
                    };
                    let subject_carrier = syntax
                        .type_reference_type(*base_type)
                        .map(|ty| syntax.typed.type_pool.peel_references(ty));
                    let subject_nominal = syntax
                        .resolved
                        .type_symbol(&syntax.dense_index, peel_ref_handle(*base_type));
                    if subject_carrier.is_none() && subject_nominal.is_none() {
                        return Err(unavailable(format!(
                            "a resolved domain constraint `{}` in `{owner}`",
                            constraint.name.as_str(&syntax.ast)
                        )));
                    }
                    let lookup_name = constraint
                        .name
                        .as_str(&syntax.ast)
                        .rsplit("::")
                        .next()
                        .unwrap_or_default();
                    let mut domain_matches = syntax
                        .ast
                        .root_item_handles()
                        .iter()
                        .copied()
                        .filter_map(|handle| {
                            let Item::Domain(candidate) = syntax.ast.root_item(handle) else {
                                return None;
                            };
                            let sym = syntax.resolved.item_symbol(&syntax.dense_index, handle)?;
                            let target_carrier = syntax
                                .type_reference_type(candidate.target_type)
                                .map(|ty| syntax.typed.type_pool.peel_references(ty));
                            let target_nominal = syntax.resolved.type_symbol(
                                &syntax.dense_index,
                                peel_ref_handle(candidate.target_type),
                            );
                            let carrier_matches = (subject_carrier.is_some()
                                && (target_carrier == subject_carrier
                                    || subject_carrier.and_then(|carrier| {
                                        declarations.authenticated_layout_subject(files, carrier)
                                    }) == target_carrier))
                                || (subject_nominal.is_some() && target_nominal == subject_nominal);
                            if carrier_matches
                                && (candidate.name.as_str(&syntax.ast) == lookup_name
                                    || syntax.resolved.domain_named(sym.raw(), lookup_name))
                            {
                                Some(sym)
                            } else {
                                None
                            }
                        });
                    match (domain_matches.next(), domain_matches.next()) {
                        (Some(sym), None) => sym,
                        _ => {
                            return Err(unavailable(format!(
                                "a resolved domain constraint `{}` in `{owner}`",
                                constraint.name.as_str(&syntax.ast)
                            )));
                        }
                    }
                };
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
                        "private domain `{}` in the public type of `{owner}`",
                        domain.name.as_str(&syntax.ast)
                    )));
                }
            }
            constrained = *base_type;
        }
    }
    if let Some(owner) = public_owner
        && let syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } =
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
        if let (Some(handle), None) = (matches.next(), matches.next()) {
            match syntax.ast.root_item(handle) {
                Item::Conformance(conformance) => {
                    let name = conformance
                        .alias
                        .as_ref()
                        .unwrap_or(&conformance.trait_name);
                    let _ = signature_nominal(
                        declarations,
                        files,
                        name,
                        conformance.is_public,
                        Some(owner),
                    )?;
                }
                Item::Data(data) => {
                    let _ = signature_nominal(
                        declarations,
                        files,
                        &data.name,
                        data.is_public,
                        Some(owner),
                    )?;
                }
                Item::TypeAlias(alias) => {
                    let _ = signature_nominal(
                        declarations,
                        files,
                        &alias.name,
                        alias.is_public,
                        Some(owner),
                    )?;
                }
                Item::Capability(_)
                | Item::Const(_)
                | Item::Domain(_)
                | Item::Machine(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Trait(_)
                | Item::Use(_) => {}
            }
        }
        for &arg_handle in syntax
            .ast
            .type_references
            .type_reference_handles(*arguments)
        {
            check_variant_argument_visibility(declarations, files, arg_handle, owner, 0)?;
        }
    }
    declarations
        .signature_type(files, reference)
        .map_err(unavailable)
}

fn check_variant_argument_visibility(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    reference: syntax_trees::types::TypeReferenceHandle,
    public_owner: &str,
    depth: usize,
) -> Result<(), Vec<Diagnostic>> {
    if depth > 32 {
        return Err(unavailable("a bounded generic argument type"));
    }
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    if let Some(arg_symbol) = syntax.resolved.type_symbol(&syntax.dense_index, reference)
        && let Some((enum_owner, _)) = syntax.resolved.variant_owner(arg_symbol)
    {
        let mut enum_matches = ast.root_item_handles().iter().copied().filter(|&handle| {
            syntax.resolved.item_symbol(&syntax.dense_index, handle) == Some(enum_owner)
        });
        if let (Some(enum_handle), None) = (enum_matches.next(), enum_matches.next())
            && let syntax_trees::item::Item::Data(data) = ast.root_item(enum_handle)
        {
            let _ = signature_nominal(
                declarations,
                files,
                &data.name,
                data.is_public,
                Some(public_owner),
            )?;
        }
        return Ok(());
    }
    match ast.type_references.type_reference(reference) {
        syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } => {
            for &child in ast.type_references.type_reference_handles(*arguments) {
                check_variant_argument_visibility(
                    declarations,
                    files,
                    child,
                    public_owner,
                    depth + 1,
                )?;
            }
        }
        syntax_trees::types::TypeReferenceNode::Reference { referee, .. } => {
            check_variant_argument_visibility(
                declarations,
                files,
                *referee,
                public_owner,
                depth + 1,
            )?;
        }
        syntax_trees::types::TypeReferenceNode::Slice { element_type }
        | syntax_trees::types::TypeReferenceNode::FixedArray { element_type, .. } => {
            check_variant_argument_visibility(
                declarations,
                files,
                *element_type,
                public_owner,
                depth + 1,
            )?;
        }
        syntax_trees::types::TypeReferenceNode::Constrained { base_type, .. } => {
            check_variant_argument_visibility(
                declarations,
                files,
                *base_type,
                public_owner,
                depth + 1,
            )?;
        }
        syntax_trees::types::TypeReferenceNode::Named(_)
        | syntax_trees::types::TypeReferenceNode::StaticSelection(_)
        | syntax_trees::types::TypeReferenceNode::ConstructorCarrier(_)
        | syntax_trees::types::TypeReferenceNode::Callable { .. }
        | syntax_trees::types::TypeReferenceNode::ConstExpression(_)
        | syntax_trees::types::TypeReferenceNode::SomeOpening(_)
        | syntax_trees::types::TypeReferenceNode::Unit => {}
    }
    Ok(())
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
        source_admission::SourceOrigin::User | source_admission::SourceOrigin::ToolchainLibrary => {
            format!("{}::{local}", file.logical_filename().map_err(unavailable)?)
        }
    };
    Ok(compound(
        NameForm::Nominal,
        [owner, atom(Label::Path, &path)],
    ))
}
