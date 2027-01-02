// Machine and state-signature contract lowering, diagnostic clause-text alignment, and domain-qualified name formatting.

use super::*;

#[derive(Clone, Copy)]
pub(crate) struct MachineContractTarget<'a> {
    pub machine_id: MachineId,
    pub conformance: Option<syntax_trees::item::ItemHandle>,
    pub spec_type_args: &'a [u32],
    pub machine_decl: &'a Machine,
    pub state: Option<&'a State>,
    pub equation_index: Option<usize>,
}

pub(crate) type MachineContractOutput = (
    Vec<(MachineId, terminal_check_tables::program::ClauseCall)>,
    Vec<crate::ClauseText>,
    Vec<crate::ClauseText>,
);

pub(crate) fn lower_machine_contracts(
    context: &mut SideTableContext<'_>,
    signatures: Option<&arena::IdTable<MachineId, Signature>>,
    target: MachineContractTarget<'_>,
    signature: &mut Signature,
) -> Checked<()> {
    let machine_id = target.machine_id;
    let mut contract_context = super::ContractContext::Mutable(context);
    let Some((clause_calls, aligned_requires_texts, aligned_ensures_texts)) =
        lower_machine_contracts_inner(&mut contract_context, signatures, target, signature)?
    else {
        return Ok(());
    };
    let super::ContractContext::Mutable(context) = contract_context else {
        unreachable!("mutable contract context");
    };
    context.clause_calls.extend(clause_calls);
    if !aligned_requires_texts.is_empty() || !aligned_ensures_texts.is_empty() {
        context.set_machine_contract_texts(
            machine_id,
            aligned_requires_texts,
            aligned_ensures_texts,
        );
    }
    Ok(())
}

pub(crate) fn lower_machine_contracts_read_only(
    context: &SideTableContext<'_>,
    signatures: Option<&arena::IdTable<MachineId, Signature>>,
    target: MachineContractTarget<'_>,
    signature: &mut Signature,
) -> Checked<Option<MachineContractOutput>> {
    let mut contract_context = super::ContractContext::ReadOnly {
        context,
        needs_serial: false,
    };
    lower_machine_contracts_inner(&mut contract_context, signatures, target, signature)
}

fn lower_machine_contracts_inner(
    context: &mut super::ContractContext<'_, '_>,
    signatures: Option<&arena::IdTable<MachineId, Signature>>,
    target: MachineContractTarget<'_>,
    signature: &mut Signature,
) -> Checked<Option<MachineContractOutput>> {
    let MachineContractTarget {
        machine_id,
        conformance,
        spec_type_args,
        machine_decl,
        state,
        equation_index: target_equation_index,
    } = target;
    let enclosing_conf_type_params = enclosing_conformance_type_parameters(context, machine_decl);
    let has_type_params = super::super::declarations::needs_static_arguments(context, machine_decl)
        || enclosing_conf_type_params.is_some_and(|params| !params.is_empty());
    if has_type_params && spec_type_args.is_empty() && context.open_callback_binders.is_empty() {
        return Ok(Some((Vec::new(), Vec::new(), Vec::new())));
    }
    let mut contracts: Vec<CapabilityContract> = context
        .syntax
        .items
        .capability_contracts(machine_decl.contracts)
        .to_vec();
    if let Some(state_node) = state {
        contracts.extend(
            context
                .syntax
                .items
                .capability_contracts(state_node.contracts)
                .iter()
                .cloned(),
        );
    }
    let has_param_or_return_domains = state.is_some_and(|state_node| {
        context
            .syntax
            .items
            .state_parameters(state_node.parameters)
            .iter()
            .any(|&param_handle| {
                let param = context.syntax.items.state_parameter(param_handle);
                type_reference_has_non_policy_domain(context, param.type_reference)
            })
            || (state_node.return_type.is_valid()
                && type_reference_has_non_policy_domain(context, state_node.return_type))
    });
    let equation_index = target_equation_index.or_else(|| {
        context
            .machine_plan(machine_id)
            .and_then(|plan| match plan.source {
                crate::side_table_lowering::context::MachineSource::MathematicalEquation {
                    index,
                } => Some(index),
                crate::side_table_lowering::context::MachineSource::Item(_)
                | crate::side_table_lowering::context::MachineSource::ConformanceMember {
                    ..
                }
                | crate::side_table_lowering::context::MachineSource::TraitDefault { .. } => None,
            })
    });
    let has_satisfies = !machine_decl.satisfies.is_empty() || enclosing_conf_type_params.is_some();
    if contracts.is_empty()
        && !has_param_or_return_domains
        && !has_satisfies
        && equation_index.is_none()
        && !indexed_signature(context, signature)
    {
        maybe_synthesize_pure_boolean_literal_ensures(
            context,
            machine_id,
            spec_type_args,
            machine_decl,
            state,
            signature,
        )?;
        return Ok(Some((Vec::new(), Vec::new(), Vec::new())));
    }
    // Generic machines with contracts, domains, or trait inheritance invoke
    // downstream helpers that read `context.active_type_parameters`, so defer
    // those to deterministic serial lowering with active parameters installed.
    if context.is_read_only() && !spec_type_args.is_empty() {
        return Ok(None);
    }

    let mut requires_scope =
        ClauseScope::from_signature(context, machine_id, spec_type_args, state, signature, false);
    let mut ensures_scope =
        ClauseScope::from_signature(context, machine_id, spec_type_args, state, signature, true);
    requires_scope.conformance = conformance;
    ensures_scope.conformance = conformance;
    if state.is_some() {
        for type_param in context
            .syntax
            .items
            .type_parameters(machine_decl.type_parameters)
        {
            if matches!(type_param.kind, TypeParameterKind::Value { .. })
                && !is_theorem_type_parameter(context, type_param)
            {
                let name: Arc<str> = Arc::from(type_param.name.as_str(context.syntax));
                requires_scope.push_formal_name(name.clone());
                ensures_scope.push_formal_name(name);
            }
        }
    }
    ensures_scope.is_boundary_ensures =
        machine_decl.boundary || is_float_meaning_wrapper(context, machine_decl, state);
    if let Some(conf_params) = enclosing_conf_type_params {
        let conf_param_count = context.syntax.items.type_parameters(conf_params).len();
        let conf_args = &spec_type_args[..spec_type_args.len().min(conf_param_count)];
        let machine_args = spec_type_args.get(conf_param_count..).unwrap_or(&[]);
        let conf_const = const_bindings_from_type_params(context, conf_params, conf_args);
        let conf_composite =
            composite_const_bindings_from_type_params(context, conf_params, conf_args);
        let conf_types = type_param_bindings_from_type_params(context, conf_params, conf_args);
        requires_scope.const_bindings.extend(conf_const.clone());
        ensures_scope.const_bindings.extend(conf_const);
        requires_scope
            .composite_const_bindings
            .extend(conf_composite.clone());
        ensures_scope
            .composite_const_bindings
            .extend(conf_composite);
        requires_scope
            .type_param_bindings
            .extend(conf_types.clone());
        ensures_scope.type_param_bindings.extend(conf_types);
        let const_bindings =
            const_bindings_from_type_params(context, machine_decl.type_parameters, machine_args);
        let composite_bindings = composite_const_bindings_from_type_params(
            context,
            machine_decl.type_parameters,
            machine_args,
        );
        let type_param_bindings = type_param_bindings_from_type_params(
            context,
            machine_decl.type_parameters,
            machine_args,
        );
        requires_scope.const_bindings.extend(const_bindings.clone());
        ensures_scope.const_bindings.extend(const_bindings);
        requires_scope
            .composite_const_bindings
            .extend(composite_bindings.clone());
        ensures_scope
            .composite_const_bindings
            .extend(composite_bindings);
        requires_scope
            .type_param_bindings
            .extend(type_param_bindings.clone());
        ensures_scope
            .type_param_bindings
            .extend(type_param_bindings);
    } else {
        let effective_type_params = if machine_decl.type_parameters.is_empty()
            && !spec_type_args.is_empty()
        {
            let target_span = machine_decl.name.source_span();
            fn find_enclosing_type_params(
                syntax: &syntax_trees::SyntaxTrees,
                machine: &syntax_trees::item::Machine,
                target_span: source_text::SourceSpan,
            ) -> Option<arena::HandleSpan<syntax_trees::item::TypeParameter>> {
                for nested in machine.nested_machines.handles() {
                    if let Item::Machine(child) = syntax.items.item(nested) {
                        if child.name.source_span() == target_span {
                            return Some(machine.type_parameters);
                        }
                        if let Some(found) = find_enclosing_type_params(syntax, child, target_span)
                        {
                            return if !found.is_empty() {
                                Some(found)
                            } else {
                                Some(machine.type_parameters)
                            };
                        }
                    }
                }
                None
            }
            context
                .syntax
                .roots
                .items
                .iter()
                .find_map(|&root_handle| {
                    let Item::Machine(root_m) = context.syntax.items.item(root_handle) else {
                        return None;
                    };
                    if root_m.type_parameters.is_empty() {
                        return None;
                    }
                    find_enclosing_type_params(context.syntax, root_m, target_span)
                })
                .unwrap_or(machine_decl.type_parameters)
        } else {
            machine_decl.type_parameters
        };
        let const_bindings =
            const_bindings_from_type_params(context, effective_type_params, spec_type_args);
        let composite_bindings = composite_const_bindings_from_type_params(
            context,
            effective_type_params,
            spec_type_args,
        );
        let type_param_bindings =
            type_param_bindings_from_type_params(context, effective_type_params, spec_type_args);
        requires_scope.const_bindings.extend(const_bindings.clone());
        ensures_scope.const_bindings.extend(const_bindings);
        requires_scope
            .composite_const_bindings
            .extend(composite_bindings.clone());
        ensures_scope
            .composite_const_bindings
            .extend(composite_bindings);
        requires_scope
            .type_param_bindings
            .extend(type_param_bindings.clone());
        ensures_scope
            .type_param_bindings
            .extend(type_param_bindings);
    }

    let mut requires_clauses = Vec::new();
    let mut ensures_clauses = Vec::new();
    if indexed_signature(context, signature)
        && let Some(header) = state
    {
        bind_signature_indices(
            context,
            context
                .syntax
                .items
                .state_parameters(header.parameters)
                .iter()
                .map(|&handle| context.syntax.items.state_parameter(handle).type_reference),
            header.return_type,
            &requires_scope,
            &ensures_scope,
            &mut requires_clauses,
            &mut ensures_clauses,
        )?;
    }
    let mut authored_crash_routes: Vec<terminal_psi::CrashRouteBucket> = Vec::new();

    if let Some(state_node) = state {
        for (position, &param_handle) in context
            .syntax
            .items
            .state_parameters(state_node.parameters)
            .iter()
            .enumerate()
        {
            let param = context.syntax.items.state_parameter(param_handle);
            expand_formal_domain_predicates(
                context,
                &requires_scope,
                position,
                param.type_reference,
                signature,
                &mut requires_clauses,
                &mut ensures_clauses,
            )?;
        }
        if state_node.return_type.is_valid() {
            expand_result_domain_predicates(
                context,
                &ensures_scope,
                state_node.return_type,
                signature.result,
                &mut ensures_clauses,
            )?;
        }
    }

    let mut ensures_texts = Vec::new();
    if !machine_decl.satisfies.is_empty() {
        inherit_satisfies_trait_contracts(
            context,
            machine_id,
            machine_decl,
            &requires_scope,
            &ensures_scope,
            signature,
            &mut requires_clauses,
            &mut ensures_clauses,
            &mut ensures_texts,
            &mut authored_crash_routes,
        )?;

        if context.needs_serial() {
            return Ok(None);
        }
    }
    inherit_enclosing_conformance_trait_contracts(
        context,
        machine_id,
        conformance,
        machine_decl,
        &requires_scope,
        &ensures_scope,
        signature,
        &mut requires_clauses,
        &mut ensures_clauses,
        &mut ensures_texts,
        &mut authored_crash_routes,
    )?;
    if context.needs_serial() {
        return Ok(None);
    }

    let evidence_bindings: Vec<(String, String)> = if !spec_type_args.is_empty() {
        context
            .syntax
            .items
            .type_parameters(machine_decl.type_parameters)
            .iter()
            .zip(spec_type_args.iter())
            .filter_map(|(param, &raw_arg)| {
                let TypeParameterKind::Const { type_reference } = param.kind else {
                    return None;
                };
                let item_handle = context.service_implementation(raw_arg, type_reference)?;
                let Item::Conformance(conf) = context.syntax.items.item(item_handle) else {
                    return None;
                };
                let bound_name = conf.alias.as_ref()?.as_str(context.syntax).to_owned();
                Some((param.name.as_str(context.syntax).to_owned(), bound_name))
            })
            .collect()
    } else {
        Vec::new()
    };

    let mut requires_texts: Vec<Option<crate::ClauseText>> = vec![None; requires_clauses.len()];
    ensures_texts.resize(ensures_clauses.len(), None);

    let mut clause_calls = Vec::new();
    requires_scope.premises = requires_clauses.clone();
    requires_scope.at_completion = false;
    requires_scope.collects_clause_calls = true;
    ensures_scope.at_completion = true;

    let direct_citation =
        super::super::structural_laws::is_direct_proof_citation(context, machine_decl);
    for contract in contracts {
        if direct_citation && contract.kind == CapabilityContractKind::Ensures {
            continue;
        }
        let facts: Vec<ProofFact> = context.syntax.items.proof_facts(contract.facts).to_vec();
        match contract.kind {
            CapabilityContractKind::Requires => {
                for fact in facts {
                    if let ProofFact::Expression(expression_handle) = fact {
                        super::collect_contract_layout_queries(
                            context,
                            machine_id,
                            spec_type_args,
                            &requires_scope.type_param_bindings,
                            expression_handle,
                            &mut requires_scope.layout_queries,
                        )?;
                        if context.needs_serial() {
                            return Ok(None);
                        }
                    }
                    let before = requires_clauses.len();
                    let req_formal_names = requires_scope.formal_names_vec();
                    let mut rendered = clause_text_from_proof_fact(
                        context.syntax,
                        &req_formal_names,
                        &requires_scope.const_bindings,
                        &evidence_bindings,
                        false,
                        &fact,
                    );
                    let expression = match &fact {
                        ProofFact::Expression(handle) => Some(*handle),
                        _ => None,
                    };
                    lower_signature_fact(
                        context,
                        &requires_scope,
                        fact.clone(),
                        signature,
                        false,
                        &mut requires_clauses,
                    )?;
                    if context.needs_serial() {
                        return Ok(None);
                    }
                    collect_clause_calls_in_fact(
                        context,
                        &requires_scope,
                        &fact,
                        &mut clause_calls,
                    )?;
                    requires_scope
                        .premises
                        .extend_from_slice(&requires_clauses[before..]);
                    if matches!(&requires_clauses[before..], [Proposition::Falsehood])
                        && let Some(reason) =
                            type_equation_mismatch(context, &requires_scope, &fact)
                    {
                        rendered.set_literal(&reason);
                    }

                    if requires_clauses[before..].contains(&Proposition::Falsehood)
                        && let Some(expression) = expression
                        && conflicting_constructor_constants(context, &requires_scope, expression)
                    {
                        rendered.push_text(
                            " (this type equation has conflicting constructor constants)",
                        );
                    }
                    requires_texts.resize(requires_clauses.len(), None);
                    for slot in &mut requires_texts[before..] {
                        *slot = Some(rendered.clone());
                    }
                }
            }
            CapabilityContractKind::Ensures => {
                ensures_scope.premises.clear();
                ensures_scope.premises.extend_from_slice(&requires_clauses);
                ensures_scope.premises.extend_from_slice(&ensures_clauses);
                let ens_formal_names = ensures_scope.formal_names_vec();
                for fact in facts {
                    if let ProofFact::Expression(expression_handle) = fact {
                        super::collect_contract_layout_queries(
                            context,
                            machine_id,
                            spec_type_args,
                            &ensures_scope.type_param_bindings,
                            expression_handle,
                            &mut ensures_scope.layout_queries,
                        )?;
                        if context.needs_serial() {
                            return Ok(None);
                        }
                    }
                    let before = ensures_clauses.len();
                    let rendered = clause_text_from_proof_fact(
                        context.syntax,
                        &ens_formal_names,
                        &ensures_scope.const_bindings,
                        &evidence_bindings,
                        true,
                        &fact,
                    );
                    lower_signature_fact(
                        context,
                        &ensures_scope,
                        fact.clone(),
                        signature,
                        true,
                        &mut ensures_clauses,
                    )?;
                    if context.needs_serial() {
                        return Ok(None);
                    }
                    collect_clause_calls_in_fact(
                        context,
                        &ensures_scope,
                        &fact,
                        &mut clause_calls,
                    )?;
                    ensures_scope
                        .premises
                        .extend_from_slice(&ensures_clauses[before..]);
                    ensures_texts.resize(ensures_clauses.len(), None);
                    for slot in &mut ensures_texts[before..] {
                        *slot = Some(rendered.clone());
                    }
                }
            }
            CapabilityContractKind::Crashes {
                cause, modality, ..
            } => {
                if modality == language_core::OperationalModality::Must {
                    signature.operational.must_crash = true;
                } else if facts.is_empty()
                    && !machine_decl.is_public
                    && !machine_decl.boundary
                    && can_narrow_generic_callback_crash(context, &requires_scope, state, cause)
                {
                    continue;
                }
                if !facts.is_empty() {
                    let mut guard_clauses = Vec::new();
                    for fact in facts {
                        lower_proof_fact(context, &requires_scope, fact, &mut guard_clauses)?;
                    }
                    let guard = crash_guard_from_clauses(guard_clauses, machine_id)?;
                    push_crash_route(&mut authored_crash_routes, cause, guard);
                } else {
                    push_crash_route(
                        &mut authored_crash_routes,
                        cause,
                        terminal_psi::CrashRouteGuard::Truth,
                    );
                }
            }
            CapabilityContractKind::EnsuresForResultCase { result_case } => {
                let ens_formal_names = ensures_scope.formal_names_vec();
                lower_result_case_clauses(
                    context,
                    machine_id,
                    &ensures_scope,
                    result_case,
                    facts,
                    &mut ensures_clauses,
                    |fact, count| {
                        let rendered = clause_text_from_proof_fact(
                            context.syntax,
                            &ens_formal_names,
                            &ensures_scope.const_bindings,
                            &evidence_bindings,
                            true,
                            fact,
                        );
                        ensures_texts.resize(count, Some(rendered));
                    },
                )?;
            }
            CapabilityContractKind::CallbackDelegation { .. } => {}
        }
    }

    if machine_decl.boundary && !spec_type_args.is_empty() {
        let mut all_contracts: Vec<CapabilityContract> = context
            .syntax
            .items
            .capability_contracts(machine_decl.contracts)
            .to_vec();
        if let Some(state_node) = state {
            all_contracts.extend(
                context
                    .syntax
                    .items
                    .capability_contracts(state_node.contracts)
                    .iter()
                    .cloned(),
            );
        }
        let type_param_names: Vec<&str> = context
            .syntax
            .items
            .type_parameters(machine_decl.type_parameters)
            .iter()
            .map(|param| param.name.as_str(context.syntax))
            .collect();
        let Some(mutable_context) = context.as_mut_or_defer() else {
            return Ok(None);
        };
        mutable_context.last_boundary_delegation = apply_boundary_delegations(
            mutable_context,
            BoundaryDelegationContext {
                signatures,
                type_param_names: &type_param_names,
                type_args: spec_type_args,
                contracts: &all_contracts,
            },
            &requires_scope,
            signature,
            &mut authored_crash_routes,
        )?;
    }

    if !authored_crash_routes.is_empty() {
        authored_crash_routes.sort_by_key(|bucket| bucket.cause);
        signature.crashes = crate::body::CrashCeiling::Authored(authored_crash_routes);
    }

    if let Some(eq_index) = equation_index {
        let equation = &context.equations[eq_index];
        let param_count = context
            .syntax
            .items
            .mathematical_parameters(
                context
                    .syntax
                    .root_mathematical_definition(equation.definition)
                    .parameters,
            )
            .len();
        for param_index in 0..param_count {
            if let Some((left, right)) =
                context.erased_equation_identity_endpoints(eq_index, param_index)
            {
                let equality = lower_binary_comparison(
                    context,
                    &requires_scope,
                    BinaryOperator::Equal,
                    left,
                    right,
                )?;
                requires_clauses.push(equality);
            }
        }
    }
    // `crate::canonical::clauses` sorts and merges duplicate propositions, so we
    // re-align authored diagnostic texts by matching each canonical clause back
    // to its pre-canonicalized position.
    let mut aligned_requires_texts = Vec::new();
    if !requires_clauses.is_empty() {
        let authored_requires = requires_clauses.clone();
        signature.requires = std::sync::Arc::from(crate::canonical::clauses(
            requires_clauses,
            crate::canonical::Repeated::Merge,
            machine_id,
        )?);
        if requires_texts.iter().any(Option::is_some) {
            aligned_requires_texts = signature
                .requires
                .iter()
                .enumerate()
                .map(|(index, clause)| {
                    authored_requires
                        .iter()
                        .enumerate()
                        .find_map(|(clause_position, candidate)| {
                            (candidate == clause)
                                .then(|| {
                                    requires_texts.get(clause_position).and_then(Option::clone)
                                })
                                .flatten()
                        })
                        .unwrap_or_else(|| {
                            crate::ClauseText::literal(&format!("clause {}", index + 1), None)
                        })
                })
                .collect();
        }
    }
    let mut aligned_ensures_texts = Vec::new();
    if ensures_clauses.is_empty()
        && conformance.is_some()
        && !machine_decl.boundary
        && !machine_decl.is_public
        && machine_decl.service_reaches.is_empty()
        && machine_decl.invokes.is_empty()
        && let Some(state) = state
        && let Some(summary) = constructor_result::result_summary(context, &ensures_scope, state)?
    {
        ensures_clauses.push(summary);
    }
    if let Some(eq_index) = equation_index {
        let equation = &context.equations[eq_index];
        if equation.body_expr.is_valid()
            && let Some((result_id, result_scalar)) = ensures_scope.result_value
        {
            let result_term = ScalarTerm::value(result_id, result_scalar);
            if let Ok((body_term, body_scalar)) = lower_scalar_term(
                context,
                &ensures_scope,
                equation.body_expr,
                Some(result_scalar),
            ) && body_scalar == result_scalar
            {
                ensures_clauses.push(crate::canonical::equal(result_term, body_term, machine_id)?);
            } else if result_scalar.is_boolean()
                && let Ok(body_prop) =
                    lower_proposition(context, &ensures_scope, equation.body_expr)
            {
                let result_true =
                    crate::canonical::equal(result_term, ScalarTerm::Boolean(true), machine_id)?;
                let forward = Proposition::Implication {
                    premise: Box::new(result_true.clone()),
                    conclusion: Box::new(body_prop.clone()),
                };
                let backward = Proposition::Implication {
                    premise: Box::new(body_prop),
                    conclusion: Box::new(result_true),
                };
                ensures_clauses.push(crate::canonical::conjunction(
                    vec![forward, backward],
                    machine_id,
                )?);
            }
        }
    }
    if !ensures_clauses.is_empty() {
        let authored_ensures = ensures_clauses.clone();
        signature.ensures = std::sync::Arc::from(crate::canonical::clauses(
            ensures_clauses,
            crate::canonical::Repeated::Merge,
            machine_id,
        )?);
        if ensures_texts.iter().any(Option::is_some) {
            aligned_ensures_texts = signature
                .ensures
                .iter()
                .enumerate()
                .map(|(index, clause)| {
                    authored_ensures
                        .iter()
                        .enumerate()
                        .find_map(|(clause_position, candidate)| {
                            (candidate == clause)
                                .then(|| ensures_texts.get(clause_position).and_then(Option::clone))
                                .flatten()
                        })
                        .unwrap_or_else(|| {
                            crate::ClauseText::literal(&format!("clause {}", index + 1), None)
                        })
                })
                .collect();
        }
    } else {
        maybe_synthesize_pure_boolean_literal_ensures(
            context,
            machine_id,
            spec_type_args,
            machine_decl,
            state,
            signature,
        )?;
    }
    let tagged_clause_calls = clause_calls
        .into_iter()
        .map(|call| (machine_id, call))
        .collect();
    Ok(Some((
        tagged_clause_calls,
        aligned_requires_texts,
        aligned_ensures_texts,
    )))
}

pub(crate) fn format_scalar_carrier_name(scalar_type: ScalarType) -> String {
    match scalar_type {
        ScalarType::UnsizedBoolean => "bool".to_owned(),
        ScalarType::BooleanBits(width) => format!("bool{}", width.bits()),
        ScalarType::Integer(int_type) => {
            let prefix = match int_type.sign() {
                IntegerSign::Signed => "i",
                IntegerSign::Unsigned => "u",
            };
            match int_type.carrier() {
                semantic_vocabulary::IntegerCarrier::Address => "address".to_owned(),
                semantic_vocabulary::IntegerCarrier::Fixed
                | semantic_vocabulary::IntegerCarrier::Unbounded => match int_type.bits() {
                    Some(bits) => format!("{prefix}{bits}"),
                    None => prefix.to_owned(),
                },
            }
        }
        ScalarType::IeeeFloat(format) => match format {
            semantic_vocabulary::IeeeFloatFormat::Binary32 => "f32".to_owned(),
            semantic_vocabulary::IeeeFloatFormat::Binary64 => "f64".to_owned(),
        },
        ScalarType::Callable(_) => "callable".to_owned(),
    }
}

pub(crate) fn integer_carrier_width(scalar: ScalarType) -> Option<String> {
    let ScalarType::Integer(integer) = scalar else {
        return None;
    };
    integer.bits().map(|bits| bits.to_string())
}

pub(crate) fn format_domain_membership_statement(
    context: &SideTableContext<'_>,
    domain_def: Option<&DomainDefinition>,
    carrier_label: Option<&str>,
    carrier_width_label: Option<String>,
    fallback_name: &str,
    const_arguments: &[String],
) -> String {
    let syntax = context.syntax;
    let Some(definition) = domain_def else {
        return format!("domain `{fallback_name}`");
    };
    // Follow the same single membership expansion as the proof. Stop at
    // conjunctions and applied domains rather than guessing a failing branch.
    let mut definition = definition;
    let mut seen = Vec::new();
    while const_arguments.is_empty()
        && definition.type_parameters.is_empty()
        && let [ProofFact::Membership(member)] = syntax.items.proof_facts(definition.facts)
        && member.domain_arguments.is_empty()
        && !seen.contains(&definition.name.source_span())
        && let Some(parent) = resolve_membership_domain(
            context,
            syntax.items.identifier_path_members(member.domain),
            member.value,
            None,
        )
    {
        seen.push(definition.name.source_span());
        definition = parent;
    }
    let domain_name = definition.name.as_str(syntax);
    let qualified_name = match carrier_label {
        Some(carrier)
            if matches!(
                syntax
                    .type_references
                    .type_reference(definition.target_type),
                syntax_trees::types::TypeReferenceNode::FixedArray { .. }
            ) =>
        {
            format!(
                "{carrier}::{}",
                super::super::access::domain_symbol(context, definition)
                    .and_then(|symbol| context.resolved.domain_name(symbol))
                    .unwrap_or(domain_name)
            )
        }
        Some(carrier) if !domain_name.contains("::") => format!("{carrier}::{domain_name}"),
        _ => domain_name.to_owned(),
    };
    let facts = syntax.items.proof_facts(definition.facts);
    if facts.is_empty() {
        return format!("domain `{qualified_name}`");
    }
    let const_param_names: Vec<Arc<str>> = syntax
        .items
        .type_parameters(definition.type_parameters)
        .iter()
        .map(|param| Arc::from(param.name.as_str(syntax)))
        .collect();
    let width_param_name = domain_width_param_name(context, definition);
    let mut effective_arguments: Vec<String> = Vec::with_capacity(const_param_names.len());
    let mut explicit_cursor = 0usize;
    for parameter_name in &const_param_names {
        if width_param_name.as_deref() == Some(parameter_name.as_ref()) {
            if let Some(width_label) = &carrier_width_label {
                effective_arguments.push(width_label.to_owned());
            } else {
                effective_arguments.push(parameter_name.as_ref().to_owned());
            }
        } else if let Some(arg) = const_arguments.get(explicit_cursor) {
            effective_arguments.push(arg.clone());
            explicit_cursor += 1;
        } else {
            effective_arguments.push(parameter_name.as_ref().to_owned());
        }
    }
    let rendered_facts: Vec<String> = facts
        .iter()
        .map(|fact| {
            let clause_text =
                clause_text_from_proof_fact(syntax, &const_param_names, &[], &[], false, fact);
            let mut rendered = String::new();
            for piece in &clause_text.pieces {
                match piece {
                    crate::Piece::Text(span) => rendered.push_str(clause_text.piece_text(*span)),
                    crate::Piece::Formal(position) => {
                        if let Some(arg) = effective_arguments.get(*position) {
                            rendered.push_str(arg);
                        } else if let Some(parameter_name) = const_param_names.get(*position) {
                            rendered.push_str(parameter_name.as_ref());
                        }
                    }
                }
            }
            rendered
        })
        .collect();
    format!(
        "domain `{qualified_name}` requires `{}`",
        rendered_facts.join(", ")
    )
}

pub(super) fn clause_text_from_proof_fact(
    syntax: &syntax_trees::SyntaxTrees,
    formal_names: &[Arc<str>],
    const_bindings: &[(Arc<str>, ScalarTerm, ScalarType)],
    evidence_bindings: &[(String, String)],
    is_ensures: bool,
    fact: &ProofFact,
) -> crate::ClauseText {
    let mut out = crate::ClauseText::default();
    match fact {
        ProofFact::Expression(handle) => {
            out.source = crate::SourceOrigin::of(syntax.expressions.source_span(*handle)).span();
            write_clause_text_from_syntax(
                syntax,
                formal_names,
                const_bindings,
                evidence_bindings,
                is_ensures,
                *handle,
                &mut out,
            );
        }
        ProofFact::Membership(membership) => {
            out.source =
                crate::SourceOrigin::of(syntax.expressions.source_span(membership.value)).span();
            write_clause_text_from_syntax(
                syntax,
                formal_names,
                const_bindings,
                evidence_bindings,
                is_ensures,
                membership.value,
                &mut out,
            );
            out.push_text(" in ");
            let parts = syntax.items.identifier_path_members(membership.domain);
            for (index, part) in parts.iter().enumerate() {
                if index != 0 {
                    out.push_text("::");
                }
                out.push_text(part.as_str(syntax));
            }
        }
    }
    out
}

pub(super) fn write_clause_text_from_syntax(
    syntax: &syntax_trees::SyntaxTrees,
    formal_names: &[Arc<str>],
    const_bindings: &[(Arc<str>, ScalarTerm, ScalarType)],
    evidence_bindings: &[(String, String)],
    is_ensures: bool,
    handle: syntax_trees::expression::ExpressionHandle,
    out: &mut crate::ClauseText,
) {
    use syntax_trees::expression::ExpressionNode;
    if !handle.is_valid() {
        return;
    }
    match syntax.expressions.expression(handle) {
        ExpressionNode::Name {
            members,
            application,
        } if application.is_none() => {
            let parts = syntax.expressions.identifier_path_members(*members);
            if let [single] = parts {
                let name = single.as_str(syntax);
                if !(is_ensures && name == "result")
                    && let Some(position) = formal_names
                        .iter()
                        .position(|formal| formal.as_ref() == name)
                {
                    out.pieces.push(crate::Piece::Formal(position));
                    return;
                }
                if let Some((_, term, _)) = const_bindings
                    .iter()
                    .find(|(const_name, _, _)| const_name.as_ref() == name)
                {
                    match term {
                        ScalarTerm::Integer {
                            value: IntegerValue::Unsigned(unsigned_value),
                            ..
                        } => {
                            out.push_text(&unsigned_value.to_string());
                            return;
                        }
                        ScalarTerm::Integer {
                            value: IntegerValue::Signed(signed_value),
                            ..
                        } => {
                            out.push_text(&signed_value.to_string());
                            return;
                        }
                        ScalarTerm::Boolean(boolean_value) => {
                            out.push_text(if *boolean_value { "true" } else { "false" });
                            return;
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
                        | ScalarTerm::BooleanNot { .. }
                        | ScalarTerm::BooleanEqual { .. }
                        | ScalarTerm::IntegerEqual { .. }
                        | ScalarTerm::IntegerLessThan { .. }
                        | ScalarTerm::IntegerLessOrEqual { .. }
                        | ScalarTerm::IntegerBitwiseAnd { .. }
                        | ScalarTerm::IntegerBitwiseNot { .. }
                        | ScalarTerm::IntegerWiden { .. }
                        | ScalarTerm::IntegerExactCast { .. }
                        | ScalarTerm::IntegerBitwiseOr { .. }
                        | ScalarTerm::IntegerBitwiseXor { .. }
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
                        | ScalarTerm::IeeeFloatBits { .. } => {}
                    }
                }
                if let Some((_, bound)) = evidence_bindings.iter().find(|(param, _)| param == name)
                {
                    out.push_text(bound);
                    return;
                }
            }
            if parts.len() == 2
                && let Some((_, bound)) = evidence_bindings
                    .iter()
                    .find(|(param, _)| param == parts[0].as_str(syntax))
            {
                out.push_text(bound);
                out.push_text(".");
                out.push_text(parts[1].as_str(syntax));
                return;
            }
            out.push_text(&syntax.expressions.expression(handle).display_name(syntax));
        }
        ExpressionNode::Binary(binary) => {
            let operand = |handle, out: &mut crate::ClauseText| {
                use syntax_trees::expression::BinaryOperator;
                let grouped = matches!(syntax.expressions.expression(handle), ExpressionNode::Binary(inner)
                    if matches!(inner.operator, BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight));
                if grouped {
                    out.push_text("(");
                }
                write_clause_text_from_syntax(
                    syntax,
                    formal_names,
                    const_bindings,
                    evidence_bindings,
                    is_ensures,
                    handle,
                    out,
                );
                if grouped {
                    out.push_text(")");
                }
            };
            operand(binary.left, out);
            out.push_text(" ");
            out.push_text(binary.operator.display_name());
            out.push_text(binary.policy.operator_suffix());
            out.push_text(" ");
            operand(binary.right, out);
        }
        ExpressionNode::Unary(unary) => {
            out.push_text(unary.operator.display_name());
            let grouped = matches!(
                syntax.expressions.expression(unary.operand),
                ExpressionNode::Binary(_)
            );
            if grouped {
                out.push_text("(");
            }
            write_clause_text_from_syntax(
                syntax,
                formal_names,
                const_bindings,
                evidence_bindings,
                is_ensures,
                unary.operand,
                out,
            );
            if grouped {
                out.push_text(")");
            }
        }
        ExpressionNode::Member(member_handle) => {
            let member = syntax.expressions.member(*member_handle);
            write_clause_text_from_syntax(
                syntax,
                formal_names,
                const_bindings,
                evidence_bindings,
                is_ensures,
                member.receiver,
                out,
            );
            out.push_text(".");
            match member.position {
                Some(position) => out.push_text(&position.to_string()),
                None => out.push_text(member.member.as_str(syntax)),
            }
        }
        ExpressionNode::Indexed(indexed) => {
            write_clause_text_from_syntax(
                syntax,
                formal_names,
                const_bindings,
                evidence_bindings,
                is_ensures,
                indexed.collection,
                out,
            );
            out.push_text("[");
            write_clause_text_from_syntax(
                syntax,
                formal_names,
                const_bindings,
                evidence_bindings,
                is_ensures,
                indexed.index,
                out,
            );
            out.push_text("]");
        }
        ExpressionNode::Range(range) => {
            let separator = if range.end_inclusive { "..=" } else { ".." };
            if range.start.is_valid() {
                write_clause_text_from_syntax(
                    syntax,
                    formal_names,
                    const_bindings,
                    evidence_bindings,
                    is_ensures,
                    range.start,
                    out,
                );
            }
            out.push_text(separator);
            if range.end.is_valid() {
                write_clause_text_from_syntax(
                    syntax,
                    formal_names,
                    const_bindings,
                    evidence_bindings,
                    is_ensures,
                    range.end,
                    out,
                );
            }
        }
        ExpressionNode::Borrow(borrow) => {
            out.push_text(borrow.access.borrow_prefix());
            write_clause_text_from_syntax(
                syntax,
                formal_names,
                const_bindings,
                evidence_bindings,
                is_ensures,
                borrow.target,
                out,
            );
        }
        ExpressionNode::Cast(cast_handle) => {
            let cast = syntax.expressions.cast(*cast_handle);
            write_clause_text_from_syntax(
                syntax,
                formal_names,
                const_bindings,
                evidence_bindings,
                is_ensures,
                cast.value,
                out,
            );
            out.push_text(" as ");
            let parts = syntax
                .expressions
                .identifier_path_members(cast.target_label);
            for (index, part) in parts.iter().enumerate() {
                if index != 0 {
                    out.push_text("::");
                }
                out.push_text(part.as_str(syntax));
            }
        }
        ExpressionNode::Membership(membership_handle) => {
            let membership = syntax.expressions.membership(*membership_handle);
            write_clause_text_from_syntax(
                syntax,
                formal_names,
                const_bindings,
                evidence_bindings,
                is_ensures,
                membership.value,
                out,
            );
            out.push_text(" in ");
            let parts = syntax
                .expressions
                .identifier_path_members(membership.domain);
            for (index, part) in parts.iter().enumerate() {
                if index != 0 {
                    out.push_text("::");
                }
                out.push_text(part.as_str(syntax));
            }
        }
        ExpressionNode::Call(call) => {
            let is_callback_ensures = call.receiver.is_valid()
                && call.target_is_static
                && call.target.as_str(syntax) == "ensures";
            let mut wrote_callee = false;
            if call.receiver.is_valid() && !is_callback_ensures {
                let bound_receiver = match syntax.expressions.expression(call.receiver) {
                    ExpressionNode::Name {
                        members,
                        application,
                    } if application.is_none() => {
                        let parts = syntax.expressions.identifier_path_members(*members);
                        if let [single] = parts {
                            let name = single.as_str(syntax);
                            evidence_bindings
                                .iter()
                                .find(|(param, _)| param == name)
                                .map(|(_, bound)| bound.as_str())
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                if let Some(bound) = bound_receiver {
                    out.push_text(bound);
                    out.push_text(".");
                } else {
                    write_clause_text_from_syntax(
                        syntax,
                        formal_names,
                        const_bindings,
                        evidence_bindings,
                        is_ensures,
                        call.receiver,
                        out,
                    );
                    out.push_text(if call.target_is_static { "::" } else { "." });
                }
            } else if !is_callback_ensures
                && call.callee.is_valid()
                && call.target.as_str(syntax).is_empty()
            {
                let is_callee_callback_ensures = matches!(
                    syntax.expressions.expression(call.callee),
                    ExpressionNode::Name { members, application: None }
                        if matches!(
                            syntax.expressions.identifier_path_members(*members),
                            [_, method] if method.as_str(syntax) == "ensures"
                        )
                );
                if is_callee_callback_ensures {
                    out.push_text("ensures");
                } else {
                    write_clause_text_from_syntax(
                        syntax,
                        formal_names,
                        const_bindings,
                        evidence_bindings,
                        is_ensures,
                        call.callee,
                        out,
                    );
                }
                wrote_callee = true;
            }
            if !wrote_callee {
                out.push_text(call.target.as_str(syntax));
            }
            out.push_text("(");
            let arguments = syntax.expressions.expression_handles(call.arguments);
            for (index, &arg) in arguments.iter().enumerate() {
                if index != 0 {
                    out.push_text(", ");
                }
                write_clause_text_from_syntax(
                    syntax,
                    formal_names,
                    const_bindings,
                    evidence_bindings,
                    is_ensures,
                    arg,
                    out,
                );
            }
            out.push_text(")");
        }
        _ => {
            out.push_text(&syntax.expressions.expression(handle).display_name(syntax));
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct StateSignatureContractTarget<'a> {
    pub signatures: Option<&'a arena::IdTable<MachineId, Signature>>,
    pub type_param_names: &'a [&'a str],
    pub machine_id: MachineId,
    pub spec_type_args: &'a [u32],
    pub state_sig_handle: StateSignatureHandle,
}

/// Lowers `requires` and `ensures` clauses on a callable `StateSignature` into `signature`.
/// Returns each canonical requirement's zero-based authored clause, if any.
/// A single requires clause can contribute multiple independent proof obligations.
pub(crate) fn lower_state_signature_contracts(
    context: &mut SideTableContext<'_>,
    target: StateSignatureContractTarget<'_>,
    signature: &mut Signature,
    boundary_text: Option<&mut (Vec<String>, Vec<crate::ClauseText>)>,
) -> Checked<Vec<Option<usize>>> {
    let StateSignatureContractTarget {
        signatures,
        type_param_names,
        machine_id,
        spec_type_args,
        state_sig_handle,
    } = target;
    let state_signature = context.syntax.items.state_signature(state_sig_handle);
    let contracts: Vec<CapabilityContract> = context
        .syntax
        .items
        .capability_contracts(state_signature.contracts)
        .to_vec();
    let parameter_handles: Vec<syntax_trees::item::StateParameterHandle> = context
        .syntax
        .items
        .state_parameters(state_signature.parameters)
        .to_vec();
    let has_domain_predicates = parameter_handles.iter().any(|&handle| {
        let param = context.syntax.items.state_parameter(handle);
        type_reference_has_non_policy_domain(context, param.type_reference)
    }) || (state_signature.return_type.is_valid()
        && type_reference_has_non_policy_domain(context, state_signature.return_type));
    if contracts.is_empty() && !indexed_signature(context, signature) && !has_domain_predicates {
        return Ok(Vec::new());
    }
    let requires_scope = ClauseScope::from_state_signature(
        context,
        machine_id,
        spec_type_args,
        state_signature,
        signature,
        false,
    );
    let ensures_scope = ClauseScope::from_state_signature(
        context,
        machine_id,
        spec_type_args,
        state_signature,
        signature,
        true,
    );
    let mut requires_clauses = Vec::new();
    let mut ensures_clauses = Vec::new();
    if indexed_signature(context, signature) {
        bind_signature_indices(
            context,
            context
                .syntax
                .items
                .state_parameters(state_signature.parameters)
                .iter()
                .map(|&handle| context.syntax.items.state_parameter(handle).type_reference),
            state_signature.return_type,
            &requires_scope,
            &ensures_scope,
            &mut requires_clauses,
            &mut ensures_clauses,
        )?;
    }
    let mut authored_crash_routes: Vec<terminal_psi::CrashRouteBucket> = Vec::new();
    for (position, &param_handle) in parameter_handles.iter().enumerate() {
        let param = context.syntax.items.state_parameter(param_handle);
        expand_formal_domain_predicates(
            context,
            &requires_scope,
            position,
            param.type_reference,
            signature,
            &mut requires_clauses,
            &mut ensures_clauses,
        )?;
    }
    if state_signature.return_type.is_valid() {
        expand_result_domain_predicates(
            context,
            &ensures_scope,
            state_signature.return_type,
            signature.result,
            &mut ensures_clauses,
        )?;
    }
    let mut origins = vec![(None, None); requires_clauses.len()];
    let mut authored = 0;
    let req_formal_names = requires_scope.formal_names_vec();
    for contract in contracts {
        let facts: Vec<ProofFact> = context.syntax.items.proof_facts(contract.facts).to_vec();
        match contract.kind {
            CapabilityContractKind::Requires => {
                for fact in facts {
                    let text = boundary_text.as_ref().map(|_| {
                        clause_text_from_proof_fact(
                            context.syntax,
                            &req_formal_names,
                            &requires_scope.const_bindings,
                            &[],
                            false,
                            &fact,
                        )
                    });
                    let mut contract_context = super::ContractContext::Mutable(context);
                    lower_signature_fact(
                        &mut contract_context,
                        &requires_scope,
                        fact,
                        signature,
                        false,
                        &mut requires_clauses,
                    )?;
                    origins.resize(requires_clauses.len(), (Some(authored), text));
                }
                authored += 1;
            }
            CapabilityContractKind::Ensures => {
                for fact in facts {
                    let mut contract_context = super::ContractContext::Mutable(context);
                    lower_signature_fact(
                        &mut contract_context,
                        &ensures_scope,
                        fact,
                        signature,
                        true,
                        &mut ensures_clauses,
                    )?;
                }
            }
            CapabilityContractKind::Crashes {
                cause, modality, ..
            } => {
                if modality == language_core::OperationalModality::Must {
                    signature.operational.must_crash = true;
                }
                if !facts.is_empty() {
                    let mut guard_clauses = Vec::new();
                    for fact in facts {
                        lower_proof_fact(context, &requires_scope, fact, &mut guard_clauses)?;
                    }
                    let guard = crash_guard_from_clauses(guard_clauses, machine_id)?;
                    push_crash_route(&mut authored_crash_routes, cause, guard);
                } else {
                    push_crash_route(
                        &mut authored_crash_routes,
                        cause,
                        terminal_psi::CrashRouteGuard::Truth,
                    );
                }
            }
            CapabilityContractKind::EnsuresForResultCase { result_case } => {
                lower_ensures_for_result_case(
                    context,
                    machine_id,
                    &ensures_scope,
                    result_case,
                    facts,
                    &mut ensures_clauses,
                )?;
            }
            CapabilityContractKind::CallbackDelegation { .. } => {}
        }
    }
    if !spec_type_args.is_empty() && !type_param_names.is_empty() {
        let all_contracts: Vec<CapabilityContract> = context
            .syntax
            .items
            .capability_contracts(
                context
                    .syntax
                    .items
                    .state_signature(state_sig_handle)
                    .contracts,
            )
            .to_vec();
        context.last_boundary_delegation = apply_boundary_delegations(
            context,
            BoundaryDelegationContext {
                signatures,
                type_param_names,
                type_args: spec_type_args,
                contracts: &all_contracts,
            },
            &requires_scope,
            signature,
            &mut authored_crash_routes,
        )?;
    }
    if !authored_crash_routes.is_empty() {
        authored_crash_routes.sort_by_key(|bucket| bucket.cause);
        signature.crashes = crate::body::CrashCeiling::Authored(authored_crash_routes);
    }
    if !requires_clauses.is_empty() {
        let canonical_requires: Vec<_>;
        (canonical_requires, origins) = crate::canonical::associated_clauses(
            requires_clauses.into_iter().zip(origins).collect(),
            crate::canonical::Repeated::Merge,
            machine_id,
        )?
        .into_iter()
        .unzip();
        signature.requires = std::sync::Arc::from(canonical_requires);
    }
    if !ensures_clauses.is_empty() {
        signature.ensures = std::sync::Arc::from(crate::canonical::clauses(
            ensures_clauses,
            crate::canonical::Repeated::Merge,
            machine_id,
        )?);
    }
    if let Some((formals, clauses)) = boundary_text
        && origins.iter().any(|(_, text)| text.is_some())
    {
        *formals = req_formal_names
            .iter()
            .map(|name| name.as_ref().to_owned())
            .collect();
        for (position, (_, text)) in origins.iter_mut().enumerate() {
            clauses.push(text.take().unwrap_or_else(|| {
                crate::ClauseText::literal(&format!("clause {}", position + 1), None)
            }));
        }
    }
    Ok(origins.into_iter().map(|(ordinal, _)| ordinal).collect())
}

pub(in super::super) fn format_type_reference_name(
    syntax: &syntax_trees::SyntaxTrees,
    handle: syntax_trees::types::TypeReferenceHandle,
) -> Option<String> {
    use syntax_trees::types::TypeReferenceNode;
    if !handle.is_valid() {
        return None;
    }
    match syntax.type_references.type_reference(handle) {
        TypeReferenceNode::Named(ident) => Some(ident.as_str(syntax).to_owned()),
        TypeReferenceNode::Generic { base_name, .. } => Some(base_name.as_str(syntax).to_owned()),
        TypeReferenceNode::StaticSelection(path) | TypeReferenceNode::ConstructorCarrier(path) => {
            let parts: Vec<&str> = path
                .path
                .iter()
                .map(|segment| segment.as_str(syntax))
                .collect();
            (!parts.is_empty()).then(|| parts.join("::"))
        }
        TypeReferenceNode::Constrained { base_type, .. } => {
            format_type_reference_name(syntax, *base_type)
        }
        TypeReferenceNode::Reference {
            referee, access, ..
        } => {
            let inner = format_type_reference_name(syntax, *referee)?;
            let prefix = match access {
                language_core::ReferenceAccess::Shared => "@",
                language_core::ReferenceAccess::Mutable => "@mutable ",
                language_core::ReferenceAccess::WriteOnly => "@out ",
            };
            Some(format!("{prefix}{inner}"))
        }
        TypeReferenceNode::Slice { element_type } => {
            let inner = format_type_reference_name(syntax, *element_type)?;
            Some(format!("[{inner}]"))
        }
        TypeReferenceNode::FixedArray { element_type, .. } => {
            let inner = format_type_reference_name(syntax, *element_type)?;
            Some(format!("[{inner}]"))
        }
        _ => None,
    }
}

pub(in super::super) fn format_domain_qualified_name(
    syntax: &syntax_trees::SyntaxTrees,
    definition: &DomainDefinition,
) -> String {
    let domain_name = definition.name.as_str(syntax);
    if domain_name.contains("::") {
        return domain_name.to_owned();
    }
    match format_type_reference_name(syntax, definition.target_type) {
        Some(carrier) if !carrier.is_empty() => format!("{carrier}::{domain_name}"),
        _ => domain_name.to_owned(),
    }
}
