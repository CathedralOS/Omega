// Trait contract inheritance (`satisfies`), enclosing conformance contract inheritance, outcome-specific `ensures`, and caller-bound trait contract propagation.

use super::*;

pub(super) fn inherit_satisfies_trait_contracts(
    context: &mut SideTableContext<'_>,
    machine_id: MachineId,
    machine_decl: &Machine,
    requires_scope: &ClauseScope<'_>,
    ensures_scope: &ClauseScope<'_>,
    signature: &mut Signature,
    requires_clauses: &mut Vec<Proposition>,
    ensures_clauses: &mut Vec<Proposition>,
    ensures_texts: &mut Vec<Option<crate::ClauseText>>,
    authored_crash_routes: &mut Vec<terminal_psi::CrashRouteBucket>,
) -> Checked<()> {
    let satisfies_list: Vec<_> = context
        .syntax
        .items
        .satisfies_clauses(machine_decl.satisfies)
        .to_vec();
    let machine_name = machine_decl.name.as_str(context.syntax);
    for sat in satisfies_list {
        let requirement = sat
            .requirement
            .as_ref()
            .map(|name| name.as_str(context.syntax))
            .unwrap_or(machine_name);
        let invalid = || {
            refuse(
                machine_id,
                Construct::Machine,
                Unserved::Contract("satisfies requires a resolved trait method"),
            )
        };
        let owner = context
            .resolved
            .satisfied_trait(sat.trait_name.source_span())
            .and_then(|symbol| context.item_for_symbol(symbol.raw()))
            .ok_or_else(invalid)?;
        let Item::Trait(definition) = context.syntax.items.item(owner) else {
            return Err(invalid());
        };
        let candidates: Vec<syntax_trees::item::StateSignatureHandle> = context
            .syntax
            .items
            .state_signatures(definition.machines)
            .iter()
            .copied()
            .filter(|&signature| {
                context
                    .syntax
                    .items
                    .state_signature(signature)
                    .name
                    .as_str(context.syntax)
                    == requirement
            })
            .collect();
        let sig_handle = if candidates.len() == 1 {
            candidates[0]
        } else if candidates.len() > 1 {
            let machine_tp_len = machine_decl.type_parameters.len();
            let entry_params: Vec<syntax_trees::item::StateParameterHandle> = context
                .syntax
                .items
                .state_handles(machine_decl.states)
                .first()
                .map(|&entry_state| {
                    context
                        .syntax
                        .items
                        .state_parameters(context.syntax.items.state(entry_state).parameters)
                        .to_vec()
                })
                .unwrap_or_default();
            let filtered: Vec<syntax_trees::item::StateSignatureHandle> = candidates
                .into_iter()
                .filter(|&sig_handle| {
                    let sig_def = context.syntax.items.state_signature(sig_handle);
                    if sig_def.type_parameters.len() != machine_tp_len {
                        return false;
                    }
                    let sig_params = context.syntax.items.state_parameters(sig_def.parameters);
                    if sig_params.len() != entry_params.len() {
                        return false;
                    }
                    sig_params.iter().zip(entry_params.iter()).all(|(&sp, &mp)| {
                        let s_ref = context.syntax.items.state_parameter(sp).type_reference;
                        let m_ref = context.syntax.items.state_parameter(mp).type_reference;
                        match (
                            context.type_reference_type(s_ref),
                            context.type_reference_type(m_ref),
                        ) {
                            (Some(st), Some(mt)) => {
                                if st == mt {
                                    return true;
                                }
                                match (
                                    context.typed.type_pool.row(st),
                                    context.typed.type_pool.row(mt),
                                ) {
                                    (Some(sr), Some(mr))
                                        if sr.kind == typed_trees::side_table::TypeKind::GenericParam
                                            && mr.kind
                                                == typed_trees::side_table::TypeKind::GenericParam =>
                                    {
                                        sr.data_second == mr.data_second
                                    }
                                    _ => false,
                                }
                            }
                            (None, None) => true,
                            (Some(_), None) | (None, Some(_)) => false,
                        }
                    })
                })
                .collect();
            if filtered.len() == 1 {
                filtered[0]
            } else {
                return Err(invalid());
            }
        } else {
            return Err(invalid());
        };
        let state_sig = context.syntax.items.state_signature(sig_handle);
        let sig_contracts: Vec<CapabilityContract> = context
            .syntax
            .items
            .capability_contracts(state_sig.contracts)
            .to_vec();
        if sig_contracts.is_empty() {
            continue;
        }
        let mut sat_req_scope = requires_scope.clone();
        let mut sat_ens_scope = ensures_scope.clone();
        let mut sig_param_names: Vec<String> = context
            .syntax
            .items
            .state_parameters(state_sig.parameters)
            .iter()
            .map(|&param_handle| {
                context
                    .syntax
                    .items
                    .state_parameter(param_handle)
                    .name
                    .as_str(context.syntax)
                    .to_owned()
            })
            .collect();
        sig_param_names.extend(
            context
                .syntax
                .items
                .type_parameters(state_sig.type_parameters)
                .iter()
                .filter(|parameter| matches!(parameter.kind, TypeParameterKind::Value { .. }))
                .map(|parameter| parameter.name.as_str(context.syntax).to_owned()),
        );
        let bindings = const_bindings_from_type_params(
            context,
            state_sig.type_parameters,
            sat_req_scope.spec_type_args,
        );
        sat_req_scope.const_bindings.extend_from_slice(&bindings);
        sat_ens_scope.const_bindings.extend(bindings);
        if sig_param_names.len() == sat_req_scope.formal_names.len() {
            sat_req_scope.formal_names = sig_param_names.clone();
            sat_ens_scope.formal_names = sig_param_names;
        }
        for contract in sig_contracts {
            let facts: Vec<ProofFact> = context.syntax.items.proof_facts(contract.facts).to_vec();
            match contract.kind {
                CapabilityContractKind::Requires => {
                    for fact in facts {
                        lower_signature_fact(
                            context,
                            &sat_req_scope,
                            fact,
                            signature,
                            false,
                            requires_clauses,
                        )?;
                    }
                }
                CapabilityContractKind::Ensures => {
                    for fact in facts {
                        lower_inherited_guarantee(
                            context,
                            &sat_ens_scope,
                            fact,
                            signature,
                            ensures_clauses,
                            ensures_texts,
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
                            lower_proof_fact(context, &sat_req_scope, fact, &mut guard_clauses)?;
                        }
                        let guard = crash_guard_from_clauses(guard_clauses, machine_id)?;
                        push_crash_route(authored_crash_routes, cause, guard);
                    } else {
                        push_crash_route(
                            authored_crash_routes,
                            cause,
                            terminal_psi::CrashRouteGuard::Truth,
                        );
                    }
                }
                CapabilityContractKind::EnsuresForResultCase { result_case } => {
                    lower_ensures_for_result_case(
                        context,
                        machine_id,
                        &sat_ens_scope,
                        result_case,
                        facts,
                        ensures_clauses,
                    )?;
                }
            }
        }
    }
    Ok(())
}

pub(super) fn lower_ensures_for_result_case(
    context: &SideTableContext<'_>,
    machine_id: MachineId,
    ensures_scope: &ClauseScope<'_>,
    result_case: arena::HandleSpan<syntax_trees::identifier::Identifier>,
    facts: Vec<ProofFact>,
    ensures_clauses: &mut Vec<Proposition>,
) -> Checked<()> {
    lower_result_case_clauses(
        context,
        machine_id,
        ensures_scope,
        result_case,
        facts,
        ensures_clauses,
        |_, _| {},
    )
}

pub(super) fn lower_result_case_clauses(
    context: &SideTableContext<'_>,
    machine_id: MachineId,
    ensures_scope: &ClauseScope<'_>,
    result_case: arena::HandleSpan<syntax_trees::identifier::Identifier>,
    facts: Vec<ProofFact>,
    ensures_clauses: &mut Vec<Proposition>,
    mut record_text: impl FnMut(&ProofFact, usize),
) -> Checked<()> {
    let Some((result_place, record_id)) = ensures_scope.result_place else {
        return Err(refuse(
            machine_id,
            Construct::Machine,
            Unserved::Contract("outcome-specific ensures on a result without cases"),
        ));
    };
    let Some(case_ident) = context
        .syntax
        .items
        .identifier_path_members(result_case)
        .last()
    else {
        return Err(refuse(
            machine_id,
            Construct::Machine,
            Unserved::Contract("outcome-specific ensures missing result case name"),
        ));
    };
    let case_name = case_ident.as_str(context.syntax);
    let selected = context.proof_symbol(case_ident.source_span());
    if selected.is_none()
        && context
            .syntax
            .items
            .identifier_path_members(result_case)
            .len()
            > 1
    {
        return Err(refuse(
            machine_id,
            Construct::Machine,
            Unserved::Contract("unresolved qualified result case"),
        ));
    }
    let case_index = context
        .case_index(record_id, selected, case_name)
        .ok_or_else(|| {
            refuse(
                machine_id,
                Construct::Machine,
                Unserved::Contract("outcome-specific ensures names an unknown result case"),
            )
        })?;
    let record = context.records.get(record_id).ok_or_else(|| {
        refuse(
            machine_id,
            Construct::Machine,
            Unserved::Contract("outcome-specific ensures missing record definition"),
        )
    })?;
    let StorageShape::Sum(cases) = &record.shape else {
        return Err(refuse(
            machine_id,
            Construct::Machine,
            Unserved::Contract("outcome-specific ensures on a non-sum result"),
        ));
    };
    let case = cases.get(case_index).ok_or_else(|| {
        refuse(
            machine_id,
            Construct::Machine,
            Unserved::Contract("outcome-specific ensures case index out of bounds"),
        )
    })?;
    let membership = Proposition::StructuralCaseMembership {
        subject: semantic_vocabulary::StructuralCaseSubject::new(result_place, Vec::new()),
        case: case.id,
    };
    let arm_scope = ensures_scope.with_active_case(case.id);
    for fact in facts {
        let mut arm_clauses = Vec::new();
        lower_proof_fact(context, &arm_scope, fact.clone(), &mut arm_clauses)?;
        for clause in arm_clauses {
            ensures_clauses.push(Proposition::Implication {
                premise: Box::new(membership.clone()),
                conclusion: Box::new(clause),
            });
        }
        record_text(&fact, ensures_clauses.len());
    }
    Ok(())
}

// Bind the selected trait application in the scope that supplies its
// arguments, both on the declaration and at specialized uses.
fn bind_trait_argument(
    context: &SideTableContext<'_>,
    parameter: &syntax_trees::item::TypeParameter,
    argument: syntax_trees::types::TypeReferenceHandle,
    actuals: &[u32],
    requires: &mut ClauseScope<'_>,
    ensures: &mut ClauseScope<'_>,
) {
    if let Some(symbol) = context
        .resolved
        .parameter_symbol(parameter.name.source_span())
        && let Some(declared) = context.type_reference_type(argument)
    {
        let concrete = substitute_generic_param_type(context, declared, actuals);
        requires.type_param_bindings.push((symbol, concrete));
        ensures.type_param_bindings.push((symbol, concrete));
    }
}

/// Propagates trait requirement contracts (including `crashes?` routes, `requires`,
/// `ensures`, and outcome-specific `ensures`) from generic `const Implementation: Trait<Args>`
/// bounds on specialized callers onto the supplied conformance's lowered method signatures.
pub(crate) fn propagate_conformance_trait_bound_contracts(
    context: &SideTableContext<'_>,
    signatures: &mut terminal_check_tables::IdTable<MachineId, Signature>,
) -> Checked<()> {
    for caller_plan in &context.machine_plans {
        if caller_plan.state_index != 0 {
            continue;
        }
        let spec_type_args = context.plan_type_args(caller_plan);
        if spec_type_args.is_empty() {
            continue;
        }
        let Some(caller_decl) = context.machine_decl(caller_plan.source) else {
            continue;
        };
        let caller_params = context
            .syntax
            .items
            .type_parameters(caller_decl.type_parameters);
        for (type_param, &raw_arg) in caller_params.iter().zip(spec_type_args.iter()) {
            let TypeParameterKind::Const { type_reference } = type_param.kind else {
                continue;
            };
            if !type_reference.is_valid() {
                continue;
            }
            let Some(implementation) = context.static_conformance(raw_arg) else {
                continue;
            };
            let Some(trait_symbol) = context
                .resolved
                .type_symbol(context.dense_index, type_reference)
            else {
                continue;
            };
            let Some(trait_def) = context.trait_definition(trait_symbol) else {
                continue;
            };
            if !context.conformance_satisfies_trait(implementation, trait_symbol) {
                return Err(crate::refuse(
                    caller_plan.machine_id,
                    Construct::Machine,
                    crate::Unserved::Contract("static argument does not implement the bound trait"),
                ));
            }
            let trait_args_handles = match context
                .syntax
                .type_references
                .type_reference(type_reference)
            {
                syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } => context
                    .syntax
                    .type_references
                    .type_reference_handles(*arguments)
                    .to_vec(),
                syntax_trees::types::TypeReferenceNode::Named(_) => Vec::new(),
                _ => continue,
            };
            let caller_const_bindings = const_bindings_from_type_params(
                context,
                caller_decl.type_parameters,
                spec_type_args,
            );
            let caller_composite_bindings = composite_const_bindings_from_type_params(
                context,
                caller_decl.type_parameters,
                spec_type_args,
            );
            let trait_params = context
                .syntax
                .items
                .type_parameters(trait_def.type_parameters);
            for &sig_handle in context.syntax.items.state_signatures(trait_def.machines) {
                let state_sig = context.syntax.items.state_signature(sig_handle);
                let sig_contracts: Vec<CapabilityContract> = context
                    .syntax
                    .items
                    .capability_contracts(state_sig.contracts)
                    .to_vec();
                if sig_contracts.is_empty() {
                    continue;
                }
                let Some(method_machine) =
                    static_conformance_method(context, raw_arg, trait_symbol, sig_handle)
                else {
                    continue;
                };
                let target_span = method_machine.name.source_span();
                let target_machine_ids: Vec<MachineId> = context
                    .machine_plans
                    .iter()
                    .filter(|plan| {
                        plan.state_index == 0
                            && context
                                .machine_decl(plan.source)
                                .is_some_and(|decl| decl.name.source_span() == target_span)
                    })
                    .map(|plan| plan.machine_id)
                    .collect();
                for target_machine_id in target_machine_ids {
                    let plan_info = context
                        .machine_plans
                        .iter()
                        .find(|plan| plan.machine_id == target_machine_id)
                        .copied();
                    let plan_spec_args: Vec<u32> = plan_info
                        .map(|plan| context.plan_type_args(&plan).to_vec())
                        .unwrap_or_default();
                    let Some(signature) = signatures.get_mut(target_machine_id) else {
                        continue;
                    };
                    let mut sat_req_scope = ClauseScope::from_signature(
                        context,
                        target_machine_id,
                        &plan_spec_args,
                        None,
                        signature,
                        false,
                    );
                    let mut sat_ens_scope = ClauseScope::from_signature(
                        context,
                        target_machine_id,
                        &plan_spec_args,
                        None,
                        signature,
                        true,
                    );
                    if let Some(plan) = plan_info
                        && let Some(member_decl) = context.machine_decl(plan.source)
                    {
                        sat_req_scope.conformance = plan.source.conformance();
                        sat_ens_scope.conformance = plan.source.conformance();
                        let conf_params = match plan.source {
                            super::super::context::MachineSource::ConformanceMember {
                                conformance_item,
                                ..
                            } => match context.syntax.items.item(conformance_item) {
                                syntax_trees::item::Item::Conformance(c) => Some(c.type_parameters),
                                _ => None,
                            },
                            _ => None,
                        };
                        if let Some(conf_params) = conf_params {
                            let conf_count =
                                context.syntax.items.type_parameters(conf_params).len();
                            let conf_args = &plan_spec_args[..plan_spec_args.len().min(conf_count)];
                            let mach_args = plan_spec_args.get(conf_count..).unwrap_or(&[]);
                            let conf_const =
                                const_bindings_from_type_params(context, conf_params, conf_args);
                            let conf_comp = composite_const_bindings_from_type_params(
                                context,
                                conf_params,
                                conf_args,
                            );
                            sat_req_scope.const_bindings.extend(conf_const.clone());
                            sat_ens_scope.const_bindings.extend(conf_const);
                            sat_req_scope
                                .composite_const_bindings
                                .extend(conf_comp.clone());
                            sat_ens_scope.composite_const_bindings.extend(conf_comp);
                            let mach_const = const_bindings_from_type_params(
                                context,
                                member_decl.type_parameters,
                                mach_args,
                            );
                            let mach_comp = composite_const_bindings_from_type_params(
                                context,
                                member_decl.type_parameters,
                                mach_args,
                            );
                            sat_req_scope.const_bindings.extend(mach_const.clone());
                            sat_ens_scope.const_bindings.extend(mach_const);
                            sat_req_scope
                                .composite_const_bindings
                                .extend(mach_comp.clone());
                            sat_ens_scope.composite_const_bindings.extend(mach_comp);
                            let sig_const = const_bindings_from_type_params(
                                context,
                                state_sig.type_parameters,
                                mach_args,
                            );
                            let sig_comp = composite_const_bindings_from_type_params(
                                context,
                                state_sig.type_parameters,
                                mach_args,
                            );
                            let sig_types = type_param_bindings_from_type_params(
                                context,
                                state_sig.type_parameters,
                                mach_args,
                            );
                            sat_req_scope.const_bindings.extend(sig_const.clone());
                            sat_ens_scope.const_bindings.extend(sig_const);
                            sat_req_scope
                                .composite_const_bindings
                                .extend(sig_comp.clone());
                            sat_ens_scope.composite_const_bindings.extend(sig_comp);
                            sat_req_scope.type_param_bindings.extend(sig_types.clone());
                            sat_ens_scope.type_param_bindings.extend(sig_types);
                        } else {
                            let mach_const = const_bindings_from_type_params(
                                context,
                                member_decl.type_parameters,
                                &plan_spec_args,
                            );
                            let mach_comp = composite_const_bindings_from_type_params(
                                context,
                                member_decl.type_parameters,
                                &plan_spec_args,
                            );
                            sat_req_scope.const_bindings.extend(mach_const.clone());
                            sat_ens_scope.const_bindings.extend(mach_const);
                            sat_req_scope
                                .composite_const_bindings
                                .extend(mach_comp.clone());
                            sat_ens_scope.composite_const_bindings.extend(mach_comp);
                            let sig_const = const_bindings_from_type_params(
                                context,
                                state_sig.type_parameters,
                                &plan_spec_args,
                            );
                            let sig_comp = composite_const_bindings_from_type_params(
                                context,
                                state_sig.type_parameters,
                                &plan_spec_args,
                            );
                            let sig_types = type_param_bindings_from_type_params(
                                context,
                                state_sig.type_parameters,
                                &plan_spec_args,
                            );
                            sat_req_scope.const_bindings.extend(sig_const.clone());
                            sat_ens_scope.const_bindings.extend(sig_const);
                            sat_req_scope
                                .composite_const_bindings
                                .extend(sig_comp.clone());
                            sat_ens_scope.composite_const_bindings.extend(sig_comp);
                            sat_req_scope.type_param_bindings.extend(sig_types.clone());
                            sat_ens_scope.type_param_bindings.extend(sig_types);
                        }
                    }
                    let mut sig_param_names: Vec<String> = context
                        .syntax
                        .items
                        .state_parameters(state_sig.parameters)
                        .iter()
                        .map(|&param_handle| {
                            context
                                .syntax
                                .items
                                .state_parameter(param_handle)
                                .name
                                .as_str(context.syntax)
                                .to_owned()
                        })
                        .collect();
                    sig_param_names.extend(
                        context
                            .syntax
                            .items
                            .type_parameters(state_sig.type_parameters)
                            .iter()
                            .filter(|parameter| {
                                matches!(parameter.kind, TypeParameterKind::Value { .. })
                            })
                            .map(|parameter| parameter.name.as_str(context.syntax).to_owned()),
                    );
                    if sig_param_names.len() == signature.parameters.len() {
                        sat_req_scope.formal_names = sig_param_names.clone();
                        sat_ens_scope.formal_names = sig_param_names;
                    }
                    for (trait_param, &arg_handle) in
                        trait_params.iter().zip(trait_args_handles.iter())
                    {
                        let param_name = trait_param.name.as_str(context.syntax).to_owned();
                        bind_trait_argument(
                            context,
                            trait_param,
                            arg_handle,
                            spec_type_args,
                            &mut sat_req_scope,
                            &mut sat_ens_scope,
                        );
                        match context.syntax.type_references.type_reference(arg_handle) {
                            syntax_trees::types::TypeReferenceNode::Named(arg_ident) => {
                                let arg_name = arg_ident.as_str(context.syntax);
                                if let Some((_, term, ty)) = caller_const_bindings
                                    .iter()
                                    .chain(sat_req_scope.const_bindings.iter())
                                    .find(|(n, _, _)| n == arg_name)
                                    .cloned()
                                    .or_else(|| {
                                        lookup_const_item_scalar(
                                            context,
                                            &sat_req_scope,
                                            context
                                                .resolved
                                                .type_symbol(context.dense_index, arg_handle)?,
                                        )
                                        .map(|(t, ty)| (String::new(), t, ty))
                                    })
                                {
                                    sat_req_scope.const_bindings.push((
                                        param_name.clone(),
                                        term.clone(),
                                        ty,
                                    ));
                                    sat_ens_scope.const_bindings.push((
                                        param_name.clone(),
                                        term,
                                        ty,
                                    ));
                                }
                                if let Some(&(_, const_id)) = caller_composite_bindings
                                    .iter()
                                    .chain(sat_req_scope.composite_const_bindings.iter())
                                    .find(|(n, _)| n == arg_name)
                                {
                                    sat_req_scope
                                        .composite_const_bindings
                                        .push((param_name.clone(), const_id));
                                    sat_ens_scope
                                        .composite_const_bindings
                                        .push((param_name, const_id));
                                }
                            }
                            syntax_trees::types::TypeReferenceNode::ConstExpression(
                                expr_handle,
                            ) => {
                                let resolved_pair =
                                    lower_scalar_term(context, &sat_req_scope, *expr_handle, None)
                                        .ok()
                                        .or_else(|| {
                                            lookup_const_item_scalar(
                                                context,
                                                &sat_req_scope,
                                                context.effective_expression_symbol(
                                                    None,
                                                    *expr_handle,
                                                )?,
                                            )
                                        });
                                if let Some((term, ty)) = resolved_pair {
                                    sat_req_scope.const_bindings.push((
                                        param_name.clone(),
                                        term.clone(),
                                        ty,
                                    ));
                                    sat_ens_scope.const_bindings.push((
                                        param_name.clone(),
                                        term,
                                        ty,
                                    ));
                                } else if let ExpressionNode::Name { members, .. } =
                                    context.syntax.expressions.expression(*expr_handle)
                                    && let Some(last_ident) = context
                                        .syntax
                                        .expressions
                                        .identifier_path_members(*members)
                                        .last()
                                {
                                    let arg_name = last_ident.as_str(context.syntax);
                                    if let Some((_, term, ty)) = caller_const_bindings
                                        .iter()
                                        .find(|(n, _, _)| n == arg_name)
                                        .cloned()
                                    {
                                        sat_req_scope.const_bindings.push((
                                            param_name.clone(),
                                            term.clone(),
                                            ty,
                                        ));
                                        sat_ens_scope.const_bindings.push((
                                            param_name.clone(),
                                            term,
                                            ty,
                                        ));
                                    }
                                    if let Some(&(_, const_id)) = caller_composite_bindings
                                        .iter()
                                        .chain(sat_req_scope.composite_const_bindings.iter())
                                        .find(|(n, _)| n == arg_name)
                                    {
                                        sat_req_scope
                                            .composite_const_bindings
                                            .push((param_name.clone(), const_id));
                                        sat_ens_scope
                                            .composite_const_bindings
                                            .push((param_name, const_id));
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    let mut requires_clauses = signature.requires.clone();
                    let mut ensures_clauses = signature.ensures.clone();
                    let mut authored_crash_routes = match &signature.crashes {
                        crate::body::CrashCeiling::Authored(routes) => routes.clone(),
                        _ => Vec::new(),
                    };
                    let mut added_crash_route = false;
                    for contract in &sig_contracts {
                        let facts: Vec<ProofFact> =
                            context.syntax.items.proof_facts(contract.facts).to_vec();
                        match contract.kind {
                            CapabilityContractKind::Requires => {
                                for fact in facts {
                                    lower_proof_fact(
                                        context,
                                        &sat_req_scope,
                                        fact,
                                        &mut requires_clauses,
                                    )?;
                                }
                            }
                            CapabilityContractKind::Ensures => {
                                for fact in facts {
                                    lower_proof_fact(
                                        context,
                                        &sat_ens_scope,
                                        fact,
                                        &mut ensures_clauses,
                                    )?;
                                }
                            }
                            CapabilityContractKind::Crashes {
                                cause, modality, ..
                            } => {
                                added_crash_route = true;
                                if modality == language_core::OperationalModality::Must {
                                    signature.operational.must_crash = true;
                                }
                                if !facts.is_empty() {
                                    let mut guard_clauses = Vec::new();
                                    for fact in facts {
                                        lower_proof_fact(
                                            context,
                                            &sat_req_scope,
                                            fact,
                                            &mut guard_clauses,
                                        )?;
                                    }
                                    let guard =
                                        crash_guard_from_clauses(guard_clauses, target_machine_id)?;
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
                                    target_machine_id,
                                    &sat_ens_scope,
                                    result_case,
                                    facts,
                                    &mut ensures_clauses,
                                )?;
                            }
                        }
                    }
                    if added_crash_route && !authored_crash_routes.is_empty() {
                        authored_crash_routes.sort_by_key(|bucket| bucket.cause);
                        signature.crashes =
                            crate::body::CrashCeiling::Authored(authored_crash_routes);
                    }
                    if !requires_clauses.is_empty() {
                        signature.requires = crate::canonical::clauses(
                            requires_clauses,
                            crate::canonical::Repeated::Merge,
                            target_machine_id,
                        )?;
                    }
                    if !ensures_clauses.is_empty() {
                        signature.ensures = crate::canonical::clauses(
                            ensures_clauses,
                            crate::canonical::Repeated::Merge,
                            target_machine_id,
                        )?;
                    }
                }
            }
        }
    }
    Ok(())
}

pub(super) fn lookup_const_item_scalar(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    symbol: symbol_resolved_trees::side_table::SymbolId,
) -> Option<(ScalarTerm, ScalarType)> {
    let Item::Const(const_def) = context
        .syntax
        .items
        .item(context.item_for_symbol(symbol.raw())?)
    else {
        return None;
    };
    let expected = Some(const_def.type_reference)
        .filter(|handle| handle.is_valid())
        .and_then(
            |handle| match context.syntax.type_references.type_reference(handle) {
                syntax_trees::types::TypeReferenceNode::Named(ty_ident) => {
                    match ty_ident.as_str(context.syntax) {
                        "i8" => Some(ScalarType::Integer(
                            semantic_vocabulary::IntegerType::new(
                                semantic_vocabulary::IntegerSign::Signed,
                                8,
                            )
                            .ok()?,
                        )),
                        "i16" => Some(ScalarType::Integer(
                            semantic_vocabulary::IntegerType::new(
                                semantic_vocabulary::IntegerSign::Signed,
                                16,
                            )
                            .ok()?,
                        )),
                        "i32" => Some(ScalarType::Integer(
                            semantic_vocabulary::IntegerType::new(
                                semantic_vocabulary::IntegerSign::Signed,
                                32,
                            )
                            .ok()?,
                        )),
                        "i64" => Some(ScalarType::Integer(
                            semantic_vocabulary::IntegerType::new(
                                semantic_vocabulary::IntegerSign::Signed,
                                64,
                            )
                            .ok()?,
                        )),
                        "u8" => Some(ScalarType::Integer(
                            semantic_vocabulary::IntegerType::new(
                                semantic_vocabulary::IntegerSign::Unsigned,
                                8,
                            )
                            .ok()?,
                        )),
                        "u16" => Some(ScalarType::Integer(
                            semantic_vocabulary::IntegerType::new(
                                semantic_vocabulary::IntegerSign::Unsigned,
                                16,
                            )
                            .ok()?,
                        )),
                        "u32" => Some(ScalarType::Integer(
                            semantic_vocabulary::IntegerType::new(
                                semantic_vocabulary::IntegerSign::Unsigned,
                                32,
                            )
                            .ok()?,
                        )),
                        "u64" => Some(ScalarType::Integer(
                            semantic_vocabulary::IntegerType::new(
                                semantic_vocabulary::IntegerSign::Unsigned,
                                64,
                            )
                            .ok()?,
                        )),
                        _ => None,
                    }
                }
                _ => None,
            },
        );
    lower_scalar_term(context, scope, const_def.value(), expected).ok()
}

pub(super) fn inherit_enclosing_conformance_trait_contracts(
    context: &mut SideTableContext<'_>,
    machine_id: MachineId,
    conformance: Option<syntax_trees::item::ItemHandle>,
    machine_decl: &Machine,
    requires_scope: &ClauseScope<'_>,
    ensures_scope: &ClauseScope<'_>,
    signature: &mut Signature,
    requires_clauses: &mut Vec<Proposition>,
    ensures_clauses: &mut Vec<Proposition>,
    ensures_texts: &mut Vec<Option<crate::ClauseText>>,
    authored_crash_routes: &mut Vec<terminal_psi::CrashRouteBucket>,
) -> Checked<()> {
    let machine_name = machine_decl.name.as_str(context.syntax);
    let Some(item) = conformance else {
        return Ok(());
    };
    let Item::Conformance(conf) = context.syntax.items.item(item) else {
        return Err(crate::refuse(
            machine_id,
            Construct::Machine,
            crate::Unserved::Contract("invalid conformance owner"),
        ));
    };
    let Some(trait_def) = context
        .conformance_owner(item)
        .and_then(|symbol| context.trait_definition(symbol))
    else {
        return Err(crate::refuse(
            machine_id,
            Construct::Machine,
            crate::Unserved::Contract("missing resolved trait for conformance"),
        ));
    };
    let mut matched_sig = None;
    for &sig_handle in context.syntax.items.state_signatures(trait_def.machines) {
        let state_sig = context.syntax.items.state_signature(sig_handle);
        if state_sig.name.as_str(context.syntax) == machine_name {
            matched_sig = Some(sig_handle);
            break;
        }
    }
    let Some(sig_handle) = matched_sig else {
        return Ok(());
    };
    let state_sig = context.syntax.items.state_signature(sig_handle);
    let has_static_callback_param = context
        .syntax
        .items
        .type_parameters(state_sig.type_parameters)
        .iter()
        .any(|param| {
            matches!(
                param.kind,
                syntax_trees::item::TypeParameterKind::Const { .. }
            )
        });
    if matches!(signature.reaches, crate::body::Ceiling::Inferred) {
        if !state_sig.service_reaches.is_empty() && has_static_callback_param {
            signature.reaches = crate::body::Ceiling::Authored(
                context.lower_service_reaches(state_sig.service_reaches),
            );
        } else if state_sig.service_reaches.is_empty()
            && !state_sig.service_reach_keyword_source_spans.is_empty()
        {
            signature.reaches = crate::body::Ceiling::Authored(Vec::new());
        }
    }
    let sig_contracts: Vec<CapabilityContract> = context
        .syntax
        .items
        .capability_contracts(state_sig.contracts)
        .to_vec();
    if sig_contracts.is_empty() {
        return Ok(());
    }
    let mut sat_req_scope = requires_scope.clone();
    let mut sat_ens_scope = ensures_scope.clone();
    let sig_param_names: Vec<String> = context
        .syntax
        .items
        .state_parameters(state_sig.parameters)
        .iter()
        .map(|&param_handle| {
            context
                .syntax
                .items
                .state_parameter(param_handle)
                .name
                .as_str(context.syntax)
                .to_owned()
        })
        .collect();
    if sig_param_names.len() == sat_req_scope.formal_names.len() {
        sat_req_scope.formal_names = sig_param_names.clone();
        sat_ens_scope.formal_names = sig_param_names;
    }
    let conf_param_count = context
        .syntax
        .items
        .type_parameters(conf.type_parameters)
        .len();
    let method_spec_args = requires_scope
        .spec_type_args
        .get(conf_param_count..)
        .unwrap_or(&[]);
    let sig_const =
        const_bindings_from_type_params(context, state_sig.type_parameters, method_spec_args);
    let sig_comp = composite_const_bindings_from_type_params(
        context,
        state_sig.type_parameters,
        method_spec_args,
    );
    let sig_types =
        type_param_bindings_from_type_params(context, state_sig.type_parameters, method_spec_args);
    sat_req_scope.const_bindings.extend(sig_const.clone());
    sat_ens_scope.const_bindings.extend(sig_const);
    sat_req_scope
        .composite_const_bindings
        .extend(sig_comp.clone());
    sat_ens_scope.composite_const_bindings.extend(sig_comp);
    sat_req_scope.type_param_bindings.extend(sig_types.clone());
    sat_ens_scope.type_param_bindings.extend(sig_types);
    let trait_params = context
        .syntax
        .items
        .type_parameters(trait_def.type_parameters);
    let trait_args = context
        .syntax
        .type_references
        .type_reference_handles(conf.trait_arguments);
    for (trait_param, &arg_handle) in trait_params.iter().zip(trait_args.iter()) {
        let param_name = trait_param.name.as_str(context.syntax).to_owned();
        bind_trait_argument(
            context,
            trait_param,
            arg_handle,
            requires_scope.spec_type_args,
            &mut sat_req_scope,
            &mut sat_ens_scope,
        );
        let arg_math_sym = context
            .resolved
            .type_symbol(context.dense_index, arg_handle)
            .or_else(
                || match context.syntax.type_references.type_reference(arg_handle) {
                    syntax_trees::types::TypeReferenceNode::ConstExpression(expr_handle) => context
                        .resolved
                        .expression_symbol(context.dense_index, *expr_handle),
                    _ => None,
                },
            )
            .filter(|sym| {
                context
                    .resolved
                    .mathematical_definitions
                    .iter()
                    .any(|(known, _)| known == sym)
            });
        if let Some(math_sym) = arg_math_sym {
            sat_req_scope
                .relation_bindings
                .push((param_name.clone(), math_sym));
            sat_ens_scope
                .relation_bindings
                .push((param_name.clone(), math_sym));
        }
        let arg_name_opt = match context.syntax.type_references.type_reference(arg_handle) {
            syntax_trees::types::TypeReferenceNode::Named(arg_ident) => {
                Some(arg_ident.as_str(context.syntax).to_owned())
            }
            syntax_trees::types::TypeReferenceNode::ConstExpression(expr_handle) => {
                if let Ok((term, ty)) =
                    lower_scalar_term(context, requires_scope, *expr_handle, None)
                {
                    sat_req_scope
                        .const_bindings
                        .push((param_name.clone(), term.clone(), ty));
                    sat_ens_scope
                        .const_bindings
                        .push((param_name.clone(), term, ty));
                    None
                } else if let ExpressionNode::Name { members, .. } =
                    context.syntax.expressions.expression(*expr_handle)
                {
                    context
                        .syntax
                        .expressions
                        .identifier_path_members(*members)
                        .last()
                        .map(|ident| ident.as_str(context.syntax).to_owned())
                } else {
                    None
                }
            }
            _ => None,
        };
        if let Some(arg_name) = arg_name_opt {
            if let Some((_, term, ty)) = requires_scope
                .const_bindings
                .iter()
                .find(|(name, _, _)| name == &arg_name)
                .cloned()
            {
                sat_req_scope
                    .const_bindings
                    .push((param_name.clone(), term.clone(), ty));
                sat_ens_scope
                    .const_bindings
                    .push((param_name.clone(), term, ty));
            }
            if let Some(&(_, const_id)) = requires_scope
                .composite_const_bindings
                .iter()
                .find(|(name, _)| name == &arg_name)
            {
                sat_req_scope
                    .composite_const_bindings
                    .push((param_name.clone(), const_id));
                sat_ens_scope
                    .composite_const_bindings
                    .push((param_name, const_id));
            }
        }
    }
    let mut trait_has_explicit_requires = false;
    let mut trait_requires_all_trivial = true;
    for contract in &sig_contracts {
        if contract.kind == CapabilityContractKind::Requires {
            trait_has_explicit_requires = true;
            for fact in context.syntax.items.proof_facts(contract.facts) {
                let is_true = matches!(
                    fact,
                    ProofFact::Expression(expr)
                        if matches!(
                            context.syntax.expressions.expression(*expr),
                            ExpressionNode::Boolean(true)
                        )
                );
                if !is_true {
                    trait_requires_all_trivial = false;
                }
            }
        }
    }
    // Behavioral subtyping: when a trait explicitly states `requires true` (or omits
    // `requires` while an implementation adds a proof/relation precondition), a conformer
    // may not strengthen the precondition with a non-trivial `requires` clause.
    if trait_requires_all_trivial {
        let stronger_requirement = context
            .syntax
            .items
            .capability_contracts(machine_decl.contracts)
            .iter()
            .filter(|c| c.kind == CapabilityContractKind::Requires)
            .flat_map(|c| context.syntax.items.proof_facts(c.facts))
            .find(|fact| {
                if matches!(
                    fact,
                    ProofFact::Expression(expr)
                        if matches!(
                            context.syntax.expressions.expression(*expr),
                            ExpressionNode::Boolean(true)
                        )
                ) {
                    return false;
                }
                if trait_has_explicit_requires {
                    return true;
                }
                matches!(
                    fact,
                    ProofFact::Expression(expr)
                        if matches!(
                            context.syntax.expressions.expression(*expr),
                            ExpressionNode::Call(call)
                                if super::propositions::is_mere_call(context, *expr, call)
                        )
                )
            });
        if let Some(fact) = stronger_requirement {
            let owner = conf
                .alias
                .as_ref()
                .unwrap_or(&conf.trait_name)
                .as_str(context.syntax);
            // Compare the declarations as written. The obligation must
            // hold for every specialization of the member's const binders.
            let names = &requires_scope.formal_names;
            let clause = clause_text_from_proof_fact(context.syntax, names, &[], &[], false, fact)
                .render(&|position| {
                    names
                        .get(position)
                        .cloned()
                        .unwrap_or_else(|| format!("argument {}", position + 1))
                });
            return Err(crate::reject(
                machine_id,
                crate::SourceOrigin::of(machine_decl.name.source_span()),
                format!(
                    "conformance member requires clause is stronger than its trait requirement: cannot prove that requirement `{machine_name}` implies `{clause}` required by implementation `{owner}::{machine_name}`"
                ),
            ));
        }
    }
    for contract in sig_contracts {
        let facts: Vec<ProofFact> = context.syntax.items.proof_facts(contract.facts).to_vec();
        match contract.kind {
            CapabilityContractKind::Requires => {
                for fact in facts {
                    lower_signature_fact(
                        context,
                        &sat_req_scope,
                        fact,
                        signature,
                        false,
                        requires_clauses,
                    )?;
                }
            }
            CapabilityContractKind::Ensures => {
                for fact in facts {
                    lower_inherited_guarantee(
                        context,
                        &sat_ens_scope,
                        fact,
                        signature,
                        ensures_clauses,
                        ensures_texts,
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
                        lower_proof_fact(context, &sat_req_scope, fact, &mut guard_clauses)?;
                    }
                    let guard = crash_guard_from_clauses(guard_clauses, machine_id)?;
                    push_crash_route(authored_crash_routes, cause, guard);
                } else {
                    push_crash_route(
                        authored_crash_routes,
                        cause,
                        terminal_psi::CrashRouteGuard::Truth,
                    );
                }
            }
            CapabilityContractKind::EnsuresForResultCase { result_case } => {
                lower_ensures_for_result_case(
                    context,
                    machine_id,
                    &sat_ens_scope,
                    result_case,
                    facts,
                    ensures_clauses,
                )?;
            }
        }
    }
    Ok(())
}
