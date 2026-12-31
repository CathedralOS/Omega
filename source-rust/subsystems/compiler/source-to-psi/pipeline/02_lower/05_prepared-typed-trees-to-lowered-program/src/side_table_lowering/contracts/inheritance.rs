// Trait contract inheritance (`satisfies`), enclosing conformance contract inheritance, outcome-specific `ensures`, and caller-bound trait contract propagation.

use super::*;

pub(super) fn inherit_satisfies_trait_contracts(
    context: &mut super::ContractContext<'_, '_>,
    machine_id: MachineId,
    machine_declaration: &Machine,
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
        .satisfies_clauses(machine_declaration.satisfies)
        .to_vec();
    let machine_name = machine_declaration.name.as_str(context.syntax);
    for sat in satisfies_list {
        let requirement = sat
            .requirement
            .as_ref()
            .map(|name| name.as_str(context.syntax))
            .unwrap_or(machine_name);
        let invalid = || {
            Unserved::Contract("satisfies requires a resolved trait method").at_machine(machine_id)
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
        let signature_handle = if candidates.len() == 1 {
            candidates[0]
        } else if candidates.len() > 1 {
            let machine_tp_len = machine_declaration.type_parameters.len();
            let entry_parameters: Vec<syntax_trees::item::StateParameterHandle> = context
                .syntax
                .items
                .state_handles(machine_declaration.states)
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
                .filter(|&signature_handle| {
                    let sig_def = context.syntax.items.state_signature(signature_handle);
                    if sig_def.type_parameters.len() != machine_tp_len {
                        return false;
                    }
                    let signature_parameters = context.syntax.items.state_parameters(sig_def.parameters);
                    if signature_parameters.len() != entry_parameters.len() {
                        return false;
                    }
                    signature_parameters.iter().zip(entry_parameters.iter()).all(|(&sp, &mp)| {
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
        let state_signature = context.syntax.items.state_signature(signature_handle);
        let signature_contracts: Vec<CapabilityContract> = context
            .syntax
            .items
            .capability_contracts(state_signature.contracts)
            .to_vec();
        if signature_contracts.is_empty() {
            continue;
        }
        let mut sat_req_scope = requires_scope.clone();
        let mut sat_ens_scope = ensures_scope.clone();
        let mut signature_parameter_names: Vec<Arc<str>> = context
            .syntax
            .items
            .state_parameters(state_signature.parameters)
            .iter()
            .map(|&param_handle| {
                Arc::from(
                    context
                        .syntax
                        .items
                        .state_parameter(param_handle)
                        .name
                        .as_str(context.syntax),
                )
            })
            .collect();
        signature_parameter_names.extend(
            context
                .syntax
                .items
                .type_parameters(state_signature.type_parameters)
                .iter()
                .filter(|parameter| matches!(parameter.kind, TypeParameterKind::Value { .. }))
                .map(|parameter| Arc::from(parameter.name.as_str(context.syntax))),
        );
        let bindings = const_bindings_from_type_params(
            context,
            state_signature.type_parameters,
            sat_req_scope.spec_type_args,
        );
        sat_req_scope.const_bindings.extend_from_slice(&bindings);
        sat_ens_scope.const_bindings.extend(bindings);
        if signature_parameter_names.len() == sat_req_scope.formals.len() {
            sat_req_scope.set_formal_names(&signature_parameter_names);
            sat_ens_scope.set_formal_names(&signature_parameter_names);
        }
        for contract in signature_contracts {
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
                CapabilityContractKind::CallbackDelegation { .. } => {}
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
        return Err(
            Unserved::Contract("outcome-specific ensures on a result without cases")
                .at_machine(machine_id),
        );
    };
    let Some(case_ident) = context
        .syntax
        .items
        .identifier_path_members(result_case)
        .last()
    else {
        return Err(
            Unserved::Contract("outcome-specific ensures missing result case name")
                .at_machine(machine_id),
        );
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
        return Err(Unserved::Contract("unresolved qualified result case").at_machine(machine_id));
    }
    let case_index = context
        .case_index(record_id, selected, case_name)
        .ok_or_else(|| {
            Unserved::Contract("outcome-specific ensures names an unknown result case")
                .at_machine(machine_id)
        })?;
    let record = context.records.get(record_id).ok_or_else(|| {
        Unserved::Contract("outcome-specific ensures missing record definition")
            .at_machine(machine_id)
    })?;
    let StorageShape::Sum(cases) = &record.shape else {
        return Err(
            Unserved::Contract("outcome-specific ensures on a non-sum result")
                .at_machine(machine_id),
        );
    };
    let case = cases.get(case_index).ok_or_else(|| {
        Unserved::Contract("outcome-specific ensures case index out of bounds")
            .at_machine(machine_id)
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
        let spec_type_arguments = context.plan_type_args(caller_plan);
        if spec_type_arguments.is_empty() {
            continue;
        }
        let Some(caller_decl) = context.machine_decl(caller_plan.source) else {
            continue;
        };
        let caller_parameters = context
            .syntax
            .items
            .type_parameters(caller_decl.type_parameters);
        for (type_param, &raw_arg) in caller_parameters.iter().zip(spec_type_arguments.iter()) {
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
                return Err(crate::Unserved::Contract(
                    "static argument does not implement the bound trait",
                )
                .at_machine(caller_plan.machine_id));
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
                syntax_trees::types::TypeReferenceNode::Reference { .. }
                | syntax_trees::types::TypeReferenceNode::Constrained { .. }
                | syntax_trees::types::TypeReferenceNode::FixedArray { .. }
                | syntax_trees::types::TypeReferenceNode::Slice { .. }
                | syntax_trees::types::TypeReferenceNode::StaticSelection(_)
                | syntax_trees::types::TypeReferenceNode::ConstructorCarrier(_)
                | syntax_trees::types::TypeReferenceNode::Callable { .. }
                | syntax_trees::types::TypeReferenceNode::ConstExpression(_)
                | syntax_trees::types::TypeReferenceNode::SomeOpening(_)
                | syntax_trees::types::TypeReferenceNode::Unit => continue,
            };
            let caller_const_bindings = const_bindings_from_type_params(
                context,
                caller_decl.type_parameters,
                spec_type_arguments,
            );
            let caller_composite_bindings = composite_const_bindings_from_type_params(
                context,
                caller_decl.type_parameters,
                spec_type_arguments,
            );
            let trait_parameters = context
                .syntax
                .items
                .type_parameters(trait_def.type_parameters);
            for &sig_handle in context.syntax.items.state_signatures(trait_def.machines) {
                let state_signature = context.syntax.items.state_signature(sig_handle);
                let signature_contracts: Vec<CapabilityContract> = context
                    .syntax
                    .items
                    .capability_contracts(state_signature.contracts)
                    .to_vec();
                if signature_contracts.is_empty() {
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
                    let plan_info = context.machine_plan(target_machine_id).copied();
                    let plan_spec_arguments: Vec<u32> = plan_info
                        .map(|plan| context.plan_type_args(&plan).to_vec())
                        .unwrap_or_default();
                    let Some(signature) = signatures.get_mut(target_machine_id) else {
                        continue;
                    };
                    let mut sat_req_scope = ClauseScope::from_signature(
                        context,
                        target_machine_id,
                        &plan_spec_arguments,
                        None,
                        signature,
                        false,
                    );
                    let mut sat_ens_scope = ClauseScope::from_signature(
                        context,
                        target_machine_id,
                        &plan_spec_arguments,
                        None,
                        signature,
                        true,
                    );
                    if let Some(plan) = plan_info
                        && let Some(member_decl) = context.machine_decl(plan.source)
                    {
                        sat_req_scope.conformance = plan.source.conformance();
                        sat_ens_scope.conformance = plan.source.conformance();
                        let conf_parameters = match plan.source {
                            super::super::context::MachineSource::ConformanceMember {
                                conformance_item,
                                ..
                            } => match context.syntax.items.item(conformance_item) {
                                syntax_trees::item::Item::Conformance(conformance) => {
                                    Some(conformance.type_parameters)
                                }
                                _ => None,
                            },
                            _ => None,
                        };
                        if let Some(conf_parameters) = conf_parameters {
                            let conf_count =
                                context.syntax.items.type_parameters(conf_parameters).len();
                            let conf_arguments =
                                &plan_spec_arguments[..plan_spec_arguments.len().min(conf_count)];
                            let mach_arguments =
                                plan_spec_arguments.get(conf_count..).unwrap_or(&[]);
                            let conf_const = const_bindings_from_type_params(
                                context,
                                conf_parameters,
                                conf_arguments,
                            );
                            let conf_comp = composite_const_bindings_from_type_params(
                                context,
                                conf_parameters,
                                conf_arguments,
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
                                mach_arguments,
                            );
                            let mach_comp = composite_const_bindings_from_type_params(
                                context,
                                member_decl.type_parameters,
                                mach_arguments,
                            );
                            sat_req_scope.const_bindings.extend(mach_const.clone());
                            sat_ens_scope.const_bindings.extend(mach_const);
                            sat_req_scope
                                .composite_const_bindings
                                .extend(mach_comp.clone());
                            sat_ens_scope.composite_const_bindings.extend(mach_comp);
                            let signature_const = const_bindings_from_type_params(
                                context,
                                state_signature.type_parameters,
                                mach_arguments,
                            );
                            let signature_comp = composite_const_bindings_from_type_params(
                                context,
                                state_signature.type_parameters,
                                mach_arguments,
                            );
                            let signature_types = type_param_bindings_from_type_params(
                                context,
                                state_signature.type_parameters,
                                mach_arguments,
                            );
                            sat_req_scope.const_bindings.extend(signature_const.clone());
                            sat_ens_scope.const_bindings.extend(signature_const);
                            sat_req_scope
                                .composite_const_bindings
                                .extend(signature_comp.clone());
                            sat_ens_scope
                                .composite_const_bindings
                                .extend(signature_comp);
                            sat_req_scope
                                .type_param_bindings
                                .extend(signature_types.clone());
                            sat_ens_scope.type_param_bindings.extend(signature_types);
                        } else {
                            let mach_const = const_bindings_from_type_params(
                                context,
                                member_decl.type_parameters,
                                &plan_spec_arguments,
                            );
                            let mach_comp = composite_const_bindings_from_type_params(
                                context,
                                member_decl.type_parameters,
                                &plan_spec_arguments,
                            );
                            sat_req_scope.const_bindings.extend(mach_const.clone());
                            sat_ens_scope.const_bindings.extend(mach_const);
                            sat_req_scope
                                .composite_const_bindings
                                .extend(mach_comp.clone());
                            sat_ens_scope.composite_const_bindings.extend(mach_comp);
                            let signature_const = const_bindings_from_type_params(
                                context,
                                state_signature.type_parameters,
                                &plan_spec_arguments,
                            );
                            let signature_comp = composite_const_bindings_from_type_params(
                                context,
                                state_signature.type_parameters,
                                &plan_spec_arguments,
                            );
                            let signature_types = type_param_bindings_from_type_params(
                                context,
                                state_signature.type_parameters,
                                &plan_spec_arguments,
                            );
                            sat_req_scope.const_bindings.extend(signature_const.clone());
                            sat_ens_scope.const_bindings.extend(signature_const);
                            sat_req_scope
                                .composite_const_bindings
                                .extend(signature_comp.clone());
                            sat_ens_scope
                                .composite_const_bindings
                                .extend(signature_comp);
                            sat_req_scope
                                .type_param_bindings
                                .extend(signature_types.clone());
                            sat_ens_scope.type_param_bindings.extend(signature_types);
                        }
                    }
                    let mut signature_parameter_names: Vec<Arc<str>> = context
                        .syntax
                        .items
                        .state_parameters(state_signature.parameters)
                        .iter()
                        .map(|&param_handle| {
                            Arc::from(
                                context
                                    .syntax
                                    .items
                                    .state_parameter(param_handle)
                                    .name
                                    .as_str(context.syntax),
                            )
                        })
                        .collect();
                    signature_parameter_names.extend(
                        context
                            .syntax
                            .items
                            .type_parameters(state_signature.type_parameters)
                            .iter()
                            .filter(|parameter| {
                                matches!(parameter.kind, TypeParameterKind::Value { .. })
                            })
                            .map(|parameter| Arc::from(parameter.name.as_str(context.syntax))),
                    );
                    if signature_parameter_names.len() == signature.parameters.len() {
                        sat_req_scope.set_formal_names(&signature_parameter_names);
                        sat_ens_scope.set_formal_names(&signature_parameter_names);
                    }
                    for (trait_param, &arg_handle) in
                        trait_parameters.iter().zip(trait_args_handles.iter())
                    {
                        let parameter_name: Arc<str> =
                            Arc::from(trait_param.name.as_str(context.syntax));
                        bind_trait_argument(
                            context,
                            trait_param,
                            arg_handle,
                            spec_type_arguments,
                            &mut sat_req_scope,
                            &mut sat_ens_scope,
                        );
                        match context.syntax.type_references.type_reference(arg_handle) {
                            syntax_trees::types::TypeReferenceNode::Named(arg_ident) => {
                                let argument_name = arg_ident.as_str(context.syntax);
                                if let Some((_, term, ty)) = caller_const_bindings
                                    .iter()
                                    .chain(sat_req_scope.const_bindings.iter())
                                    .find(|(binding_name, _, _)| {
                                        binding_name.as_ref() == argument_name
                                    })
                                    .cloned()
                                    .or_else(|| {
                                        lookup_const_item_scalar(
                                            context,
                                            &sat_req_scope,
                                            context
                                                .resolved
                                                .type_symbol(context.dense_index, arg_handle)?,
                                        )
                                        .map(|(term, ty)| (Arc::from(""), term, ty))
                                    })
                                {
                                    sat_req_scope.const_bindings.push((
                                        parameter_name.clone(),
                                        term.clone(),
                                        ty,
                                    ));
                                    sat_ens_scope.const_bindings.push((
                                        parameter_name.clone(),
                                        term,
                                        ty,
                                    ));
                                }
                                if let Some(&(_, const_id)) = caller_composite_bindings
                                    .iter()
                                    .chain(sat_req_scope.composite_const_bindings.iter())
                                    .find(|(binding_name, _)| {
                                        binding_name.as_ref() == argument_name
                                    })
                                {
                                    sat_req_scope
                                        .composite_const_bindings
                                        .push((parameter_name.clone(), const_id));
                                    sat_ens_scope
                                        .composite_const_bindings
                                        .push((parameter_name, const_id));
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
                                        parameter_name.clone(),
                                        term.clone(),
                                        ty,
                                    ));
                                    sat_ens_scope.const_bindings.push((
                                        parameter_name.clone(),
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
                                    let argument_name = last_ident.as_str(context.syntax);
                                    if let Some((_, term, ty)) = caller_const_bindings
                                        .iter()
                                        .find(|(binding_name, _, _)| {
                                            binding_name.as_ref() == argument_name
                                        })
                                        .cloned()
                                    {
                                        sat_req_scope.const_bindings.push((
                                            parameter_name.clone(),
                                            term.clone(),
                                            ty,
                                        ));
                                        sat_ens_scope.const_bindings.push((
                                            parameter_name.clone(),
                                            term,
                                            ty,
                                        ));
                                    }
                                    if let Some(&(_, const_id)) = caller_composite_bindings
                                        .iter()
                                        .chain(sat_req_scope.composite_const_bindings.iter())
                                        .find(|(binding_name, _)| {
                                            binding_name.as_ref() == argument_name
                                        })
                                    {
                                        sat_req_scope
                                            .composite_const_bindings
                                            .push((parameter_name.clone(), const_id));
                                        sat_ens_scope
                                            .composite_const_bindings
                                            .push((parameter_name, const_id));
                                    }
                                }
                            }
                            syntax_trees::types::TypeReferenceNode::Reference { .. }
                            | syntax_trees::types::TypeReferenceNode::Constrained { .. }
                            | syntax_trees::types::TypeReferenceNode::FixedArray { .. }
                            | syntax_trees::types::TypeReferenceNode::Slice { .. }
                            | syntax_trees::types::TypeReferenceNode::Generic { .. }
                            | syntax_trees::types::TypeReferenceNode::StaticSelection(_)
                            | syntax_trees::types::TypeReferenceNode::ConstructorCarrier(_)
                            | syntax_trees::types::TypeReferenceNode::Callable { .. }
                            | syntax_trees::types::TypeReferenceNode::SomeOpening(_)
                            | syntax_trees::types::TypeReferenceNode::Unit => {}
                        }
                    }
                    let mut requires_clauses = signature.requires.to_vec();
                    let mut ensures_clauses = signature.ensures.to_vec();
                    let mut authored_crash_routes = match &signature.crashes {
                        crate::body::CrashCeiling::Authored(routes) => routes.clone(),
                        _ => Vec::new(),
                    };
                    let mut added_crash_route = false;
                    for contract in &signature_contracts {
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
                            CapabilityContractKind::CallbackDelegation { .. } => {}
                        }
                    }
                    if added_crash_route && !authored_crash_routes.is_empty() {
                        authored_crash_routes.sort_by_key(|bucket| bucket.cause);
                        signature.crashes =
                            crate::body::CrashCeiling::Authored(authored_crash_routes);
                    }
                    if !requires_clauses.is_empty() {
                        signature.requires = std::sync::Arc::from(crate::canonical::clauses(
                            requires_clauses,
                            crate::canonical::Repeated::Merge,
                            target_machine_id,
                        )?);
                    }
                    if !ensures_clauses.is_empty() {
                        signature.ensures = std::sync::Arc::from(crate::canonical::clauses(
                            ensures_clauses,
                            crate::canonical::Repeated::Merge,
                            target_machine_id,
                        )?);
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
        .and_then(|handle| context.type_reference_type(handle))
        .and_then(|ty| context.integer_type(ty))
        .map(ScalarType::Integer);
    lower_scalar_term(context, scope, const_def.value(), expected).ok()
}

pub(super) fn inherit_enclosing_conformance_trait_contracts(
    context: &mut super::ContractContext<'_, '_>,
    machine_id: MachineId,
    conformance: Option<syntax_trees::item::ItemHandle>,
    machine_declaration: &Machine,
    requires_scope: &ClauseScope<'_>,
    ensures_scope: &ClauseScope<'_>,
    signature: &mut Signature,
    requires_clauses: &mut Vec<Proposition>,
    ensures_clauses: &mut Vec<Proposition>,
    ensures_texts: &mut Vec<Option<crate::ClauseText>>,
    authored_crash_routes: &mut Vec<terminal_psi::CrashRouteBucket>,
) -> Checked<()> {
    let machine_name = machine_declaration.name.as_str(context.syntax);
    let Some(item) = conformance else {
        return Ok(());
    };
    let Item::Conformance(conf) = context.syntax.items.item(item) else {
        return Err(crate::Unserved::Contract("invalid conformance owner").at_machine(machine_id));
    };
    let Some(trait_def) = context
        .conformance_owner(item)
        .and_then(|symbol| context.trait_definition(symbol))
    else {
        return Err(
            crate::Unserved::Contract("missing resolved trait for conformance")
                .at_machine(machine_id),
        );
    };
    let mut matched_signature = None;
    for &sig_handle in context.syntax.items.state_signatures(trait_def.machines) {
        let state_signature = context.syntax.items.state_signature(sig_handle);
        if state_signature.name.as_str(context.syntax) == machine_name {
            matched_signature = Some(sig_handle);
            break;
        }
    }
    let Some(sig_handle) = matched_signature else {
        return Ok(());
    };
    let state_signature = context.syntax.items.state_signature(sig_handle);
    let has_static_callback_parameter = context
        .syntax
        .items
        .type_parameters(state_signature.type_parameters)
        .iter()
        .any(|param| {
            matches!(
                param.kind,
                syntax_trees::item::TypeParameterKind::Const { .. }
            )
        });
    if matches!(signature.reaches, crate::body::Ceiling::Inferred) {
        if !state_signature.service_reaches.is_empty() && has_static_callback_parameter {
            let Some(services) =
                context.lower_service_reaches_or_defer(state_signature.service_reaches)
            else {
                return Ok(());
            };
            signature.reaches = crate::body::Ceiling::Authored(services);
        } else if state_signature.service_reaches.is_empty()
            && !state_signature
                .service_reach_keyword_source_spans
                .is_empty()
        {
            signature.reaches = crate::body::Ceiling::Authored(Vec::new());
        }
    }
    let signature_contracts: Vec<CapabilityContract> = context
        .syntax
        .items
        .capability_contracts(state_signature.contracts)
        .to_vec();
    if signature_contracts.is_empty() {
        return Ok(());
    }
    let mut sat_req_scope = requires_scope.clone();
    let mut sat_ens_scope = ensures_scope.clone();
    let signature_parameter_names: Vec<Arc<str>> = context
        .syntax
        .items
        .state_parameters(state_signature.parameters)
        .iter()
        .map(|&param_handle| {
            Arc::from(
                context
                    .syntax
                    .items
                    .state_parameter(param_handle)
                    .name
                    .as_str(context.syntax),
            )
        })
        .collect();
    if signature_parameter_names.len() == sat_req_scope.formals.len() {
        sat_req_scope.set_formal_names(&signature_parameter_names);
        sat_ens_scope.set_formal_names(&signature_parameter_names);
    }
    let conf_param_count = context
        .syntax
        .items
        .type_parameters(conf.type_parameters)
        .len();
    let method_spec_arguments = requires_scope
        .spec_type_args
        .get(conf_param_count..)
        .unwrap_or(&[]);
    let signature_const = const_bindings_from_type_params(
        context,
        state_signature.type_parameters,
        method_spec_arguments,
    );
    let signature_comp = composite_const_bindings_from_type_params(
        context,
        state_signature.type_parameters,
        method_spec_arguments,
    );
    let signature_types = type_param_bindings_from_type_params(
        context,
        state_signature.type_parameters,
        method_spec_arguments,
    );
    sat_req_scope.const_bindings.extend(signature_const.clone());
    sat_ens_scope.const_bindings.extend(signature_const);
    sat_req_scope
        .composite_const_bindings
        .extend(signature_comp.clone());
    sat_ens_scope
        .composite_const_bindings
        .extend(signature_comp);
    sat_req_scope
        .type_param_bindings
        .extend(signature_types.clone());
    sat_ens_scope.type_param_bindings.extend(signature_types);
    let trait_parameters = context
        .syntax
        .items
        .type_parameters(trait_def.type_parameters);
    let trait_arguments = context
        .syntax
        .type_references
        .type_reference_handles(conf.trait_arguments);
    for (trait_param, &arg_handle) in trait_parameters.iter().zip(trait_arguments.iter()) {
        let parameter_name: Arc<str> = Arc::from(trait_param.name.as_str(context.syntax));
        bind_trait_argument(
            context,
            trait_param,
            arg_handle,
            requires_scope.spec_type_args,
            &mut sat_req_scope,
            &mut sat_ens_scope,
        );
        let argument_math_symbol = context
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
        if let Some(math_sym) = argument_math_symbol {
            sat_req_scope
                .relation_bindings
                .push((parameter_name.clone(), math_sym));
            sat_ens_scope
                .relation_bindings
                .push((parameter_name.clone(), math_sym));
        }
        let argument_name_opt = match context.syntax.type_references.type_reference(arg_handle) {
            syntax_trees::types::TypeReferenceNode::Named(arg_ident) => {
                Some(arg_ident.as_str(context.syntax))
            }
            syntax_trees::types::TypeReferenceNode::ConstExpression(expr_handle) => {
                if let Ok((term, ty)) =
                    lower_scalar_term(context, requires_scope, *expr_handle, None)
                {
                    sat_req_scope
                        .const_bindings
                        .push((parameter_name.clone(), term.clone(), ty));
                    sat_ens_scope
                        .const_bindings
                        .push((parameter_name.clone(), term, ty));
                    None
                } else if let ExpressionNode::Name { members, .. } =
                    context.syntax.expressions.expression(*expr_handle)
                {
                    context
                        .syntax
                        .expressions
                        .identifier_path_members(*members)
                        .last()
                        .map(|ident| ident.as_str(context.syntax))
                } else {
                    None
                }
            }
            _ => None,
        };
        if let Some(arg_name) = argument_name_opt {
            if let Some((_, term, ty)) = requires_scope
                .const_bindings
                .iter()
                .find(|(name, _, _)| name.as_ref() == arg_name)
                .cloned()
            {
                sat_req_scope
                    .const_bindings
                    .push((parameter_name.clone(), term.clone(), ty));
                sat_ens_scope
                    .const_bindings
                    .push((parameter_name.clone(), term, ty));
            }
            if let Some(&(_, const_id)) = requires_scope
                .composite_const_bindings
                .iter()
                .find(|(name, _)| name.as_ref() == arg_name)
            {
                sat_req_scope
                    .composite_const_bindings
                    .push((parameter_name.clone(), const_id));
                sat_ens_scope
                    .composite_const_bindings
                    .push((parameter_name, const_id));
            }
        }
    }
    let mut trait_has_explicit_requires = false;
    let mut trait_requires_all_trivial = true;
    for contract in &signature_contracts {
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
            .capability_contracts(machine_declaration.contracts)
            .iter()
            .filter(|contract| contract.kind == CapabilityContractKind::Requires)
            .flat_map(|contract| context.syntax.items.proof_facts(contract.facts))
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
            let names = requires_scope.formal_names_vec();
            let clause = clause_text_from_proof_fact(context.syntax, &names, &[], &[], false, fact)
                .render(&|position| {
                    names
                        .get(position)
                        .map(|name| name.as_ref().to_owned())
                        .unwrap_or_else(|| format!("argument {}", position + 1))
                });
            return Err(crate::reject(
                machine_id,
                crate::SourceOrigin::of(machine_declaration.name.source_span()),
                format!(
                    "conformance member requires clause is stronger than its trait requirement: cannot prove that requirement `{machine_name}` implies `{clause}` required by implementation `{owner}::{machine_name}`"
                ),
            ));
        }
    }
    for contract in signature_contracts {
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
            CapabilityContractKind::CallbackDelegation { .. } => {}
        }
    }
    Ok(())
}
