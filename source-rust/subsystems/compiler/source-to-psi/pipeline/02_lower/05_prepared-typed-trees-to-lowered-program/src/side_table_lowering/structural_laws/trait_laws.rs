// Support for `structural_laws`: lowers inherited trait law requirements on
// carrier satisfiers (`satisfies Trait<Carrier>::law`) and generic algebraic
// laws over abstract carrier type parameters (`<T, const Ring: Trait<T>>`).

use super::*;

pub(super) fn inherited_trait_law<'syntax>(
    context: &SideTableContext<'syntax>,
    machine: &Machine,
) -> Option<(
    u32,
    &'syntax syntax_trees::item::StateSignature,
    Vec<(String, u32)>,
)> {
    if machine.boundary {
        return None;
    }
    let syntax = context.syntax;
    for clause in syntax.items.satisfies_clauses(machine.satisfies) {
        let req_ident = clause.requirement.as_ref()?;
        let req_name = req_ident.as_str(syntax);
        let type_arguments = syntax
            .type_references
            .type_reference_handles(clause.arguments);
        if type_arguments.len() != 1 {
            continue;
        }
        let carrier_sym = data_symbol(context, type_arguments[0])?;
        let carrier_sym = if is_recursive(context, carrier_sym) {
            carrier_sym
        } else {
            record_carrier(context, carrier_sym)?
        };
        let trait_symbol = context
            .resolved
            .satisfied_trait(clause.trait_name.source_span())?;
        let Item::Trait(trait_def) = syntax
            .items
            .item(context.item_for_symbol(trait_symbol.raw())?)
        else {
            return None;
        };
        let hierarchy = collect_trait_hierarchy(context, trait_symbol.raw(), trait_def);
        let req_signature = hierarchy.iter().find_map(|&(_, current_trait)| {
            syntax
                .items
                .state_signatures(current_trait.machines)
                .iter()
                .find_map(|&sig_handle| {
                    let sig = syntax.items.state_signature(sig_handle);
                    (sig.name.as_str(syntax) == req_name).then_some(sig)
                })
        })?;
        let has_ensures = syntax
            .items
            .capability_contracts(req_signature.contracts)
            .iter()
            .any(|contract| {
                contract.kind == CapabilityContractKind::Ensures
                    && !syntax.items.proof_facts(contract.facts).is_empty()
            });
        if !has_ensures {
            continue;
        }
        let mut sibling_ops = Vec::new();
        for &cand_sym in &context.resolved.satisfying_machines {
            let Some(candidate) = context
                .item_for_symbol(cand_sym.raw())
                .and_then(|handle| syntax.items.item(handle).as_machine())
            else {
                continue;
            };
            for candidate_clause in syntax.items.satisfies_clauses(candidate.satisfies) {
                let Some(ref candidate_requirement) = candidate_clause.requirement else {
                    continue;
                };
                let candidate_arguments = syntax
                    .type_references
                    .type_reference_handles(candidate_clause.arguments);
                if candidate_arguments.len() != 1
                    || data_symbol(context, candidate_arguments[0]) != Some(carrier_sym)
                {
                    continue;
                }
                if let Some(satisfied_sym) = context
                    .resolved
                    .satisfied_trait(candidate_clause.trait_name.source_span())
                    && hierarchy.iter().any(|&(sym, _)| sym == satisfied_sym.raw())
                {
                    sibling_ops.push((
                        candidate_requirement.as_str(syntax).to_owned(),
                        cand_sym.raw(),
                    ));
                }
            }
        }
        return Some((carrier_sym, req_signature, sibling_ops));
    }
    None
}

fn collect_trait_hierarchy<'syntax>(
    context: &SideTableContext<'syntax>,
    root_symbol: u32,
    root_def: &'syntax syntax_trees::item::TraitDefinition,
) -> Vec<(u32, &'syntax syntax_trees::item::TraitDefinition)> {
    let syntax = context.syntax;
    let mut hierarchy = Vec::new();
    let mut stack = vec![(root_symbol, root_def)];
    while let Some((sym, def)) = stack.pop() {
        if hierarchy.iter().any(|&(seen, _)| seen == sym) {
            continue;
        }
        hierarchy.push((sym, def));
        let child_tparams = syntax.items.type_parameters(def.type_parameters);
        let child_carrier_name = child_tparams.first().map(|tp| tp.name.as_str(syntax));
        for &parent_ref in syntax.type_references.type_reference_handles(def.parents) {
            let Some(parent_sym) = context
                .resolved
                .type_symbol(context.dense_index, parent_ref)
                .map(|s| s.raw())
                .or_else(|| data_symbol(context, parent_ref))
            else {
                continue;
            };
            let Some(parent_item) = context.item_for_symbol(parent_sym) else {
                continue;
            };
            let Item::Trait(parent_def) = syntax.items.item(parent_item) else {
                continue;
            };
            if parent_def.is_boundary {
                continue;
            }
            let parent_tparams = syntax.items.type_parameters(parent_def.type_parameters);
            if parent_tparams.len() != 1 {
                continue;
            }
            // Verify parent trait is instantiated with the child trait's carrier parameter.
            if let syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } =
                syntax.type_references.type_reference(parent_ref)
            {
                let arg_handles = syntax.type_references.type_reference_handles(*arguments);
                if arg_handles.len() != 1 {
                    continue;
                }
                let matches_carrier = matches!(
                    syntax.type_references.type_reference(arg_handles[0]),
                    syntax_trees::types::TypeReferenceNode::Named(ident)
                        if Some(ident.as_str(syntax)) == child_carrier_name
                );
                if !matches_carrier {
                    continue;
                }
            } else {
                continue;
            }
            stack.push((parent_sym, parent_def));
        }
    }
    hierarchy
}

struct AbstractTraitLawInfo<'syntax> {
    carrier_param_name: &'syntax str,
    trait_params: Vec<(
        &'syntax str,
        u32,
        &'syntax syntax_trees::item::TraitDefinition,
    )>,
    state: &'syntax State,
    facts: Vec<(CapabilityContractKind, ExpressionHandle)>,
}

fn abstract_trait_law_info<'syntax>(
    context: &SideTableContext<'syntax>,
    machine: &'syntax Machine,
) -> Option<AbstractTraitLawInfo<'syntax>> {
    if machine.boundary || machine.bodyless || !machine.nested_machines.is_empty() {
        return None;
    }
    let syntax = context.syntax;
    let state = entry(syntax, machine)?;
    if state.return_type.is_valid() {
        return None;
    }
    let type_parameters = syntax.items.type_parameters(machine.type_parameters);
    if type_parameters.is_empty() {
        return None;
    }
    let mut carrier_param_name: Option<&'syntax str> = None;
    let mut trait_params: Vec<(
        &'syntax str,
        u32,
        &'syntax syntax_trees::item::TraitDefinition,
        TypeReferenceHandle,
    )> = Vec::new();
    for type_param in type_parameters {
        match type_param.kind {
            syntax_trees::item::TypeParameterKind::Type => {
                if carrier_param_name.is_some() {
                    return None;
                }
                carrier_param_name = Some(type_param.name.as_str(syntax));
            }
            syntax_trees::item::TypeParameterKind::Const { type_reference } => {
                let bound_sym_raw = context
                    .resolved
                    .type_symbol(context.dense_index, type_reference)
                    .map(|sym| sym.raw())
                    .or_else(|| data_symbol(context, type_reference))?;
                let item_handle = context.item_for_symbol(bound_sym_raw)?;
                let Item::Trait(trait_def) = syntax.items.item(item_handle) else {
                    return None;
                };
                if trait_def.is_boundary {
                    return None;
                }
                let trait_tparams = syntax.items.type_parameters(trait_def.type_parameters);
                if trait_tparams.len() != 1 {
                    return None;
                }
                trait_params.push((
                    type_param.name.as_str(syntax),
                    bound_sym_raw,
                    trait_def,
                    type_reference,
                ));
            }
            syntax_trees::item::TypeParameterKind::Implementation
            | syntax_trees::item::TypeParameterKind::Value { .. }
            | syntax_trees::item::TypeParameterKind::Proof { .. }
            | syntax_trees::item::TypeParameterKind::Machine { .. }
            | syntax_trees::item::TypeParameterKind::Proposition { .. }
            | syntax_trees::item::TypeParameterKind::SomeType => return None,
        }
    }
    let carrier_param_name = carrier_param_name?;
    let mut validated_trait_params = Vec::with_capacity(trait_params.len());
    for (param_name, bound_sym_raw, trait_def, type_reference) in trait_params {
        let syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } =
            syntax.type_references.type_reference(type_reference)
        else {
            return None;
        };
        let arg_handles = syntax.type_references.type_reference_handles(*arguments);
        let [arg_handle] = arg_handles else {
            return None;
        };
        let matches_carrier = matches!(
            syntax.type_references.type_reference(*arg_handle),
            syntax_trees::types::TypeReferenceNode::Named(ident)
                if ident.as_str(syntax) == carrier_param_name
        );
        if !matches_carrier {
            return None;
        }
        validated_trait_params.push((param_name, bound_sym_raw, trait_def));
    }
    let trait_params = validated_trait_params;
    for &param_handle in syntax.items.state_parameters(state.parameters) {
        let parameter = syntax.items.state_parameter(param_handle);
        if parameter.is_mutable {
            return None;
        }
        let syntax_trees::types::TypeReferenceNode::Named(ident) = syntax
            .type_references
            .type_reference(parameter.type_reference)
        else {
            return None;
        };
        if ident.as_str(syntax) != carrier_param_name {
            return None;
        }
    }
    let facts = proof_facts(syntax, machine, state)?;
    let has_identity_ensures = facts.iter().any(|(kind, expr)| {
        *kind == CapabilityContractKind::Ensures
            && matches!(
                syntax.expressions.expression(*expr),
                ExpressionNode::Call(call)
                    if super::super::contracts::is_identity(context, *expr, call)
            )
    });
    if !has_identity_ensures {
        return None;
    }
    Some(AbstractTraitLawInfo {
        carrier_param_name,
        trait_params,
        state,
        facts,
    })
}

pub(in crate::side_table_lowering) fn is_abstract_trait_law(
    context: &SideTableContext<'_>,
    machine: &Machine,
) -> bool {
    abstract_trait_law_info(context, machine).is_some()
}

/// Returns `true` when `machine` declares at least one `ensures |proof|::Identity`
/// contract clause on its entry state.
pub(in crate::side_table_lowering) fn has_identity_ensures_clause(
    context: &SideTableContext<'_>,
    machine: &Machine,
) -> bool {
    let syntax = context.syntax;
    let Some(state) = entry(syntax, machine) else {
        return false;
    };
    for contract in syntax
        .items
        .capability_contracts(machine.contracts)
        .iter()
        .chain(syntax.items.capability_contracts(state.contracts).iter())
    {
        if contract.kind != CapabilityContractKind::Ensures {
            continue;
        }
        for fact in syntax.items.proof_facts(contract.facts) {
            if let ProofFact::Expression(expr) = fact
                && let ExpressionNode::Call(call) = syntax.expressions.expression(*expr)
                && super::super::contracts::is_identity(context, *expr, call)
            {
                return true;
            }
        }
    }
    false
}

fn trait_call_members<'syntax>(
    syntax: &'syntax syntax_trees::SyntaxTrees,
    call: &'syntax syntax_trees::expression::TableCallExpression,
    default_trait_parameter: Option<&'syntax str>,
) -> Option<(&'syntax str, &'syntax str)> {
    if call.target_is_static
        && call.receiver.is_valid()
        && let ExpressionNode::Name { members, .. } = syntax.expressions.expression(call.receiver)
        && let [owner] = syntax.expressions.identifier_path_members(*members)
        && !call.target.as_str(syntax).is_empty()
    {
        return Some((owner.as_str(syntax), call.target.as_str(syntax)));
    }
    if call.callee.is_valid()
        && let ExpressionNode::Name { members, .. } = syntax.expressions.expression(call.callee)
    {
        return match syntax.expressions.identifier_path_members(*members) {
            [only] => Some((default_trait_parameter?, only.as_str(syntax))),
            [owner, method] => Some((owner.as_str(syntax), method.as_str(syntax))),
            _ => None,
        };
    }
    let target = call.target.as_str(syntax);
    (!target.is_empty()).then_some((default_trait_parameter?, target))
}

fn lower_abstract_trait_term(
    syntax: &syntax_trees::SyntaxTrees,
    signature: &mut MathematicalSignature,
    expression: ExpressionHandle,
    formal_names: &[String],
    local_aliases: &[(String, TermHandle)],
    op_decls: &[(String, String, u32, usize)],
    trait_alias_map: &[(&str, &str)],
    default_trait_parameter: Option<&str>,
) -> Option<TermHandle> {
    let count = formal_names.len();
    match syntax.expressions.expression(expression) {
        ExpressionNode::Name { members, .. } => {
            let parts = syntax.expressions.identifier_path_members(*members);
            let [ident] = parts else {
                return None;
            };
            let name = ident.as_str(syntax);
            if let Some(&(_, aliased)) = local_aliases.iter().rev().find(|(alias, _)| alias == name)
            {
                return Some(aliased);
            }
            let slot = formal_names.iter().position(|formal| formal == name)?;
            Some(
                signature
                    .arena
                    .insert(Term::Variable((count - 1 - slot) as u32)),
            )
        }
        ExpressionNode::Call(call) => {
            let (raw_qualifier, method_name) =
                trait_call_members(syntax, call, default_trait_parameter)?;
            let qualifier = trait_alias_map
                .iter()
                .find(|&&(from, _)| from == raw_qualifier)
                .map(|&(_, to)| to)
                .unwrap_or(raw_qualifier);
            let &(_, _, decl_index, arity) =
                op_decls.iter().find(|(trait_param, method, _, _)| {
                    trait_param == qualifier && method == method_name
                })?;
            let argument_handles = syntax.expressions.expression_handles(call.arguments);
            if argument_handles.len() != arity {
                return None;
            }
            let mut result = signature.arena.insert(Term::Constant {
                declaration: decl_index,
                levels: Vec::new(),
            });
            for &arg_handle in argument_handles {
                let argument_term = lower_abstract_trait_term(
                    syntax,
                    signature,
                    arg_handle,
                    formal_names,
                    local_aliases,
                    op_decls,
                    trait_alias_map,
                    default_trait_parameter,
                )?;
                result = signature.arena.insert(Term::Apply {
                    function: result,
                    argument: argument_term,
                });
            }
            Some(result)
        }
        _ => None,
    }
}

fn static_argument_single_ident<'syntax>(
    syntax: &'syntax syntax_trees::SyntaxTrees,
    argument: &'syntax syntax_trees::expression::StaticMachineArgument,
) -> Option<&'syntax str> {
    if argument.application.is_some()
        || argument.evidence_projection.is_some()
        || argument.const_literal.is_some()
    {
        return None;
    }
    if argument.type_reference.is_valid() {
        return match syntax
            .type_references
            .type_reference(argument.type_reference)
        {
            syntax_trees::types::TypeReferenceNode::Named(ident) => Some(ident.as_str(syntax)),
            _ => None,
        };
    }
    let [ident] = argument.path.as_ref() else {
        return None;
    };
    Some(ident.as_str(syntax))
}

pub(super) fn append_abstract_trait_law(
    context: &SideTableContext<'_>,
    sources: Option<&source_symbol_table::source_inputs::SourceMap>,
    signature: &mut MathematicalSignature,
    machine: &Machine,
    owner: u32,
    id: MachineId,
) -> Checked<()> {
    let mut in_progress = Vec::new();
    append_abstract_trait_law_inner(
        context,
        sources,
        signature,
        machine,
        owner,
        id,
        &mut in_progress,
    )
}

fn append_abstract_trait_law_inner(
    context: &SideTableContext<'_>,
    sources: Option<&source_symbol_table::source_inputs::SourceMap>,
    signature: &mut MathematicalSignature,
    machine: &Machine,
    owner: u32,
    id: MachineId,
    in_progress: &mut Vec<u32>,
) -> Checked<()> {
    if find_existing_law_statement(signature, owner).is_some() {
        return Ok(());
    }
    let invalid = || Unserved::Contract("unsupported generic algebraic law").at_machine(id);
    if in_progress.contains(&owner) {
        return Err(invalid());
    }
    in_progress.push(owner);
    let result = append_abstract_trait_law_body(
        context,
        sources,
        signature,
        machine,
        owner,
        id,
        in_progress,
    );
    in_progress.pop();
    result
}

fn append_abstract_trait_law_body(
    context: &SideTableContext<'_>,
    sources: Option<&source_symbol_table::source_inputs::SourceMap>,
    signature: &mut MathematicalSignature,
    machine: &Machine,
    owner: u32,
    id: MachineId,
    in_progress: &mut Vec<u32>,
) -> Checked<()> {
    let invalid = || Unserved::Contract("unsupported generic algebraic law").at_machine(id);
    let info = abstract_trait_law_info(context, machine).ok_or_else(invalid)?;
    let syntax = context.syntax;
    let type0 = signature
        .arena
        .insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let carrier_declaration = signature.declarations.len() as u32;
    signature.entries.push(SignatureEntry {
        kind: SignatureEntryKind::TypeParameter {
            declaration: SymbolHandle::from_parts(owner, 1),
        },
        name: Box::from(info.carrier_param_name),
    });
    signature
        .declarations
        .push(Declaration::assumption(0, type0));
    let carrier_type = signature.arena.insert(Term::Constant {
        declaration: carrier_declaration,
        levels: Vec::new(),
    });

    // Collect each trait parameter's full transitive super-trait hierarchy.
    let trait_hierarchies: Vec<(&str, Vec<(u32, &syntax_trees::item::TraitDefinition)>)> = info
        .trait_params
        .iter()
        .map(|&(trait_param_name, trait_sym, trait_def)| {
            (
                trait_param_name,
                collect_trait_hierarchy(context, trait_sym, trait_def),
            )
        })
        .collect();

    // Declare every total trait operation (`Ring::add : T -> T -> T`), including
    // operations inherited from super-traits, as an abstract function constant.
    let mut op_decls: Vec<(String, String, u32, usize)> = Vec::new();
    for &(trait_param_name, ref hierarchy) in &trait_hierarchies {
        for &(_, trait_def) in hierarchy {
            let trait_tparam_name = syntax
                .items
                .type_parameters(trait_def.type_parameters)
                .first()
                .map(|tp| tp.name.as_str(syntax))
                .unwrap_or(info.carrier_param_name);
            for &sig_handle in syntax.items.state_signatures(trait_def.machines) {
                let sig = syntax.items.state_signature(sig_handle);
                let is_carrier_ref = |ty_ref: TypeReferenceHandle| -> bool {
                    ty_ref.is_valid()
                        && matches!(
                            syntax.type_references.type_reference(ty_ref),
                            syntax_trees::types::TypeReferenceNode::Named(ident)
                                if ident.as_str(syntax) == trait_tparam_name
                        )
                };
                if !is_carrier_ref(sig.return_type) {
                    continue;
                }
                // Skip partial operations guarded by `requires` clauses.
                let has_requires =
                    syntax
                        .items
                        .capability_contracts(sig.contracts)
                        .iter()
                        .any(|contract| {
                            contract.kind == CapabilityContractKind::Requires
                                && !syntax.items.proof_facts(contract.facts).is_empty()
                        });
                if has_requires {
                    continue;
                }
                let parameters = syntax.items.state_parameters(sig.parameters);
                if !parameters.iter().all(|&param_handle| {
                    is_carrier_ref(syntax.items.state_parameter(param_handle).type_reference)
                }) {
                    continue;
                }
                let op_name = sig.name.as_str(syntax);
                if op_decls
                    .iter()
                    .any(|(tp, name, _, _)| tp == trait_param_name && name == op_name)
                {
                    continue;
                }
                let mut function_type = carrier_type;
                for _ in 0..parameters.len() {
                    function_type = signature.arena.insert(Term::Pi {
                        domain: carrier_type,
                        codomain: function_type,
                    });
                }
                let declaration_index = signature.declarations.len() as u32;
                signature.entries.push(SignatureEntry {
                    kind: SignatureEntryKind::Function {
                        machine: SymbolHandle::from_parts(owner, 1),
                        cases: None,
                    },
                    name: format!("{trait_param_name}::{op_name}").into_boxed_str(),
                });
                signature
                    .declarations
                    .push(Declaration::assumption(0, function_type));
                op_decls.push((
                    trait_param_name.to_owned(),
                    op_name.to_owned(),
                    declaration_index,
                    parameters.len(),
                ));
            }
        }
    }

    // Declare every trait law (`Ring::add_comm`), including super-trait laws, as an assumed statement.
    let mut law_decls: Vec<(String, String, u32, usize)> = Vec::new();
    for &(trait_param_name, ref hierarchy) in &trait_hierarchies {
        for &(_, trait_def) in hierarchy {
            let trait_tparam_name = syntax
                .items
                .type_parameters(trait_def.type_parameters)
                .first()
                .map(|tp| tp.name.as_str(syntax))
                .unwrap_or(info.carrier_param_name);
            for &sig_handle in syntax.items.state_signatures(trait_def.machines) {
                let sig = syntax.items.state_signature(sig_handle);
                if sig.return_type.is_valid() {
                    continue;
                }
                let law_name = sig.name.as_str(syntax);
                if law_decls
                    .iter()
                    .any(|(tp, name, _, _)| tp == trait_param_name && name == law_name)
                {
                    continue;
                }
                let parameters = syntax.items.state_parameters(sig.parameters);
                let mut signature_formal_names = Vec::with_capacity(parameters.len());
                let mut all_carrier = true;
                for &param_h in parameters {
                    let parameter = syntax.items.state_parameter(param_h);
                    if matches!(
                        syntax.type_references.type_reference(parameter.type_reference),
                        syntax_trees::types::TypeReferenceNode::Named(ident)
                            if ident.as_str(syntax) == trait_tparam_name
                    ) {
                        signature_formal_names.push(parameter.name.as_str(syntax).to_owned());
                    } else {
                        all_carrier = false;
                        break;
                    }
                }
                if !all_carrier {
                    continue;
                }
                let mut signature_premises = Vec::new();
                let mut signature_goals = Vec::new();
                let mut supported = true;
                for contract in syntax.items.capability_contracts(sig.contracts) {
                    for fact in syntax.items.proof_facts(contract.facts) {
                        let ProofFact::Expression(expr_h) = fact else {
                            supported = false;
                            break;
                        };
                        let Some(call) = syntax.expressions.call_if_present(*expr_h) else {
                            supported = false;
                            break;
                        };
                        if !(super::super::contracts::is_identity(context, *expr_h, call)) {
                            supported = false;
                            break;
                        }
                        let [left_h, right_h] =
                            syntax.expressions.expression_handles(call.arguments)
                        else {
                            supported = false;
                            break;
                        };
                        let (Some(left_term), Some(right_term)) = (
                            lower_abstract_trait_term(
                                syntax,
                                signature,
                                *left_h,
                                &signature_formal_names,
                                &[],
                                &op_decls,
                                &[],
                                Some(trait_param_name),
                            ),
                            lower_abstract_trait_term(
                                syntax,
                                signature,
                                *right_h,
                                &signature_formal_names,
                                &[],
                                &op_decls,
                                &[],
                                Some(trait_param_name),
                            ),
                        ) else {
                            supported = false;
                            break;
                        };
                        let eq = signature.arena.insert(Term::Id {
                            ty: carrier_type,
                            left: left_term,
                            right: right_term,
                        });
                        match contract.kind {
                            CapabilityContractKind::Requires => signature_premises.push(eq),
                            CapabilityContractKind::Ensures => signature_goals.push(eq),
                            CapabilityContractKind::EnsuresForResultCase { .. }
                            | CapabilityContractKind::Crashes { .. }
                            | CapabilityContractKind::CallbackDelegation { .. } => {
                                supported = false;
                                break;
                            }
                        }
                    }
                    if !supported {
                        break;
                    }
                }
                if !supported || signature_goals.is_empty() {
                    continue;
                }
                let signature_formals = vec![carrier_type; signature_formal_names.len()];
                for (clause_index, goal) in signature_goals.into_iter().enumerate() {
                    let proposition =
                        statement(signature, &signature_formals, &signature_premises, goal);
                    let statement_position = signature.declarations.len() as u32;
                    let law_index = signature.laws.len() as u32;
                    signature.entries.push(SignatureEntry {
                        kind: SignatureEntryKind::Statement { law: law_index },
                        name: format!("{trait_param_name}::{law_name}").into_boxed_str(),
                    });
                    signature
                        .declarations
                        .push(Declaration::assumption(0, proposition));
                    signature.laws.push(Law {
                        machine: SymbolHandle::from_parts(owner, 1),
                        clause: clause_index as u32,
                        statement: statement_position,
                        formals: signature_formals.clone(),
                        premises: signature_premises.clone(),
                        goal,
                        declared: None,
                        proof: LawProof::Assumed,
                        formal_names: signature_formal_names
                            .iter()
                            .map(|name| Box::from(name.as_str()))
                            .collect(),
                        machine_name: format!("{trait_param_name}::{law_name}").into_boxed_str(),
                        text: Box::from(""),
                        source: Some(sig.name.source_span()),
                    });
                    if clause_index == 0 {
                        law_decls.push((
                            trait_param_name.to_owned(),
                            law_name.to_owned(),
                            statement_position,
                            signature_formal_names.len(),
                        ));
                    }
                }
            }
        }
    }

    // Lower the machine's own formals, requires, ensures, and body citations.
    let formal_names: Vec<String> = syntax
        .items
        .state_parameters(info.state.parameters)
        .iter()
        .map(|&param_handle| {
            syntax
                .items
                .state_parameter(param_handle)
                .name
                .as_str(syntax)
                .to_owned()
        })
        .collect();
    let formals = vec![carrier_type; formal_names.len()];
    let mut premises = Vec::new();
    let mut conclusions = Vec::new();
    for (kind, expr_h) in info.facts {
        let Some(call) = syntax.expressions.call_if_present(expr_h) else {
            return Err(invalid());
        };
        if !(super::super::contracts::is_identity(context, expr_h, call)) {
            return Err(invalid());
        }
        let [left_h, right_h] = syntax.expressions.expression_handles(call.arguments) else {
            return Err(invalid());
        };
        let left_term = lower_abstract_trait_term(
            syntax,
            signature,
            *left_h,
            &formal_names,
            &[],
            &op_decls,
            &[],
            None,
        )
        .ok_or_else(invalid)?;
        let right_term = lower_abstract_trait_term(
            syntax,
            signature,
            *right_h,
            &formal_names,
            &[],
            &op_decls,
            &[],
            None,
        )
        .ok_or_else(invalid)?;
        let eq = signature.arena.insert(Term::Id {
            ty: carrier_type,
            left: left_term,
            right: right_term,
        });
        match kind {
            CapabilityContractKind::Requires => premises.push(eq),
            CapabilityContractKind::Ensures => conclusions.push((eq, expr_h)),
            CapabilityContractKind::EnsuresForResultCase { .. }
            | CapabilityContractKind::Crashes { .. }
            | CapabilityContractKind::CallbackDelegation { .. } => return Err(invalid()),
        }
    }

    let mut local_aliases: Vec<(String, TermHandle)> = Vec::new();
    let mut helper_statements: Vec<(u32, Vec<String>, Vec<u32>, usize)> = Vec::new();
    let mut citations = Vec::new();
    for &stmt_h in syntax.items.statements(info.state.statements) {
        let call_expression = match syntax.statements.statement(stmt_h) {
            StatementNode::LocalData(local_h) => {
                let local = syntax.statements.local_data(*local_h);
                if local.is_mutable || !local.initial_value.is_valid() {
                    return Err(invalid());
                }
                let aliased = lower_abstract_trait_term(
                    syntax,
                    signature,
                    local.initial_value,
                    &formal_names,
                    &local_aliases,
                    &op_decls,
                    &[],
                    None,
                )
                .ok_or_else(invalid)?;
                local_aliases.push((local.name.as_str(syntax).to_owned(), aliased));
                continue;
            }
            StatementNode::Call(call) => call.expression,
            StatementNode::Expression(expr) => *expr,
            _ => return Err(invalid()),
        };
        let Some(call) = syntax.expressions.call_if_present(call_expression) else {
            return Err(invalid());
        };
        let argument_handles = syntax.expressions.expression_handles(call.arguments);
        if let Some((qualifier, method_name)) = trait_call_members(syntax, call, None)
            && let Some(&(_, _, statement_position, arity)) = law_decls
                .iter()
                .find(|(trait_param, law, _, _)| trait_param == qualifier && law == method_name)
        {
            if argument_handles.len() != arity {
                return Err(invalid());
            }
            let mut arguments = Vec::with_capacity(arity);
            for &arg_h in argument_handles {
                arguments.push(
                    lower_abstract_trait_term(
                        syntax,
                        signature,
                        arg_h,
                        &formal_names,
                        &local_aliases,
                        &op_decls,
                        &[],
                        None,
                    )
                    .ok_or_else(invalid)?,
                );
            }
            citations.push(Citation {
                evidence: Evidence::Statement(statement_position),
                arguments,
                descent: None,
            });
            continue;
        }

        // Otherwise, allow citing a previously lowered proved abstract trait law
        // whose own proof Stage 06 verifies in this compilation unit.
        let helper_sym = context
            .resolved
            .expression_symbol(context.dense_index, call_expression)
            .or_else(|| {
                call.callee
                    .is_valid()
                    .then(|| {
                        context
                            .resolved
                            .expression_symbol(context.dense_index, call.callee)
                    })
                    .flatten()
            })
            .ok_or_else(invalid)?;
        if helper_sym.raw() == owner || in_progress.contains(&helper_sym.raw()) {
            return Err(invalid());
        }
        let helper_item = context
            .item_for_symbol(helper_sym.raw())
            .ok_or_else(invalid)?;
        let Item::Machine(helper_machine) = syntax.items.item(helper_item) else {
            return Err(invalid());
        };
        let helper_handle = SymbolHandle::from_parts(helper_sym.raw(), 1);
        let mut helper_previously_proved = signature
            .laws
            .iter()
            .any(|law| law.machine == helper_handle && matches!(law.proof, LawProof::Direct(_)));
        if !helper_previously_proved {
            append_abstract_trait_law_inner(
                context,
                sources,
                signature,
                helper_machine,
                helper_sym.raw(),
                id,
                in_progress,
            )?;
            helper_previously_proved = signature.laws.iter().any(|law| {
                law.machine == helper_handle && matches!(law.proof, LawProof::Direct(_))
            });
        }
        if !helper_previously_proved {
            return Err(invalid());
        }
        let helper_info = abstract_trait_law_info(context, helper_machine).ok_or_else(invalid)?;
        let helper_type_params = syntax.items.type_parameters(helper_machine.type_parameters);
        if call.machine_arguments.len() != helper_type_params.len() {
            return Err(invalid());
        }
        let mut trait_alias_map: Vec<(&str, &str)> = Vec::new();
        let mut binding_key: Vec<String> = Vec::new();
        for (helper_tp, static_arg) in helper_type_params.iter().zip(call.machine_arguments.iter())
        {
            let arg_name = static_argument_single_ident(syntax, static_arg).ok_or_else(invalid)?;
            match helper_tp.kind {
                syntax_trees::item::TypeParameterKind::Type => {
                    if arg_name != info.carrier_param_name {
                        return Err(invalid());
                    }
                }
                syntax_trees::item::TypeParameterKind::Const { .. } => {
                    let helper_tp_name = helper_tp.name.as_str(syntax);
                    let &(_, required_trait_sym, _) = helper_info
                        .trait_params
                        .iter()
                        .find(|&&(name, _, _)| name == helper_tp_name)
                        .ok_or_else(invalid)?;
                    let (_, caller_hierarchy) = trait_hierarchies
                        .iter()
                        .find(|&&(caller_name, _)| caller_name == arg_name)
                        .ok_or_else(invalid)?;
                    if !caller_hierarchy
                        .iter()
                        .any(|&(sym, _)| sym == required_trait_sym)
                    {
                        return Err(invalid());
                    }
                    trait_alias_map.push((helper_tp_name, arg_name));
                    binding_key.push(arg_name.to_owned());
                }
                syntax_trees::item::TypeParameterKind::Implementation
                | syntax_trees::item::TypeParameterKind::Value { .. }
                | syntax_trees::item::TypeParameterKind::Proof { .. }
                | syntax_trees::item::TypeParameterKind::Machine { .. }
                | syntax_trees::item::TypeParameterKind::Proposition { .. }
                | syntax_trees::item::TypeParameterKind::SomeType => return Err(invalid()),
            }
        }
        let (positions, helper_arity) = if let Some((_, _, existing_positions, arity)) =
            helper_statements
                .iter()
                .find(|(sym, key, _, _)| *sym == helper_sym.raw() && *key == binding_key)
        {
            (existing_positions.clone(), *arity)
        } else {
            let helper_formal_names: Vec<String> = syntax
                .items
                .state_parameters(helper_info.state.parameters)
                .iter()
                .map(|&param_handle| {
                    syntax
                        .items
                        .state_parameter(param_handle)
                        .name
                        .as_str(syntax)
                        .to_owned()
                })
                .collect();
            let helper_formals = vec![carrier_type; helper_formal_names.len()];
            let mut helper_premises = Vec::new();
            let mut helper_goals = Vec::new();
            for (kind, expr_h) in &helper_info.facts {
                let Some(fact_call) = syntax.expressions.call_if_present(*expr_h) else {
                    return Err(invalid());
                };
                if !(super::super::contracts::is_identity(context, *expr_h, fact_call)) {
                    return Err(invalid());
                }
                let [left_h, right_h] = syntax.expressions.expression_handles(fact_call.arguments)
                else {
                    return Err(invalid());
                };
                let left_term = lower_abstract_trait_term(
                    syntax,
                    signature,
                    *left_h,
                    &helper_formal_names,
                    &[],
                    &op_decls,
                    &trait_alias_map,
                    None,
                )
                .ok_or_else(invalid)?;
                let right_term = lower_abstract_trait_term(
                    syntax,
                    signature,
                    *right_h,
                    &helper_formal_names,
                    &[],
                    &op_decls,
                    &trait_alias_map,
                    None,
                )
                .ok_or_else(invalid)?;
                let eq = signature.arena.insert(Term::Id {
                    ty: carrier_type,
                    left: left_term,
                    right: right_term,
                });
                match kind {
                    CapabilityContractKind::Requires => helper_premises.push(eq),
                    CapabilityContractKind::Ensures => helper_goals.push(eq),
                    CapabilityContractKind::EnsuresForResultCase { .. }
                    | CapabilityContractKind::Crashes { .. }
                    | CapabilityContractKind::CallbackDelegation { .. } => return Err(invalid()),
                }
            }
            if helper_goals.is_empty() {
                return Err(invalid());
            }
            let helper_name = helper_machine.name.as_str(syntax);
            let mut new_positions = Vec::with_capacity(helper_goals.len());
            for (clause_index, goal) in helper_goals.into_iter().enumerate() {
                let proposition = statement(signature, &helper_formals, &helper_premises, goal);
                let statement_position = signature.declarations.len() as u32;
                let law_index = signature.laws.len() as u32;
                signature.entries.push(SignatureEntry {
                    kind: SignatureEntryKind::Statement { law: law_index },
                    name: Box::from(helper_name),
                });
                signature
                    .declarations
                    .push(Declaration::assumption(0, proposition));
                signature.laws.push(Law {
                    machine: SymbolHandle::from_parts(owner, 1),
                    clause: clause_index as u32,
                    statement: statement_position,
                    formals: helper_formals.clone(),
                    premises: helper_premises.clone(),
                    goal,
                    declared: None,
                    proof: LawProof::Assumed,
                    formal_names: helper_formal_names
                        .iter()
                        .map(|name| Box::from(name.as_str()))
                        .collect(),
                    machine_name: Box::from(helper_name),
                    text: Box::from(""),
                    source: Some(helper_machine.name.source_span()),
                });
                new_positions.push(statement_position);
            }
            let arity = helper_formal_names.len();
            helper_statements.push((helper_sym.raw(), binding_key, new_positions.clone(), arity));
            (new_positions, arity)
        };
        if argument_handles.len() != helper_arity {
            return Err(invalid());
        }
        let mut arguments = Vec::with_capacity(helper_arity);
        for &arg_h in argument_handles {
            arguments.push(
                lower_abstract_trait_term(
                    syntax,
                    signature,
                    arg_h,
                    &formal_names,
                    &local_aliases,
                    &op_decls,
                    &[],
                    None,
                )
                .ok_or_else(invalid)?,
            );
        }
        for statement_position in positions {
            citations.push(Citation {
                evidence: Evidence::Statement(statement_position),
                arguments: arguments.clone(),
                descent: None,
            });
        }
    }

    let machine_name: Box<str> = Box::from(machine.name.as_str(syntax));
    let boxed_formal_names: Vec<Box<str>> = formal_names
        .iter()
        .map(|name| Box::from(name.as_str()))
        .collect();
    for (clause_index, (goal, expr_h)) in conclusions.into_iter().enumerate() {
        let expression_span = syntax.expressions.source_span(expr_h);
        let authored_text = sources
            .map(|files| files.text_at(expression_span))
            .filter(|text| !text.is_empty())
            .map(Box::from)
            .unwrap_or_else(|| render_expr_text(syntax, expr_h).into_boxed_str());
        let proposition = statement(signature, &formals, &premises, goal);
        let position = signature.declarations.len() as u32;
        let law_index = signature.laws.len() as u32;
        signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Statement { law: law_index },
            name: machine_name.clone(),
        });
        signature
            .declarations
            .push(Declaration::assumption(0, proposition));
        signature.laws.push(Law {
            machine: SymbolHandle::from_parts(owner, 1),
            clause: clause_index as u32,
            statement: position,
            formals: formals.clone(),
            premises: premises.clone(),
            goal,
            declared: None,
            proof: LawProof::Direct(LawCase {
                citations: citations.clone(),
                source: Some(expression_span),
                ..LawCase::default()
            }),
            formal_names: boxed_formal_names.clone(),
            machine_name: machine_name.clone(),
            text: authored_text,
            source: Some(expression_span),
        });
    }
    Ok(())
}
