// Support for `structural_laws`: lowers inherited trait law requirements on
// carrier satisfiers (`satisfies Trait<Carrier>::law`) and generic algebraic
// laws over abstract carrier type parameters (`<T, const Ring: Trait<T>>`).

use super::*;

fn find_trait_for_satisfies<'syntax>(
    context: &SideTableContext<'syntax>,
    clause: &syntax_trees::item::SatisfiesClause,
) -> Option<(
    Option<source_text::SourceId>,
    String,
    &'syntax syntax_trees::item::TraitDefinition,
)> {
    let syntax = context.syntax;
    let raw_name = clause.trait_name.as_str(syntax);
    let source_id = clause.trait_name.source_span().source_id;
    let (trait_source, trait_name) = match context.resolved.product_path(source_id, raw_name) {
        Some(locator) => (locator.source, locator.declaration.to_owned()),
        None => (None, raw_name.to_owned()),
    };
    let leaf = trait_name.rsplit("::").next().unwrap_or(&trait_name);
    let trait_def = syntax.roots.items.iter().find_map(|&item_handle| {
        let Item::Trait(definition) = syntax.items.item(item_handle) else {
            return None;
        };
        if definition.name.as_str(syntax) != leaf {
            return None;
        }
        if let Some(expected_source) = trait_source
            && definition.name.source_span().source_id != expected_source
        {
            return None;
        }
        Some(definition)
    })?;
    Some((trait_source, trait_name, trait_def))
}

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
        let type_args = syntax
            .type_references
            .type_reference_handles(clause.arguments);
        if type_args.len() != 1 {
            continue;
        }
        let carrier_sym = data_symbol(context, type_args[0])?;
        let carrier_sym = if is_recursive(context, carrier_sym) {
            carrier_sym
        } else {
            record_carrier(context, carrier_sym)?
        };
        let (trait_source, trait_name, trait_def) = find_trait_for_satisfies(context, clause)?;
        let req_sig = syntax
            .items
            .state_signatures(trait_def.machines)
            .iter()
            .find_map(|&sig_handle| {
                let sig = syntax.items.state_signature(sig_handle);
                (sig.name.as_str(syntax) == req_name).then_some(sig)
            })?;
        let has_ensures = syntax
            .items
            .capability_contracts(req_sig.contracts)
            .iter()
            .any(|contract| {
                contract.kind == CapabilityContractKind::Ensures
                    && !syntax.items.proof_facts(contract.facts).is_empty()
            });
        if !has_ensures {
            continue;
        }
        let target_key = ConformanceKey {
            trait_source,
            trait_name,
            carrier_symbol: carrier_sym,
        };
        let mut sibling_ops = Vec::new();
        for &item_handle in &syntax.roots.items {
            let Item::Machine(candidate) = syntax.items.item(item_handle) else {
                continue;
            };
            let Some(cand_sym) = context
                .resolved
                .item_symbol(context.dense_index, item_handle)
            else {
                continue;
            };
            for cand_clause in syntax.items.satisfies_clauses(candidate.satisfies) {
                let Some(ref cand_req) = cand_clause.requirement else {
                    continue;
                };
                let cand_args = syntax
                    .type_references
                    .type_reference_handles(cand_clause.arguments);
                if cand_args.len() != 1 || data_symbol(context, cand_args[0]) != Some(carrier_sym) {
                    continue;
                }
                let cand_raw = cand_clause.trait_name.as_str(syntax);
                let cand_sid = cand_clause.trait_name.source_span().source_id;
                let (cand_source, cand_name) =
                    match context.resolved.product_path(cand_sid, cand_raw) {
                        Some(locator) => (locator.source, locator.declaration.to_owned()),
                        None => (None, cand_raw.to_owned()),
                    };
                let cand_key = ConformanceKey {
                    trait_source: cand_source,
                    trait_name: cand_name,
                    carrier_symbol: carrier_sym,
                };
                if cand_key == target_key {
                    sibling_ops.push((cand_req.as_str(syntax).to_owned(), cand_sym.raw()));
                }
            }
        }
        return Some((carrier_sym, req_sig, sibling_ops));
    }
    None
}

struct AbstractTraitLawInfo<'syntax> {
    carrier_param_name: &'syntax str,
    trait_params: Vec<(&'syntax str, &'syntax syntax_trees::item::TraitDefinition)>,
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
    let type_params = syntax.items.type_parameters(machine.type_parameters);
    if type_params.len() < 2 {
        return None;
    }
    let mut carrier_param_name: Option<&'syntax str> = None;
    let mut trait_params: Vec<(&'syntax str, &'syntax syntax_trees::item::TraitDefinition)> =
        Vec::new();
    for type_param in type_params {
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
                let trait_tparams = syntax.items.type_parameters(trait_def.type_parameters);
                if trait_tparams.len() != 1 {
                    return None;
                }
                trait_params.push((type_param.name.as_str(syntax), trait_def));
            }
            _ => return None,
        }
    }
    let carrier_param_name = carrier_param_name?;
    if trait_params.is_empty() {
        return None;
    }
    for &param_handle in syntax.items.state_parameters(state.parameters) {
        let param = syntax.items.state_parameter(param_handle);
        if param.is_mutable {
            return None;
        }
        let syntax_trees::types::TypeReferenceNode::Named(ident) =
            syntax.type_references.type_reference(param.type_reference)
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
                        || call_leaf_name(syntax, call) == "Identity"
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

fn split_trait_call<'syntax>(
    syntax: &'syntax syntax_trees::SyntaxTrees,
    call: &'syntax syntax_trees::expression::TableCallExpression,
    default_trait_param: Option<&'syntax str>,
) -> Option<(&'syntax str, &'syntax str)> {
    let target = call.target.as_str(syntax);
    if !target.is_empty() {
        if let Some((prefix, leaf)) = target.rsplit_once("::") {
            return Some((prefix, leaf));
        }
        if call.target_is_static
            && call.receiver.is_valid()
            && let ExpressionNode::Name { members, .. } =
                syntax.expressions.expression(call.receiver)
            && let [prefix] = syntax.expressions.identifier_path_members(*members)
        {
            return Some((prefix.as_str(syntax), target));
        }
        return Some((default_trait_param?, target));
    }
    if call.callee.is_valid()
        && let ExpressionNode::Name { members, .. } = syntax.expressions.expression(call.callee)
    {
        return match syntax.expressions.identifier_path_members(*members) {
            [only] => Some((default_trait_param?, only.as_str(syntax))),
            [prefix, leaf] => Some((prefix.as_str(syntax), leaf.as_str(syntax))),
            _ => None,
        };
    }
    None
}

fn lower_abstract_trait_term(
    syntax: &syntax_trees::SyntaxTrees,
    signature: &mut MathematicalSignature,
    expr: ExpressionHandle,
    formal_names: &[String],
    op_decls: &[(String, String, u32, usize)],
    default_trait_param: Option<&str>,
) -> Option<TermHandle> {
    let count = formal_names.len();
    match syntax.expressions.expression(expr) {
        ExpressionNode::Name { members, .. } => {
            let parts = syntax.expressions.identifier_path_members(*members);
            let [ident] = parts else {
                return None;
            };
            let name = ident.as_str(syntax);
            let slot = formal_names.iter().position(|formal| formal == name)?;
            Some(
                signature
                    .arena
                    .insert(Term::Variable((count - 1 - slot) as u32)),
            )
        }
        ExpressionNode::Call(call) => {
            let (qualifier, method_name) = split_trait_call(syntax, call, default_trait_param)?;
            let &(_, _, decl_index, arity) = op_decls
                .iter()
                .find(|(trait_param, op, _, _)| trait_param == qualifier && op == method_name)?;
            let arg_handles = syntax.expressions.expression_handles(call.arguments);
            if arg_handles.len() != arity {
                return None;
            }
            let mut result = signature.arena.insert(Term::Constant {
                declaration: decl_index,
                levels: Vec::new(),
            });
            for &arg_handle in arg_handles {
                let arg_term = lower_abstract_trait_term(
                    syntax,
                    signature,
                    arg_handle,
                    formal_names,
                    op_decls,
                    default_trait_param,
                )?;
                result = signature.arena.insert(Term::Apply {
                    function: result,
                    argument: arg_term,
                });
            }
            Some(result)
        }
        _ => None,
    }
}

pub(super) fn append_abstract_trait_law(
    context: &SideTableContext<'_>,
    sources: Option<&source_symbol_table::source_inputs::SourceMap>,
    signature: &mut MathematicalSignature,
    machine: &Machine,
    owner: u32,
    id: MachineId,
) -> Checked<()> {
    if find_existing_law_statement(signature, owner).is_some() {
        return Ok(());
    }
    let invalid = || {
        refuse(
            id,
            Construct::Machine,
            Unserved::Contract("unsupported generic algebraic law"),
        )
    };
    let info = abstract_trait_law_info(context, machine).ok_or_else(invalid)?;
    let syntax = context.syntax;
    let type0 = signature
        .arena
        .insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let carrier_decl = signature.declarations.len() as u32;
    signature.entries.push(SignatureEntry {
        kind: SignatureEntryKind::TypeParameter {
            declaration: SymbolHandle::from_parts(owner, 1),
        },
        name: info.carrier_param_name.to_owned(),
    });
    signature
        .declarations
        .push(Declaration::assumption(0, type0));
    let carrier_ty = signature.arena.insert(Term::Constant {
        declaration: carrier_decl,
        levels: Vec::new(),
    });

    // Declare every trait operation (`Ring::add : T -> T -> T`) as an abstract function constant.
    let mut op_decls: Vec<(String, String, u32, usize)> = Vec::new();
    for &(trait_param_name, trait_def) in &info.trait_params {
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
            let params = syntax.items.state_parameters(sig.parameters);
            if !params
                .iter()
                .all(|&h| is_carrier_ref(syntax.items.state_parameter(h).type_reference))
            {
                continue;
            }
            let mut fn_ty = carrier_ty;
            for _ in 0..params.len() {
                fn_ty = signature.arena.insert(Term::Pi {
                    domain: carrier_ty,
                    codomain: fn_ty,
                });
            }
            let op_name = sig.name.as_str(syntax);
            let decl_index = signature.declarations.len() as u32;
            signature.entries.push(SignatureEntry {
                kind: SignatureEntryKind::Function {
                    machine: SymbolHandle::from_parts(owner, 1),
                    cases: None,
                },
                name: format!("{trait_param_name}::{op_name}"),
            });
            signature
                .declarations
                .push(Declaration::assumption(0, fn_ty));
            op_decls.push((
                trait_param_name.to_owned(),
                op_name.to_owned(),
                decl_index,
                params.len(),
            ));
        }
    }

    // Declare every trait law (`Ring::add_comm`) as an assumed statement in the signature.
    let mut law_decls: Vec<(String, String, u32, usize)> = Vec::new();
    for &(trait_param_name, trait_def) in &info.trait_params {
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
            let params = syntax.items.state_parameters(sig.parameters);
            let mut sig_formal_names = Vec::with_capacity(params.len());
            let mut all_carrier = true;
            for &param_h in params {
                let param = syntax.items.state_parameter(param_h);
                if matches!(
                    syntax.type_references.type_reference(param.type_reference),
                    syntax_trees::types::TypeReferenceNode::Named(ident)
                        if ident.as_str(syntax) == trait_tparam_name
                ) {
                    sig_formal_names.push(param.name.as_str(syntax).to_owned());
                } else {
                    all_carrier = false;
                    break;
                }
            }
            if !all_carrier {
                continue;
            }
            let mut sig_premises = Vec::new();
            let mut sig_goals = Vec::new();
            let mut supported = true;
            for contract in syntax.items.capability_contracts(sig.contracts) {
                for fact in syntax.items.proof_facts(contract.facts) {
                    let ProofFact::Expression(expr_h) = fact else {
                        supported = false;
                        break;
                    };
                    let ExpressionNode::Call(call) = syntax.expressions.expression(*expr_h) else {
                        supported = false;
                        break;
                    };
                    if !(super::super::contracts::is_identity(context, *expr_h, call)
                        || call_leaf_name(syntax, call) == "Identity")
                    {
                        supported = false;
                        break;
                    }
                    let [left_h, right_h] = syntax.expressions.expression_handles(call.arguments)
                    else {
                        supported = false;
                        break;
                    };
                    let (Some(left_term), Some(right_term)) = (
                        lower_abstract_trait_term(
                            syntax,
                            signature,
                            *left_h,
                            &sig_formal_names,
                            &op_decls,
                            Some(trait_param_name),
                        ),
                        lower_abstract_trait_term(
                            syntax,
                            signature,
                            *right_h,
                            &sig_formal_names,
                            &op_decls,
                            Some(trait_param_name),
                        ),
                    ) else {
                        supported = false;
                        break;
                    };
                    let eq = signature.arena.insert(Term::Id {
                        ty: carrier_ty,
                        left: left_term,
                        right: right_term,
                    });
                    match contract.kind {
                        CapabilityContractKind::Requires => sig_premises.push(eq),
                        CapabilityContractKind::Ensures => sig_goals.push(eq),
                        _ => {}
                    }
                }
                if !supported {
                    break;
                }
            }
            if !supported || sig_goals.is_empty() {
                continue;
            }
            let sig_formals = vec![carrier_ty; sig_formal_names.len()];
            let law_name = sig.name.as_str(syntax);
            for (clause_idx, goal) in sig_goals.into_iter().enumerate() {
                let proposition = statement(signature, &sig_formals, &sig_premises, goal);
                let stmt_pos = signature.declarations.len() as u32;
                let law_idx = signature.laws.len() as u32;
                signature.entries.push(SignatureEntry {
                    kind: SignatureEntryKind::Statement { law: law_idx },
                    name: format!("{trait_param_name}::{law_name}"),
                });
                signature
                    .declarations
                    .push(Declaration::assumption(0, proposition));
                signature.laws.push(Law {
                    machine: SymbolHandle::from_parts(owner, 1),
                    clause: clause_idx as u32,
                    statement: stmt_pos,
                    formals: sig_formals.clone(),
                    premises: sig_premises.clone(),
                    goal,
                    declared: None,
                    proof: LawProof::Assumed,
                    formal_names: sig_formal_names.clone(),
                    machine_name: format!("{trait_param_name}::{law_name}"),
                    text: String::new(),
                    source: Some(sig.name.source_span()),
                });
                if clause_idx == 0 {
                    law_decls.push((
                        trait_param_name.to_owned(),
                        law_name.to_owned(),
                        stmt_pos,
                        sig_formal_names.len(),
                    ));
                }
            }
        }
    }

    // Lower the machine's own formals, requires, ensures, and body citations.
    let formal_names: Vec<String> = syntax
        .items
        .state_parameters(info.state.parameters)
        .iter()
        .map(|&h| {
            syntax
                .items
                .state_parameter(h)
                .name
                .as_str(syntax)
                .to_owned()
        })
        .collect();
    let formals = vec![carrier_ty; formal_names.len()];
    let mut premises = Vec::new();
    let mut conclusions = Vec::new();
    for (kind, expr_h) in info.facts {
        let ExpressionNode::Call(call) = syntax.expressions.expression(expr_h) else {
            return Err(invalid());
        };
        if !(super::super::contracts::is_identity(context, expr_h, call)
            || call_leaf_name(syntax, call) == "Identity")
        {
            return Err(invalid());
        }
        let [left_h, right_h] = syntax.expressions.expression_handles(call.arguments) else {
            return Err(invalid());
        };
        let left_term =
            lower_abstract_trait_term(syntax, signature, *left_h, &formal_names, &op_decls, None)
                .ok_or_else(invalid)?;
        let right_term =
            lower_abstract_trait_term(syntax, signature, *right_h, &formal_names, &op_decls, None)
                .ok_or_else(invalid)?;
        let eq = signature.arena.insert(Term::Id {
            ty: carrier_ty,
            left: left_term,
            right: right_term,
        });
        match kind {
            CapabilityContractKind::Requires => premises.push(eq),
            CapabilityContractKind::Ensures => conclusions.push((eq, expr_h)),
            _ => {}
        }
    }

    let mut citations = Vec::new();
    for &stmt_h in syntax.items.statements(info.state.statements) {
        let call_expr = match syntax.statements.statement(stmt_h) {
            StatementNode::Call(call) => call.expression,
            StatementNode::Expression(expr) => *expr,
            _ => return Err(invalid()),
        };
        let ExpressionNode::Call(call) = syntax.expressions.expression(call_expr) else {
            return Err(invalid());
        };
        let (qualifier, method_name) = split_trait_call(syntax, call, None).ok_or_else(invalid)?;
        let arg_handles = syntax.expressions.expression_handles(call.arguments);
        let &(_, _, stmt_pos, arity) = law_decls
            .iter()
            .find(|(trait_param, law, _, _)| trait_param == qualifier && law == method_name)
            .ok_or_else(invalid)?;
        if arg_handles.len() != arity {
            return Err(invalid());
        }
        let mut arguments = Vec::with_capacity(arity);
        for &arg_h in arg_handles {
            arguments.push(
                lower_abstract_trait_term(syntax, signature, arg_h, &formal_names, &op_decls, None)
                    .ok_or_else(invalid)?,
            );
        }
        citations.push(Citation {
            evidence: Evidence::Statement(stmt_pos),
            arguments,
            descent: None,
        });
    }

    let machine_name = machine.name.as_str(syntax).to_owned();
    for (clause_idx, (goal, expr_h)) in conclusions.into_iter().enumerate() {
        let expr_span = syntax.expressions.source_span(expr_h);
        let authored_text = sources
            .map(|files| files.text_at(expr_span))
            .filter(|text| !text.is_empty())
            .map(str::to_owned)
            .unwrap_or_else(|| render_expr_text(syntax, expr_h));
        let proposition = statement(signature, &formals, &premises, goal);
        let position = signature.declarations.len() as u32;
        let law_idx = signature.laws.len() as u32;
        signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Statement { law: law_idx },
            name: machine_name.clone(),
        });
        signature
            .declarations
            .push(Declaration::assumption(0, proposition));
        signature.laws.push(Law {
            machine: SymbolHandle::from_parts(owner, 1),
            clause: clause_idx as u32,
            statement: position,
            formals: formals.clone(),
            premises: premises.clone(),
            goal,
            declared: None,
            proof: LawProof::Direct(LawCase {
                citations: citations.clone(),
                source: Some(expr_span),
                ..LawCase::default()
            }),
            formal_names: formal_names.clone(),
            machine_name: machine_name.clone(),
            text: authored_text,
            source: Some(expr_span),
        });
    }
    Ok(())
}
