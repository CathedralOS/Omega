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
        let req_signature = syntax
            .items
            .state_signatures(trait_def.machines)
            .iter()
            .find_map(|&sig_handle| {
                let sig = syntax.items.state_signature(sig_handle);
                (sig.name.as_str(syntax) == req_name).then_some(sig)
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
                if context
                    .resolved
                    .satisfied_trait(candidate_clause.trait_name.source_span())
                    == Some(trait_symbol)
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
    let type_parameters = syntax.items.type_parameters(machine.type_parameters);
    if type_parameters.len() < 2 {
        return None;
    }
    let mut carrier_param_name: Option<&'syntax str> = None;
    let mut trait_params: Vec<(&'syntax str, &'syntax syntax_trees::item::TraitDefinition)> =
        Vec::new();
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
    op_decls: &[(String, String, u32, usize)],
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
            let slot = formal_names.iter().position(|formal| formal == name)?;
            Some(
                signature
                    .arena
                    .insert(Term::Variable((count - 1 - slot) as u32)),
            )
        }
        ExpressionNode::Call(call) => {
            let (qualifier, method_name) =
                trait_call_members(syntax, call, default_trait_parameter)?;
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
                    op_decls,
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
            let parameters = syntax.items.state_parameters(sig.parameters);
            if !parameters.iter().all(|&param_handle| {
                is_carrier_ref(syntax.items.state_parameter(param_handle).type_reference)
            }) {
                continue;
            }
            let mut function_type = carrier_type;
            for _ in 0..parameters.len() {
                function_type = signature.arena.insert(Term::Pi {
                    domain: carrier_type,
                    codomain: function_type,
                });
            }
            let op_name = sig.name.as_str(syntax);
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
                            &signature_formal_names,
                            &op_decls,
                            Some(trait_param_name),
                        ),
                        lower_abstract_trait_term(
                            syntax,
                            signature,
                            *right_h,
                            &signature_formal_names,
                            &op_decls,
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
                        | CapabilityContractKind::CallbackDelegation { .. } => {}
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
            let law_name = sig.name.as_str(syntax);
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
        let left_term =
            lower_abstract_trait_term(syntax, signature, *left_h, &formal_names, &op_decls, None)
                .ok_or_else(invalid)?;
        let right_term =
            lower_abstract_trait_term(syntax, signature, *right_h, &formal_names, &op_decls, None)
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
            | CapabilityContractKind::CallbackDelegation { .. } => {}
        }
    }

    let mut citations = Vec::new();
    for &stmt_h in syntax.items.statements(info.state.statements) {
        let call_expression = match syntax.statements.statement(stmt_h) {
            StatementNode::Call(call) => call.expression,
            StatementNode::Expression(expr) => *expr,
            _ => return Err(invalid()),
        };
        let Some(call) = syntax.expressions.call_if_present(call_expression) else {
            return Err(invalid());
        };
        let (qualifier, method_name) =
            trait_call_members(syntax, call, None).ok_or_else(invalid)?;
        let argument_handles = syntax.expressions.expression_handles(call.arguments);
        let &(_, _, statement_position, arity) = law_decls
            .iter()
            .find(|(trait_param, law, _, _)| trait_param == qualifier && law == method_name)
            .ok_or_else(invalid)?;
        if argument_handles.len() != arity {
            return Err(invalid());
        }
        let mut arguments = Vec::with_capacity(arity);
        for &arg_h in argument_handles {
            arguments.push(
                lower_abstract_trait_term(syntax, signature, arg_h, &formal_names, &op_decls, None)
                    .ok_or_else(invalid)?,
            );
        }
        citations.push(Citation {
            evidence: Evidence::Statement(statement_position),
            arguments,
            descent: None,
        });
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
