// Carrier function declaration and recursive body lowering for structural laws.

use super::*;

pub(super) fn call_target_machine_symbol(
    context: &SideTableContext<'_>,
    expression: ExpressionHandle,
    call: &syntax_trees::expression::TableCallExpression,
) -> Option<u32> {
    if let Some(slot) = context.dense_index.expression_slot(expression)
        && let Some(symbol) = context.typed.call_target_for_expression(slot)
    {
        return Some(symbol);
    }
    let symbol = context
        .resolved
        .expression_symbol(context.dense_index, expression)
        .or_else(|| {
            call.callee
                .is_valid()
                .then(|| {
                    context
                        .resolved
                        .expression_symbol(context.dense_index, call.callee)
                })
                .flatten()
        })?;
    Some(symbol.raw())
}

pub(super) fn find_existing_function(
    signature: &MathematicalSignature,
    machine_symbol: u32,
) -> Option<u32> {
    let handle = SymbolHandle::from_parts(machine_symbol, 1);
    signature
        .entries
        .iter()
        .position(|entry| {
            matches!(
                &entry.kind,
                SignatureEntryKind::Function { machine, .. } if *machine == handle
            )
        })
        .and_then(|entry_index| u32::try_from(entry_index).ok())
}

pub(super) fn is_internal_helper_law(signature: &MathematicalSignature, law: &Law) -> bool {
    signature
        .entries
        .get(law.statement as usize)
        .is_some_and(|entry| {
            entry.name.ends_with(" fuel bound")
                || entry.name.contains("#premise_")
                || entry.name.contains("#descent_")
        })
}

pub(super) fn find_existing_law_statement(
    signature: &MathematicalSignature,
    machine_symbol: u32,
) -> Option<u32> {
    let handle = SymbolHandle::from_parts(machine_symbol, 1);
    signature
        .laws
        .iter()
        .find(|law| {
            law.machine == handle && law.clause == 0 && !is_internal_helper_law(signature, law)
        })
        .map(|law| law.statement)
}

pub(super) fn declare_carrier_function<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    machine_symbol: u32,
    machine: &'syntax Machine,
    in_progress: &mut Vec<u32>,
) -> Option<u32> {
    if let Some(existing) = find_existing_function(signature, machine_symbol) {
        return Some(existing);
    }
    if in_progress.contains(&machine_symbol)
        || (!machine.type_parameters.is_empty()
            && !is_callable_generic_proof_machine(context, machine))
        || machine.boundary
        || machine.bodyless
    {
        return None;
    }
    let syntax = context.syntax;
    let state = entry(syntax, machine)?;
    let return_declaration = type_decl_for_ref(context, carrier, signature, state.return_type)?;
    let parameters: Vec<_> = syntax
        .items
        .state_parameters(state.parameters)
        .iter()
        .map(|&handle| syntax.items.state_parameter(handle))
        .collect();
    let mut parameter_declarations = Vec::with_capacity(parameters.len());
    for parameter in &parameters {
        let decl = type_decl_for_ref(context, carrier, signature, parameter.type_reference)?;
        parameter_declarations.push(decl);
    }
    in_progress.push(machine_symbol);
    let declared = lower_carrier_function_body(
        context,
        carrier,
        signature,
        machine_symbol,
        machine,
        state,
        &parameters,
        &parameter_declarations,
        return_declaration,
        in_progress,
    );
    in_progress.pop();
    declared
}

pub(super) fn lower_carrier_function_body<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    machine_symbol: u32,
    machine: &'syntax Machine,
    state: &'syntax State,
    parameters: &[&'syntax syntax_trees::item::StateParameterNode],
    parameter_declarations: &[u32],
    return_declaration: u32,
    in_progress: &mut Vec<u32>,
) -> Option<u32> {
    let syntax = context.syntax;
    let mut callable_parameters: Vec<(String, usize)> = Vec::new();
    for type_param in syntax.items.type_parameters(machine.type_parameters) {
        let arity = callable_const_param_arity(context, type_param, carrier.symbol)?;
        callable_parameters.push((type_param.name.as_str(syntax).to_owned(), arity));
    }
    let callable_count = callable_parameters.len();
    let count = callable_count + parameters.len();
    let carrier_type = signature.arena.insert(Term::Constant {
        declaration: carrier.data,
        levels: Vec::new(),
    });
    let return_type = signature.arena.insert(Term::Constant {
        declaration: return_declaration,
        levels: Vec::new(),
    });
    let statements = syntax.items.statements(state.statements);
    let (tail_statement, leading_locals) = statements.split_last()?;
    let mut initial_bindings: Vec<(String, RecursionBinding)> = Vec::with_capacity(count);
    for (index, (name, _)) in callable_parameters.iter().enumerate() {
        let term = signature
            .arena
            .insert(Term::Variable((count - 1 - index) as u32));
        initial_bindings.push((name.clone(), RecursionBinding::Term(term)));
    }
    for (index, parameter) in parameters.iter().enumerate() {
        let term = signature.arena.insert(Term::Variable(
            (count - 1 - (callable_count + index)) as u32,
        ));
        initial_bindings.push((
            parameter.name.as_str(syntax).to_owned(),
            RecursionBinding::Term(term),
        ));
    }
    for &local_stmt in leading_locals {
        match syntax.statements.statement(local_stmt) {
            StatementNode::LocalData(local_handle) => {
                let local = syntax.statements.local_data(*local_handle);
                if !local.initial_value.is_valid() {
                    return None;
                }
                let term = lower_function_expr(
                    context,
                    carrier,
                    signature,
                    machine,
                    return_type,
                    local.initial_value,
                    &initial_bindings,
                    None,
                    in_progress,
                    0,
                )?;
                initial_bindings.push((
                    local.name.as_str(syntax).to_owned(),
                    RecursionBinding::Term(term),
                ));
            }
            StatementNode::Call(_)
            | StatementNode::Assignment(_)
            | StatementNode::ProofOutputBindingStatement(_) => {}
            _ => return None,
        }
    }
    let (body_term, cases) = match syntax.statements.statement(*tail_statement) {
        StatementNode::Dispatch(handle) => {
            let dispatch = syntax.statements.dispatch(*handle);
            if dispatch.subjects.is_empty() {
                let [arm] = dispatch.arms.as_ref() else {
                    return None;
                };
                if !matches!(arm.guard, TransitionGuardNode::Always) {
                    return None;
                }
                let expression = syntax
                    .statements
                    .transition_target(arm.target)
                    .expression()?;
                let term = lower_function_expr(
                    context,
                    carrier,
                    signature,
                    machine,
                    return_type,
                    expression,
                    &initial_bindings,
                    None,
                    in_progress,
                    0,
                )?;
                (term, None)
            } else {
                if callable_count > 0 || !leading_locals.is_empty() {
                    return None;
                }
                let [subject_expr] = syntax.statements.expression_handles(dispatch.subjects) else {
                    return None;
                };
                let ExpressionNode::Name { members, .. } =
                    syntax.expressions.expression(*subject_expr)
                else {
                    return None;
                };
                let [subject_ident] = syntax.expressions.identifier_path_members(*members) else {
                    return None;
                };
                let subject = parameters.iter().position(|parameter| {
                    parameter.name.as_str(syntax) == subject_ident.as_str(syntax)
                })?;
                let others: Vec<usize> = (0..count)
                    .filter(|&param_index| param_index != subject)
                    .collect();
                let rest = others.len() as u32;
                let mut landing = return_type;
                for &other_index in others.iter().rev() {
                    let other_type = signature.arena.insert(Term::Constant {
                        declaration: parameter_declarations[other_index],
                        levels: Vec::new(),
                    });
                    landing = signature.arena.insert(Term::Pi {
                        domain: other_type,
                        codomain: landing,
                    });
                }
                let motive = signature.arena.insert(Term::Lambda {
                    domain: carrier_type,
                    body: landing,
                });
                let mut branches = Vec::with_capacity(carrier.shape.cases());
                for case_index in 0..carrier.shape.cases() {
                    let expected_variant = (carrier.symbol, u32::try_from(case_index).ok()?);
                    let arm = dispatch.arms.iter().find(|arm| {
                        let [pattern] = arm.patterns.as_ref() else {
                            return false;
                        };
                        let head = match &pattern.pattern {
                            MatchPattern::Value(head) => *head,
                            MatchPattern::Destructure(destructure) => destructure.head,
                            _ => return false,
                        };
                        context
                            .resolved
                            .expression_symbol(context.dense_index, head)
                            .and_then(|sym| context.resolved.variant_owner(sym))
                            .is_some_and(|(owner, ordinal)| {
                                (owner.raw(), ordinal) == expected_variant
                            })
                    })?;
                    let target_expression = syntax
                        .statements
                        .transition_target(arm.target)
                        .expression()?;
                    let arity = carrier.shape.arity(case_index);
                    let field_terms: Vec<TermHandle> = (0..arity)
                        .map(|field_idx| {
                            carrier
                                .shape
                                .field(&mut signature.arena, case_index, field_idx, rest)
                        })
                        .collect();
                    let hypotheses: Vec<Option<TermHandle>> = (0..arity)
                        .map(|field_idx| {
                            carrier.shape.hypothesis(
                                &mut signature.arena,
                                case_index,
                                field_idx,
                                rest,
                            )
                        })
                        .collect();
                    let mut bindings: Vec<(String, RecursionBinding)> = Vec::new();
                    let case_value = carrier.shape.case_value(
                        &mut signature.arena,
                        carrier.data,
                        case_index,
                        rest,
                    );
                    bindings.push((
                        parameters[subject].name.as_str(syntax).to_owned(),
                        RecursionBinding::Term(case_value),
                    ));
                    for (position, &other_index) in others.iter().enumerate() {
                        let term = signature
                            .arena
                            .insert(Term::Variable(rest - 1 - position as u32));
                        bindings.push((
                            parameters[other_index].name.as_str(syntax).to_owned(),
                            RecursionBinding::Term(term),
                        ));
                    }
                    if let [pattern] = arm.patterns.as_ref()
                        && let MatchPattern::Destructure(destructure) = &pattern.pattern
                    {
                        let case_field_names = carrier.case_fields(case_index);
                        for (position, field_pattern) in syntax
                            .expressions
                            .match_fields(destructure.fields)
                            .iter()
                            .enumerate()
                        {
                            let field_name = field_pattern.member.as_str(syntax);
                            let field_idx = if field_name.is_empty() {
                                (position < case_field_names.len()).then_some(position)?
                            } else {
                                case_field_names
                                    .iter()
                                    .position(|&expected| expected == field_name)?
                            };
                            let MatchFieldAction::Bind(ident) = &field_pattern.action else {
                                continue;
                            };
                            let binding = RecursionBinding::CaseField {
                                field_index: field_idx as u32,
                                term: field_terms[field_idx],
                            };
                            bindings.push((
                                saved_subject_field_key(case_field_names[field_idx]),
                                binding.clone(),
                            ));
                            bindings.push((ident.as_str(syntax).to_owned(), binding));
                        }
                    }
                    let recursion_ctx = (machine_symbol, machine, subject, hypotheses.as_slice());
                    let mut branch_body = lower_function_expr(
                        context,
                        carrier,
                        signature,
                        machine,
                        return_type,
                        target_expression,
                        &bindings,
                        Some(recursion_ctx),
                        in_progress,
                        0,
                    )?;
                    for &other_index in others.iter().rev() {
                        let other_type = signature.arena.insert(Term::Constant {
                            declaration: parameter_declarations[other_index],
                            levels: Vec::new(),
                        });
                        branch_body = signature.arena.insert(Term::Lambda {
                            domain: other_type,
                            body: branch_body,
                        });
                    }
                    branches.push(carrier.shape.branch(
                        &mut signature.arena,
                        carrier.data,
                        motive,
                        case_index,
                        branch_body,
                    ));
                }
                let subject_var = signature
                    .arena
                    .insert(Term::Variable((count - 1 - subject) as u32));
                let induction = carrier.shape.induct(
                    &mut signature.arena,
                    carrier.data,
                    motive,
                    &branches,
                    subject_var,
                );
                let other_vars: Vec<TermHandle> = others
                    .iter()
                    .map(|&other_index| {
                        signature
                            .arena
                            .insert(Term::Variable((count - 1 - other_index) as u32))
                    })
                    .collect();
                let applied = signature.arena.apply_arguments(induction, &other_vars);
                (
                    applied,
                    Some(FunctionCases {
                        data: carrier.data,
                        subject: subject as u32,
                        arity: count as u32,
                        motive,
                        branches,
                    }),
                )
            }
        }
        StatementNode::Transition(transfer_handle)
            if {
                let transfer = syntax.statements.transition(*transfer_handle);
                matches!(transfer.guard, TransitionGuardNode::Always)
                    && transfer.patterns.is_empty()
            } =>
        {
            let transfer = syntax.statements.transition(*transfer_handle);
            let expression = syntax
                .statements
                .transition_target(transfer.target)
                .expression()?;
            let term = lower_function_expr(
                context,
                carrier,
                signature,
                machine,
                return_type,
                expression,
                &initial_bindings,
                None,
                in_progress,
                0,
            )?;
            (term, None)
        }
        StatementNode::Expression(expression) => {
            let term = lower_function_expr(
                context,
                carrier,
                signature,
                machine,
                return_type,
                *expression,
                &initial_bindings,
                None,
                in_progress,
                0,
            )?;
            (term, None)
        }
        _ => return None,
    };
    let mut full_term = body_term;
    let mut full_type = return_type;
    for &param_decl in parameter_declarations.iter().rev() {
        let parameter_type = signature.arena.insert(Term::Constant {
            declaration: param_decl,
            levels: Vec::new(),
        });
        full_term = signature.arena.insert(Term::Lambda {
            domain: parameter_type,
            body: full_term,
        });
        full_type = signature.arena.insert(Term::Pi {
            domain: parameter_type,
            codomain: full_type,
        });
    }
    for &(_, arity) in callable_parameters.iter().rev() {
        let function_type = callable_term_type(signature, carrier_type, arity);
        full_term = signature.arena.insert(Term::Lambda {
            domain: function_type,
            body: full_term,
        });
        full_type = signature.arena.insert(Term::Pi {
            domain: function_type,
            codomain: full_type,
        });
    }
    let position = u32::try_from(signature.declarations.len()).ok()?;
    signature.entries.push(SignatureEntry {
        kind: SignatureEntryKind::Function {
            machine: SymbolHandle::from_parts(machine_symbol, 1),
            cases,
        },
        name: Box::from(machine.name.as_str(syntax)),
    });
    signature
        .declarations
        .push(Declaration::definition(0, full_type, full_term));
    Some(position)
}

pub(super) fn shift_recursion_binding(
    signature: &mut MathematicalSignature,
    binding: &RecursionBinding,
    amount: u32,
) -> RecursionBinding {
    if amount == 0 {
        return binding.clone();
    }
    match binding {
        RecursionBinding::Term(term) => {
            RecursionBinding::Term(shift(&mut signature.arena, *term, 0, amount))
        }
        RecursionBinding::CaseField { field_index, term } => RecursionBinding::CaseField {
            field_index: *field_index,
            term: shift(&mut signature.arena, *term, 0, amount),
        },
    }
}

pub(super) fn lower_nested_function_body<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    enclosing_machine: &'syntax Machine,
    state: &'syntax State,
    return_type: TermHandle,
    bindings: &[(String, RecursionBinding)],
    recursion: Option<(u32, &'syntax Machine, usize, &[Option<TermHandle>])>,
    in_progress: &mut Vec<u32>,
    depth: u32,
) -> Option<TermHandle> {
    if depth >= 64 {
        return None;
    }
    let syntax = context.syntax;
    let statements = syntax.items.statements(state.statements);
    let (tail_statement, leading) = statements.split_last()?;
    let mut local_bindings = bindings.to_vec();
    for &stmt_h in leading {
        match syntax.statements.statement(stmt_h) {
            StatementNode::LocalData(local_handle) => {
                let local = syntax.statements.local_data(*local_handle);
                if !local.initial_value.is_valid() {
                    return None;
                }
                let term = lower_function_expr(
                    context,
                    carrier,
                    signature,
                    enclosing_machine,
                    return_type,
                    local.initial_value,
                    &local_bindings,
                    recursion,
                    in_progress,
                    depth + 1,
                )?;
                local_bindings.push((
                    local.name.as_str(syntax).to_owned(),
                    RecursionBinding::Term(term),
                ));
            }
            StatementNode::Call(_)
            | StatementNode::Assignment(_)
            | StatementNode::ProofOutputBindingStatement(_) => {}
            _ => return None,
        }
    }
    match syntax.statements.statement(*tail_statement) {
        StatementNode::Transition(transfer_handle)
            if {
                let transfer = syntax.statements.transition(*transfer_handle);
                matches!(transfer.guard, TransitionGuardNode::Always)
                    && transfer.patterns.is_empty()
            } =>
        {
            let transfer = syntax.statements.transition(*transfer_handle);
            let expression = syntax
                .statements
                .transition_target(transfer.target)
                .expression()?;
            lower_function_expr(
                context,
                carrier,
                signature,
                enclosing_machine,
                return_type,
                expression,
                &local_bindings,
                recursion,
                in_progress,
                depth + 1,
            )
        }
        StatementNode::Expression(expression) => lower_function_expr(
            context,
            carrier,
            signature,
            enclosing_machine,
            return_type,
            *expression,
            &local_bindings,
            recursion,
            in_progress,
            depth + 1,
        ),
        StatementNode::Dispatch(dispatch_h) => {
            let dispatch = syntax.statements.dispatch(*dispatch_h);
            if dispatch.subjects.is_empty() {
                let [arm] = dispatch.arms.as_ref() else {
                    return None;
                };
                if !matches!(arm.guard, TransitionGuardNode::Always) {
                    return None;
                }
                let expression = syntax
                    .statements
                    .transition_target(arm.target)
                    .expression()?;
                return lower_function_expr(
                    context,
                    carrier,
                    signature,
                    enclosing_machine,
                    return_type,
                    expression,
                    &local_bindings,
                    recursion,
                    in_progress,
                    depth + 1,
                );
            }
            let [subject_expr] = syntax.statements.expression_handles(dispatch.subjects) else {
                return None;
            };
            let subject_term = lower_function_expr(
                context,
                carrier,
                signature,
                enclosing_machine,
                return_type,
                *subject_expr,
                &local_bindings,
                recursion,
                in_progress,
                depth + 1,
            )?;
            let carrier_type = signature.arena.insert(Term::Constant {
                declaration: carrier.data,
                levels: Vec::new(),
            });
            let inner_motive = signature.arena.insert(Term::Lambda {
                domain: carrier_type,
                body: return_type,
            });
            let mut inner_branches = Vec::with_capacity(carrier.shape.cases());
            for case_index in 0..carrier.shape.cases() {
                let expected_variant = (carrier.symbol, u32::try_from(case_index).ok()?);
                let arm = dispatch.arms.iter().find(|arm| {
                    let [pattern] = arm.patterns.as_ref() else {
                        return false;
                    };
                    let head = match &pattern.pattern {
                        MatchPattern::Value(head) => *head,
                        MatchPattern::Destructure(destructure) => destructure.head,
                        _ => return false,
                    };
                    context
                        .resolved
                        .expression_symbol(context.dense_index, head)
                        .and_then(|sym| context.resolved.variant_owner(sym))
                        .is_some_and(|(owner, ordinal)| (owner.raw(), ordinal) == expected_variant)
                })?;
                let target_expression = syntax
                    .statements
                    .transition_target(arm.target)
                    .expression()?;
                let arity = carrier.shape.arity(case_index);
                // PlainData::branch introduces `arity` field binders + `arity` hypothesis binders.
                let introduced = arity * 2;
                let mut arm_bindings: Vec<(String, RecursionBinding)> = local_bindings
                    .iter()
                    .map(|(name, binding)| {
                        (
                            name.clone(),
                            shift_recursion_binding(signature, binding, introduced),
                        )
                    })
                    .collect();
                let shifted_hypotheses: Vec<Option<TermHandle>> = recursion
                    .map(|(_, _, _, hyps)| {
                        hyps.iter()
                            .map(|opt| {
                                opt.map(|hypothesis| {
                                    shift(&mut signature.arena, hypothesis, 0, introduced)
                                })
                            })
                            .collect()
                    })
                    .unwrap_or_default();
                let arm_recursion = recursion
                    .map(|(sym, mach, subj, _)| (sym, mach, subj, shifted_hypotheses.as_slice()));
                if let [pattern] = arm.patterns.as_ref()
                    && let MatchPattern::Destructure(destructure) = &pattern.pattern
                {
                    let case_field_names = carrier.case_fields(case_index);
                    for (position, field_pattern) in syntax
                        .expressions
                        .match_fields(destructure.fields)
                        .iter()
                        .enumerate()
                    {
                        let field_name = field_pattern.member.as_str(syntax);
                        let field_index = if field_name.is_empty() {
                            (position < case_field_names.len()).then_some(position)?
                        } else {
                            case_field_names
                                .iter()
                                .position(|&expected| expected == field_name)?
                        };
                        let MatchFieldAction::Bind(ident) = &field_pattern.action else {
                            continue;
                        };
                        let field_term = carrier.shape.field(
                            &mut signature.arena,
                            case_index,
                            field_index as u32,
                            0,
                        );
                        arm_bindings.push((
                            saved_subject_field_key(case_field_names[field_index]),
                            RecursionBinding::Term(field_term),
                        ));
                        arm_bindings.push((
                            ident.as_str(syntax).to_owned(),
                            RecursionBinding::Term(field_term),
                        ));
                    }
                }
                let branch_body = lower_function_expr(
                    context,
                    carrier,
                    signature,
                    enclosing_machine,
                    return_type,
                    target_expression,
                    &arm_bindings,
                    arm_recursion,
                    in_progress,
                    depth + 1,
                )?;
                inner_branches.push(carrier.shape.branch(
                    &mut signature.arena,
                    carrier.data,
                    inner_motive,
                    case_index,
                    branch_body,
                ));
            }
            Some(carrier.shape.induct(
                &mut signature.arena,
                carrier.data,
                inner_motive,
                &inner_branches,
                subject_term,
            ))
        }
        _ => None,
    }
}

pub(super) fn lower_function_expr<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    enclosing_machine: &'syntax Machine,
    return_type: TermHandle,
    expression: ExpressionHandle,
    bindings: &[(String, RecursionBinding)],
    recursion: Option<(u32, &'syntax Machine, usize, &[Option<TermHandle>])>,
    in_progress: &mut Vec<u32>,
    depth: u32,
) -> Option<TermHandle> {
    if depth >= 64 {
        return None;
    }
    let syntax = context.syntax;
    match syntax.expressions.expression(expression) {
        ExpressionNode::Name { members, .. } => {
            if let Some(symbol) = context
                .resolved
                .expression_symbol(context.dense_index, expression)
                && let Some((owner, ordinal)) = context.resolved.variant_owner(symbol)
                && owner.raw() == carrier.symbol
            {
                let case_index = ordinal as usize;
                if carrier.shape.arity(case_index) != 0 {
                    return None;
                }
                return Some(signature.arena.insert(Term::Constant {
                    declaration: carrier.shape.constructor_entry(carrier.data, case_index),
                    levels: Vec::new(),
                }));
            }
            let [name] = syntax.expressions.identifier_path_members(*members) else {
                return None;
            };
            bindings
                .iter()
                .rev()
                .find(|(binding_name, _)| binding_name == name.as_str(syntax))
                .map(|(_, binding)| match binding {
                    RecursionBinding::Term(term) | RecursionBinding::CaseField { term, .. } => {
                        *term
                    }
                })
        }
        ExpressionNode::Member(member_handle) => {
            let member = syntax.expressions.member(*member_handle);
            if matches!(
                syntax.expressions.expression(member.receiver),
                ExpressionNode::SavedSubject(_)
            ) {
                let field_name = member.member.as_str(syntax);
                let field_key = saved_subject_field_key(field_name);
                return bindings
                    .iter()
                    .rev()
                    .find(|(binding_name, _)| *binding_name == field_key)
                    .or_else(|| {
                        bindings
                            .iter()
                            .rev()
                            .find(|(binding_name, _)| binding_name == field_name)
                    })
                    .map(|(_, binding)| match binding {
                        RecursionBinding::Term(term) | RecursionBinding::CaseField { term, .. } => {
                            *term
                        }
                    });
            }
            let recv_record_sym = context
                .effective_expression_type(None, member.receiver)
                .and_then(|ty| context.typed.type_pool.row(ty))
                .filter(|row| matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance))
                .map(|row| row.data_first)
                .or_else(|| {
                    if let ExpressionNode::Call(call) =
                        syntax.expressions.expression(member.receiver)
                    {
                        let sym = call_target_machine_symbol(context, member.receiver, call)?;
                        let item = context.item_for_symbol(sym)?;
                        let Item::Machine(machine) = syntax.items.item(item) else {
                            return None;
                        };
                        let st = entry(syntax, machine)?;
                        data_symbol(context, st.return_type)
                    } else {
                        None
                    }
                })?;
            if record_carrier(context, recv_record_sym) == Some(carrier.symbol) {
                let field_names = record_field_names(context, recv_record_sym)?;
                let field_idx = field_names
                    .iter()
                    .position(|&name| name == member.member.as_str(syntax))?;
                let recv = lower_function_expr(
                    context,
                    carrier,
                    signature,
                    enclosing_machine,
                    return_type,
                    member.receiver,
                    bindings,
                    recursion,
                    in_progress,
                    depth + 1,
                )?;
                return Some(
                    signature
                        .arena
                        .tuple_component(recv, field_idx, field_names.len()),
                );
            }
            None
        }
        ExpressionNode::StructLiteral(literal_handle) => {
            let literal = syntax.expressions.struct_literal(*literal_handle);
            let symbol_opt = context
                .resolved
                .expression_symbol(context.dense_index, expression);
            if let Some(symbol) = symbol_opt
                && let Some((owner, ordinal)) = context.resolved.variant_owner(symbol)
            {
                if owner.raw() != carrier.symbol {
                    return None;
                }
                let case_index = ordinal as usize;
                let fields = syntax.expressions.struct_fields(literal.fields);
                if fields.len() != carrier.shape.arity(case_index) as usize {
                    return None;
                }
                let mut function = signature.arena.insert(Term::Constant {
                    declaration: carrier.shape.constructor_entry(carrier.data, case_index),
                    levels: Vec::new(),
                });
                for &expected in carrier.case_fields(case_index) {
                    let field = fields
                        .iter()
                        .find(|field| field.name.as_str(syntax) == expected)?;
                    let argument = lower_function_expr(
                        context,
                        carrier,
                        signature,
                        enclosing_machine,
                        return_type,
                        field.value,
                        bindings,
                        recursion,
                        in_progress,
                        depth + 1,
                    )?;
                    function = signature.arena.insert(Term::Apply { function, argument });
                }
                return Some(function);
            }
            let rec_sym = symbol_opt.map(|symbol| symbol.raw()).or_else(|| {
                context
                    .effective_expression_type(None, expression)
                    .and_then(|ty| context.typed.type_pool.row(ty))
                    .filter(|row| matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance))
                    .map(|row| row.data_first)
            })?;
            if record_carrier(context, rec_sym) == Some(carrier.symbol) {
                declare_record(context, carrier, signature, rec_sym)?;
                let field_names = record_field_names(context, rec_sym)?;
                let fields = syntax.expressions.struct_fields(literal.fields);
                if fields.len() != field_names.len() {
                    return None;
                }
                let mut field_terms = Vec::with_capacity(field_names.len());
                for &expected in &field_names {
                    let field = fields
                        .iter()
                        .find(|field| field.name.as_str(syntax) == expected)?;
                    let argument = lower_function_expr(
                        context,
                        carrier,
                        signature,
                        enclosing_machine,
                        return_type,
                        field.value,
                        bindings,
                        recursion,
                        in_progress,
                        depth + 1,
                    )?;
                    field_terms.push(argument);
                }
                return signature.arena.tuple(&field_terms);
            }
            None
        }
        ExpressionNode::Call(call) => {
            let argument_handles = syntax.expressions.expression_handles(call.arguments);
            // Inline nested helper state machines inside `enclosing_machine`
            // (e.g. `divide_next(prev, k, q, c)`, `gcd_within_step(prev, a, b)`, `mod_of(a, k)`).
            let nested_callee_name = if !call.target.as_str(syntax).is_empty() {
                call.target.as_str(syntax)
            } else if call.callee.is_valid()
                && let ExpressionNode::Name { members, .. } =
                    syntax.expressions.expression(call.callee)
                && let [ident] = syntax.expressions.identifier_path_members(*members)
            {
                ident.as_str(syntax)
            } else {
                ""
            };
            if !nested_callee_name.is_empty()
                && let Some(nested) = enclosing_machine
                    .nested_machines
                    .handles()
                    .filter_map(|item_handle| match syntax.items.item(item_handle) {
                        Item::Machine(nested_machine) => Some(nested_machine),
                        _ => None,
                    })
                    .find(|nested| nested.name.as_str(syntax) == nested_callee_name)
                && let Some(nested_state) = entry(syntax, nested)
            {
                let nested_parameters: Vec<_> = syntax
                    .items
                    .state_parameters(nested_state.parameters)
                    .iter()
                    .map(|&param_handle| syntax.items.state_parameter(param_handle))
                    .collect();
                if nested_parameters.len() == argument_handles.len() {
                    let mut nested_bindings = Vec::with_capacity(nested_parameters.len());
                    for (&param, &arg_expr) in nested_parameters.iter().zip(argument_handles.iter())
                    {
                        // A bare name, or a field of the dispatched subject
                        // (`prev` bound by `Nat::Succ { prev }`), keeps its
                        // binding, so a recursive call inside the nested step
                        // still sees the case field and its hypothesis.
                        let bound_name = match syntax.expressions.expression(arg_expr) {
                            ExpressionNode::Name { members, .. } => {
                                match syntax.expressions.identifier_path_members(*members) {
                                    [ident] => Some(ident.as_str(syntax).to_owned()),
                                    _ => None,
                                }
                            }
                            ExpressionNode::Member(member_handle)
                                if matches!(
                                    syntax.expressions.expression(
                                        syntax.expressions.member(*member_handle).receiver
                                    ),
                                    ExpressionNode::SavedSubject(_)
                                ) =>
                            {
                                Some(saved_subject_field_key(
                                    syntax
                                        .expressions
                                        .member(*member_handle)
                                        .member
                                        .as_str(syntax),
                                ))
                            }
                            _ => None,
                        };
                        let bound = if let Some(name) = bound_name
                            && let Some((_, existing)) = bindings
                                .iter()
                                .rev()
                                .find(|(binding_name, _)| *binding_name == name)
                                .or_else(|| {
                                    let plain = name.strip_prefix(SAVED_SUBJECT_FIELD)?;
                                    bindings
                                        .iter()
                                        .rev()
                                        .find(|(binding_name, _)| binding_name == plain)
                                }) {
                            existing.clone()
                        } else {
                            let term = lower_function_expr(
                                context,
                                carrier,
                                signature,
                                enclosing_machine,
                                return_type,
                                arg_expr,
                                bindings,
                                recursion,
                                in_progress,
                                depth + 1,
                            )?;
                            RecursionBinding::Term(term)
                        };
                        nested_bindings.push((param.name.as_str(syntax).to_owned(), bound));
                    }
                    return lower_nested_function_body(
                        context,
                        carrier,
                        signature,
                        enclosing_machine,
                        nested_state,
                        return_type,
                        &nested_bindings,
                        recursion,
                        in_progress,
                        depth + 1,
                    );
                }
            }
            if !call.receiver.is_valid()
                && call.machine_arguments.is_empty()
                && let callee_name = call_unqualified_name(syntax, call)
                && !callee_name.is_empty()
                && let Some((_, binding)) = bindings
                    .iter()
                    .rev()
                    .find(|(binding_name, _)| binding_name == callee_name)
            {
                let mut function = match binding {
                    RecursionBinding::Term(term) | RecursionBinding::CaseField { term, .. } => {
                        *term
                    }
                };
                for &arg_handle in argument_handles {
                    let argument = lower_function_expr(
                        context,
                        carrier,
                        signature,
                        enclosing_machine,
                        return_type,
                        arg_handle,
                        bindings,
                        recursion,
                        in_progress,
                        depth + 1,
                    )?;
                    function = signature.arena.insert(Term::Apply { function, argument });
                }
                return Some(function);
            }
            let target_symbol_opt = call_target_machine_symbol(context, expression, call);
            let is_self_call = if let Some((self_symbol, self_machine, _, _)) = recursion {
                target_symbol_opt == Some(self_symbol)
                    || crate::side_table_lowering::contracts::resolved_inline_machine(
                        context,
                        None,
                        &[],
                        expression,
                        call,
                    )
                    .is_some_and(|callee| {
                        callee.name.source_span() == self_machine.name.source_span()
                    })
                    || (!call.receiver.is_valid()
                        && call_unqualified_name(syntax, call) == self_machine.name.as_str(syntax))
            } else {
                false
            };
            if is_self_call && let Some((_, _, subject, hypotheses)) = recursion {
                let subject_argument = *argument_handles.get(subject)?;
                let saved_key: String;
                let bound_name = match syntax.expressions.expression(subject_argument) {
                    ExpressionNode::Name { members, .. } => {
                        let [ident] = syntax.expressions.identifier_path_members(*members) else {
                            return None;
                        };
                        ident.as_str(syntax)
                    }
                    ExpressionNode::Member(member_handle)
                        if matches!(
                            syntax
                                .expressions
                                .expression(syntax.expressions.member(*member_handle).receiver),
                            ExpressionNode::SavedSubject(_)
                        ) =>
                    {
                        let member = syntax.expressions.member(*member_handle);
                        let key = saved_subject_field_key(member.member.as_str(syntax));
                        if bindings
                            .iter()
                            .any(|(binding_name, _)| *binding_name == key)
                        {
                            saved_key = key;
                            saved_key.as_str()
                        } else {
                            member.member.as_str(syntax)
                        }
                    }
                    _ => return None,
                };
                let field_index = bindings
                    .iter()
                    .rev()
                    .find(|(binding_name, _)| binding_name == bound_name)
                    .and_then(|(_, binding)| match binding {
                        RecursionBinding::CaseField { field_index, .. } => Some(*field_index),
                        RecursionBinding::Term(_) => None,
                    })?;
                let mut result = (*hypotheses.get(field_index as usize)?)?;
                for (arg_pos, &arg_handle) in argument_handles.iter().enumerate() {
                    if arg_pos == subject {
                        continue;
                    }
                    let argument = lower_function_expr(
                        context,
                        carrier,
                        signature,
                        enclosing_machine,
                        return_type,
                        arg_handle,
                        bindings,
                        recursion,
                        in_progress,
                        depth + 1,
                    )?;
                    result = signature.arena.insert(Term::Apply {
                        function: result,
                        argument,
                    });
                }
                return Some(result);
            }
            let target_symbol = target_symbol_opt?;
            let callee_machine = crate::side_table_lowering::contracts::resolved_inline_machine(
                context,
                None,
                &[],
                expression,
                call,
            )
            .or_else(|| {
                let item = context.item_for_symbol(target_symbol)?;
                match syntax.items.item(item) {
                    Item::Machine(machine) => Some(machine),
                    _ => None,
                }
            })?;
            let declaration = declare_carrier_function(
                context,
                carrier,
                signature,
                target_symbol,
                callee_machine,
                in_progress,
            )?;
            let mut function = signature.arena.insert(Term::Constant {
                declaration,
                levels: Vec::new(),
            });
            for &arg_handle in argument_handles {
                let argument = lower_function_expr(
                    context,
                    carrier,
                    signature,
                    enclosing_machine,
                    return_type,
                    arg_handle,
                    bindings,
                    recursion,
                    in_progress,
                    depth + 1,
                )?;
                function = signature.arena.insert(Term::Apply { function, argument });
            }
            Some(function)
        }
        ExpressionNode::Binary(binary) => {
            let target_symbol = operator_target_machine_symbol(context, expression)?;
            let item = context.item_for_symbol(target_symbol)?;
            let Item::Machine(callee_machine) = syntax.items.item(item) else {
                return None;
            };
            let declaration = declare_carrier_function(
                context,
                carrier,
                signature,
                target_symbol,
                callee_machine,
                in_progress,
            )?;
            let left = lower_function_expr(
                context,
                carrier,
                signature,
                enclosing_machine,
                return_type,
                binary.left,
                bindings,
                recursion,
                in_progress,
                depth + 1,
            )?;
            let right = lower_function_expr(
                context,
                carrier,
                signature,
                enclosing_machine,
                return_type,
                binary.right,
                bindings,
                recursion,
                in_progress,
                depth + 1,
            )?;
            let mut function = signature.arena.insert(Term::Constant {
                declaration,
                levels: Vec::new(),
            });
            function = signature.arena.insert(Term::Apply {
                function,
                argument: left,
            });
            function = signature.arena.insert(Term::Apply {
                function,
                argument: right,
            });
            Some(function)
        }
        _ => None,
    }
}
