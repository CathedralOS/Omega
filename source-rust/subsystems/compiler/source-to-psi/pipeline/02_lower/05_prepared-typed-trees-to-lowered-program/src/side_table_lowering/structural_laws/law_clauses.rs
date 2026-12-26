// Law clause expansion, quotient declarations, and law statement appending.

use super::*;

pub(super) fn operator_target_machine_symbol(
    context: &SideTableContext<'_>,
    expression: ExpressionHandle,
) -> Option<u32> {
    if let Some(slot) = context.dense_index.expression_slot(expression)
        && let Some(symbol) = context.typed.call_target_for_expression(slot)
    {
        return Some(symbol);
    }
    // Typing selects an operator machine by its spelling and exact operand
    // types without recording the call target. Select the same declaration
    // here, and refuse when the spelling and operand types do not name
    // exactly one machine.
    use language_core::OperatorSpelling;
    let syntax = context.syntax;
    let ExpressionNode::Binary(binary) = syntax.expressions.expression(expression) else {
        return None;
    };
    let expected = match binary.operator {
        BinaryOperator::Add => OperatorSpelling::Add,
        BinaryOperator::Subtract => OperatorSpelling::Subtract,
        BinaryOperator::Multiply => OperatorSpelling::Multiply,
        BinaryOperator::Divide => OperatorSpelling::Divide,
        BinaryOperator::Modulo => OperatorSpelling::Modulo,
        BinaryOperator::Equal => OperatorSpelling::Equal,
        BinaryOperator::NotEqual => OperatorSpelling::NotEqual,
        BinaryOperator::Less => OperatorSpelling::Less,
        BinaryOperator::LessOrEqual => OperatorSpelling::LessEqual,
        BinaryOperator::Greater => OperatorSpelling::Greater,
        BinaryOperator::GreaterOrEqual => OperatorSpelling::GreaterEqual,
        BinaryOperator::BitwiseAnd => OperatorSpelling::BitAnd,
        BinaryOperator::BitwiseOr => OperatorSpelling::BitOr,
        BinaryOperator::BitwiseXor => OperatorSpelling::BitXor,
        BinaryOperator::ShiftLeft => OperatorSpelling::ShiftLeft,
        BinaryOperator::ShiftRight => OperatorSpelling::ShiftRight,
        BinaryOperator::And | BinaryOperator::Or => return None,
    };
    let left = data_symbol_of_expression(context, binary.left)?;
    let right = data_symbol_of_expression(context, binary.right)?;
    let mut selected = None;
    for &symbol in &context.resolved.binary_machines {
        let item_handle = context.item_for_symbol(symbol.raw())?;
        let Item::Machine(candidate) = syntax.items.item(item_handle) else {
            continue;
        };
        if candidate.spelling != Some(expected) {
            continue;
        }
        let Some(state) = entry(syntax, candidate) else {
            continue;
        };
        let parameters = syntax.items.state_parameters(state.parameters);
        let [first, second] = parameters else {
            continue;
        };
        if data_symbol(context, syntax.items.state_parameter(*first).type_reference) != Some(left)
            || data_symbol(
                context,
                syntax.items.state_parameter(*second).type_reference,
            ) != Some(right)
        {
            continue;
        }
        let symbol = symbol.raw();
        if selected.replace(symbol).is_some() {
            return None;
        }
    }
    selected
}

pub(super) fn data_symbol_of_expression(
    context: &SideTableContext<'_>,
    expression: ExpressionHandle,
) -> Option<u32> {
    let ty = context.effective_expression_type(None, expression)?;
    let row = context.typed.type_pool.row(ty)?;
    matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance).then_some(row.data_first)
}

pub(super) fn expand_binary_relation_operands(
    reader: &mut Reader<'_, '_, '_>,
    expression: ExpressionHandle,
    binary: &syntax_trees::expression::TableBinaryExpression,
    bindings: &[(String, Value)],
    depth: u32,
) -> Option<(Operand, Operand)> {
    let context = reader.context;
    let syntax = context.syntax;
    let op_symbol = operator_target_machine_symbol(context, expression)?;
    let item = context.item_for_symbol(op_symbol)?;
    let Item::Machine(op_machine) = syntax.items.item(item) else {
        return None;
    };
    let op_state = entry(syntax, op_machine)?;
    let params = syntax.items.state_parameters(op_state.parameters);
    if params.len() != 2 {
        return None;
    }
    let left_val = reader.proof_value(binary.left, bindings, depth + 1)?;
    let right_val = reader.proof_value(binary.right, bindings, depth + 1)?;
    let op_bindings = vec![
        (
            syntax
                .items
                .state_parameter(params[0])
                .name
                .as_str(syntax)
                .to_owned(),
            left_val,
        ),
        (
            syntax
                .items
                .state_parameter(params[1])
                .name
                .as_str(syntax)
                .to_owned(),
            right_val,
        ),
    ];
    let [stmt_h] = syntax.items.statements(op_state.statements) else {
        return None;
    };
    let StatementNode::Dispatch(dispatch_h) = syntax.statements.statement(*stmt_h) else {
        return None;
    };
    let dispatch = syntax.statements.dispatch(*dispatch_h);
    let [subject_h] = syntax.statements.expression_handles(dispatch.subjects) else {
        return None;
    };
    let mut true_case = None;
    for arm in dispatch.arms.iter() {
        let target = syntax
            .statements
            .transition_target(arm.target)
            .expression()?;
        let ExpressionNode::Boolean(value) = syntax.expressions.expression(target) else {
            return None;
        };
        if *value {
            if true_case.is_some() {
                return None;
            }
            let [pattern] = arm.patterns.as_ref() else {
                return None;
            };
            let MatchPattern::Value(head) = &pattern.pattern else {
                return None;
            };
            let (owner, ordinal) = reader.variant(*head)?;
            if owner != reader.carrier.symbol || reader.carrier.shape.arity(ordinal as usize) != 0 {
                return None;
            }
            true_case = Some(ordinal as usize);
        }
    }
    let true_case = true_case?;
    let Value::Term(subject_op) = reader.proof_value(*subject_h, &op_bindings, depth + 1)? else {
        return None;
    };
    Some((subject_op, Operand::Constructor(true_case, Vec::new())))
}

pub(super) fn expand_math_relation_call_operands(
    reader: &mut Reader<'_, '_, '_>,
    expression: ExpressionHandle,
    bindings: &[(String, Value)],
    depth: u32,
) -> Option<(Operand, Operand)> {
    let context = reader.context;
    let syntax = context.syntax;
    let ExpressionNode::Call(call) = syntax.expressions.expression(expression) else {
        return None;
    };
    let symbol = call_target_machine_symbol(context, expression, call)?;
    let (_, handle) = context
        .resolved
        .mathematical_definitions
        .iter()
        .find(|row| row.0.raw() == symbol)?;
    let math_def = syntax.root_mathematical_definition(*handle);
    let syntax_trees::item::MathematicalDefinitionBody::Definition(body_expr) = math_def.body
    else {
        return None;
    };
    let (body_left, body_right) = match syntax.expressions.expression(body_expr) {
        ExpressionNode::Call(inner_call)
            if crate::side_table_lowering::contracts::is_identity(
                context, body_expr, inner_call,
            ) =>
        {
            let [left_arg, right_arg] = syntax.expressions.expression_handles(inner_call.arguments)
            else {
                return None;
            };
            (*left_arg, *right_arg)
        }
        ExpressionNode::Binary(comp) if comp.operator == BinaryOperator::Equal => {
            (comp.left, comp.right)
        }
        _ => return None,
    };
    let param_handles = syntax.items.mathematical_parameters(math_def.parameters);
    let call_args = syntax.expressions.expression_handles(call.arguments);
    if param_handles.len() != call_args.len() {
        return None;
    }
    let mut rel_bindings = Vec::with_capacity(param_handles.len());
    for (&param_h, &arg_h) in param_handles.iter().zip(call_args.iter()) {
        let param = syntax.items.mathematical_parameter(param_h);
        let value = reader.proof_value(arg_h, bindings, depth + 1)?;
        rel_bindings.push((param.name.as_str(syntax).to_owned(), value));
    }
    let Value::Term(left) = reader.proof_value(body_left, &rel_bindings, depth + 1)? else {
        return None;
    };
    let Value::Term(right) = reader.proof_value(body_right, &rel_bindings, depth + 1)? else {
        return None;
    };
    Some((left, right))
}

pub(super) fn expand_math_relation_call(
    context: &SideTableContext<'_>,
    expression: ExpressionHandle,
) -> Option<(ExpressionHandle, ExpressionHandle)> {
    let syntax = context.syntax;
    let ExpressionNode::Call(call) = syntax.expressions.expression(expression) else {
        return None;
    };
    let symbol = call_target_machine_symbol(context, expression, call)?;
    let (_, handle) = context
        .resolved
        .mathematical_definitions
        .iter()
        .find(|row| row.0.raw() == symbol)?;
    let math_def = syntax.root_mathematical_definition(*handle);
    let syntax_trees::item::MathematicalDefinitionBody::Definition(body_expr) = math_def.body
    else {
        return None;
    };
    let (body_left, body_right) = match syntax.expressions.expression(body_expr) {
        ExpressionNode::Call(inner_call)
            if crate::side_table_lowering::contracts::is_identity(
                context, body_expr, inner_call,
            ) =>
        {
            let [left_arg, right_arg] = syntax.expressions.expression_handles(inner_call.arguments)
            else {
                return None;
            };
            (*left_arg, *right_arg)
        }
        ExpressionNode::Binary(comp) if comp.operator == BinaryOperator::Equal => {
            (comp.left, comp.right)
        }
        _ => return None,
    };
    let param_handles = syntax.items.mathematical_parameters(math_def.parameters);
    let call_args = syntax.expressions.expression_handles(call.arguments);
    if param_handles.len() != call_args.len() {
        return None;
    }
    let resolve_param = |expr_h: ExpressionHandle| -> Option<ExpressionHandle> {
        let ExpressionNode::Name { members, .. } = syntax.expressions.expression(expr_h) else {
            return None;
        };
        let idents = syntax.expressions.identifier_path_members(*members);
        if idents.len() != 1 {
            return None;
        }
        let target = idents[0].as_str(syntax);
        for (param_index, &param_h) in param_handles.iter().enumerate() {
            let param = syntax.items.mathematical_parameter(param_h);
            if param.name.as_str(syntax) == target {
                return call_args.get(param_index).copied();
            }
        }
        None
    };
    Some((resolve_param(body_left)?, resolve_param(body_right)?))
}

pub(super) fn strip_quotient_cast(
    context: &SideTableContext<'_>,
    expression: ExpressionHandle,
) -> Option<(u32, ExpressionHandle)> {
    let syntax = context.syntax;
    let ExpressionNode::Cast(cast_handle) = syntax.expressions.expression(expression) else {
        return None;
    };
    let cast = syntax.expressions.cast(*cast_handle);
    let symbol = data_symbol(context, cast.target_type)?;
    context
        .resolved
        .quotient_carriers
        .iter()
        .any(|row| row.0.raw() == symbol)
        .then_some((symbol, cast.value))
}

pub(super) fn ensure_quotient_declaration(
    context: &SideTableContext<'_>,
    carrier: &Inductive<'_>,
    signature: &mut MathematicalSignature,
    data_sym_raw: u32,
) -> Option<(u32, QuotientFamily)> {
    let carrier_ty = signature.arena.insert(Term::Constant {
        declaration: carrier.data,
        levels: Vec::new(),
    });
    if let Some((decl_idx, relation_decl)) =
        signature
            .entries
            .iter()
            .enumerate()
            .find_map(|(entry_index, entry)| {
                if let SignatureEntryKind::Quotient {
                    declaration,
                    carrier: entry_carrier,
                    relation,
                    ..
                } = entry.kind
                    && entry_carrier == carrier.data
                    && declaration.arena_index() == data_sym_raw
                {
                    Some((entry_index as u32, relation))
                } else {
                    None
                }
            })
    {
        let relation_term = signature.arena.insert(Term::Constant {
            declaration: relation_decl,
            levels: Vec::new(),
        });
        return Some((
            decl_idx,
            QuotientFamily {
                levels: [Level::Constant(0), Level::Constant(0)],
                carrier: carrier_ty,
                relation: relation_term,
            },
        ));
    }

    let syntax = context.syntax;
    let Item::Data(data_def) = syntax.items.item(context.item_for_symbol(data_sym_raw)?) else {
        return None;
    };
    let quotient_name = data_def.name.as_str(syntax);
    let quotient = data_def.quotient.as_ref()?;
    let rel_name = syntax
        .items
        .identifier_path_members(quotient.relation)
        .last()
        .map(|ident| ident.as_str(syntax))
        .unwrap_or("equivalent");

    let (rel_left_op, rel_right_op) =
        {
            let mut custom = None;
            if let Some(relation) = context.resolved.quotient_relation(data_sym_raw)
                && let Some(math_def) = context.resolved.mathematical_definitions.iter().find_map(
                    |&(symbol, handle)| {
                        (symbol == relation).then(|| syntax.root_mathematical_definition(handle))
                    },
                )
                && let syntax_trees::item::MathematicalDefinitionBody::Definition(body_expr) =
                    math_def.body
                && let Some((body_left, body_right)) =
                    match syntax.expressions.expression(body_expr) {
                        ExpressionNode::Call(inner_call)
                            if crate::side_table_lowering::contracts::is_identity(
                                context, body_expr, inner_call,
                            ) =>
                        {
                            let [left_arg, right_arg] =
                                syntax.expressions.expression_handles(inner_call.arguments)
                            else {
                                return None;
                            };
                            Some((*left_arg, *right_arg))
                        }
                        ExpressionNode::Binary(comp) if comp.operator == BinaryOperator::Equal => {
                            Some((comp.left, comp.right))
                        }
                        _ => None,
                    }
            {
                let param_handles = syntax.items.mathematical_parameters(math_def.parameters);
                if param_handles.len() == 2 {
                    let p0 = syntax
                        .items
                        .mathematical_parameter(param_handles[0])
                        .name
                        .as_str(syntax)
                        .to_owned();
                    let p1 = syntax
                        .items
                        .mathematical_parameter(param_handles[1])
                        .name
                        .as_str(syntax)
                        .to_owned();
                    let rel_bindings = vec![
                        (p0.clone(), Value::Term(Operand::Formal(0))),
                        (p1.clone(), Value::Term(Operand::Formal(1))),
                    ];
                    let mut reader = Reader {
                        context,
                        carrier,
                        signature,
                        binders: vec![p0.as_str(), p1.as_str()],
                        applications: Vec::new(),
                        declared_functions: Vec::new(),
                        inline_reduce: true,
                    };
                    if let (Some(Value::Term(left_op)), Some(Value::Term(right_op))) = (
                        reader.proof_value(body_left, &rel_bindings, 0),
                        reader.proof_value(body_right, &rel_bindings, 0),
                    ) {
                        drop(reader);
                        custom = Some((left_op, right_op));
                    }
                }
            }
            custom.unwrap_or((Operand::Formal(0), Operand::Formal(1)))
        };
    let rel_left_term = carrier.term(signature, &rel_left_op, 2);
    let rel_right_term = carrier.term(signature, &rel_right_op, 2);
    let type0 = signature
        .arena
        .insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let rel_pi_inner = signature.arena.insert(Term::Pi {
        domain: carrier_ty,
        codomain: type0,
    });
    let rel_ty = signature.arena.insert(Term::Pi {
        domain: carrier_ty,
        codomain: rel_pi_inner,
    });
    let id_body = signature.arena.insert(Term::Id {
        ty: carrier_ty,
        left: rel_left_term,
        right: rel_right_term,
    });
    let rel_lam_inner = signature.arena.insert(Term::Lambda {
        domain: carrier_ty,
        body: id_body,
    });
    let rel_body = signature.arena.insert(Term::Lambda {
        domain: carrier_ty,
        body: rel_lam_inner,
    });
    let relation_decl = signature.declarations.len() as u32;
    signature.entries.push(SignatureEntry {
        kind: SignatureEntryKind::Function {
            machine: SymbolHandle::from_parts(data_sym_raw, 1),
            cases: None,
        },
        name: Box::from(rel_name),
    });
    signature
        .declarations
        .push(Declaration::definition(0, rel_ty, rel_body));

    let find_stmt = |sig: &MathematicalSignature, member_name: &str| -> Option<u32> {
        sig.entries
            .iter()
            .enumerate()
            .rev()
            .find_map(|(entry_index, entry)| {
                (matches!(entry.kind, SignatureEntryKind::Statement { .. })
                    && (entry.name.as_ref() == member_name
                        || entry.name.ends_with(&format!("::{member_name}"))))
                .then_some(entry_index as u32)
            })
    };
    if quotient.equivalence.is_some() {
        let selected = context.resolved.quotient_equivalence(data_sym_raw)?;
        let conf_handle = context.item_for_symbol(selected.raw())?;
        if let Item::Conformance(conformance) = syntax.items.item(conf_handle) {
            let conf_name = conformance.alias.as_ref()?.as_str(syntax);
            let dummy_id = MachineId::new(1).expect("1 is nonzero");
            fn subst_operand(operand: &Operand, first: usize, second: usize) -> Operand {
                match operand {
                    Operand::Formal(0) => Operand::Formal(first),
                    Operand::Formal(1) => Operand::Formal(second),
                    Operand::Formal(other) => Operand::Formal(*other),
                    Operand::CaseField(field_index) => Operand::CaseField(*field_index),
                    Operand::Constructor(case, args) => Operand::Constructor(
                        *case,
                        args.iter()
                            .map(|argument| subst_operand(argument, first, second))
                            .collect(),
                    ),
                    Operand::Apply(decl, args) => Operand::Apply(
                        *decl,
                        args.iter()
                            .map(|argument| subst_operand(argument, first, second))
                            .collect(),
                    ),
                    Operand::ApplyVar(slot, args) => Operand::ApplyVar(
                        *slot,
                        args.iter()
                            .map(|argument| subst_operand(argument, first, second))
                            .collect(),
                    ),
                    Operand::Record(decl, fields) => Operand::Record(
                        *decl,
                        fields
                            .iter()
                            .map(|argument| subst_operand(argument, first, second))
                            .collect(),
                    ),
                    Operand::Field(recv, field_index, count) => Operand::Field(
                        std::sync::Arc::new(subst_operand(recv, first, second)),
                        *field_index,
                        *count,
                    ),
                }
            }
            let rel_eq = |sig: &mut MathematicalSignature,
                          formals_count: usize,
                          first: usize,
                          second: usize| {
                let left = subst_operand(&rel_left_op, first, second);
                let right = subst_operand(&rel_right_op, first, second);
                carrier.equation(sig, &(left, right), formals_count)
            };
            let conf_symbol = context
                .resolved
                .item_symbol(context.dense_index, conf_handle);
            for (member_index, member) in syntax
                .items
                .conformance_members(conformance.members)
                .iter()
                .enumerate()
            {
                if let syntax_trees::item::ConformanceMember::Machine(member_machine) = member {
                    let member_name = member_machine.name.as_str(syntax);
                    if find_stmt(signature, member_name).is_none() {
                        let member_owner = conf_symbol
                            .and_then(|sym| {
                                context
                                    .resolved
                                    .conformance_member_symbol(sym.raw(), member_index)
                            })
                            .map(|sym| sym.raw())
                            .unwrap_or_else(|| data_sym_raw.wrapping_add(member_index as u32 + 1));
                        let mut quotient_fuel_ctx = FuelContext::default();
                        let _ = append_law(
                            context,
                            signature,
                            member_machine,
                            member_owner,
                            dummy_id,
                            carrier.symbol,
                            &mut quotient_fuel_ctx,
                        );
                    }
                    if let Some(stmt_idx) = find_stmt(signature, member_name) {
                        let expected_declared = match member_name {
                            "reflexive" => Some((Vec::new(), rel_eq(signature, 1, 0, 0))),
                            "symmetric" => {
                                Some((vec![rel_eq(signature, 2, 0, 1)], rel_eq(signature, 2, 1, 0)))
                            }
                            "transitive" => Some((
                                vec![rel_eq(signature, 3, 0, 1), rel_eq(signature, 3, 1, 2)],
                                rel_eq(signature, 3, 0, 2),
                            )),
                            "proofs_agree" => {
                                let prop = rel_eq(signature, 2, 0, 1);
                                let prop_1 = shift(&mut signature.arena, prop, 0, 1);
                                let prop_2 = shift(&mut signature.arena, prop, 0, 2);
                                let p1 = signature.arena.insert(Term::Variable(1));
                                let p0 = signature.arena.insert(Term::Variable(0));
                                let eq = signature.arena.insert(Term::Id {
                                    ty: prop_2,
                                    left: p1,
                                    right: p0,
                                });
                                let inner = signature.arena.insert(Term::Pi {
                                    domain: prop_1,
                                    codomain: eq,
                                });
                                let is_mere = signature.arena.insert(Term::Pi {
                                    domain: prop,
                                    codomain: inner,
                                });
                                Some((Vec::new(), is_mere))
                            }
                            _ => None,
                        };
                        if let Some(law) = signature
                            .laws
                            .iter_mut()
                            .find(|law| law.statement == stmt_idx)
                        {
                            law.machine_name =
                                format!("{conf_name}::{member_name}").into_boxed_str();
                            if let Some((exp_premises, exp_goal)) = expected_declared {
                                law.declared = Some(DeclaredLaw {
                                    premises: exp_premises,
                                    goal: exp_goal,
                                    refusal: format!(
                                        "the proved equality is not the `{member_name}` law that the quotient `{quotient_name}` needs of `{rel_name}`"
                                    )
                                    .into_boxed_str(),
                                });
                            }
                        }
                    }
                }
            }
        }
    }
    let propositional = find_stmt(signature, "proofs_agree")?;
    let reflexive = find_stmt(signature, "reflexive")?;
    let symmetric = find_stmt(signature, "symmetric")?;
    let transitive = find_stmt(signature, "transitive")?;

    let relation_term = signature.arena.insert(Term::Constant {
        declaration: relation_decl,
        levels: Vec::new(),
    });
    let family = QuotientFamily {
        levels: [Level::Constant(0), Level::Constant(0)],
        carrier: carrier_ty,
        relation: relation_term,
    };
    let quotient_body = family.quotient(&mut signature.arena);
    let quotient_decl = signature.declarations.len() as u32;
    signature.entries.push(SignatureEntry {
        kind: SignatureEntryKind::Quotient {
            declaration: SymbolHandle::from_parts(data_sym_raw, 1),
            carrier: carrier.data,
            relation: relation_decl,
            laws: [propositional, reflexive, symmetric, transitive],
            type_identity: Box::from(quotient_name),
        },
        name: Box::from(quotient_name),
    });
    signature
        .declarations
        .push(Declaration::definition(0, type0, quotient_body));
    Some((quotient_decl, family))
}
pub(super) fn render_expr_text(
    syntax: &syntax_trees::SyntaxTrees,
    expr: ExpressionHandle,
) -> String {
    if !expr.is_valid() {
        return String::new();
    }
    match syntax.expressions.expression(expr) {
        ExpressionNode::Name { members, .. } => syntax
            .expressions
            .identifier_path_members(*members)
            .iter()
            .map(|ident| ident.as_str(syntax))
            .collect::<Vec<_>>()
            .join("::"),
        ExpressionNode::Call(call) => {
            let head = if !call.target.as_str(syntax).is_empty() {
                call.target.as_str(syntax).to_owned()
            } else if call.callee.is_valid() {
                render_expr_text(syntax, call.callee)
            } else {
                String::new()
            };
            let args: Vec<String> = syntax
                .expressions
                .expression_handles(call.arguments)
                .iter()
                .map(|&arg| render_expr_text(syntax, arg))
                .collect();
            format!("{head}({})", args.join(", "))
        }
        ExpressionNode::Member(member_handle) => {
            let member = syntax.expressions.member(*member_handle);
            format!(
                "{}.{}",
                render_expr_text(syntax, member.receiver),
                member.member.as_str(syntax)
            )
        }
        ExpressionNode::Binary(bin) => format!(
            "{} == {}",
            render_expr_text(syntax, bin.left),
            render_expr_text(syntax, bin.right)
        ),
        ExpressionNode::Cast(cast_handle) => {
            render_expr_text(syntax, syntax.expressions.cast(*cast_handle).value)
        }
        _ => String::from("ensures"),
    }
}

pub(super) fn callable_term_type(
    signature: &mut MathematicalSignature,
    carrier_ty: TermHandle,
    arity: usize,
) -> TermHandle {
    let mut ty = carrier_ty;
    for _ in 0..arity {
        ty = signature.arena.insert(Term::Pi {
            domain: carrier_ty,
            codomain: ty,
        });
    }
    ty
}

pub(super) fn expr_mentions_ident(
    syntax: &syntax_trees::SyntaxTrees,
    expr: ExpressionHandle,
    target: &str,
) -> bool {
    if !expr.is_valid() {
        return false;
    }
    match syntax.expressions.expression(expr) {
        ExpressionNode::Name { members, .. } => syntax
            .expressions
            .identifier_path_members(*members)
            .iter()
            .any(|ident| ident.as_str(syntax) == target),
        ExpressionNode::Call(call) => {
            expr_mentions_ident(syntax, call.receiver, target)
                || expr_mentions_ident(syntax, call.callee, target)
                || syntax
                    .expressions
                    .expression_handles(call.arguments)
                    .iter()
                    .any(|&arg| expr_mentions_ident(syntax, arg, target))
        }
        ExpressionNode::Member(member_handle) => expr_mentions_ident(
            syntax,
            syntax.expressions.member(*member_handle).receiver,
            target,
        ),
        ExpressionNode::Binary(bin) => {
            expr_mentions_ident(syntax, bin.left, target)
                || expr_mentions_ident(syntax, bin.right, target)
        }
        ExpressionNode::Unary(unary) => expr_mentions_ident(syntax, unary.operand, target),
        ExpressionNode::Cast(cast_handle) => {
            expr_mentions_ident(syntax, syntax.expressions.cast(*cast_handle).value, target)
        }
        ExpressionNode::StructLiteral(lit_handle) => syntax
            .expressions
            .struct_fields(syntax.expressions.struct_literal(*lit_handle).fields)
            .iter()
            .any(|field| expr_mentions_ident(syntax, field.value, target)),
        _ => false,
    }
}

pub(super) fn append_law(
    context: &SideTableContext<'_>,
    signature: &mut MathematicalSignature,
    machine: &Machine,
    owner: u32,
    id: MachineId,
    symbol: u32,
    fuel_ctx: &mut FuelContext,
) -> Checked<()> {
    if find_existing_law_statement(signature, owner).is_some() {
        return Ok(());
    }
    let syntax = context.syntax;
    let state = entry(syntax, machine).expect("planned single-state law");
    let facts = proof_facts(syntax, machine, state).expect("planned equality clauses");

    let invalid = || {
        refuse(
            id,
            Construct::Machine,
            Unserved::Contract("unsupported recursive data law"),
        )
    };

    let carrier = Inductive::declare(context, symbol, signature).ok_or_else(invalid)?;
    if pointwise::handles(context, &facts) {
        return pointwise::append(context, &carrier, signature, machine, owner, state, &facts)
            .ok_or_else(invalid);
    }
    if let Some((op_sym, respects_sym)) = quotient_lift_call(context, machine)
        && let Some((quotient_symbol, _)) = quotient_recursive_carrier(context, state.return_type)
    {
        ensure_quotient_declaration(context, &carrier, signature, quotient_symbol)
            .ok_or_else(invalid)?;
        let op_machine = context
            .item_for_symbol(op_sym)
            .and_then(|handle| syntax.items.item(handle).as_machine())
            .ok_or_else(invalid)?;
        let op_decl = declare_carrier_function(
            context,
            &carrier,
            signature,
            op_sym,
            op_machine,
            &mut Vec::new(),
        )
        .ok_or_else(invalid)?;
        let respects_machine = context
            .item_for_symbol(respects_sym)
            .and_then(|handle| syntax.items.item(handle).as_machine())
            .ok_or_else(invalid)?;
        if find_existing_law_statement(signature, respects_sym).is_none() {
            append_law(
                context,
                signature,
                respects_machine,
                respects_sym,
                id,
                symbol,
                fuel_ctx,
            )?;
        }
        let respects_stmt =
            find_existing_law_statement(signature, respects_sym).ok_or_else(invalid)?;
        // Build expected congruence statement: requires rel(left, right) + op's requires,
        // ensures rel(op(left), op(right)).
        let (rel_left_op, rel_right_op) = {
            let mut custom = None;
            if let Some(relation) = context.resolved.quotient_relation(quotient_symbol)
                && let Some(math_def) = context.resolved.mathematical_definitions.iter().find_map(
                    |&(symbol, handle)| {
                        (symbol == relation).then(|| syntax.root_mathematical_definition(handle))
                    },
                )
                && let syntax_trees::item::MathematicalDefinitionBody::Definition(body_expr) =
                    math_def.body
                && let Some((body_left, body_right)) =
                    match syntax.expressions.expression(body_expr) {
                        ExpressionNode::Call(inner_call)
                            if crate::side_table_lowering::contracts::is_identity(
                                context, body_expr, inner_call,
                            ) =>
                        {
                            let [left_arg, right_arg] =
                                syntax.expressions.expression_handles(inner_call.arguments)
                            else {
                                return Err(invalid());
                            };
                            Some((*left_arg, *right_arg))
                        }
                        ExpressionNode::Binary(comp) if comp.operator == BinaryOperator::Equal => {
                            Some((comp.left, comp.right))
                        }
                        _ => None,
                    }
            {
                let param_handles = syntax.items.mathematical_parameters(math_def.parameters);
                if param_handles.len() == 2 {
                    let p0 = syntax
                        .items
                        .mathematical_parameter(param_handles[0])
                        .name
                        .as_str(syntax)
                        .to_owned();
                    let p1 = syntax
                        .items
                        .mathematical_parameter(param_handles[1])
                        .name
                        .as_str(syntax)
                        .to_owned();
                    let rel_bindings = vec![
                        (p0.clone(), Value::Term(Operand::Formal(0))),
                        (p1.clone(), Value::Term(Operand::Formal(1))),
                    ];
                    let mut reader = Reader {
                        context,
                        carrier: &carrier,
                        signature,
                        binders: vec![p0.as_str(), p1.as_str()],
                        applications: Vec::new(),
                        declared_functions: Vec::new(),
                        inline_reduce: true,
                    };
                    if let (Some(Value::Term(left_op)), Some(Value::Term(right_op))) = (
                        reader.proof_value(body_left, &rel_bindings, 0),
                        reader.proof_value(body_right, &rel_bindings, 0),
                    ) {
                        drop(reader);
                        custom = Some((left_op, right_op));
                    }
                }
            }
            custom.unwrap_or((Operand::Formal(0), Operand::Formal(1)))
        };
        fn subst_op_operands(operand: &Operand, first: &Operand, second: &Operand) -> Operand {
            match operand {
                Operand::Formal(0) => first.clone(),
                Operand::Formal(1) => second.clone(),
                Operand::Formal(other) => Operand::Formal(*other),
                Operand::CaseField(field_index) => Operand::CaseField(*field_index),
                Operand::Constructor(case, args) => Operand::Constructor(
                    *case,
                    args.iter()
                        .map(|argument| subst_op_operands(argument, first, second))
                        .collect(),
                ),
                Operand::Apply(decl, args) => Operand::Apply(
                    *decl,
                    args.iter()
                        .map(|argument| subst_op_operands(argument, first, second))
                        .collect(),
                ),
                Operand::ApplyVar(slot, args) => Operand::ApplyVar(
                    *slot,
                    args.iter()
                        .map(|argument| subst_op_operands(argument, first, second))
                        .collect(),
                ),
                Operand::Record(decl, fields) => Operand::Record(
                    *decl,
                    fields
                        .iter()
                        .map(|argument| subst_op_operands(argument, first, second))
                        .collect(),
                ),
                Operand::Field(recv, field_index, count) => Operand::Field(
                    std::sync::Arc::new(subst_op_operands(recv, first, second)),
                    *field_index,
                    *count,
                ),
            }
        }
        let left_var = Operand::Formal(0);
        let right_var = Operand::Formal(1);
        let op_left = Operand::Apply(op_decl, vec![left_var.clone()]);
        let op_right = Operand::Apply(op_decl, vec![right_var.clone()]);
        let mut expected_premises = vec![carrier.equation(
            signature,
            &(
                subst_op_operands(&rel_left_op, &left_var, &right_var),
                subst_op_operands(&rel_right_op, &left_var, &right_var),
            ),
            2,
        )];
        if let Some(op_state) = entry(syntax, op_machine)
            && let Some(op_facts) = proof_facts(syntax, op_machine, op_state)
        {
            let op_params = syntax.items.state_parameters(op_state.parameters);
            if let [op_param_h] = op_params {
                let op_param_name = syntax
                    .items
                    .state_parameter(*op_param_h)
                    .name
                    .as_str(syntax)
                    .to_owned();
                for target_slot in [0usize, 1usize] {
                    let bnd = vec![(
                        op_param_name.clone(),
                        Value::Term(Operand::Formal(target_slot)),
                    )];
                    for &(ref kind, expr) in &op_facts {
                        if *kind != CapabilityContractKind::Requires {
                            continue;
                        }
                        if let ExpressionNode::Call(call) = syntax.expressions.expression(expr)
                            && crate::side_table_lowering::contracts::is_identity(
                                context, expr, call,
                            )
                            && let [left_arg, right_arg] =
                                syntax.expressions.expression_handles(call.arguments)
                        {
                            let mut reader = Reader {
                                context,
                                carrier: &carrier,
                                signature,
                                binders: vec!["left", "right"],
                                applications: Vec::new(),
                                declared_functions: Vec::new(),
                                inline_reduce: true,
                            };
                            if let (Some(Value::Term(left_term)), Some(Value::Term(ro))) = (
                                reader.proof_value(*left_arg, &bnd, 0),
                                reader.proof_value(*right_arg, &bnd, 0),
                            ) {
                                drop(reader);
                                expected_premises.push(carrier.equation(
                                    signature,
                                    &(left_term, ro),
                                    2,
                                ));
                            }
                        }
                    }
                }
            }
        }
        let expected_goal = carrier.equation(
            signature,
            &(
                subst_op_operands(&rel_left_op, &op_left, &op_right),
                subst_op_operands(&rel_right_op, &op_left, &op_right),
            ),
            2,
        );
        if let Some(law) = signature
            .laws
            .iter_mut()
            .find(|law| law.statement == respects_stmt)
        {
            law.declared = Some(DeclaredLaw {
                premises: expected_premises,
                goal: expected_goal,
                refusal: format!(
                    "the proved equality is not the congruence `{}` needs",
                    machine.name.as_str(syntax)
                )
                .into_boxed_str(),
            });
        }
        return Ok(());
    }
    let inherited_law = if !facts
        .iter()
        .any(|(kind, _)| *kind == CapabilityContractKind::Ensures)
    {
        trait_laws::inherited_trait_law(context, machine)
    } else {
        None
    };
    if inherited_law.is_none()
        && !facts
            .iter()
            .any(|(kind, _)| *kind == CapabilityContractKind::Ensures)
        && !machine.boundary
    {
        let decl = declare_carrier_function_fueled(
            context,
            &carrier,
            signature,
            FuelOwner {
                symbol: owner,
                id,
                machine,
            },
            &mut Vec::new(),
            fuel_ctx,
        );
        if let Some(refusal) = fuel_ctx.refusal.take() {
            return Err(refusal);
        }
        decl.ok_or_else(invalid)?;
        emit_call_premise_laws(context, &carrier, signature, owner, machine, state, &facts)?;
        return Ok(());
    }
    let mut reader = Reader {
        context,
        carrier: &carrier,
        signature,
        binders: Vec::new(),
        applications: Vec::new(),
        declared_functions: Vec::new(),
        inline_reduce: true,
    };
    let mut bindings = Vec::new();
    let mut formal_types: Vec<(u32, usize)> = Vec::new(); // (type_decl, callable_arity)
    for type_param in syntax.items.type_parameters(machine.type_parameters) {
        let Some(arity) = callable_const_param_arity(context, type_param, symbol) else {
            return Err(invalid());
        };
        let name = type_param.name.as_str(syntax);
        let slot = reader.binders.len();
        reader.binders.push(name);
        formal_types.push((carrier.data, arity));
        bindings.push((name.to_owned(), Value::Term(Operand::Formal(slot))));
    }
    for &handle in syntax.items.state_parameters(state.parameters) {
        let parameter = syntax.items.state_parameter(handle);
        if parameter.is_mutable {
            return Err(invalid());
        }
        let name = parameter.name.as_str(syntax);
        let value = if let Some(ty_decl) = type_decl_for_ref(
            context,
            &carrier,
            reader.signature,
            parameter.type_reference,
        ) {
            let slot = reader.binders.len();
            reader.binders.push(name);
            formal_types.push((ty_decl, 0));
            Value::Term(Operand::Formal(slot))
        } else {
            Value::Input(bindings.len())
        };
        bindings.push((name.to_owned(), value));
    }
    let mentions_result = facts.iter().any(|(kind, expr)| {
        *kind == CapabilityContractKind::Ensures && expr_mentions_ident(syntax, *expr, "result")
    });
    let is_inductive_dispatch = !machine.boundary
        && syntax
            .items
            .statements(state.statements)
            .last()
            .is_some_and(|&stmt_h| {
                if let StatementNode::Dispatch(dispatch_h) = syntax.statements.statement(stmt_h) {
                    let dispatch = syntax.statements.dispatch(*dispatch_h);
                    !dispatch.subjects.is_empty() && dispatch.arms.len() > 1
                } else {
                    false
                }
            });
    // Direct carrier returns can cite a boundary even when the goal names only
    // inputs. Read their actual transfers before constructing the citation list.
    let direct_return = !is_inductive_dispatch
        && recursive_result(context, machine) == Some(symbol)
        && !body_calls_machine(context, machine, owner);
    let use_law_proof = !machine.boundary
        && !direct_return
        && machine.type_parameters.is_empty()
        && bindings.len() == reader.binders.len()
        && !state.statements.is_empty()
        && (!mentions_result || is_inductive_dispatch);
    let mut cited = Vec::new();
    let result = if machine.boundary {
        // Admission applies only to the exact, bodyless boundary contract.
        // An opaque application would add a universally quantified variable
        // and thereby strengthen the assumption.
        if !machine.bodyless
            || !has_proof_signature(machine)
            || !machine.nested_machines.is_empty()
            || !state.statements.is_empty()
            || recursive_result(context, machine) != Some(symbol)
            || bindings.len() != reader.binders.len()
            || facts.is_empty()
            || facts
                .iter()
                .any(|(kind, _)| *kind != CapabilityContractKind::Ensures)
        {
            return Err(invalid());
        }
        None
    } else if use_law_proof {
        if mentions_result {
            let fn_decl = declare_carrier_function_fueled(
                context,
                &carrier,
                reader.signature,
                FuelOwner {
                    symbol: owner,
                    id,
                    machine,
                },
                &mut Vec::new(),
                fuel_ctx,
            );
            if let Some(refusal) = fuel_ctx.refusal.take() {
                return Err(refusal);
            }
            let fn_decl = fn_decl.ok_or_else(invalid)?;
            let formals: Vec<Operand> = (0..reader.binders.len()).map(Operand::Formal).collect();
            Some(Value::Term(Operand::Apply(fn_decl, formals)))
        } else {
            None
        }
    } else {
        let expects_carrier_result = data_symbol(context, state.return_type) == Some(symbol);
        let value =
            match reader.direct_body(machine, state, &bindings, id, &mut cited) {
                Some(value) => value,
                None if !expects_carrier_result
                    && syntax.items.statements(state.statements).iter().all(
                        |&stmt_h| match syntax.statements.statement(stmt_h) {
                            StatementNode::Call(_) => true,
                            StatementNode::Transition(transfer_handle)
                                if {
                                    let transfer = syntax.statements.transition(*transfer_handle);
                                    matches!(transfer.guard, TransitionGuardNode::Always)
                                        && transfer.patterns.is_empty()
                                } =>
                            {
                                let transfer = syntax.statements.transition(*transfer_handle);
                                syntax
                                    .statements
                                    .transition_target(transfer.target)
                                    .expression()
                                    .is_some_and(|expr_h| {
                                        matches!(
                                            syntax.expressions.expression(expr_h),
                                            ExpressionNode::Call(_)
                                        )
                                    })
                            }
                            _ => false,
                        },
                    ) =>
                {
                    None
                }
                None => return Err(invalid()),
            };
        if value.is_some() != expects_carrier_result {
            return Err(invalid());
        }
        value
    };
    let is_inherited_law = inherited_law.is_some();
    let facts = if let Some((_, req_sig, sibling_ops)) = inherited_law {
        let req_params = syntax.items.state_parameters(req_sig.parameters);
        let machine_params = syntax.items.state_parameters(state.parameters);
        if req_params.len() != machine_params.len() {
            return Err(invalid());
        }
        for (param_index, &req_param_h) in req_params.iter().enumerate() {
            let req_param_name = syntax
                .items
                .state_parameter(req_param_h)
                .name
                .as_str(syntax)
                .to_owned();
            if let Some((_, existing_value)) = bindings.get(param_index).cloned() {
                bindings.push((req_param_name, existing_value));
            }
        }
        for (op_name, op_sym) in sibling_ops {
            bindings.push((op_name, Value::CarrierFunction(op_sym)));
        }
        let mut inherited_facts = facts;
        for contract in syntax.items.capability_contracts(req_sig.contracts) {
            if !matches!(
                contract.kind,
                CapabilityContractKind::Requires | CapabilityContractKind::Ensures
            ) {
                return Err(invalid());
            }
            for fact in syntax.items.proof_facts(contract.facts) {
                let ProofFact::Expression(expression) = fact else {
                    return Err(invalid());
                };
                inherited_facts.push((contract.kind.clone(), *expression));
            }
        }
        inherited_facts
    } else {
        facts
    };
    let mut premises: Vec<LawClause> = Vec::new();
    let mut conclusions: Vec<(LawClause, ExpressionHandle)> = Vec::new();
    for (kind, expression) in facts {
        if kind == CapabilityContractKind::Ensures
            && let Some(value) = &result
        {
            bindings.push(("result".to_owned(), value.clone()))
        }
        let clause = match syntax.expressions.expression(expression) {
            ExpressionNode::Call(call)
                if crate::side_table_lowering::contracts::is_identity(
                    context, expression, call,
                ) =>
            {
                let [left_h, right_h] = syntax.expressions.expression_handles(call.arguments)
                else {
                    return Err(invalid());
                };
                if let (Some((left_q, left_inner)), Some((right_q, right_inner))) = (
                    strip_quotient_cast(context, *left_h),
                    strip_quotient_cast(context, *right_h),
                ) && left_q == right_q
                {
                    let Some(Value::Term(left)) = reader.proof_value(left_inner, &bindings, 0)
                    else {
                        return Err(invalid());
                    };
                    let Some(Value::Term(right)) = reader.proof_value(right_inner, &bindings, 0)
                    else {
                        return Err(invalid());
                    };
                    LawClause::QuotientEquality {
                        quotient_symbol: left_q,
                        left,
                        right,
                    }
                } else {
                    let eq_decl = carrier_for(context, expression)
                        .and_then(|sym| {
                            if sym == carrier.symbol {
                                Some(carrier.data)
                            } else {
                                declare_record(context, &carrier, reader.signature, sym)
                            }
                        })
                        .unwrap_or(carrier.data);
                    let Some(Value::Term(left)) = reader.proof_value(*left_h, &bindings, 0) else {
                        return Err(invalid());
                    };
                    let Some(Value::Term(right)) = reader.proof_value(*right_h, &bindings, 0)
                    else {
                        return Err(invalid());
                    };
                    LawClause::Equality(eq_decl, left, right)
                }
            }
            ExpressionNode::Call(call)
                if crate::side_table_lowering::contracts::is_mere_call(
                    context, expression, call,
                ) =>
            {
                let [inner_h] = syntax.expressions.expression_handles(call.arguments) else {
                    return Err(invalid());
                };
                let (left, right) = if let Some(pair) =
                    expand_math_relation_call_operands(&mut reader, *inner_h, &bindings, 0)
                {
                    pair
                } else if let ExpressionNode::Call(inner_call) =
                    syntax.expressions.expression(*inner_h)
                    && crate::side_table_lowering::contracts::is_identity(
                        context, *inner_h, inner_call,
                    )
                    && let [left_arg, right_arg] =
                        syntax.expressions.expression_handles(inner_call.arguments)
                {
                    let Some(Value::Term(left)) = reader.proof_value(*left_arg, &bindings, 0)
                    else {
                        return Err(invalid());
                    };
                    let Some(Value::Term(right)) = reader.proof_value(*right_arg, &bindings, 0)
                    else {
                        return Err(invalid());
                    };
                    (left, right)
                } else {
                    return Err(invalid());
                };
                LawClause::IsMereEquality(left, right)
            }
            ExpressionNode::Call(_) => {
                let (left, right) =
                    expand_math_relation_call_operands(&mut reader, expression, &bindings, 0)
                        .ok_or_else(invalid)?;
                LawClause::Equality(carrier.data, left, right)
            }
            ExpressionNode::Binary(comparison) if comparison.operator == BinaryOperator::Equal => {
                let Some(Value::Term(left)) = reader.proof_value(comparison.left, &bindings, 0)
                else {
                    return Err(invalid());
                };
                let Some(Value::Term(right)) = reader.proof_value(comparison.right, &bindings, 0)
                else {
                    return Err(invalid());
                };
                LawClause::Equality(carrier.data, left, right)
            }
            ExpressionNode::Binary(comparison) => {
                let (left, right) = expand_binary_relation_operands(
                    &mut reader,
                    expression,
                    comparison,
                    &bindings,
                    0,
                )
                .ok_or_else(invalid)?;
                LawClause::Equality(carrier.data, left, right)
            }
            _ => return Err(invalid()),
        };
        if kind == CapabilityContractKind::Ensures {
            if result.is_some() {
                bindings.pop();
            }
            conclusions.push((clause, expression));
        } else {
            premises.push(clause);
        }
    }
    if machine.boundary && !reader.applications.is_empty() {
        return Err(invalid());
    }
    let count = reader.binders.len();
    let formal_names = reader.binders;
    let declared_functions = reader.declared_functions;
    for (_, _, slot, result_type) in reader.applications {
        if slot != Some(formal_types.len()) {
            return Err(invalid());
        }
        formal_types.push((result_type, 0));
    }
    let mut license_in_progress = vec![owner];
    let function_conformance_keys = if !machine.boundary && !declared_functions.is_empty() {
        ensure_conformance_licenses(
            context,
            &carrier,
            signature,
            &declared_functions,
            &mut license_in_progress,
        )
    } else {
        Vec::new()
    };
    let fueled_self = fuel_ctx
        .fueled
        .iter()
        .copied()
        .find(|entry| entry.machine_symbol == owner);
    let mut within_law_data: Option<WithinInfo> = None;
    let proof = if machine.boundary {
        LawProof::Assumed
    } else if let Some(fueled) = fueled_self
        && use_law_proof
    {
        let parameters: Vec<_> = syntax
            .items
            .state_parameters(state.parameters)
            .iter()
            .map(|&handle| syntax.items.state_parameter(handle))
            .collect();
        let saved_unfolding = fuel_ctx.unfolding.replace(UnfoldingMode::FuelLaw {
            machine_symbol: owner,
        });
        let script = collect_body_script(
            FuelLoweringEnv {
                context,
                carrier: &carrier,
            },
            signature,
            FuelMachineTarget {
                symbol: owner,
                machine,
                state,
                parameters: &parameters,
                formals_count: count,
            },
            0,
            &function_conformance_keys,
            &mut license_in_progress,
            fuel_ctx,
        );
        fuel_ctx.unfolding = saved_unfolding;
        let script = script.ok_or_else(invalid)?;
        LawProof::Fuel {
            data: carrier.data,
            formal: fueled.measure as u32,
            order: fueled.order,
            goal: signature.arena.insert(Term::Dummy),
            script,
        }
    } else if use_law_proof {
        let parameters: Vec<_> = syntax
            .items
            .state_parameters(state.parameters)
            .iter()
            .map(|&handle| syntax.items.state_parameter(handle))
            .collect();
        let computed_self_law = !mentions_result
            && !is_dispatch_on_formal(syntax, state, &parameters)
            && body_calls_machine(context, machine, owner);
        let env = FuelLoweringEnv {
            context,
            carrier: &carrier,
        };
        let target = FuelMachineTarget {
            symbol: owner,
            machine,
            state,
            parameters: &parameters,
            formals_count: count,
        };
        if computed_self_law {
            let within_info = build_within_info(
                env,
                signature,
                id,
                target,
                &function_conformance_keys,
                &mut license_in_progress,
                fuel_ctx,
            )?;
            within_law_data = Some(within_info);
            LawProof::Direct(LawCase::default())
        } else {
            let proof_result = lower_law_proof(
                env,
                signature,
                target,
                &function_conformance_keys,
                &mut license_in_progress,
                fuel_ctx,
            );
            if let Some(refusal) = fuel_ctx.refusal.take() {
                return Err(refusal);
            }
            proof_result.ok_or_else(invalid)?
        }
    } else {
        let citations = cited
            .into_iter()
            .map(|(statement, operands)| Citation {
                evidence: Evidence::Statement(statement),
                arguments: operands
                    .iter()
                    .map(|operand| carrier.term(signature, operand, count))
                    .collect(),
                descent: None,
            })
            .collect();
        LawProof::Direct(LawCase {
            citations,
            ..LawCase::default()
        })
    };
    let formals: Vec<TermHandle> = formal_types
        .iter()
        .map(|&(ty_decl, arity)| {
            let base = signature.arena.insert(Term::Constant {
                declaration: ty_decl,
                levels: Vec::new(),
            });
            if arity == 0 {
                base
            } else {
                callable_term_type(signature, base, arity)
            }
        })
        .collect();
    let lower_clause =
        |signature: &mut MathematicalSignature, clause: &LawClause| -> Checked<TermHandle> {
            match clause {
                LawClause::Equality(eq_decl, left, right) => Ok(carrier.equation_typed(
                    signature,
                    *eq_decl,
                    &(left.clone(), right.clone()),
                    count,
                )),
                LawClause::IsMereEquality(left, right) => {
                    let prop = carrier.equation(signature, &(left.clone(), right.clone()), count);
                    let prop_1 = shift(&mut signature.arena, prop, 0, 1);
                    let prop_2 = shift(&mut signature.arena, prop, 0, 2);
                    let var_1 = signature.arena.insert(Term::Variable(1));
                    let var_0 = signature.arena.insert(Term::Variable(0));
                    let eq = signature.arena.insert(Term::Id {
                        ty: prop_2,
                        left: var_1,
                        right: var_0,
                    });
                    let inner = signature.arena.insert(Term::Pi {
                        domain: prop_1,
                        codomain: eq,
                    });
                    Ok(signature.arena.insert(Term::Pi {
                        domain: prop,
                        codomain: inner,
                    }))
                }
                LawClause::QuotientEquality {
                    quotient_symbol,
                    left,
                    right,
                } => {
                    let (quotient_decl, family) =
                        ensure_quotient_declaration(context, &carrier, signature, *quotient_symbol)
                            .ok_or_else(invalid)?;
                    let left_term = carrier.term(signature, left, count);
                    let right_term = carrier.term(signature, right, count);
                    let projected_left = family.project(&mut signature.arena, left_term);
                    let projected_right = family.project(&mut signature.arena, right_term);
                    let quotient_ty = signature.arena.insert(Term::Constant {
                        declaration: quotient_decl,
                        levels: Vec::new(),
                    });
                    Ok(signature.arena.insert(Term::Id {
                        ty: quotient_ty,
                        left: projected_left,
                        right: projected_right,
                    }))
                }
            }
        };
    let mut lowered_premises = Vec::with_capacity(premises.len());
    for fact in &premises {
        lowered_premises.push(lower_clause(signature, fact)?);
    }
    let premises = lowered_premises;
    let law_keys = machine_conformance_keys(context, machine, carrier.symbol);
    for (clause, (equation, expr_handle)) in conclusions.iter().enumerate() {
        let goal = lower_clause(signature, equation)?;
        let name = machine.name.as_str(syntax).to_owned();
        let clause_proof = if let (
            Some(fueled),
            LawProof::Fuel {
                data,
                formal,
                order,
                script,
                ..
            },
        ) = (fueled_self, &proof)
        {
            let fuel_goal = lower_fuel_law_goal(
                context,
                &carrier,
                signature,
                state,
                *expr_handle,
                fueled.over_fuel,
                count,
            )
            .ok_or_else(invalid)?;
            LawProof::Fuel {
                data: *data,
                formal: *formal,
                order: *order,
                goal: fuel_goal,
                script: script.clone(),
            }
        } else if let Some(ref within) = within_law_data {
            let within_stmt = emit_within_law(
                &carrier,
                signature,
                within,
                WithinLawSpec {
                    owner,
                    types: &formals,
                    own_premises: &premises,
                    goal,
                    formal_names: &formal_names,
                    machine_name: &name,
                    source: Some(machine.name.source_span()),
                },
                render_expr_text(syntax, *expr_handle),
            )
            .ok_or_else(invalid)?;
            let ranked = signature
                .arena
                .insert(Term::Variable((count - 1 - within.measure) as u32));
            let mut within_args = vec![ranked];
            for slot in 0..count {
                within_args.push(
                    signature
                        .arena
                        .insert(Term::Variable((count - 1 - slot) as u32)),
                );
            }
            LawProof::Direct(LawCase {
                citations: vec![
                    Citation {
                        evidence: Evidence::Statement(within.sub_self),
                        arguments: vec![ranked],
                        descent: None,
                    },
                    Citation {
                        evidence: Evidence::Statement(within_stmt),
                        arguments: within_args,
                        descent: None,
                    },
                ],
                field_names: Vec::new(),
                source: Some(machine.name.source_span()),
                split: None,
            })
        } else {
            proof.clone()
        };
        let proposition = statement(signature, &formals, &premises, goal);
        let position = signature.declarations.len() as u32;
        let law = signature.laws.len() as u32;
        let name: Box<str> = name.into_boxed_str();
        signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Statement { law },
            name: name.clone(),
        });
        signature
            .declarations
            .push(Declaration::assumption(0, proposition));
        signature.laws.push(Law {
            machine: SymbolHandle::from_parts(owner, 1),
            clause: clause as u32,
            statement: position,
            formals: formals.clone(),
            premises: premises.clone(),
            goal,
            declared: None,
            proof: clause_proof,
            formal_names: formal_names.iter().map(|name| Box::from(*name)).collect(),
            machine_name: name,
            text: if is_inherited_law {
                Box::from("")
            } else {
                render_expr_text(syntax, *expr_handle).into_boxed_str()
            },
            source: Some(machine.name.source_span()),
        });
        if !law_keys.is_empty()
            && let Some((operation, op_law)) = operand_law(&signature.arena, proposition)
        {
            let over = match op_law {
                OperandLaw::Distributes { over, .. } => Some(over),
                OperandLaw::Commutes | OperandLaw::Associates { .. } => None,
            };
            let licensed = law_keys.iter().any(|law_key| {
                let op_ok = function_conformance_keys
                    .iter()
                    .any(|(decl, key)| *decl == operation && key == law_key);
                let over_ok = over.is_none_or(|inner| {
                    function_conformance_keys
                        .iter()
                        .any(|(decl, key)| *decl == inner && key == law_key)
                });
                op_ok && over_ok
            });
            if licensed
                && !signature
                    .licenses
                    .iter()
                    .any(|existing| existing.statement == position)
            {
                signature.licenses.push(OperandLicense {
                    operation,
                    statement: position,
                    law: op_law,
                });
                signature.licenses.sort_by_key(|license| license.statement);
            }
        }
    }
    Ok(())
}

impl<'syntax> Reader<'_, '_, 'syntax> {
    fn direct_call(
        &mut self,
        expression: ExpressionHandle,
        discards_result: bool,
        bindings: &[(String, Value)],
        id: MachineId,
        cited: &mut Vec<(u32, Vec<Operand>)>,
    ) -> Option<()> {
        let context = self.context;
        let syntax = context.syntax;
        let ExpressionNode::Call(call) = syntax.expressions.expression(expression) else {
            return None;
        };
        let owner = call_target_machine_symbol(context, expression, call)?;
        let Item::Machine(target) = syntax.items.item(context.item_for_symbol(owner)?) else {
            return None;
        };
        let target_state = entry(syntax, target)?;
        let facts = proof_facts(syntax, target, target_state)?;
        // Public functions are not internal law declarations. A discarded
        // pure result can be checked as a value without importing any of its
        // postconditions. Calls with premises still need citation evidence.
        let public_value = target.is_public
            && !target.boundary
            && has_proof_signature(target)
            && facts
                .iter()
                .all(|(kind, _)| *kind == CapabilityContractKind::Ensures);
        if facts.is_empty() || public_value {
            if !discards_result {
                return None;
            }
            self.proof_value(expression, bindings, 0)?;
            return Some(());
        }
        // Internal citations must refer to an already lowered law; a public
        // law machine on the same carrier may be lowered on demand here. The
        // kernel checks its instantiated premises at the citation site.
        let void_or_discarded = discards_result || !target_state.return_type.is_valid();
        if !target.boundary
            && (!void_or_discarded
                || law_carrier(context, target) != Some(self.carrier.symbol)
                || (!target.is_public
                    && find_existing_law_statement(self.signature, owner).is_none()))
        {
            return None;
        }
        // Only a resolved call can introduce a boundary statement. Retain the
        // operands until all formal slots (including opaque terms) are known.
        let operands = syntax
            .expressions
            .expression_handles(call.arguments)
            .iter()
            .map(|&argument| match self.proof_value(argument, bindings, 0)? {
                Value::Term(term) => Some(term),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        if operands.len() != target_state.parameters.len() {
            return None;
        }
        if find_existing_law_statement(self.signature, owner).is_none() {
            append_law(
                context,
                self.signature,
                target,
                owner,
                id,
                self.carrier.symbol,
                &mut FuelContext::default(),
            )
            .ok()?;
        }
        for law in &self.signature.laws {
            if law.machine == SymbolHandle::from_parts(owner, 1)
                && law.formals.len() == operands.len()
                && !is_internal_helper_law(self.signature, law)
            {
                cited.push((law.statement, operands.clone()));
            }
        }
        Some(())
    }

    // Read the actual tail transfer before binding a nested step. Never infer
    // a citation from a helper name or from an unexecuted declaration.
    fn direct_body(
        &mut self,
        machine: &Machine,
        state: &State,
        bindings: &[(String, Value)],
        id: MachineId,
        cited: &mut Vec<(u32, Vec<Operand>)>,
    ) -> Option<Option<Value>> {
        let context = self.context;
        let syntax = context.syntax;
        let mut local_bindings = bindings.to_vec();
        let statements = syntax.items.statements(state.statements);
        for (position, &handle) in statements.iter().enumerate() {
            let expression = match syntax.statements.statement(handle) {
                StatementNode::LocalData(local_handle) => {
                    let local = syntax.statements.local_data(*local_handle);
                    if !local.initial_value.is_valid() {
                        return None;
                    }
                    let initial_value =
                        self.proof_value(local.initial_value, &local_bindings, 0)?;
                    local_bindings.push((local.name.as_str(syntax).to_owned(), initial_value));
                    continue;
                }
                StatementNode::Call(statement) => {
                    self.direct_call(
                        statement.expression,
                        statement.discards_result,
                        &local_bindings,
                        id,
                        cited,
                    )?;
                    continue;
                }
                StatementNode::Transition(transfer_handle)
                    if {
                        let transfer = syntax.statements.transition(*transfer_handle);
                        matches!(transfer.guard, TransitionGuardNode::Always)
                            && transfer.patterns.is_empty()
                    } =>
                {
                    let transfer = syntax.statements.transition(*transfer_handle);
                    syntax
                        .statements
                        .transition_target(transfer.target)
                        .expression()
                }
                StatementNode::Dispatch(handle) => {
                    let dispatch = syntax.statements.dispatch(*handle);
                    let [arm] = dispatch.arms.as_ref() else {
                        return None;
                    };
                    if !dispatch.subjects.is_empty()
                        || !matches!(arm.guard, TransitionGuardNode::Always)
                    {
                        return None;
                    }
                    syntax.statements.transition_target(arm.target).expression()
                }
                _ => return None,
            }?;

            if position + 1 != statements.len() {
                return None;
            }
            if machine.nested_machines.is_empty() {
                return self.proof_value(expression, &local_bindings, 0).map(Some);
            }
            let ExpressionNode::Call(call) = syntax.expressions.expression(expression) else {
                return None;
            };
            let target =
                context.item_for_symbol(call_target_machine_symbol(context, expression, call)?)?;
            let Item::Machine(step) = syntax.items.item(target) else {
                return None;
            };
            let step_state = entry(syntax, step)?;
            let parameters = syntax.items.state_parameters(step_state.parameters);
            let arguments = syntax.expressions.expression_handles(call.arguments);
            if !machine.nested_machines.handles().eq([target])
                || !has_proof_signature(step)
                || step.boundary
                || step.bodyless
                || step.is_public
                || !step.nested_machines.is_empty()
                || !proof_facts(syntax, step, step_state)?.is_empty()
                || recursive_result(context, step) != Some(self.carrier.symbol)
                || parameters.len() != arguments.len()
            {
                return None;
            }
            let mut locals = Vec::with_capacity(parameters.len());
            for (&parameter, &argument) in parameters.iter().zip(arguments) {
                let parameter = syntax.items.state_parameter(parameter);
                if parameter.is_mutable
                    || data_symbol(context, parameter.type_reference) != Some(self.carrier.symbol)
                {
                    return None;
                }
                let value = self.proof_value(argument, bindings, 0)?;
                locals.push((parameter.name.as_str(syntax).to_owned(), value));
            }
            return self.direct_body(step, step_state, &locals, id, cited);
        }
        machine.nested_machines.is_empty().then_some(None)
    }
}
