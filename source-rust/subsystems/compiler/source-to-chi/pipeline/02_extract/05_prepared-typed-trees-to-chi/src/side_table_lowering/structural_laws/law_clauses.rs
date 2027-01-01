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
    let value_type = context.effective_expression_type(None, expression)?;
    let row = context.typed.type_pool.row(value_type)?;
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
    let parameters = syntax.items.state_parameters(op_state.parameters);
    if parameters.len() != 2 {
        return None;
    }
    let left_val = reader.proof_value(binary.left, bindings, depth + 1)?;
    let right_val = reader.proof_value(binary.right, bindings, depth + 1)?;
    let op_bindings = vec![
        (
            syntax
                .items
                .state_parameter(parameters[0])
                .name
                .as_str(syntax)
                .to_owned(),
            left_val,
        ),
        (
            syntax
                .items
                .state_parameter(parameters[1])
                .name
                .as_str(syntax)
                .to_owned(),
            right_val,
        ),
    ];
    let selection =
        terminal_dispatch_selection(syntax, syntax.items.statements(op_state.statements))?;
    if selection.leading_count != 0 {
        return None;
    }
    let subject_h = selection.subject?;
    let mut true_case = None;
    for arm in selection.arms.iter() {
        let target = arm.value?;
        let ExpressionNode::Boolean(value) = syntax.expressions.expression(target) else {
            return None;
        };
        if *value {
            if true_case.is_some() {
                return None;
            }
            let MatchPattern::Value(head) = &arm.pattern else {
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
    let Value::Term(subject_op) = reader.proof_value(subject_h, &op_bindings, depth + 1)? else {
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
    let call = syntax.expressions.call_if_present(expression)?;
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
    let parameter_handles = syntax.items.mathematical_parameters(math_def.parameters);
    let call_arguments = syntax.expressions.expression_handles(call.arguments);
    if parameter_handles.len() != call_arguments.len() {
        return None;
    }
    let mut rel_bindings = Vec::with_capacity(parameter_handles.len());
    for (&param_h, &arg_h) in parameter_handles.iter().zip(call_arguments.iter()) {
        let parameter = syntax.items.mathematical_parameter(param_h);
        let value = reader.proof_value(arg_h, bindings, depth + 1)?;
        rel_bindings.push((parameter.name.as_str(syntax).to_owned(), value));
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
    let call = syntax.expressions.call_if_present(expression)?;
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
    let parameter_handles = syntax.items.mathematical_parameters(math_def.parameters);
    let call_arguments = syntax.expressions.expression_handles(call.arguments);
    if parameter_handles.len() != call_arguments.len() {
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
        for (param_index, &param_h) in parameter_handles.iter().enumerate() {
            let parameter = syntax.items.mathematical_parameter(param_h);
            if parameter.name.as_str(syntax) == target {
                return call_arguments.get(param_index).copied();
            }
        }
        None
    };
    Some((resolve_param(body_left)?, resolve_param(body_right)?))
}

pub(super) enum RelationArgRef<'a> {
    TypeRef(TypeReferenceHandle),
    Static(&'a syntax_trees::expression::StaticMachineArgument),
}

fn is_level_type_parameter(
    context: &SideTableContext<'_>,
    parameter: &syntax_trees::item::TypeParameter,
) -> bool {
    match parameter.kind {
        syntax_trees::item::TypeParameterKind::Const { type_reference }
        | syntax_trees::item::TypeParameterKind::Value { type_reference }
            if type_reference.is_valid() =>
        {
            context
                .resolved
                .type_symbol(context.dense_index, type_reference)
                .and_then(|sym| context.resolved.intrinsic(sym.raw()))
                == Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::UniverseLevel)
        }
        _ => false,
    }
}

pub(super) fn parse_expression_level(
    context: &SideTableContext<'_>,
    expression: ExpressionHandle,
    level_env: &[(symbol_resolved_trees::side_table::SymbolId, Level)],
) -> Option<Level> {
    let syntax = context.syntax;
    match syntax.expressions.expression(expression) {
        ExpressionNode::Integer(literal) => {
            Some(Level::Constant(u32::try_from(literal.value_u64()?).ok()?))
        }
        ExpressionNode::Name {
            application: None, ..
        } => {
            let sym = context
                .resolved
                .expression_symbol(context.dense_index, expression)?;
            level_env
                .iter()
                .find(|&&(param_sym, _)| param_sym == sym)
                .map(|(_, level)| level.clone())
        }
        ExpressionNode::Binary(binary) => {
            if binary.operator != BinaryOperator::Add {
                return None;
            }
            let base = parse_expression_level(context, binary.left, level_env)?;
            let ExpressionNode::Integer(offset) = syntax.expressions.expression(binary.right)
            else {
                return None;
            };
            let steps = u32::try_from(offset.value_u64()?).ok()?;
            let mut level = base;
            for _ in 0..steps {
                level = Level::Successor(Box::new(level));
            }
            Some(level)
        }
        ExpressionNode::Call(call) => {
            if !call.callee.is_valid()
                || call.receiver.is_valid()
                || call.is_runtime_invoke
                || !call.machine_arguments.is_empty()
                || !call.lifetime_arguments.is_empty()
                || !call.evidence_arguments.is_empty()
                || call
                    .operational_acknowledgement
                    .has_waiting_acknowledgement()
            {
                return None;
            }
            let ExpressionNode::Name {
                application: None, ..
            } = syntax.expressions.expression(call.callee)
            else {
                return None;
            };
            let callee_symbol = context
                .resolved
                .expression_symbol(context.dense_index, call.callee)?;
            if context.resolved.intrinsic(callee_symbol.raw())
                != Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::ProofMaximumLevel)
            {
                return None;
            }
            let [left_expr, right_expr] = syntax.expressions.expression_handles(call.arguments)
            else {
                return None;
            };
            let left = parse_expression_level(context, *left_expr, level_env)?;
            let right = parse_expression_level(context, *right_expr, level_env)?;
            Some(Level::Maximum(Box::new(left), Box::new(right)))
        }
        _ => None,
    }
}

pub(super) fn parse_type_ref_level(
    context: &SideTableContext<'_>,
    handle: TypeReferenceHandle,
    level_env: &[(symbol_resolved_trees::side_table::SymbolId, Level)],
) -> Option<Level> {
    if !handle.is_valid() {
        return None;
    }
    match context.syntax.type_references.type_reference(handle) {
        syntax_trees::types::TypeReferenceNode::ConstExpression(expr) => {
            parse_expression_level(context, *expr, level_env)
        }
        syntax_trees::types::TypeReferenceNode::Named(_) => {
            let sym = context.resolved.type_symbol(context.dense_index, handle)?;
            level_env
                .iter()
                .find(|&&(param_sym, _)| param_sym == sym)
                .map(|(_, level)| level.clone())
        }
        _ => None,
    }
}

pub(super) fn parse_static_arg_level(
    context: &SideTableContext<'_>,
    argument: &syntax_trees::expression::StaticMachineArgument,
    level_env: &[(symbol_resolved_trees::side_table::SymbolId, Level)],
) -> Option<Level> {
    if argument.application.is_some() || argument.evidence_projection.is_some() {
        return None;
    }
    if let Some(literal) = &argument.const_literal {
        return Some(Level::Constant(u32::try_from(literal.value_u64()?).ok()?));
    }
    if argument.type_reference.is_valid() {
        return parse_type_ref_level(context, argument.type_reference, level_env);
    }
    let sym = context
        .resolved
        .static_argument_symbol(context.dense_index, argument)?;
    level_env
        .iter()
        .find(|&&(param_sym, _)| param_sym == sym)
        .map(|(_, level)| level.clone())
}

fn parse_relation_arg_level(
    context: &SideTableContext<'_>,
    arg: &RelationArgRef<'_>,
    level_env: &[(symbol_resolved_trees::side_table::SymbolId, Level)],
) -> Option<Level> {
    match arg {
        RelationArgRef::TypeRef(type_ref) => parse_type_ref_level(context, *type_ref, level_env),
        RelationArgRef::Static(static_arg) => {
            parse_static_arg_level(context, static_arg, level_env)
        }
    }
}

pub(super) fn parse_type_sort_level(
    context: &SideTableContext<'_>,
    reference: TypeReferenceHandle,
    level_env: &[(symbol_resolved_trees::side_table::SymbolId, Level)],
) -> Option<Sort> {
    let syntax = context.syntax;
    let symbol = context
        .resolved
        .type_symbol(context.dense_index, reference)?;
    let intrinsic = context.resolved.intrinsic(symbol.raw())?;
    let level = match syntax.type_references.type_reference(reference) {
        syntax_trees::types::TypeReferenceNode::Generic {
            arguments,
            lifetime_arguments,
            ..
        } if lifetime_arguments.is_empty() => {
            let [argument] = syntax.type_references.type_reference_handles(*arguments) else {
                return None;
            };
            parse_type_ref_level(context, *argument, level_env)?
        }
        syntax_trees::types::TypeReferenceNode::StaticSelection(selection) => {
            let application = selection.application.as_ref()?;
            if !application.lifetime_arguments.is_empty() || application.member.is_valid() {
                return None;
            }
            let [argument] = application.arguments.as_ref() else {
                return None;
            };
            parse_static_arg_level(context, argument, level_env)?
        }
        _ => return None,
    };
    match intrinsic {
        symbol_resolved_trees::side_table::IntrinsicDeclaration::TypeWitness => {
            Some(Sort::Type(level))
        }
        symbol_resolved_trees::side_table::IntrinsicDeclaration::Strict => {
            Some(Sort::Strict(level))
        }
        _ => None,
    }
}

fn kernel_context_for_signature(
    signature: &mut MathematicalSignature,
    level_arity: u32,
) -> Option<mathematical_kernel::Context> {
    let checked = match mathematical_kernel::check_signature_with_attribution(
        &mut signature.arena,
        &signature.declarations,
        &mut mathematical_kernel::Budget::new(mathematical_kernel::DEFAULT_CONVERSION_STEPS),
    ) {
        Ok(checked) => checked,
        Err(first_error) => {
            // Keep Stage 05's helper signature usable when an earlier unrelated
            // `let` definition in the same file has a body type error, so Stage 06
            // still checks the unmodified `signature.declarations` and reports
            // the exact kernel diagnostic (`TypeMismatch`, `SquashTargetNotStrict`).
            let mut probe = signature.declarations.clone();
            let mut failure_index = first_error.declaration;
            let mut recovered = None;
            for _ in 0..probe.len() {
                let slot = probe.get_mut(failure_index)?;
                match slot.kind {
                    mathematical_kernel::DeclarationKind::Ordinary if slot.body.is_some() => {
                        slot.body = None;
                    }
                    mathematical_kernel::DeclarationKind::Ordinary
                    | mathematical_kernel::DeclarationKind::Inductive { .. }
                    | mathematical_kernel::DeclarationKind::Constructor { .. }
                    | mathematical_kernel::DeclarationKind::Recursor { .. } => return None,
                }
                match mathematical_kernel::check_signature_with_attribution(
                    &mut signature.arena,
                    &probe,
                    &mut mathematical_kernel::Budget::new(
                        mathematical_kernel::DEFAULT_CONVERSION_STEPS,
                    ),
                ) {
                    Ok(checked) => {
                        recovered = Some(checked);
                        break;
                    }
                    Err(next_error) => {
                        if next_error.declaration == failure_index {
                            return None;
                        }
                        failure_index = next_error.declaration;
                    }
                }
            }
            recovered?
        }
    };
    Some(mathematical_kernel::Context::with_level_arity(level_arity).with_signature(checked))
}

fn verify_predicate_term(
    signature: &mut MathematicalSignature,
    param_tys: &[TermHandle],
    predicate_term: TermHandle,
) -> Option<Level> {
    if param_tys.is_empty() {
        return None;
    }
    let mut ctx = kernel_context_for_signature(signature, 0)?;
    let mut budget =
        mathematical_kernel::Budget::new(mathematical_kernel::DEFAULT_CONVERSION_STEPS);
    let mut current_ty =
        mathematical_kernel::infer_type(&mut signature.arena, &ctx, predicate_term, &mut budget)
            .ok()?;
    for (depth, &param_ty) in param_tys.iter().enumerate() {
        current_ty = mathematical_kernel::weak_head_normalize(
            &mut signature.arena,
            ctx.signature(),
            current_ty,
            &mut budget,
        )
        .ok()?;
        let Term::Pi { domain, codomain } = signature.arena.get(current_ty) else {
            return None;
        };
        let shifted_param = if depth == 0 {
            param_ty
        } else {
            shift(&mut signature.arena, param_ty, 0, depth as u32)
        };
        let param_sort =
            mathematical_kernel::infer_sort(&mut signature.arena, &ctx, shifted_param, &mut budget)
                .ok()?;
        let param_sort_term = signature.arena.insert(Term::Sort(param_sort));
        if !mathematical_kernel::convertible(
            &mut signature.arena,
            &ctx,
            domain,
            shifted_param,
            param_sort_term,
            &mut budget,
        )
        .ok()?
        {
            return None;
        }
        ctx = ctx.extend(domain);
        current_ty = codomain;
    }
    let result_ty = mathematical_kernel::weak_head_normalize(
        &mut signature.arena,
        ctx.signature(),
        current_ty,
        &mut budget,
    )
    .ok()?;
    match signature.arena.get(result_ty) {
        Term::Sort(Sort::Type(level)) => Some(level),
        _ => None,
    }
}

fn lower_relation_body_static_arg(
    context: &SideTableContext<'_>,
    carrier: &Inductive<'_>,
    signature: &mut MathematicalSignature,
    argument: &syntax_trees::expression::StaticMachineArgument,
    bindings: &[(String, Value)],
    binder_names: &[&str],
    level_env: &[(symbol_resolved_trees::side_table::SymbolId, Level)],
    machine_id: MachineId,
    visited: &mut Vec<u32>,
) -> Checked<TermHandle> {
    let unsupported =
        || Unserved::Contract("unsupported quotient relation body").at_machine(machine_id);
    if argument.type_reference.is_valid() {
        return lower_relation_body_type_ref(
            context,
            carrier,
            signature,
            argument.type_reference,
            bindings,
            binder_names,
            level_env,
            machine_id,
            visited,
        );
    }
    if let Some(application) = &argument.application {
        if !application.lifetime_arguments.is_empty() || application.member.is_valid() {
            return Err(unsupported());
        }
        let is_box = crate::side_table_lowering::access::library_member(
            context,
            &argument.path,
            &["language", "core", "proof", "foundation"],
            "Box",
        );
        let is_squash = crate::side_table_lowering::access::library_member(
            context,
            &argument.path,
            &["language", "core", "proof", "foundation"],
            "Squash",
        );
        if !is_box && !is_squash {
            return Err(unsupported());
        }
        let [inner_arg] = application.arguments.as_ref() else {
            return Err(unsupported());
        };
        let inner = lower_relation_body_static_arg(
            context,
            carrier,
            signature,
            inner_arg,
            bindings,
            binder_names,
            level_env,
            machine_id,
            visited,
        )?;
        return Ok(if is_box {
            signature.arena.insert(Term::Box { ty: inner })
        } else {
            signature.arena.insert(Term::Squash { ty: inner })
        });
    }
    Err(unsupported())
}

fn lower_relation_body_type_ref(
    context: &SideTableContext<'_>,
    carrier: &Inductive<'_>,
    signature: &mut MathematicalSignature,
    type_ref: TypeReferenceHandle,
    bindings: &[(String, Value)],
    binder_names: &[&str],
    level_env: &[(symbol_resolved_trees::side_table::SymbolId, Level)],
    machine_id: MachineId,
    visited: &mut Vec<u32>,
) -> Checked<TermHandle> {
    let syntax = context.syntax;
    let unsupported =
        || Unserved::Contract("unsupported quotient relation body").at_machine(machine_id);
    match syntax.type_references.type_reference(type_ref) {
        syntax_trees::types::TypeReferenceNode::ConstExpression(inner_expr) => {
            lower_relation_body_term(
                context,
                carrier,
                signature,
                *inner_expr,
                bindings,
                binder_names,
                level_env,
                machine_id,
                visited,
            )
        }
        syntax_trees::types::TypeReferenceNode::StaticSelection(selection) => {
            let is_box = crate::side_table_lowering::access::library_member(
                context,
                &selection.path,
                &["language", "core", "proof", "foundation"],
                "Box",
            );
            let is_squash = crate::side_table_lowering::access::library_member(
                context,
                &selection.path,
                &["language", "core", "proof", "foundation"],
                "Squash",
            );
            if !is_box && !is_squash {
                return Err(unsupported());
            }
            let Some(application) = selection.application.as_ref() else {
                return Err(unsupported());
            };
            if !application.lifetime_arguments.is_empty() || application.member.is_valid() {
                return Err(unsupported());
            }
            let [argument] = application.arguments.as_ref() else {
                return Err(unsupported());
            };
            let inner = lower_relation_body_static_arg(
                context,
                carrier,
                signature,
                argument,
                bindings,
                binder_names,
                level_env,
                machine_id,
                visited,
            )?;
            Ok(if is_box {
                signature.arena.insert(Term::Box { ty: inner })
            } else {
                signature.arena.insert(Term::Squash { ty: inner })
            })
        }
        syntax_trees::types::TypeReferenceNode::Generic {
            base_name,
            arguments,
            lifetime_arguments,
        } if lifetime_arguments.is_empty() => {
            let is_box = crate::side_table_lowering::access::library_member(
                context,
                std::slice::from_ref(base_name),
                &["language", "core", "proof", "foundation"],
                "Box",
            );
            let is_squash = crate::side_table_lowering::access::library_member(
                context,
                std::slice::from_ref(base_name),
                &["language", "core", "proof", "foundation"],
                "Squash",
            );
            if !is_box && !is_squash {
                return Err(unsupported());
            }
            let arg_handles = syntax.type_references.type_reference_handles(*arguments);
            let [arg_ref] = arg_handles else {
                return Err(unsupported());
            };
            let inner = lower_relation_body_type_ref(
                context,
                carrier,
                signature,
                *arg_ref,
                bindings,
                binder_names,
                level_env,
                machine_id,
                visited,
            )?;
            Ok(if is_box {
                signature.arena.insert(Term::Box { ty: inner })
            } else {
                signature.arena.insert(Term::Squash { ty: inner })
            })
        }
        _ => Err(unsupported()),
    }
}

fn lower_relation_body_term(
    context: &SideTableContext<'_>,
    carrier: &Inductive<'_>,
    signature: &mut MathematicalSignature,
    expression: ExpressionHandle,
    bindings: &[(String, Value)],
    binder_names: &[&str],
    level_env: &[(symbol_resolved_trees::side_table::SymbolId, Level)],
    machine_id: MachineId,
    visited: &mut Vec<u32>,
) -> Checked<TermHandle> {
    let syntax = context.syntax;
    let count = binder_names.len();
    let unsupported =
        || Unserved::Contract("unsupported quotient relation body").at_machine(machine_id);
    match syntax.expressions.expression(expression) {
        ExpressionNode::Name {
            members,
            application: Some(application),
        } => {
            let path = syntax.expressions.identifier_path_members(*members);
            let is_box = crate::side_table_lowering::access::library_member(
                context,
                path,
                &["language", "core", "proof", "foundation"],
                "Box",
            );
            let is_squash = crate::side_table_lowering::access::library_member(
                context,
                path,
                &["language", "core", "proof", "foundation"],
                "Squash",
            );
            if is_box || is_squash {
                let [argument] = application.arguments.as_ref() else {
                    return Err(unsupported());
                };
                let inner = lower_relation_body_static_arg(
                    context,
                    carrier,
                    signature,
                    argument,
                    bindings,
                    binder_names,
                    level_env,
                    machine_id,
                    visited,
                )?;
                return Ok(if is_box {
                    signature.arena.insert(Term::Box { ty: inner })
                } else {
                    signature.arena.insert(Term::Squash { ty: inner })
                });
            }
            Err(unsupported())
        }
        ExpressionNode::Call(inner_call)
            if crate::side_table_lowering::contracts::is_identity(
                context, expression, inner_call,
            ) =>
        {
            let [left_arg, right_arg] = syntax.expressions.expression_handles(inner_call.arguments)
            else {
                return Err(unsupported());
            };
            let eq_decl = carrier_for(context, expression)
                .and_then(|sym| {
                    if sym == carrier.symbol {
                        Some(carrier.data)
                    } else {
                        declare_record(context, carrier, signature, sym)
                    }
                })
                .unwrap_or(carrier.data);
            let mut reader = Reader {
                context,
                carrier,
                signature,
                binders: binder_names.to_vec(),
                applications: Vec::new(),
                declared_functions: Vec::new(),
                inline_reduce: true,
            };
            let left_val = reader.proof_value(*left_arg, bindings, 0);
            let right_val = reader.proof_value(*right_arg, bindings, 0);
            let added_apps = !reader.applications.is_empty();
            drop(reader);
            if added_apps {
                return Err(unsupported());
            }
            let (Some(Value::Term(left_op)), Some(Value::Term(right_op))) = (left_val, right_val)
            else {
                return Err(unsupported());
            };
            Ok(carrier.equation_typed(signature, eq_decl, &(left_op, right_op), count))
        }
        ExpressionNode::Binary(comp) if comp.operator == BinaryOperator::Equal => {
            let mut reader = Reader {
                context,
                carrier,
                signature,
                binders: binder_names.to_vec(),
                applications: Vec::new(),
                declared_functions: Vec::new(),
                inline_reduce: true,
            };
            let left_val = reader.proof_value(comp.left, bindings, 0);
            let right_val = reader.proof_value(comp.right, bindings, 0);
            let added_apps = !reader.applications.is_empty();
            drop(reader);
            if added_apps {
                return Err(unsupported());
            }
            let (Some(Value::Term(left_op)), Some(Value::Term(right_op))) = (left_val, right_val)
            else {
                return Err(unsupported());
            };
            Ok(carrier.equation(signature, &(left_op, right_op), count))
        }
        ExpressionNode::Call(inner_call) => {
            let target_sym = call_target_machine_symbol(context, expression, inner_call)
                .ok_or_else(unsupported)?;
            let call_args = syntax.expressions.expression_handles(inner_call.arguments);
            if call_args.len() != 2 {
                return Err(unsupported());
            }
            let static_args: &[syntax_trees::expression::StaticMachineArgument] =
                if !inner_call.machine_arguments.is_empty() {
                    &inner_call.machine_arguments[..]
                } else if inner_call.callee.is_valid()
                    && let ExpressionNode::Name {
                        application: Some(app),
                        ..
                    } = syntax.expressions.expression(inner_call.callee)
                {
                    &app.arguments[..]
                } else {
                    &[]
                };
            let wrapped_args: Vec<RelationArgRef<'_>> =
                static_args.iter().map(RelationArgRef::Static).collect();
            let (_, target_rel_term, _) = ensure_math_relation_declaration_with_env(
                context,
                carrier,
                signature,
                target_sym,
                &wrapped_args,
                None,
                level_env,
                machine_id,
                visited,
            )?;
            let mut reader = Reader {
                context,
                carrier,
                signature,
                binders: binder_names.to_vec(),
                applications: Vec::new(),
                declared_functions: Vec::new(),
                inline_reduce: true,
            };
            let left_val = reader.proof_value(call_args[0], bindings, 0);
            let right_val = reader.proof_value(call_args[1], bindings, 0);
            let added_apps = !reader.applications.is_empty();
            drop(reader);
            if added_apps {
                return Err(unsupported());
            }
            let (Some(Value::Term(left_op)), Some(Value::Term(right_op))) = (left_val, right_val)
            else {
                return Err(unsupported());
            };
            let left_term = carrier.term(signature, &left_op, count);
            let right_term = carrier.term(signature, &right_op, count);
            let shifted_rel = shift(&mut signature.arena, target_rel_term, 0, count as u32);
            Ok(signature
                .arena
                .apply_arguments(shifted_rel, &[left_term, right_term]))
        }
        _ => Err(unsupported()),
    }
}

fn ensure_math_relation_declaration_with_env(
    context: &SideTableContext<'_>,
    carrier: &Inductive<'_>,
    signature: &mut MathematicalSignature,
    rel_sym: u32,
    rel_args: &[RelationArgRef<'_>],
    expected_carrier: Option<u32>,
    outer_level_env: &[(symbol_resolved_trees::side_table::SymbolId, Level)],
    machine_id: MachineId,
    visited: &mut Vec<u32>,
) -> Checked<(u32, TermHandle, Level)> {
    let syntax = context.syntax;
    let invalid_rel = || {
        Unserved::Contract("unsupported quotient relation or invalid level substitution")
            .at_machine(machine_id)
    };
    if visited.contains(&rel_sym) {
        return Err(invalid_rel());
    }
    let rel_handle = SymbolHandle::from_parts(rel_sym, 1);
    let math_def =
        context
            .resolved
            .mathematical_definitions
            .iter()
            .find_map(|&(symbol, handle)| {
                (symbol.raw() == rel_sym).then(|| syntax.root_mathematical_definition(handle))
            });

    let resolve_param_decls = |signature: &mut MathematicalSignature| -> Checked<Vec<u32>> {
        let decls = if let Some(def) = math_def {
            let param_handles = syntax.items.mathematical_parameters(def.parameters);
            if param_handles.is_empty() || (expected_carrier.is_some() && param_handles.len() != 2)
            {
                return Err(invalid_rel());
            }
            let mut resolved = Vec::with_capacity(param_handles.len());
            for &param_h in param_handles {
                let param = syntax.items.mathematical_parameter(param_h);
                let syntax_trees::item::MathematicalTypeNode::Ordinary(type_ref) =
                    syntax.items.mathematical_type(param.ty)
                else {
                    return Err(invalid_rel());
                };
                let decl = type_decl_for_ref(context, carrier, signature, *type_ref)
                    .ok_or_else(invalid_rel)?;
                resolved.push(decl);
            }
            resolved
        } else {
            let decl = expected_carrier.unwrap_or(carrier.data);
            vec![decl, decl]
        };
        if let Some(expected) = expected_carrier
            && (decls.len() != 2 || decls[0] != expected || decls[1] != expected)
        {
            return Err(invalid_rel());
        }
        Ok(decls)
    };

    if let Some(existing_idx) = signature.entries.iter().position(|entry| {
        matches!(
            entry.kind,
            SignatureEntryKind::Function { machine, .. }
                | SignatureEntryKind::Assumption { declaration: machine }
                if machine == rel_handle
        )
    }) {
        let param_decls = resolve_param_decls(signature)?;
        let param_tys: Vec<TermHandle> = param_decls
            .iter()
            .map(|&declaration| {
                signature.arena.insert(Term::Constant {
                    declaration,
                    levels: Vec::new(),
                })
            })
            .collect();
        let decl_idx = existing_idx as u32;
        let level_arity = signature.declarations[existing_idx].level_arity as usize;
        let mut levels = Vec::with_capacity(rel_args.len());
        if let Some(def) = math_def {
            let type_params = syntax.items.type_parameters(def.type_parameters);
            if type_params.len() != rel_args.len() {
                return Err(invalid_rel());
            }
            for (tp, arg) in type_params.iter().zip(rel_args.iter()) {
                if !is_level_type_parameter(context, tp) {
                    return Err(invalid_rel());
                }
                let level = parse_relation_arg_level(context, arg, outer_level_env)
                    .ok_or_else(invalid_rel)?;
                levels.push(level);
            }
        } else if !rel_args.is_empty() {
            return Err(invalid_rel());
        }
        if levels.len() != level_arity {
            return Err(invalid_rel());
        }
        let rel_term = signature.arena.insert(Term::Constant {
            declaration: decl_idx,
            levels,
        });
        let rel_level = if outer_level_env.is_empty() {
            verify_predicate_term(signature, &param_tys, rel_term).ok_or_else(invalid_rel)?
        } else {
            Level::Constant(0)
        };
        return Ok((decl_idx, rel_term, rel_level));
    }

    let math_def = math_def.ok_or_else(invalid_rel)?;
    let param_decls = resolve_param_decls(signature)?;
    let param_tys: Vec<TermHandle> = param_decls
        .iter()
        .map(|&declaration| {
            signature.arena.insert(Term::Constant {
                declaration,
                levels: Vec::new(),
            })
        })
        .collect();
    let type_params = syntax.items.type_parameters(math_def.type_parameters);
    if type_params.len() != rel_args.len() {
        return Err(invalid_rel());
    }
    let mut def_level_env = Vec::with_capacity(type_params.len());
    let mut instantiated_levels = Vec::with_capacity(type_params.len());
    for (param_index, (tp, arg)) in type_params.iter().zip(rel_args.iter()).enumerate() {
        if !is_level_type_parameter(context, tp) {
            return Err(invalid_rel());
        }
        let tp_sym = context
            .resolved
            .parameter_symbol(tp.name.source_span())
            .ok_or_else(invalid_rel)?;
        def_level_env.push((tp_sym, Level::Parameter(param_index as u32)));
        let inst_level =
            parse_relation_arg_level(context, arg, outer_level_env).ok_or_else(invalid_rel)?;
        instantiated_levels.push(inst_level);
    }

    let param_handles = syntax.items.mathematical_parameters(math_def.parameters);
    let param_names: Vec<String> = param_handles
        .iter()
        .map(|&param_h| {
            syntax
                .items
                .mathematical_parameter(param_h)
                .name
                .as_str(syntax)
                .to_owned()
        })
        .collect();

    let syntax_trees::item::MathematicalTypeNode::Ordinary(result_ref) =
        syntax.items.mathematical_type(math_def.result)
    else {
        return Err(invalid_rel());
    };
    let Sort::Type(declared_rel_level) =
        parse_type_sort_level(context, *result_ref, &def_level_env).ok_or_else(invalid_rel)?
    else {
        return Err(invalid_rel());
    };

    visited.push(rel_sym);
    let body_result: Checked<TermHandle> = (|| {
        let mut rel_bindings: Vec<(String, Value)> = param_names
            .iter()
            .enumerate()
            .map(|(slot, name)| (name.clone(), Value::Term(Operand::Formal(slot))))
            .collect();
        let mut binder_names: Vec<&str> = param_names.iter().map(String::as_str).collect();
        match math_def.body {
            syntax_trees::item::MathematicalDefinitionBody::Definition(body_expr) => {
                lower_relation_body_term(
                    context,
                    carrier,
                    signature,
                    body_expr,
                    &rel_bindings,
                    &binder_names,
                    &def_level_env,
                    machine_id,
                    visited,
                )
            }
            syntax_trees::item::MathematicalDefinitionBody::DependentArrow { binders, body } => {
                let arrow_params = syntax.items.mathematical_parameters(binders);
                let mut arrow_domains = Vec::with_capacity(arrow_params.len());
                for &arrow_param_h in arrow_params {
                    let arrow_param = syntax.items.mathematical_parameter(arrow_param_h);
                    let syntax_trees::item::MathematicalTypeNode::Ordinary(domain_ref) =
                        syntax.items.mathematical_type(arrow_param.ty)
                    else {
                        return Err(invalid_rel());
                    };
                    let domain_term = if let Some(sort) =
                        parse_type_sort_level(context, *domain_ref, &def_level_env)
                    {
                        signature.arena.insert(Term::Sort(sort))
                    } else if let Some(ty_decl) =
                        type_decl_for_ref(context, carrier, signature, *domain_ref)
                    {
                        signature.arena.insert(Term::Constant {
                            declaration: ty_decl,
                            levels: Vec::new(),
                        })
                    } else {
                        return Err(invalid_rel());
                    };
                    let slot = binder_names.len();
                    let pname = arrow_param.name.as_str(syntax);
                    binder_names.push(pname);
                    rel_bindings.push((pname.to_owned(), Value::Term(Operand::Formal(slot))));
                    arrow_domains.push(domain_term);
                }
                let mut term = lower_relation_body_term(
                    context,
                    carrier,
                    signature,
                    body,
                    &rel_bindings,
                    &binder_names,
                    &def_level_env,
                    machine_id,
                    visited,
                )?;
                for &domain in arrow_domains.iter().rev() {
                    term = signature.arena.insert(Term::Pi {
                        domain,
                        codomain: term,
                    });
                }
                Ok(term)
            }
            syntax_trees::item::MathematicalDefinitionBody::Assumption => Err(invalid_rel()),
        }
    })();
    visited.pop();
    let lowered_body = body_result?;

    let mut rel_ty = signature
        .arena
        .insert(Term::Sort(Sort::Type(declared_rel_level)));
    let mut rel_body = lowered_body;
    for &domain in param_tys.iter().rev() {
        rel_ty = signature.arena.insert(Term::Pi {
            domain,
            codomain: rel_ty,
        });
        rel_body = signature.arena.insert(Term::Lambda {
            domain,
            body: rel_body,
        });
    }
    let level_arity = type_params.len() as u32;
    {
        let kernel_ctx =
            kernel_context_for_signature(signature, level_arity).ok_or_else(invalid_rel)?;
        let mut budget =
            mathematical_kernel::Budget::new(mathematical_kernel::DEFAULT_CONVERSION_STEPS);
        mathematical_kernel::check_type(
            &mut signature.arena,
            &kernel_ctx,
            rel_body,
            rel_ty,
            &mut budget,
        )
        .map_err(|_| invalid_rel())?;
    }
    let relation_decl = signature.declarations.len() as u32;
    signature.entries.push(SignatureEntry {
        kind: SignatureEntryKind::Function {
            machine: rel_handle,
            cases: None,
        },
        name: Box::from(math_def.name.as_str(syntax)),
    });
    signature
        .declarations
        .push(Declaration::definition(level_arity, rel_ty, rel_body));

    let rel_term = signature.arena.insert(Term::Constant {
        declaration: relation_decl,
        levels: instantiated_levels,
    });
    let rel_level = if outer_level_env.is_empty() {
        verify_predicate_term(signature, &param_tys, rel_term).ok_or_else(invalid_rel)?
    } else {
        Level::Constant(0)
    };
    Ok((relation_decl, rel_term, rel_level))
}

pub(super) fn ensure_math_relation_declaration(
    context: &SideTableContext<'_>,
    carrier: &Inductive<'_>,
    signature: &mut MathematicalSignature,
    rel_sym: u32,
    rel_args: &[RelationArgRef<'_>],
    expected_carrier: Option<u32>,
    machine_id: MachineId,
) -> Checked<(u32, TermHandle, Level)> {
    ensure_math_relation_declaration_with_env(
        context,
        carrier,
        signature,
        rel_sym,
        rel_args,
        expected_carrier,
        &[],
        machine_id,
        &mut Vec::new(),
    )
}

pub(super) fn verify_quotient_trait_lifetimes(
    syntax: &syntax_trees::SyntaxTrees,
    conformance: &syntax_trees::item::ConformanceItem,
    owner_lifetimes: &[syntax_trees::identifier::Identifier],
    selection_trait_lifetimes: &[syntax_trees::identifier::Identifier],
) -> bool {
    if selection_trait_lifetimes.len() != conformance.trait_lifetime_arguments.len() {
        return false;
    }
    for (selected_lifetime, conformance_lifetime) in selection_trait_lifetimes
        .iter()
        .zip(conformance.trait_lifetime_arguments.iter())
    {
        let selected_name = selected_lifetime.as_str(syntax);
        let conformance_name = conformance_lifetime.as_str(syntax);
        let conformance_param_position = conformance
            .lifetime_parameters
            .iter()
            .position(|parameter| parameter.as_str(syntax) == conformance_name);
        let matches = match conformance_param_position {
            Some(position) => {
                owner_lifetimes
                    .iter()
                    .position(|parameter| parameter.as_str(syntax) == selected_name)
                    == Some(position)
            }
            None => selected_name == conformance_name,
        };
        if !matches {
            return false;
        }
    }
    true
}

pub(super) fn verify_quotient_conformance_target(
    context: &SideTableContext<'_>,
    conformance: &syntax_trees::item::ConformanceItem,
    carrier_sym: u32,
    rel_sym: u32,
    expected_rel_args: &[TypeReferenceHandle],
    selection_conf_args: &[TypeReferenceHandle],
    owner_lifetimes: &[syntax_trees::identifier::Identifier],
    selection_trait_lifetimes: &[syntax_trees::identifier::Identifier],
) -> bool {
    let syntax = context.syntax;
    if !verify_quotient_trait_lifetimes(
        syntax,
        conformance,
        owner_lifetimes,
        selection_trait_lifetimes,
    ) {
        return false;
    }
    let trait_args = syntax
        .type_references
        .type_reference_handles(conformance.trait_arguments);
    let [conf_carrier_ref, conf_rel_ref] = trait_args else {
        return false;
    };
    let conf_carrier = data_symbol(context, *conf_carrier_ref).or_else(|| {
        context
            .resolved
            .type_symbol(context.dense_index, *conf_carrier_ref)
            .map(|sym| sym.raw())
    });
    if conf_carrier != Some(carrier_sym) {
        return false;
    }
    let conf_rel = context
        .resolved
        .type_symbol(context.dense_index, *conf_rel_ref)
        .map(|sym| sym.raw());
    if conf_rel != Some(rel_sym) {
        return false;
    }
    let compare_level_arg = |actual: &RelationArgRef<'_>, expected: TypeReferenceHandle| -> bool {
        let actual_level = parse_relation_arg_level(context, actual, &[]);
        let expected_level = parse_type_ref_level(context, expected, &[]);
        if let (Some(left_lvl), Some(right_lvl)) = (actual_level, expected_level) {
            return left_lvl == right_lvl;
        }
        match (actual, syntax.type_references.type_reference(expected)) {
            (
                RelationArgRef::TypeRef(actual_ref),
                syntax_trees::types::TypeReferenceNode::Named(required),
            ) => matches!(
                syntax.type_references.type_reference(*actual_ref),
                syntax_trees::types::TypeReferenceNode::Named(actual_name)
                    if actual_name.as_str(syntax) == required.as_str(syntax)
            ),
            (RelationArgRef::TypeRef(actual_ref), _) => context
                .type_reference_type(*actual_ref)
                .is_some_and(|actual_ty| Some(actual_ty) == context.type_reference_type(expected)),
            _ => false,
        }
    };
    if !conformance.type_parameters.is_empty() {
        if selection_conf_args.len() != expected_rel_args.len() {
            return false;
        }
        for (&actual, &expected) in selection_conf_args.iter().zip(expected_rel_args.iter()) {
            if !compare_level_arg(&RelationArgRef::TypeRef(actual), expected) {
                return false;
            }
        }
    } else {
        if !selection_conf_args.is_empty() {
            return false;
        }
        let conf_rel_args: Vec<RelationArgRef<'_>> =
            match syntax.type_references.type_reference(*conf_rel_ref) {
                syntax_trees::types::TypeReferenceNode::Generic {
                    arguments,
                    lifetime_arguments,
                    ..
                } if lifetime_arguments.is_empty() => syntax
                    .type_references
                    .type_reference_handles(*arguments)
                    .iter()
                    .copied()
                    .map(RelationArgRef::TypeRef)
                    .collect(),
                syntax_trees::types::TypeReferenceNode::StaticSelection(selection) => selection
                    .application
                    .as_ref()
                    .map(|app| app.arguments.iter().map(RelationArgRef::Static).collect())
                    .unwrap_or_default(),
                _ => Vec::new(),
            };
        if conf_rel_args.len() != expected_rel_args.len() {
            return false;
        }
        for (actual, &expected) in conf_rel_args.iter().zip(expected_rel_args.iter()) {
            if !compare_level_arg(actual, expected) {
                return false;
            }
        }
    }
    true
}

pub(super) fn ensure_quotient_declaration(
    context: &SideTableContext<'_>,
    carrier: &Inductive<'_>,
    signature: &mut MathematicalSignature,
    data_sym_raw: u32,
    machine_id: MachineId,
) -> Checked<(u32, QuotientFamily)> {
    let invalid = |reason| Unserved::Contract(reason).at_machine(machine_id);
    if let Some(decl_idx) = signature
        .entries
        .iter()
        .enumerate()
        .find_map(|(idx, entry)| {
            if let SignatureEntryKind::Quotient {
                declaration,
                carrier: entry_carrier,
                ..
            } = entry.kind
                && entry_carrier == carrier.data
                && declaration.arena_index() == data_sym_raw
            {
                Some(idx as u32)
            } else {
                None
            }
        })
    {
        let family = signature
            .quotient_family_for(decl_idx)
            .ok_or_else(|| invalid("missing quotient family for declared quotient"))?;
        return Ok((decl_idx, family));
    }

    let syntax = context.syntax;
    let Item::Data(data_def) = syntax.items.item(
        context
            .item_for_symbol(data_sym_raw)
            .ok_or_else(|| invalid("unresolved quotient declaration"))?,
    ) else {
        return Err(invalid("unresolved quotient declaration"));
    };
    let quotient_name = data_def.name.as_str(syntax);
    let quotient = data_def
        .quotient
        .as_ref()
        .ok_or_else(|| invalid("data declaration is not a quotient"))?;
    let rel_name = syntax
        .items
        .identifier_path_members(quotient.relation)
        .last()
        .map(|ident| ident.as_str(syntax))
        .unwrap_or("equivalent");
    let rel_sym = context
        .resolved
        .quotient_relation(data_sym_raw)
        .ok_or_else(|| invalid("unresolved quotient relation"))?;

    // Declare the quotient scheme BEFORE lowering the equivalence rows so
    // `scheme.box_prop` is in scope for `proofs_agree` on boxed-squash relations.
    let scheme = signature
        .ensure_quotient_scheme()
        .ok_or_else(|| invalid("quotient scheme allocation failed"))?;

    let rel_arg_refs = syntax
        .type_references
        .type_reference_handles(quotient.relation_arguments);
    let wrapped_rel_args: Vec<RelationArgRef<'_>> = rel_arg_refs
        .iter()
        .copied()
        .map(RelationArgRef::TypeRef)
        .collect();
    let (relation_decl, relation_term, rel_level) = ensure_math_relation_declaration(
        context,
        carrier,
        signature,
        rel_sym.raw(),
        &wrapped_rel_args,
        Some(carrier.data),
        machine_id,
    )?;

    let selection = quotient
        .equivalence
        .as_ref()
        .ok_or_else(|| invalid("quotient must select a closed MereEquivalence conformance"))?;
    let selected = context
        .resolved
        .quotient_equivalence(data_sym_raw)
        .ok_or_else(|| invalid("quotient must select a closed MereEquivalence conformance"))?;
    let conf_handle = context
        .item_for_symbol(selected.raw())
        .ok_or_else(|| invalid("quotient must select a closed MereEquivalence conformance"))?;
    let Item::Conformance(conformance) = syntax.items.item(conf_handle) else {
        return Err(invalid(
            "quotient must select a closed MereEquivalence conformance",
        ));
    };
    let selection_conf_args = syntax
        .type_references
        .type_reference_handles(selection.conformance_arguments);
    let selection_trait_lifetimes = syntax
        .items
        .identifier_path_members(selection.trait_lifetime_arguments);
    if !verify_quotient_conformance_target(
        context,
        conformance,
        carrier.symbol,
        rel_sym.raw(),
        rel_arg_refs,
        selection_conf_args,
        &data_def.lifetime_parameters,
        selection_trait_lifetimes,
    ) {
        return Err(invalid(
            "quotient equivalence conformance selects a different carrier or relation",
        ));
    }
    let conf_name = conformance
        .alias
        .as_ref()
        .ok_or_else(|| invalid("quotient must select a named MereEquivalence conformance"))?
        .as_str(syntax);

    let rel_applied =
        |sig: &mut MathematicalSignature, formals_count: usize, first: usize, second: usize| {
            let left_var = sig
                .arena
                .insert(Term::Variable((formals_count - 1 - first) as u32));
            let right_var = sig
                .arena
                .insert(Term::Variable((formals_count - 1 - second) as u32));
            let shifted_rel = shift(&mut sig.arena, relation_term, 0, formals_count as u32);
            sig.arena
                .apply_arguments(shifted_rel, &[left_var, right_var])
        };

    let mut propositional_stmt = None;
    let mut reflexive_stmt = None;
    let mut symmetric_stmt = None;
    let mut transitive_stmt = None;

    for (member_index, member) in syntax
        .items
        .conformance_members(conformance.members)
        .iter()
        .enumerate()
    {
        let syntax_trees::item::ConformanceMember::Machine(member_machine) = member else {
            continue;
        };
        let member_name = member_machine.name.as_str(syntax);
        if !matches!(
            member_name,
            "proofs_agree" | "reflexive" | "symmetric" | "transitive"
        ) {
            continue;
        }
        if member_machine.boundary
            || member_machine.bodyless
            || !has_proof_signature(member_machine)
        {
            return Err(invalid("quotient equivalence law must be pure and bodyful"));
        }
        let member_owner = context
            .resolved
            .conformance_member_symbol(selected.raw(), member_index)
            .ok_or_else(|| invalid("unresolved quotient equivalence conformance member"))?
            .raw();
        if find_existing_law_statement(signature, member_owner).is_none() {
            let mut quotient_fuel_ctx = FuelContext::default();
            append_law(
                context,
                signature,
                member_machine,
                member_owner,
                machine_id,
                carrier.symbol,
                &mut quotient_fuel_ctx,
            )?;
        }
        let stmt_idx = find_existing_law_statement(signature, member_owner)
            .ok_or_else(|| invalid("quotient equivalence law statement missing"))?;
        let (exp_premises, exp_goal) = match member_name {
            "reflexive" => {
                reflexive_stmt = Some(stmt_idx);
                (Vec::new(), rel_applied(signature, 1, 0, 0))
            }
            "symmetric" => {
                symmetric_stmt = Some(stmt_idx);
                (
                    vec![rel_applied(signature, 2, 0, 1)],
                    rel_applied(signature, 2, 1, 0),
                )
            }
            "transitive" => {
                transitive_stmt = Some(stmt_idx);
                (
                    vec![
                        rel_applied(signature, 3, 0, 1),
                        rel_applied(signature, 3, 1, 2),
                    ],
                    rel_applied(signature, 3, 0, 2),
                )
            }
            "proofs_agree" => {
                propositional_stmt = Some(stmt_idx);
                let prop = rel_applied(signature, 2, 0, 1);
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
                (Vec::new(), is_mere)
            }
            _ => unreachable!(),
        };
        if let Some(law) = signature
            .laws
            .iter_mut()
            .find(|law| law.statement == stmt_idx)
        {
            law.machine_name = format!("{conf_name}::{member_name}").into_boxed_str();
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

    let propositional = propositional_stmt
        .ok_or_else(|| invalid("quotient must select a closed MereEquivalence conformance"))?;
    let reflexive = reflexive_stmt
        .ok_or_else(|| invalid("quotient must select a closed MereEquivalence conformance"))?;
    let symmetric = symmetric_stmt
        .ok_or_else(|| invalid("quotient must select a closed MereEquivalence conformance"))?;
    let transitive = transitive_stmt
        .ok_or_else(|| invalid("quotient must select a closed MereEquivalence conformance"))?;

    let carrier_ty = signature.arena.insert(Term::Constant {
        declaration: carrier.data,
        levels: Vec::new(),
    });
    let carrier_level = Level::Constant(0);
    let levels = [carrier_level.clone(), rel_level.clone()];
    let family = QuotientFamily {
        scheme,
        levels: levels.clone(),
        carrier: carrier_ty,
        relation: relation_term,
    };
    let quotient_body = family.quotient(&mut signature.arena);
    let quotient_level = if carrier_level == rel_level {
        carrier_level
    } else {
        Level::Maximum(Box::new(carrier_level), Box::new(rel_level))
    };
    let quotient_sort = signature
        .arena
        .insert(Term::Sort(Sort::Type(quotient_level)));
    let quotient_decl = signature.declarations.len() as u32;
    signature.entries.push(SignatureEntry {
        kind: SignatureEntryKind::Quotient {
            declaration: SymbolHandle::from_parts(data_sym_raw, 1),
            carrier: carrier.data,
            relation: relation_decl,
            relation_term,
            levels,
            laws: [propositional, reflexive, symmetric, transitive],
            type_identity: Box::from(quotient_name),
        },
        name: Box::from(quotient_name),
    });
    signature
        .declarations
        .push(Declaration::definition(0, quotient_sort, quotient_body));
    Ok((quotient_decl, family))
}
pub(super) fn render_expr_text(
    syntax: &syntax_trees::SyntaxTrees,
    expression: ExpressionHandle,
) -> String {
    if !expression.is_valid() {
        return String::new();
    }
    match syntax.expressions.expression(expression) {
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
            let arguments: Vec<String> = syntax
                .expressions
                .expression_handles(call.arguments)
                .iter()
                .map(|&arg| render_expr_text(syntax, arg))
                .collect();
            format!("{head}({})", arguments.join(", "))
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
    carrier_type: TermHandle,
    arity: usize,
) -> TermHandle {
    let mut value_type = carrier_type;
    for _ in 0..arity {
        value_type = signature.arena.insert(Term::Pi {
            domain: carrier_type,
            codomain: value_type,
        });
    }
    value_type
}

pub(super) fn expr_mentions_ident(
    syntax: &syntax_trees::SyntaxTrees,
    expression: ExpressionHandle,
    target: &str,
) -> bool {
    if !expression.is_valid() {
        return false;
    }
    match syntax.expressions.expression(expression) {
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

fn lower_lift_arg_template(
    context: &SideTableContext<'_>,
    carrier: &Inductive<'_>,
    signature: &mut MathematicalSignature,
    expr: ExpressionHandle,
    param_names: &[&str],
    is_quotient_param: &[bool],
) -> Option<quotient_induct::LiftArgTemplate> {
    let syntax = context.syntax;
    match syntax.expressions.expression(expr) {
        ExpressionNode::Name {
            members,
            application: None,
        } => {
            if let Some((owner, ordinal)) = context
                .resolved
                .expression_symbol(context.dense_index, expr)
                .and_then(|sym| context.resolved.variant_owner(sym))
                && owner.raw() == carrier.symbol
                && carrier.shape.arity(ordinal as usize) == 0
            {
                let ctor = carrier
                    .shape
                    .constructor_entry(carrier.data, ordinal as usize);
                return Some(quotient_induct::LiftArgTemplate::Apply {
                    decl: ctor,
                    arguments: Vec::new(),
                });
            }
            let [ident] = syntax.expressions.identifier_path_members(*members) else {
                return None;
            };
            let name = ident.as_str(syntax);
            let pos = param_names.iter().position(|&p| p == name)?;
            if is_quotient_param[pos] {
                Some(quotient_induct::LiftArgTemplate::QuotientFormal(pos))
            } else {
                Some(quotient_induct::LiftArgTemplate::NonQuotientFormal(pos))
            }
        }
        ExpressionNode::Call(call) => {
            let callee_sym = call_target_machine_symbol(context, expr, call)?;
            let item_h = context.item_for_symbol(callee_sym)?;
            let Item::Machine(callee_machine) = syntax.items.item(item_h) else {
                return None;
            };
            let decl = declare_carrier_function(
                context,
                carrier,
                signature,
                callee_sym,
                callee_machine,
                &mut Vec::new(),
            )?;
            let mut arguments = Vec::new();
            for &arg_h in syntax.expressions.expression_handles(call.arguments) {
                let lowered = lower_lift_arg_template(
                    context,
                    carrier,
                    signature,
                    arg_h,
                    param_names,
                    is_quotient_param,
                )?;
                // An adapted expression cannot unwrap an opaque quotient formal.
                if lowered.contains_quotient_formal() {
                    return None;
                }
                arguments.push(lowered);
            }
            Some(quotient_induct::LiftArgTemplate::Apply { decl, arguments })
        }
        ExpressionNode::StructLiteral(lit_h) => {
            let lit = syntax.expressions.struct_literal(*lit_h);
            let sym = context
                .resolved
                .expression_symbol(context.dense_index, expr)?;
            let (owner, ordinal) = context.resolved.variant_owner(sym)?;
            if owner.raw() != carrier.symbol {
                return None;
            }
            let case_idx = ordinal as usize;
            let fields = syntax.expressions.struct_fields(lit.fields);
            let expected_fields = carrier.case_fields(case_idx);
            if fields.len() != expected_fields.len() {
                return None;
            }
            let mut arguments = Vec::with_capacity(expected_fields.len());
            for &expected_name in expected_fields {
                let field = fields
                    .iter()
                    .find(|f| f.name.as_str(syntax) == expected_name)?;
                let lowered = lower_lift_arg_template(
                    context,
                    carrier,
                    signature,
                    field.value,
                    param_names,
                    is_quotient_param,
                )?;
                if lowered.contains_quotient_formal() {
                    return None;
                }
                arguments.push(lowered);
            }
            let ctor = carrier.shape.constructor_entry(carrier.data, case_idx);
            Some(quotient_induct::LiftArgTemplate::Apply {
                decl: ctor,
                arguments,
            })
        }
        _ => None,
    }
}

pub(super) fn ensure_lifted_quotient_function_for_carrier(
    context: &SideTableContext<'_>,
    carrier: &Inductive<'_>,
    signature: &mut MathematicalSignature,
    machine: &Machine,
    owner: u32,
    id: MachineId,
    fuel_ctx: &mut FuelContext,
) -> Checked<Option<u32>> {
    let owner_handle = SymbolHandle::from_parts(owner, 1);
    if let Some(pos) = signature.entries.iter().position(|entry| {
        matches!(
            entry.kind,
            SignatureEntryKind::Function { machine, .. } if machine == owner_handle
        )
    }) {
        return Ok(Some(pos as u32));
    }
    let syntax = context.syntax;
    let invalid = |reason| Unserved::Contract(reason).at_machine(id);
    let lift_call = quotient_lift_call(context, machine)
        .ok_or_else(|| invalid("expected Quotient::lift or Quotient::define call"))?;
    let state = entry(syntax, machine).ok_or_else(|| invalid("invalid quotient lift state"))?;
    let op_sym = lift_call.operation;
    let respects_sym = lift_call.respects;
    let op_machine = context
        .item_for_symbol(op_sym)
        .and_then(|handle| syntax.items.item(handle).as_machine())
        .ok_or_else(|| invalid("unresolved Quotient::lift representative operation"))?;
    if op_machine.boundary || op_machine.bodyless || !has_proof_signature(op_machine) {
        return Err(invalid(
            "Quotient::lift representative operation must be pure and bodyful",
        ));
    }
    let op_state = entry(syntax, op_machine)
        .ok_or_else(|| invalid("invalid representative operation state"))?;
    let op_params = syntax.items.state_parameters(op_state.parameters);
    if op_params.len() != lift_call.arguments.len() {
        return Err(invalid(
            "Quotient::lift argument count does not match the representative operation",
        ));
    }
    let op_decl = declare_carrier_function(
        context,
        carrier,
        signature,
        op_sym,
        op_machine,
        &mut Vec::new(),
    )
    .ok_or_else(|| invalid("unsupported Quotient::lift representative operation"))?;

    let respects_machine = context
        .item_for_symbol(respects_sym)
        .and_then(|handle| syntax.items.item(handle).as_machine())
        .ok_or_else(|| invalid("unresolved Quotient::lift congruence theorem"))?;
    if respects_machine.boundary
        || respects_machine.bodyless
        || !has_proof_signature(respects_machine)
    {
        return Err(invalid(
            "Quotient::lift congruence theorem must be pure and bodyful",
        ));
    }

    // Classify machine parameters into quotient vs plain parameters.
    let param_handles = syntax.items.state_parameters(state.parameters);
    let mut param_names: Vec<&str> = Vec::with_capacity(param_handles.len());
    let mut is_quotient_param: Vec<bool> = Vec::with_capacity(param_handles.len());
    let mut lift_params: Vec<quotient_induct::LiftParamSpec> =
        Vec::with_capacity(param_handles.len());
    let mut resp_formal_slots: Vec<(usize, Option<usize>)> =
        Vec::with_capacity(param_handles.len());
    let mut next_resp_slot = 0usize;

    for (formal_index, &param_h) in param_handles.iter().enumerate() {
        let param = syntax.items.state_parameter(param_h);
        if param.is_mutable {
            return Err(invalid("Quotient::lift parameter must be immutable"));
        }
        param_names.push(param.name.as_str(syntax));
        if let Some((q_sym, q_carrier)) = quotient_recursive_carrier(context, param.type_reference)
        {
            if q_carrier != carrier.symbol {
                return Err(invalid(
                    "Quotient::lift quotient parameter belongs to a different carrier",
                ));
            }
            let (q_decl, q_family) =
                ensure_quotient_declaration(context, carrier, signature, q_sym, id)?;
            let reflexive_decl = match signature.entries.get(q_decl as usize).map(|e| &e.kind) {
                Some(SignatureEntryKind::Quotient {
                    laws: [_, refl, _, _],
                    ..
                }) => *refl,
                _ => return Err(invalid("missing quotient reflexive law")),
            };
            let domain = signature.arena.insert(Term::Constant {
                declaration: q_decl,
                levels: Vec::new(),
            });
            is_quotient_param.push(true);
            resp_formal_slots.push((next_resp_slot, Some(next_resp_slot + 1)));
            next_resp_slot += 2;
            lift_params.push(quotient_induct::LiftParamSpec {
                formal_index,
                quotient: Some(quotient_induct::QuotientInfo {
                    decl: q_decl,
                    reflexive_decl,
                    family: q_family,
                }),
                domain,
            });
        } else if let Some(ty_decl) =
            type_decl_for_ref(context, carrier, signature, param.type_reference)
        {
            let domain = signature.arena.insert(Term::Constant {
                declaration: ty_decl,
                levels: Vec::new(),
            });
            is_quotient_param.push(false);
            resp_formal_slots.push((next_resp_slot, None));
            next_resp_slot += 1;
            lift_params.push(quotient_induct::LiftParamSpec {
                formal_index,
                quotient: None,
                domain,
            });
        } else {
            return Err(invalid("unsupported Quotient::lift parameter type"));
        }
    }
    let expected_resp_formals = next_resp_slot;
    let quotient_formals: Vec<usize> = lift_params
        .iter()
        .filter(|spec| spec.quotient.is_some())
        .map(|spec| spec.formal_index)
        .collect();
    if quotient_formals.is_empty() {
        return Err(invalid(
            "Quotient::lift requires at least one quotient parameter",
        ));
    }
    let non_quotient_formals: Vec<usize> = lift_params
        .iter()
        .filter(|spec| spec.quotient.is_none())
        .map(|spec| spec.formal_index)
        .collect();

    // Classify return type (quotient vs plain set).
    let (ret_ty, ret_level, ret_set_proof, ret_quotient) = if let Some((ret_q_sym, ret_q_carrier)) =
        quotient_recursive_carrier(context, state.return_type)
    {
        if ret_q_carrier != carrier.symbol {
            return Err(invalid(
                "Quotient::lift quotient result belongs to a different carrier",
            ));
        }
        let (ret_q_decl, ret_q_family) =
            ensure_quotient_declaration(context, carrier, signature, ret_q_sym, id)?;
        let reflexive_decl = match signature.entries.get(ret_q_decl as usize).map(|e| &e.kind) {
            Some(SignatureEntryKind::Quotient {
                laws: [_, refl, _, _],
                ..
            }) => *refl,
            _ => return Err(invalid("missing quotient reflexive law")),
        };
        let ret_ty = signature.arena.insert(Term::Constant {
            declaration: ret_q_decl,
            levels: Vec::new(),
        });
        let ret_level = if ret_q_family.levels[0] == ret_q_family.levels[1] {
            ret_q_family.levels[0].clone()
        } else {
            Level::Maximum(
                Box::new(ret_q_family.levels[0].clone()),
                Box::new(ret_q_family.levels[1].clone()),
            )
        };
        let ret_set_proof = Some(ret_q_family.law(
            &mut signature.arena,
            ret_q_family.scheme.set,
            Vec::new(),
            &[],
        ));
        let ret_q_info = quotient_induct::QuotientInfo {
            decl: ret_q_decl,
            reflexive_decl,
            family: ret_q_family,
        };
        (ret_ty, ret_level, ret_set_proof, Some(ret_q_info))
    } else if let Some(ret_ty_decl) =
        type_decl_for_ref(context, carrier, signature, state.return_type)
    {
        let ret_ty = signature.arena.insert(Term::Constant {
            declaration: ret_ty_decl,
            levels: Vec::new(),
        });
        let set_proof = if ret_ty_decl == carrier.data {
            carrier.shape.is_set(&mut signature.arena, carrier.data)
        } else {
            None
        };
        (ret_ty, Level::Constant(0), set_proof, None)
    } else {
        return Err(invalid("unsupported Quotient::lift return type"));
    };

    // Map each call argument expression to a `LiftArgTemplate` AND left/right `Operand`s
    // in `respects_machine`'s formal telescope (`expected_resp_formals`).
    let mut arg_templates = Vec::with_capacity(lift_call.arguments.len());
    for &arg_h in &lift_call.arguments {
        let template = lower_lift_arg_template(
            context,
            carrier,
            signature,
            arg_h,
            &param_names,
            &is_quotient_param,
        )
        .ok_or_else(|| invalid("unsupported Quotient::lift argument mapping"))?;
        arg_templates.push(template);
    }

    let mut left_bindings = Vec::with_capacity(param_names.len());
    let mut right_bindings = Vec::with_capacity(param_names.len());
    for (idx, &pname) in param_names.iter().enumerate() {
        let (left_slot, right_opt) = resp_formal_slots[idx];
        left_bindings.push((pname.to_owned(), Value::Term(Operand::Formal(left_slot))));
        right_bindings.push((
            pname.to_owned(),
            Value::Term(Operand::Formal(right_opt.unwrap_or(left_slot))),
        ));
    }
    let resp_binder_names: Vec<&str> = (0..expected_resp_formals).map(|_| "_").collect();
    let mut op_left_args = Vec::with_capacity(lift_call.arguments.len());
    let mut op_right_args = Vec::with_capacity(lift_call.arguments.len());
    for &arg_h in &lift_call.arguments {
        let mut reader = Reader {
            context,
            carrier,
            signature,
            binders: resp_binder_names.clone(),
            applications: Vec::new(),
            declared_functions: Vec::new(),
            inline_reduce: true,
        };
        let left_val = reader.proof_value(arg_h, &left_bindings, 0);
        let right_val = reader.proof_value(arg_h, &right_bindings, 0);
        let added = !reader.applications.is_empty();
        drop(reader);
        if added {
            return Err(invalid("unsupported Quotient::lift argument expression"));
        }
        let (Some(Value::Term(left_op)), Some(Value::Term(right_op))) = (left_val, right_val)
        else {
            return Err(invalid("unsupported Quotient::lift argument expression"));
        };
        op_left_args.push(left_op);
        op_right_args.push(right_op);
    }

    if find_existing_law_statement(signature, respects_sym).is_none() {
        append_law(
            context,
            signature,
            respects_machine,
            respects_sym,
            id,
            carrier.symbol,
            fuel_ctx,
        )?;
    }
    let respects_stmt = find_existing_law_statement(signature, respects_sym)
        .ok_or_else(|| invalid("Quotient::lift congruence theorem statement missing"))?;

    // Check formal arity of `respects_machine`.
    // Form B (machine-formal congruence): `2*k + u` formals matching the lifted
    // machine's parameters with adapted expressions baked into `respects_machine`.
    // Form A (universal op-argument congruence): `2*k + p_plain` formals where
    // each non-quotient argument of `op` is universally quantified and instantiated
    // with the exact adapted `arg_templates[i]` in the checked wrapper.
    let resp_formal_count = signature
        .laws
        .iter()
        .find(|law| law.statement == respects_stmt)
        .map(|law| law.formals.len())
        .ok_or_else(|| invalid("Quotient::lift congruence theorem law missing"))?;

    let mut op_q_pair_slots: Vec<Option<(usize, usize)>> = vec![None; lift_params.len()];
    let mut op_arg_slots: Vec<(usize, Option<usize>)> = Vec::with_capacity(arg_templates.len());
    let mut op_resp_formals = 0usize;
    for template in &arg_templates {
        match *template {
            quotient_induct::LiftArgTemplate::QuotientFormal(qf) => {
                let pair = if let Some(existing) = op_q_pair_slots[qf] {
                    existing
                } else {
                    let pair = (op_resp_formals, op_resp_formals + 1);
                    op_resp_formals += 2;
                    op_q_pair_slots[qf] = Some(pair);
                    pair
                };
                op_arg_slots.push((pair.0, Some(pair.1)));
            }
            _ => {
                let slot = op_resp_formals;
                op_resp_formals += 1;
                op_arg_slots.push((slot, None));
            }
        }
    }
    let all_quotients_used_in_op = quotient_formals
        .iter()
        .all(|&qf| op_q_pair_slots[qf].is_some());

    if resp_formal_count != expected_resp_formals
        && !(all_quotients_used_in_op && resp_formal_count == op_resp_formals)
    {
        return Err(invalid(
            "Quotient::lift congruence theorem formal count does not match the lifted signature",
        ));
    }

    let build_goal = |sig: &mut MathematicalSignature,
                      formal_count: usize,
                      left_args: &[Operand],
                      right_args: &[Operand]|
     -> TermHandle {
        let op_left_term = carrier.term(
            sig,
            &Operand::Apply(op_decl, left_args.to_vec()),
            formal_count,
        );
        let op_right_term = carrier.term(
            sig,
            &Operand::Apply(op_decl, right_args.to_vec()),
            formal_count,
        );
        match &ret_quotient {
            Some(ret_q) => {
                let shifted_ret_rel = shift(
                    &mut sig.arena,
                    ret_q.family.relation,
                    0,
                    formal_count as u32,
                );
                sig.arena
                    .apply_arguments(shifted_ret_rel, &[op_left_term, op_right_term])
            }
            None => sig.arena.insert(Term::Id {
                ty: ret_ty,
                left: op_left_term,
                right: op_right_term,
            }),
        }
    };

    let goal_matches_law = |sig: &mut MathematicalSignature, candidate_goal: TermHandle| -> bool {
        let Some(actual_goal) = sig
            .laws
            .iter()
            .find(|law| law.statement == respects_stmt)
            .map(|law| law.goal)
        else {
            return false;
        };
        if sig.arena.structurally_equal(actual_goal, candidate_goal) {
            return true;
        }
        let Some(kernel_ctx) = kernel_context_for_signature(sig, 0) else {
            return false;
        };
        let mut under = kernel_ctx;
        let resp_formals = sig
            .laws
            .iter()
            .find(|law| law.statement == respects_stmt)
            .map(|law| law.formals.clone())
            .unwrap_or_default();
        for formal in resp_formals {
            under = under.extend(formal);
        }
        let mut budget =
            mathematical_kernel::Budget::new(mathematical_kernel::DEFAULT_CONVERSION_STEPS);
        mathematical_kernel::infer_sort(&mut sig.arena, &under, candidate_goal, &mut budget)
            .and_then(|sort| {
                let univ = sig.arena.insert(Term::Sort(sort));
                mathematical_kernel::convertible(
                    &mut sig.arena,
                    &under,
                    actual_goal,
                    candidate_goal,
                    univ,
                    &mut budget,
                )
            })
            .unwrap_or(false)
    };

    let op_left_args_a: Vec<Operand> = op_arg_slots
        .iter()
        .map(|&(l, _)| Operand::Formal(l))
        .collect();
    let op_right_args_a: Vec<Operand> = op_arg_slots
        .iter()
        .map(|&(l, r)| Operand::Formal(r.unwrap_or(l)))
        .collect();

    let use_op_universal_respects = if resp_formal_count != expected_resp_formals {
        true
    } else if all_quotients_used_in_op && resp_formal_count == op_resp_formals {
        let goal_b = build_goal(
            signature,
            expected_resp_formals,
            &op_left_args,
            &op_right_args,
        );
        if goal_matches_law(signature, goal_b) {
            false
        } else {
            let goal_a = build_goal(
                signature,
                op_resp_formals,
                &op_left_args_a,
                &op_right_args_a,
            );
            goal_matches_law(signature, goal_a)
        }
    } else {
        false
    };

    let active_resp_formals = if use_op_universal_respects {
        op_resp_formals
    } else {
        expected_resp_formals
    };
    let active_left_args = if use_op_universal_respects {
        &op_left_args_a
    } else {
        &op_left_args
    };
    let active_right_args = if use_op_universal_respects {
        &op_right_args_a
    } else {
        &op_right_args
    };

    // Build expected relation premises directly from each quotient formal's stored relation term.
    let mut expected_rel_premises = Vec::with_capacity(quotient_formals.len());
    for &qf in &quotient_formals {
        let (left_slot, right_slot) = if use_op_universal_respects {
            op_q_pair_slots[qf].ok_or_else(|| invalid("missing quotient formal pair"))?
        } else {
            let (l, Some(r)) = resp_formal_slots[qf] else {
                return Err(invalid("missing quotient formal pair"));
            };
            (l, r)
        };
        let family = &lift_params[qf]
            .quotient
            .as_ref()
            .expect("quotient formal")
            .family;
        let left_var = signature
            .arena
            .insert(Term::Variable((active_resp_formals - 1 - left_slot) as u32));
        let right_var = signature.arena.insert(Term::Variable(
            (active_resp_formals - 1 - right_slot) as u32,
        ));
        let shifted_rel = shift(
            &mut signature.arena,
            family.relation,
            0,
            active_resp_formals as u32,
        );
        expected_rel_premises.push(
            signature
                .arena
                .apply_arguments(shifted_rel, &[left_var, right_var]),
        );
    }

    // Collect any `op_machine` `requires` preconditions instantiated at both left and right tuples.
    let active_binder_names: Vec<&str> = (0..active_resp_formals).map(|_| "_").collect();
    let mut expected_premises = expected_rel_premises.clone();
    let mut op_requires_count = 0usize;
    if let Some(op_facts) = proof_facts(syntax, op_machine, op_state) {
        let op_param_names: Vec<String> = op_params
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
        for &(ref kind, expr) in &op_facts {
            if *kind != CapabilityContractKind::Requires {
                continue;
            }
            op_requires_count += 1;
            for side_args in [active_left_args, active_right_args] {
                let side_bindings: Vec<(String, Value)> = op_param_names
                    .iter()
                    .zip(side_args.iter())
                    .map(|(name, op)| (name.clone(), Value::Term(op.clone())))
                    .collect();
                if let ExpressionNode::Call(call) = syntax.expressions.expression(expr)
                    && crate::side_table_lowering::contracts::is_identity(context, expr, call)
                    && let [left_arg, right_arg] =
                        syntax.expressions.expression_handles(call.arguments)
                {
                    let eq_decl = carrier_for(context, expr)
                        .and_then(|sym| {
                            if sym == carrier.symbol {
                                Some(carrier.data)
                            } else {
                                declare_record(context, carrier, signature, sym)
                            }
                        })
                        .unwrap_or(carrier.data);
                    let mut reader = Reader {
                        context,
                        carrier,
                        signature,
                        binders: active_binder_names.clone(),
                        applications: Vec::new(),
                        declared_functions: Vec::new(),
                        inline_reduce: true,
                    };
                    if let (Some(Value::Term(l_op)), Some(Value::Term(r_op))) = (
                        reader.proof_value(*left_arg, &side_bindings, 0),
                        reader.proof_value(*right_arg, &side_bindings, 0),
                    ) {
                        drop(reader);
                        expected_premises.push(carrier.equation_typed(
                            signature,
                            eq_decl,
                            &(l_op, r_op),
                            active_resp_formals,
                        ));
                    } else {
                        return Err(invalid(
                            "unsupported representative precondition in Quotient::lift",
                        ));
                    }
                } else if let ExpressionNode::Binary(comp) = syntax.expressions.expression(expr)
                    && comp.operator == BinaryOperator::Equal
                {
                    let mut reader = Reader {
                        context,
                        carrier,
                        signature,
                        binders: active_binder_names.clone(),
                        applications: Vec::new(),
                        declared_functions: Vec::new(),
                        inline_reduce: true,
                    };
                    if let (Some(Value::Term(l_op)), Some(Value::Term(r_op))) = (
                        reader.proof_value(comp.left, &side_bindings, 0),
                        reader.proof_value(comp.right, &side_bindings, 0),
                    ) {
                        drop(reader);
                        expected_premises.push(carrier.equation(
                            signature,
                            &(l_op, r_op),
                            active_resp_formals,
                        ));
                    } else {
                        return Err(invalid(
                            "unsupported representative precondition in Quotient::lift",
                        ));
                    }
                } else {
                    return Err(invalid(
                        "unsupported representative precondition in Quotient::lift",
                    ));
                }
            }
        }
    }

    // Build expected congruence goal directly from `ret_quotient` (or `Id ret_ty`)
    // and the exact mapped `active_left_args` / `active_right_args`.
    let expected_goal = build_goal(
        signature,
        active_resp_formals,
        active_left_args,
        active_right_args,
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

    // When `op_machine` has no extra un-bundled preconditions and `ret_ty` has
    // a checked set proof, emit a hoisted `QUOTIENT_LIFT` definition backed by
    // `respects_stmt` so point equations check against `op_decl` via `QUOTIENT_LIFT_BETA`.
    let Some(ret_set_proof) = ret_set_proof else {
        return Ok(None);
    };
    if op_requires_count > 0 {
        return Ok(None);
    }

    // Match `respects_stmt`'s premise order against `expected_rel_premises`.
    let law_premises = signature
        .laws
        .iter()
        .find(|law| law.statement == respects_stmt)
        .map(|law| law.premises.clone())
        .unwrap_or_default();
    if law_premises.len() != expected_rel_premises.len() {
        return Ok(None);
    }
    let mut premise_perm: Vec<usize> = Vec::with_capacity(law_premises.len());
    let mut used_expected = vec![false; expected_rel_premises.len()];
    if let Some(kernel_ctx) = kernel_context_for_signature(signature, 0) {
        let mut under = kernel_ctx;
        let resp_formals = signature
            .laws
            .iter()
            .find(|law| law.statement == respects_stmt)
            .map(|law| law.formals.clone())
            .unwrap_or_default();
        for formal in resp_formals {
            under = under.extend(formal);
        }
        let mut budget =
            mathematical_kernel::Budget::new(mathematical_kernel::DEFAULT_CONVERSION_STEPS);
        for &actual_prem in &law_premises {
            let mut matched = None;
            for (exp_idx, &exp_prem) in expected_rel_premises.iter().enumerate() {
                if used_expected[exp_idx] {
                    continue;
                }
                if signature.arena.structurally_equal(actual_prem, exp_prem) {
                    matched = Some(exp_idx);
                    break;
                }
                let ok = mathematical_kernel::infer_sort(
                    &mut signature.arena,
                    &under,
                    exp_prem,
                    &mut budget,
                )
                .and_then(|sort| {
                    let univ = signature.arena.insert(Term::Sort(sort));
                    mathematical_kernel::convertible(
                        &mut signature.arena,
                        &under,
                        actual_prem,
                        exp_prem,
                        univ,
                        &mut budget,
                    )
                })
                .unwrap_or(false);
                if ok {
                    matched = Some(exp_idx);
                    break;
                }
            }
            let Some(exp_idx) = matched else {
                // `respects_stmt` does not match the required relation premises;
                // Stage 06 will refuse `respects_stmt` via its `DeclaredLaw`.
                return Ok(None);
            };
            used_expected[exp_idx] = true;
            premise_perm.push(exp_idx);
        }
    } else {
        return Ok(None);
    }

    // Also verify `respects_stmt`'s goal matches `expected_goal` before emitting
    // the checked wrapper (otherwise Stage 06 refuses `respects_stmt` directly).
    if !goal_matches_law(signature, expected_goal) {
        return Ok(None);
    }

    // Emit checked wrapper `respects_decl` taking
    // `(a_0, b_0, ..., a_{k-1}, b_{k-1}, w_0, ..., w_{u-1}, r_0, ..., r_{k-1})`
    // and forwarding to `respects_stmt` in `respects_machine`'s exact formal and premise order.
    let k = quotient_formals.len();
    let u = non_quotient_formals.len();
    let total_val = 2 * k + u;
    let total_binders = total_val + k;
    let mut wrapper_domains = Vec::with_capacity(total_binders);
    for &qf in &quotient_formals {
        let c_ty = lift_params[qf]
            .quotient
            .as_ref()
            .expect("quotient formal")
            .family
            .carrier;
        wrapper_domains.push(c_ty);
        wrapper_domains.push(c_ty);
    }
    for &nf in &non_quotient_formals {
        wrapper_domains.push(lift_params[nf].domain);
    }
    for (j, &qf) in quotient_formals.iter().enumerate() {
        let rel = lift_params[qf]
            .quotient
            .as_ref()
            .expect("quotient formal")
            .family
            .relation;
        let depth_now = total_val + j;
        let a_var = signature
            .arena
            .insert(Term::Variable((depth_now - 1 - (2 * j)) as u32));
        let b_var = signature
            .arena
            .insert(Term::Variable((depth_now - 1 - (2 * j + 1)) as u32));
        let shifted_rel = shift(&mut signature.arena, rel, 0, depth_now as u32);
        wrapper_domains.push(
            signature
                .arena
                .apply_arguments(shifted_rel, &[a_var, b_var]),
        );
    }
    let left_q_slots: Vec<usize> = (0..k).map(|j| 2 * j).collect();
    let right_q_slots: Vec<usize> = (0..k).map(|j| 2 * j + 1).collect();
    let non_q_slots: Vec<usize> = (0..u).map(|nj| 2 * k + nj).collect();

    let mut stmt_args = Vec::with_capacity(active_resp_formals + k);
    if use_op_universal_respects {
        let mut emitted_q = vec![false; lift_params.len()];
        for template in &arg_templates {
            match *template {
                quotient_induct::LiftArgTemplate::QuotientFormal(qf) => {
                    if !emitted_q[qf] {
                        emitted_q[qf] = true;
                        let j = quotient_formals
                            .iter()
                            .position(|&idx| idx == qf)
                            .expect("quotient formal");
                        stmt_args.push(
                            signature
                                .arena
                                .insert(Term::Variable((total_binders - 1 - (2 * j)) as u32)),
                        );
                        stmt_args.push(
                            signature
                                .arena
                                .insert(Term::Variable((total_binders - 1 - (2 * j + 1)) as u32)),
                        );
                    }
                }
                _ => {
                    stmt_args.push(template.eval_term(
                        &mut signature.arena,
                        total_binders,
                        &quotient_formals,
                        &non_quotient_formals,
                        &left_q_slots,
                        &non_q_slots,
                    ));
                }
            }
        }
    } else {
        for spec in &lift_params {
            if let Some(j) = quotient_formals
                .iter()
                .position(|&qf| qf == spec.formal_index)
            {
                stmt_args.push(
                    signature
                        .arena
                        .insert(Term::Variable((total_binders - 1 - (2 * j)) as u32)),
                );
                stmt_args.push(
                    signature
                        .arena
                        .insert(Term::Variable((total_binders - 1 - (2 * j + 1)) as u32)),
                );
            } else {
                let nj = non_quotient_formals
                    .iter()
                    .position(|&nf| nf == spec.formal_index)
                    .expect("non-quotient formal");
                stmt_args.push(
                    signature
                        .arena
                        .insert(Term::Variable((total_binders - 1 - (2 * k + nj)) as u32)),
                );
            }
        }
    }
    for &exp_j in &premise_perm {
        stmt_args.push(signature.arena.insert(Term::Variable(
            (total_binders - 1 - (total_val + exp_j)) as u32,
        )));
    }
    let respects_const = signature.arena.insert(Term::Constant {
        declaration: respects_stmt,
        levels: Vec::new(),
    });
    let mut wrapper_body = signature.arena.apply_arguments(respects_const, &stmt_args);
    let op_const = signature.arena.insert(Term::Constant {
        declaration: op_decl,
        levels: Vec::new(),
    });
    let mut left_wrapper_args = Vec::with_capacity(arg_templates.len());
    let mut right_wrapper_args = Vec::with_capacity(arg_templates.len());
    for template in &arg_templates {
        left_wrapper_args.push(template.eval_term(
            &mut signature.arena,
            total_binders,
            &quotient_formals,
            &non_quotient_formals,
            &left_q_slots,
            &non_q_slots,
        ));
        right_wrapper_args.push(template.eval_term(
            &mut signature.arena,
            total_binders,
            &quotient_formals,
            &non_quotient_formals,
            &right_q_slots,
            &non_q_slots,
        ));
    }
    let w_op_left = signature
        .arena
        .apply_arguments(op_const, &left_wrapper_args);
    let w_op_right = signature
        .arena
        .apply_arguments(op_const, &right_wrapper_args);
    let mut wrapper_ty = match &ret_quotient {
        Some(ret_q) => {
            let shifted_ret_rel = shift(
                &mut signature.arena,
                ret_q.family.relation,
                0,
                total_binders as u32,
            );
            signature
                .arena
                .apply_arguments(shifted_ret_rel, &[w_op_left, w_op_right])
        }
        None => signature.arena.insert(Term::Id {
            ty: ret_ty,
            left: w_op_left,
            right: w_op_right,
        }),
    };
    for &domain in wrapper_domains.iter().rev() {
        wrapper_body = signature.arena.insert(Term::Lambda {
            domain,
            body: wrapper_body,
        });
        wrapper_ty = signature.arena.insert(Term::Pi {
            domain,
            codomain: wrapper_ty,
        });
    }
    let respects_wrapper_decl = signature.declarations.len() as u32;
    signature.entries.push(SignatureEntry {
        kind: SignatureEntryKind::Proof {
            machine: owner_handle,
        },
        name: format!("{}::respects", machine.name.as_str(syntax)).into_boxed_str(),
    });
    signature
        .declarations
        .push(Declaration::definition(0, wrapper_ty, wrapper_body));

    let lifted_decl = quotient_induct::emit_hoisted_lift_into_signature(
        signature,
        owner,
        machine.name.as_str(syntax),
        &lift_params,
        &quotient_formals,
        &non_quotient_formals,
        &arg_templates,
        op_const,
        respects_wrapper_decl,
        ret_ty,
        &ret_level,
        ret_set_proof,
        ret_quotient.as_ref(),
    );
    Ok(Some(lifted_decl))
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

    let invalid = || Unserved::Contract("unsupported recursive data law").at_machine(id);

    let carrier = Inductive::declare(context, symbol, signature).ok_or_else(invalid)?;
    if pointwise::handles(context, &facts) {
        return pointwise::append(context, &carrier, signature, machine, owner, state, &facts)
            .ok_or_else(invalid);
    }
    if quotient_lift_call(context, machine).is_some()
        && quotient_lift_recursive_carrier(context, machine) == Some(carrier.symbol)
    {
        ensure_lifted_quotient_function_for_carrier(
            context, &carrier, signature, machine, owner, id, fuel_ctx,
        )?;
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
        && terminal_dispatch_selection(syntax, syntax.items.statements(state.statements))
            .is_some_and(|selection| selection.subject.is_some() && selection.arms.len() > 1);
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
                let eq_decl = if let Some(sym) = carrier_for(context, expression) {
                    if sym == carrier.symbol {
                        carrier.data
                    } else if quotient_recursive_carrier_symbol(context, sym)
                        == Some(carrier.symbol)
                    {
                        ensure_quotient_declaration(context, &carrier, reader.signature, sym, id)?.0
                    } else {
                        declare_record(context, &carrier, reader.signature, sym)
                            .unwrap_or(carrier.data)
                    }
                } else {
                    carrier.data
                };
                let Some(Value::Term(left)) = reader.proof_value(*left_h, &bindings, 0) else {
                    return Err(invalid());
                };
                let Some(Value::Term(right)) = reader.proof_value(*right_h, &bindings, 0) else {
                    return Err(invalid());
                };
                LawClause::Equality(eq_decl, left, right)
            }
            ExpressionNode::Call(call)
                if crate::side_table_lowering::contracts::is_mere_call(
                    context, expression, call,
                ) =>
            {
                let [inner_h] = syntax.expressions.expression_handles(call.arguments) else {
                    return Err(invalid());
                };
                if let ExpressionNode::Call(inner_call) = syntax.expressions.expression(*inner_h) {
                    if crate::side_table_lowering::contracts::is_identity(
                        context, *inner_h, inner_call,
                    ) {
                        let [left_arg, right_arg] =
                            syntax.expressions.expression_handles(inner_call.arguments)
                        else {
                            return Err(invalid());
                        };
                        let Some(Value::Term(left)) = reader.proof_value(*left_arg, &bindings, 0)
                        else {
                            return Err(invalid());
                        };
                        let Some(Value::Term(right)) = reader.proof_value(*right_arg, &bindings, 0)
                        else {
                            return Err(invalid());
                        };
                        LawClause::IsMereEquality(left, right)
                    } else if let Some(rel_sym) =
                        call_target_machine_symbol(context, *inner_h, inner_call)
                        && context
                            .resolved
                            .mathematical_definitions
                            .iter()
                            .any(|(sym, _)| sym.raw() == rel_sym)
                    {
                        let static_args: &[syntax_trees::expression::StaticMachineArgument] =
                            if !inner_call.machine_arguments.is_empty() {
                                &inner_call.machine_arguments[..]
                            } else if inner_call.callee.is_valid()
                                && let ExpressionNode::Name {
                                    application: Some(app),
                                    ..
                                } = syntax.expressions.expression(inner_call.callee)
                            {
                                &app.arguments[..]
                            } else {
                                &[]
                            };
                        let wrapped_args: Vec<RelationArgRef<'_>> =
                            static_args.iter().map(RelationArgRef::Static).collect();
                        let (_, relation_term, _) = ensure_math_relation_declaration(
                            context,
                            &carrier,
                            reader.signature,
                            rel_sym,
                            &wrapped_args,
                            None,
                            id,
                        )?;
                        let mut arguments = Vec::new();
                        for &arg_h in syntax.expressions.expression_handles(inner_call.arguments) {
                            let Some(Value::Term(op)) = reader.proof_value(arg_h, &bindings, 0)
                            else {
                                return Err(invalid());
                            };
                            arguments.push(op);
                        }
                        // Ensure `scheme.box_prop` precedes this `IsMere(...)` law statement in `signature`.
                        let _ = reader.signature.ensure_quotient_scheme();
                        LawClause::IsMereRelationCall {
                            relation_term,
                            arguments,
                        }
                    } else {
                        return Err(invalid());
                    }
                } else {
                    return Err(invalid());
                }
            }
            ExpressionNode::Call(call) => {
                let rel_sym =
                    call_target_machine_symbol(context, expression, call).ok_or_else(invalid)?;
                if !context
                    .resolved
                    .mathematical_definitions
                    .iter()
                    .any(|(sym, _)| sym.raw() == rel_sym)
                {
                    return Err(invalid());
                }
                let static_args: &[syntax_trees::expression::StaticMachineArgument] =
                    if !call.machine_arguments.is_empty() {
                        &call.machine_arguments[..]
                    } else if call.callee.is_valid()
                        && let ExpressionNode::Name {
                            application: Some(app),
                            ..
                        } = syntax.expressions.expression(call.callee)
                    {
                        &app.arguments[..]
                    } else {
                        &[]
                    };
                let wrapped_args: Vec<RelationArgRef<'_>> =
                    static_args.iter().map(RelationArgRef::Static).collect();
                let (_, relation_term, _) = ensure_math_relation_declaration(
                    context,
                    &carrier,
                    reader.signature,
                    rel_sym,
                    &wrapped_args,
                    None,
                    id,
                )?;
                let mut arguments = Vec::new();
                for &arg_h in syntax.expressions.expression_handles(call.arguments) {
                    let Some(Value::Term(op)) = reader.proof_value(arg_h, &bindings, 0) else {
                        return Err(invalid());
                    };
                    arguments.push(op);
                }
                LawClause::RelationCall {
                    relation_term,
                    arguments,
                }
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
            // Overwritten per clause by `lower_fuel_law_goal`; avoid `Term::Dummy`,
            // which permanently disables hash-consing on `signature.arena`.
            goal: signature.arena.insert_two_zero(),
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
                LawClause::RelationCall {
                    relation_term,
                    arguments,
                } => {
                    let arg_terms: Vec<TermHandle> = arguments
                        .iter()
                        .map(|op| carrier.term(signature, op, count))
                        .collect();
                    let shifted_rel = shift(&mut signature.arena, *relation_term, 0, count as u32);
                    Ok(signature.arena.apply_arguments(shifted_rel, &arg_terms))
                }
                LawClause::IsMereRelationCall {
                    relation_term,
                    arguments,
                } => {
                    let arg_terms: Vec<TermHandle> = arguments
                        .iter()
                        .map(|op| carrier.term(signature, op, count))
                        .collect();
                    let shifted_rel = shift(&mut signature.arena, *relation_term, 0, count as u32);
                    let prop = signature.arena.apply_arguments(shifted_rel, &arg_terms);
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
        register_law_operand_licenses(
            signature,
            &law_keys,
            &function_conformance_keys,
            position,
            proposition,
        );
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
        let call = syntax.expressions.call_if_present(expression)?;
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
            && target_state.return_type.is_valid()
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
            let call = syntax.expressions.call_if_present(expression)?;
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

#[cfg(test)]
mod quotient_lifetime_tests {
    use super::verify_quotient_trait_lifetimes;
    use syntax_trees::SyntaxTrees;
    use syntax_trees::identifier::Identifier;
    use syntax_trees::item::ConformanceItem;

    fn make_conformance(
        lifetime_parameters: &[&str],
        trait_lifetime_arguments: &[&str],
    ) -> ConformanceItem {
        ConformanceItem {
            is_public: false,
            lifetime_parameters: lifetime_parameters
                .iter()
                .copied()
                .map(Identifier::generated)
                .collect(),
            type_parameters: arena::HandleSpan::empty(),
            trait_name: Identifier::generated("LifetimeEquivalence"),
            trait_lifetime_arguments: trait_lifetime_arguments
                .iter()
                .copied()
                .map(Identifier::generated)
                .collect(),
            trait_arguments: arena::HandleSpan::empty(),
            alias: Some(Identifier::generated("Laws")),
            members: arena::HandleSpan::empty(),
        }
    }

    #[test]
    fn quotient_trait_lifetimes_match_bound_positions_and_reject_mismatches() {
        let syntax = SyntaxTrees::default();
        let owner_single = [Identifier::generated("a")];
        let owner_pair = [Identifier::generated("a"), Identifier::generated("b")];
        let selected_a = [Identifier::generated("a")];
        let selected_b = [Identifier::generated("b")];

        // Positive: bound lifetime position matches even across renamed binders (`'a` <-> `'x`).
        let matching_renamed = make_conformance(&["x"], &["x"]);
        assert!(verify_quotient_trait_lifetimes(
            &syntax,
            &matching_renamed,
            &owner_single,
            &selected_a,
        ));

        // Negative twin 1: lifetime mismatch (`'a` at position 0 vs `'b` at position 1).
        let mismatched_position = make_conformance(&["a", "b"], &["b"]);
        assert!(!verify_quotient_trait_lifetimes(
            &syntax,
            &mismatched_position,
            &owner_pair,
            &selected_a,
        ));

        // Positive twin for position 1 (`'b` <-> `'b`).
        assert!(verify_quotient_trait_lifetimes(
            &syntax,
            &mismatched_position,
            &owner_pair,
            &selected_b,
        ));

        // Negative twin 2: arity mismatch (selection supplies `'a`, conformance is lifetime-free).
        let lifetime_free = make_conformance(&[], &[]);
        assert!(!verify_quotient_trait_lifetimes(
            &syntax,
            &lifetime_free,
            &owner_single,
            &selected_a,
        ));

        // Negative twin 3: unbound concrete lifetime mismatch (`'a` vs `'b`).
        let unbound_b = make_conformance(&[], &["b"]);
        assert!(!verify_quotient_trait_lifetimes(
            &syntax,
            &unbound_b,
            &owner_single,
            &selected_a,
        ));
    }
}
