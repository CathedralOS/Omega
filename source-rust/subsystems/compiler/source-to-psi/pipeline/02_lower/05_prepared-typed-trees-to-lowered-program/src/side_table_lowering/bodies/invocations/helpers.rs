// Support for `bodies`: shared lowering helpers for user measures, ranking
// distances, default collection contracts, literal conversions, borrowed-local
// scanning, and binding-span recording.

use super::*;

pub(super) fn lower_user_measure_ranking(
    lowerer: &mut BodyLowerer<'_, '_>,
    ranking_view: arena::HandleSpan<syntax_trees::identifier::Identifier>,
    subject_handle: ExpressionHandle,
) -> Checked<Option<Vec<Expression>>> {
    let syntax = lowerer.context.syntax;
    let view_members = syntax.items.identifier_path_members(ranking_view);
    if view_members.is_empty() {
        return Ok(None);
    }
    let measure_def = syntax.root_items().find_map(|item| {
        let syntax_trees::declarations::Item::Measure(measure) = item else {
            return None;
        };
        let measure_members = syntax.items.identifier_path_members(measure.name);
        let matches_path = measure_members.len() == view_members.len()
            && measure_members
                .iter()
                .zip(view_members.iter())
                .all(|(left, right)| left.as_str(syntax) == right.as_str(syntax));
        matches_path.then(|| measure.clone())
    });
    let Some(measure_def) = measure_def else {
        return Ok(None);
    };
    let body_exprs: Vec<ExpressionHandle> = lowerer
        .context
        .syntax
        .expressions
        .expression_handles(measure_def.body)
        .to_vec();
    if measure_def.lexicographic {
        let subject = lowerer.lower_expression(subject_handle)?;
        let unsupported = || {
            refuse(
                lowerer.machine_id,
                Construct::Machine,
                Unserved::Expression("lexicographic measure requires named scalar fields"),
            )
        };
        let Some(ValueType::Record(record, _, _)) = subject.result else {
            return Err(unsupported());
        };
        let metadata = lowerer
            .context
            .record_metadata_for(record)
            .ok_or_else(unsupported)?;
        let fields = lowerer
            .context
            .records
            .get(record)
            .ok_or_else(unsupported)?
            .fields();
        let mut measures = Vec::with_capacity(body_exprs.len());
        for component in body_exprs {
            let ExpressionNode::Name { members, .. } =
                lowerer.context.syntax.expressions.expression(component)
            else {
                return Err(unsupported());
            };
            let [name] = lowerer
                .context
                .syntax
                .expressions
                .identifier_path_members(*members)
            else {
                return Err(unsupported());
            };
            let field = metadata
                .field_names
                .iter()
                .position(|field| field.as_ref() == name.as_str(lowerer.context.syntax))
                .ok_or_else(unsupported)?;
            let result = fields.get(field).ok_or_else(unsupported)?.value_type;
            measures.push(Expression {
                call_context: None,
                source: subject.source,
                result: Some(result),
                kind: ExpressionKind::Field {
                    base: std::sync::Arc::new(subject.clone()),
                    field,
                },
            });
        }
        if measures.is_empty() {
            return Err(unsupported());
        }
        return Ok(Some(measures));
    }
    let [body_expr] = body_exprs.as_slice() else {
        return Ok(None);
    };
    let ExpressionNode::Call(call) = lowerer
        .context
        .syntax
        .expressions
        .expression(*body_expr)
        .clone()
    else {
        return Ok(None);
    };
    let param_name = lowerer
        .context
        .syntax
        .items
        .state_parameter(measure_def.parameter)
        .name
        .as_str(lowerer.context.syntax)
        .to_owned();
    let call_args: Vec<ExpressionHandle> = lowerer
        .context
        .syntax
        .expressions
        .expression_handles(call.arguments)
        .to_vec();
    if call_args.len() != 1 {
        return Ok(None);
    }
    let passes_param = matches!(
        lowerer.context.syntax.expressions.expression(call_args[0]),
        ExpressionNode::Name { members, .. }
            if lowerer
                .context
                .syntax
                .expressions
                .identifier_path_members(*members)
                .last()
                .is_some_and(|ident| ident.as_str(lowerer.context.syntax) == param_name)
    );
    if !passes_param {
        return Ok(None);
    }
    let Some(callee_id) = lowerer.context.resolve_call_machine(
        lowerer.source,
        lowerer.active_spec,
        *body_expr,
        call.callee,
    ) else {
        return Ok(None);
    };
    let subject_expr = lowerer.lower_expression(subject_handle)?;
    let source = subject_expr.source;
    let callee_result = lowerer.signatures.get(callee_id).and_then(|sig| sig.result);
    Ok(Some(vec![Expression {
        call_context: None,
        source,
        kind: ExpressionKind::Call {
            callee: CallTarget::Machine(callee_id),
            arguments: std::sync::Arc::from([subject_expr]),
            proof_arguments: std::sync::Arc::from([]),
            required_contract: None,
            static_reach_binding: None,
            static_reach_arguments: std::sync::Arc::from([]),
            forwarded_binders: std::sync::Arc::from([]),
            designated: None,
        },
        result: callee_result,
    }]))
}

pub(super) fn ranking_distance(lower: Expression, upper: Expression) -> Expression {
    let result = lower
        .result
        .and_then(ValueType::scalar)
        .map(ValueType::plain);
    let source = lower.source;
    Expression {
        call_context: None,
        source,
        kind: ExpressionKind::Strict {
            operation: Strict::Subtract,
            policy: Some(Policy::Saturating),
            left: std::sync::Arc::new(upper),
            right: std::sync::Arc::new(lower),
        },
        result,
    }
}

pub(super) fn conjoin_optional_expr(
    left: Option<Expression>,
    right: Option<Expression>,
    origin: SourceOrigin,
) -> Option<Expression> {
    match (left, right) {
        (None, other) | (other, None) => other,
        (Some(lhs), Some(rhs)) => Some(Expression {
            call_context: None,
            kind: ExpressionKind::ShortCircuit {
                conjunction: true,
                left: std::sync::Arc::new(lhs),
                right: std::sync::Arc::new(rhs),
            },
            result: Some(ValueType::plain(ScalarType::Boolean)),
            source: origin,
        }),
    }
}

pub(super) fn wrap_target_with_bindings(
    bindings: Vec<Statement>,
    target: Target,
    origin: SourceOrigin,
) -> Target {
    if bindings.is_empty() {
        return target;
    }
    match target {
        Target::Value(value_expr) => {
            let result = value_expr.result;
            Target::Value(Expression {
                call_context: None,
                kind: ExpressionKind::Block {
                    statements: std::sync::Arc::from(bindings),
                    value: Some(std::sync::Arc::new(value_expr)),
                },
                result,
                source: origin,
            })
        }
        Target::Unit => Target::Value(Expression {
            call_context: None,
            kind: ExpressionKind::Block {
                statements: std::sync::Arc::from(bindings),
                value: None,
            },
            result: None,
            source: origin,
        }),
        Target::Crash(cause) => Target::Crash(cause),
        Target::AssemblyReturn(view, expr) => Target::AssemblyReturn(view, expr),
    }
}

pub(super) fn extract_call_path(
    context: &SideTableContext<'_>,
    receiver: ExpressionHandle,
    target_name: &str,
) -> String {
    if semantic_vocabulary::SourceLocator::parse(target_name)
        .is_some_and(|locator| locator.alias.is_some())
    {
        return target_name.to_owned();
    }
    if receiver.is_valid()
        && let ExpressionNode::Name { members, .. } =
            context.syntax.expressions.expression(receiver)
        && let Some(first) = context
            .syntax
            .expressions
            .identifier_path_members(*members)
            .first()
    {
        return first.as_str(context.syntax).to_owned();
    }
    target_name.to_owned()
}

pub(super) fn element_value_type_for_record(
    context: &SideTableContext<'_>,
    element_record: semantic_vocabulary::StructuralTypeId,
    qualification: crate::body::Qualification,
) -> Option<ValueType> {
    let row = context.records.get(element_record)?;
    match row.shape {
        StorageShape::PrimitiveScalar {
            scalar_type,
            qualification: elem_qual,
        } => {
            let effective_qual = if qualification.is_none() {
                elem_qual
            } else {
                qualification
            };
            Some(ValueType::Scalar(scalar_type, effective_qual))
        }
        _ => Some(ValueType::Record(
            element_record,
            qualification,
            crate::body::Regions::NONE,
        )),
    }
}

pub(super) fn reference_lifetime_name(
    syntax: &syntax_trees::SyntaxTrees,
    reference: syntax_trees::types::TypeReferenceHandle,
) -> Option<String> {
    if !reference.is_valid() {
        return None;
    }
    match syntax.type_references.type_reference(reference) {
        syntax_trees::types::TypeReferenceNode::Reference {
            lifetime: Some(life),
            ..
        } => Some(life.as_str(syntax).to_owned()),
        _ => None,
    }
}

pub(super) fn default_index_contract(primitive: CollectionPrimitive) -> CollectionContract {
    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
    let u64_scalar = ScalarType::Integer(u64_ty);
    CollectionContract {
        primitive,
        requires: std::sync::Arc::from([Proposition::LessThan(
            ScalarTerm::value(ValueId::new(1).expect("val1"), u64_scalar),
            ScalarTerm::ViewExtent {
                root: PlaceId::new(1).expect("place1"),
                path: Vec::new(),
                scalar_type: u64_ty,
            },
        )]),
        ensures: std::sync::Arc::from([]),
        extent: None,
    }
}

pub(super) fn default_range_contract() -> CollectionContract {
    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
    let u64_scalar = ScalarType::Integer(u64_ty);
    CollectionContract {
        primitive: CollectionPrimitive::Range,
        requires: std::sync::Arc::from([Proposition::Conjunction(vec![
            Proposition::LessOrEqual(
                ScalarTerm::value(ValueId::new(1).expect("val1"), u64_scalar),
                ScalarTerm::value(ValueId::new(2).expect("val2"), u64_scalar),
            ),
            Proposition::LessOrEqual(
                ScalarTerm::value(ValueId::new(2).expect("val2"), u64_scalar),
                ScalarTerm::ViewExtent {
                    root: PlaceId::new(1).expect("place1"),
                    path: Vec::new(),
                    scalar_type: u64_ty,
                },
            ),
        ])]),
        ensures: std::sync::Arc::from([]),
        extent: None,
    }
}

pub(super) fn lower_crash_cause(cause: SyntaxCrashCause) -> CrashCause {
    match cause {
        SyntaxCrashCause::Trap => CrashCause::Trap,
        SyntaxCrashCause::Abort => CrashCause::Abort,
    }
}

pub(in super::super) fn lower_binary_operator(operator: BinaryOperator) -> Strict {
    match operator {
        BinaryOperator::Add => Strict::Add,
        BinaryOperator::Subtract => Strict::Subtract,
        BinaryOperator::Multiply => Strict::Multiply,
        BinaryOperator::Divide => Strict::Divide,
        BinaryOperator::Modulo => Strict::Remainder,
        BinaryOperator::ShiftLeft => Strict::ShiftLeft,
        BinaryOperator::ShiftRight => Strict::ShiftRight,
        BinaryOperator::BitwiseAnd => Strict::BitwiseAnd,
        BinaryOperator::BitwiseOr => Strict::BitwiseOr,
        BinaryOperator::BitwiseXor => Strict::BitwiseXor,
        BinaryOperator::Equal => Strict::Equal,
        BinaryOperator::NotEqual => Strict::NotEqual,
        BinaryOperator::Less => Strict::Less,
        BinaryOperator::LessOrEqual => Strict::LessOrEqual,
        BinaryOperator::Greater => Strict::Greater,
        BinaryOperator::GreaterOrEqual => Strict::GreaterOrEqual,
        BinaryOperator::And | BinaryOperator::Or => unreachable!("short-circuit handled above"),
    }
}

pub(super) fn builtin_integer_bound_expression(
    type_name: &str,
    bound_name: &str,
    result_type: Option<ValueType>,
    source: SourceOrigin,
) -> Option<Expression> {
    let (sign, bits, raw_val): (IntegerSign, u16, i128) = match (type_name, bound_name) {
        ("u8", "MIN") => (IntegerSign::Unsigned, 8, 0),
        ("u8", "MAX") => (IntegerSign::Unsigned, 8, u8::MAX as i128),
        ("u16", "MIN") => (IntegerSign::Unsigned, 16, 0),
        ("u16", "MAX") => (IntegerSign::Unsigned, 16, u16::MAX as i128),
        ("u32", "MIN") => (IntegerSign::Unsigned, 32, 0),
        ("u32", "MAX") => (IntegerSign::Unsigned, 32, u32::MAX as i128),
        ("u64", "MIN") => (IntegerSign::Unsigned, 64, 0),
        ("u64", "MAX") => (IntegerSign::Unsigned, 64, u64::MAX as i128),
        ("i8", "MIN") => (IntegerSign::Signed, 8, i8::MIN as i128),
        ("i8", "MAX") => (IntegerSign::Signed, 8, i8::MAX as i128),
        ("i16", "MIN") => (IntegerSign::Signed, 16, i16::MIN as i128),
        ("i16", "MAX") => (IntegerSign::Signed, 16, i16::MAX as i128),
        ("i32", "MIN") => (IntegerSign::Signed, 32, i32::MIN as i128),
        ("i32", "MAX") => (IntegerSign::Signed, 32, i32::MAX as i128),
        ("i64", "MIN") => (IntegerSign::Signed, 64, i64::MIN as i128),
        ("i64", "MAX") => (IntegerSign::Signed, 64, i64::MAX as i128),
        _ => return None,
    };
    let int_ty = match result_type.and_then(ValueType::scalar) {
        Some(ScalarType::Integer(ty)) => ty,
        _ => IntegerType::new(sign, bits).ok()?,
    };
    let integer_val = if int_ty.sign() == IntegerSign::Signed {
        IntegerValue::Signed(raw_val)
    } else {
        IntegerValue::Unsigned(raw_val as u128)
    };
    Some(Expression {
        call_context: None,
        kind: ExpressionKind::Integer(integer_val),
        result: Some(result_type.unwrap_or_else(|| ValueType::plain(ScalarType::Integer(int_ty)))),
        source,
    })
}

pub(super) fn float_value_from_integer_literal(
    literal: &numeric_literals::IntegerLiteral,
    format: IeeeFloatFormat,
) -> Option<semantic_vocabulary::IeeeFloatValue> {
    use semantic_vocabulary::IeeeFloatValue;
    if let Some(signed) = literal.decimal_value_i128() {
        return Some(match format {
            IeeeFloatFormat::Binary32 => IeeeFloatValue::Binary32((signed as f32).to_bits()),
            IeeeFloatFormat::Binary64 => IeeeFloatValue::Binary64((signed as f64).to_bits()),
        });
    }
    if !literal.is_negative()
        && let Some(unsigned) = literal.magnitude_u128()
    {
        return Some(match format {
            IeeeFloatFormat::Binary32 => IeeeFloatValue::Binary32((unsigned as f32).to_bits()),
            IeeeFloatFormat::Binary64 => IeeeFloatValue::Binary64((unsigned as f64).to_bits()),
        });
    }
    None
}

pub(super) fn integer_value_from_literal(
    literal: &numeric_literals::IntegerLiteral,
    value_type: ValueType,
) -> Option<IntegerValue> {
    let is_signed = value_type
        .scalar()
        .and_then(|scalar| scalar.as_integer())
        .is_some_and(|int_type| int_type.sign() == IntegerSign::Signed);
    let magnitude = literal.magnitude_u128()?;
    if is_signed {
        let signed = if literal.is_negative() {
            if magnitude == (1_u128 << 127) {
                i128::MIN
            } else {
                i128::try_from(magnitude).ok()?.checked_neg()?
            }
        } else {
            i128::try_from(magnitude).ok()?
        };
        Some(IntegerValue::Signed(signed))
    } else if literal.is_negative() {
        None
    } else {
        Some(IntegerValue::Unsigned(magnitude))
    }
}

pub(super) fn collect_borrowed_local_names<'ctx>(
    context: &SideTableContext<'ctx>,
    statements: &[StatementHandle],
) -> Vec<&'ctx str> {
    let mut borrowed = Vec::new();
    for &statement_handle in statements {
        collect_borrowed_names_in_statement(context, statement_handle, &mut borrowed);
    }
    borrowed
}

pub(super) fn collect_borrowed_names_in_statement<'ctx>(
    context: &SideTableContext<'ctx>,
    statement_handle: StatementHandle,
    out: &mut Vec<&'ctx str>,
) {
    let syntax = context.syntax;
    if !statement_handle.is_valid() {
        return;
    }
    match syntax.statements.statement(statement_handle) {
        StatementNode::LocalData(local_handle) => {
            collect_borrowed_names_in_expr(
                context,
                syntax.statements.local_data(*local_handle).initial_value,
                out,
            );
        }
        StatementNode::Assignment(assignment) => {
            collect_borrowed_names_in_expr(context, assignment.target, out);
            collect_borrowed_names_in_expr(context, assignment.value, out);
        }
        StatementNode::Call(call) => {
            collect_borrowed_names_in_expr(context, call.expression, out);
        }
        StatementNode::ProofOutputBindingStatement(proof_stmt) => {
            collect_borrowed_names_in_expr(context, proof_stmt.call, out);
        }
        StatementNode::Expression(expr_handle) => {
            collect_borrowed_names_in_expr(context, *expr_handle, out);
        }
        StatementNode::Transition(transition_handle) => {
            let transition = syntax.statements.transition(*transition_handle);
            if let TransitionGuardNode::When(expr) = transition.guard {
                collect_borrowed_names_in_expr(context, expr, out);
            }
            collect_borrowed_names_in_transition_target(context, transition.target, out);
        }
        StatementNode::Dispatch(dispatch_handle) => {
            let dispatch = syntax.statements.dispatch(*dispatch_handle);
            for &subject in syntax.statements.expression_handles(dispatch.subjects) {
                collect_borrowed_names_in_expr(context, subject, out);
            }
            for arm in dispatch.arms.iter() {
                if let TransitionGuardNode::When(expr) = arm.guard {
                    collect_borrowed_names_in_expr(context, expr, out);
                }
                collect_borrowed_names_in_transition_target(context, arm.target, out);
            }
        }
        _ => {}
    }
}

pub(super) fn collect_borrowed_names_in_transition_target<'ctx>(
    context: &SideTableContext<'ctx>,
    target_handle: Handle<TransitionTargetNode>,
    out: &mut Vec<&'ctx str>,
) {
    let syntax = context.syntax;
    if !target_handle.is_valid() {
        return;
    }
    let target = syntax.statements.transition_target(target_handle);
    if let Some(expr) = target.expression() {
        collect_borrowed_names_in_expr(context, expr, out);
    }
}

pub(super) fn collect_borrowed_names_in_expr<'ctx>(
    context: &SideTableContext<'ctx>,
    expr_handle: ExpressionHandle,
    out: &mut Vec<&'ctx str>,
) {
    let syntax = context.syntax;
    if !expr_handle.is_valid() {
        return;
    }
    let node = syntax.expressions.expression(expr_handle);
    let location = match node {
        ExpressionNode::Borrow(borrow) => Some(borrow.target),
        ExpressionNode::Call(call) => {
            super::super::storage_location_operand(context, expr_handle, call)
                .map(|(_, place)| place)
        }
        _ => None,
    };
    if let Some(mut root) = location {
        while root.is_valid() {
            match syntax.expressions.expression(root) {
                ExpressionNode::Name { members, .. } => {
                    let idents = syntax.expressions.identifier_path_members(*members);
                    if idents.len() == 1 {
                        let name = idents[0].as_str(syntax);
                        if !out.contains(&name) {
                            out.push(name);
                        }
                    }
                    break;
                }
                ExpressionNode::Indexed(index) => root = index.collection,
                ExpressionNode::Member(member_handle) => {
                    root = syntax.expressions.member(*member_handle).receiver
                }
                _ => break,
            }
        }
    }
    match node {
        ExpressionNode::Borrow(borrow) => {
            collect_borrowed_names_in_expr(context, borrow.target, out);
        }
        ExpressionNode::Binary(bin) => {
            collect_borrowed_names_in_expr(context, bin.left, out);
            collect_borrowed_names_in_expr(context, bin.right, out);
        }
        ExpressionNode::Unary(unary) => {
            collect_borrowed_names_in_expr(context, unary.operand, out);
        }
        ExpressionNode::Cast(cast_handle) => {
            collect_borrowed_names_in_expr(
                context,
                syntax.expressions.cast(*cast_handle).value,
                out,
            );
        }
        ExpressionNode::Call(call) => {
            collect_borrowed_names_in_expr(context, call.receiver, out);
            collect_borrowed_names_in_expr(context, call.callee, out);
            for &arg in syntax.expressions.expression_handles(call.arguments) {
                collect_borrowed_names_in_expr(context, arg, out);
            }
        }
        ExpressionNode::Member(member_handle) => {
            collect_borrowed_names_in_expr(
                context,
                syntax.expressions.member(*member_handle).receiver,
                out,
            );
        }
        ExpressionNode::Indexed(indexed) => {
            collect_borrowed_names_in_expr(context, indexed.collection, out);
            collect_borrowed_names_in_expr(context, indexed.index, out);
        }
        ExpressionNode::ArrayLiteral(elements) => {
            for &elem in syntax.expressions.expression_handles(*elements) {
                collect_borrowed_names_in_expr(context, elem, out);
            }
        }
        ExpressionNode::StructLiteral(lit_handle) => {
            let lit = syntax.expressions.struct_literal(*lit_handle);
            for field in syntax.expressions.struct_fields(lit.fields) {
                collect_borrowed_names_in_expr(context, field.value, out);
            }
        }
        ExpressionNode::Block(block) => {
            for &stmt in syntax.statements.block_statements(block.statements) {
                collect_borrowed_names_in_statement(context, stmt, out);
            }
            collect_borrowed_names_in_expr(context, block.tail, out);
        }
        ExpressionNode::Match(match_expr) => {
            for &capture_handle in syntax.expressions.match_captures(*match_expr) {
                let capture = syntax.expressions.match_subject(capture_handle);
                collect_borrowed_names_in_expr(context, capture.subject, out);
            }
            for arm in syntax.expressions.match_arms(match_expr.arms) {
                collect_borrowed_names_in_expr(context, arm.value, out);
            }
        }
        ExpressionNode::Membership(membership_handle) => {
            collect_borrowed_names_in_expr(
                context,
                syntax.expressions.membership(*membership_handle).value,
                out,
            );
        }
        ExpressionNode::Range(range) => {
            collect_borrowed_names_in_expr(context, range.start, out);
            collect_borrowed_names_in_expr(context, range.end, out);
        }
        _ => {}
    }
}

// Guards and bindings read the exact subject evaluated by the match, even
// when evaluating the source expression again would select another place.
pub(super) fn saved_match_subject(operand: &MatchOperand) -> Expression {
    Expression {
        call_context: None,
        kind: ExpressionKind::SavedSubject(operand.capture),
        result: operand.value.result,
        source: operand.value.source,
    }
}

pub(super) fn is_place_expression(expression: &Expression) -> bool {
    match &expression.kind {
        ExpressionKind::Slot(_) => true,
        ExpressionKind::Field { base, .. }
        | ExpressionKind::Payload { base, .. }
        | ExpressionKind::Index { base, .. } => is_place_expression(base),
        _ => false,
    }
}

pub(super) fn is_addressable_place_expression(expression: &Expression) -> bool {
    match &expression.kind {
        ExpressionKind::Slot(_) | ExpressionKind::Referent(_) | ExpressionKind::SavedSubject(_) => {
            true
        }
        ExpressionKind::Field { base, .. }
        | ExpressionKind::Payload { base, .. }
        | ExpressionKind::Index { base, .. }
        | ExpressionKind::ByteElement { base, .. } => is_addressable_place_expression(base),
        _ => false,
    }
}

pub(super) fn record_statement_bindings(
    statement: &Statement,
    slot_names: &[String],
    names: &mut crate::MachineNames,
) {
    match statement {
        Statement::Observe { slot, value, .. } | Statement::Bind { slot, value } => {
            if let Some(name) = slot_names.get(*slot)
                && !name.is_empty()
            {
                let binder = names.intern_local_binder(name);
                record_expression_binding_spans(value, binder, names);
            }
        }
        Statement::Arm { target, .. } => record_target_binding_spans(target, names),
        Statement::Dispatch { arms, default, .. } => {
            for (_, target, _) in arms.iter() {
                record_target_binding_spans(target, names);
            }
            if let Some((target, _)) = default {
                record_target_binding_spans(target, names);
            }
        }
        Statement::AssemblyRegister { .. }
        | Statement::AssemblyAdjacent { .. }
        | Statement::AssemblyGraph { .. }
        | Statement::RegisterAccess { .. }
        | Statement::GlobalDescriptorTable { .. }
        | Statement::FxState { .. }
        | Statement::PrivilegeExit { .. }
        | Statement::CaptureReference { .. }
        | Statement::Decompose { .. }
        | Statement::ProveCase { .. }
        | Statement::Declare { .. }
        | Statement::Witness { .. }
        | Statement::Store { .. }
        | Statement::Evaluate { .. } => {}
    }
}

pub(super) fn record_value_exits(
    statement: &Statement,
    exits: &mut Vec<(source_text::SourceSpan, usize)>,
) {
    let arms: Vec<(&Target, SourceOrigin)> = match statement {
        Statement::Arm { target, source, .. } => vec![(target, *source)],
        Statement::Dispatch { arms, default, .. } => arms
            .iter()
            .map(|(_, target, source)| (target, *source))
            .chain(default.iter().map(|(target, source)| (target, *source)))
            .collect(),
        _ => Vec::new(),
    };
    for (target, arm) in arms {
        let (Target::Value(value) | Target::AssemblyReturn(_, value), Some(arm)) =
            (target, arm.span())
        else {
            continue;
        };
        let Some(span) = value.source.span() else {
            continue;
        };
        let position = exits
            .iter()
            .find(|(exit, _)| *exit == arm)
            .map(|(_, position)| *position);
        if let Some(position) = position {
            exits.push((span, position));
        }
    }
}

pub(super) fn record_target_binding_spans(target: &Target, names: &mut crate::MachineNames) {
    if let Target::Value(value) | Target::AssemblyReturn(_, value) = target {
        record_expression_binding_spans(
            value,
            terminal_check_tables::names::BinderRef::ReturnValue,
            names,
        );
    }
}

pub(super) fn record_expression_binding_spans(
    expression: &Expression,
    binder: terminal_check_tables::names::BinderRef,
    out: &mut crate::MachineNames,
) {
    if let Some(span) = expression.source.span() {
        out.push_binding(span, binder);
    }
    match &expression.kind {
        ExpressionKind::TheoremApplication { arguments, .. }
        | ExpressionKind::Applied { arguments, .. } => {
            for argument in arguments.iter() {
                record_expression_binding_spans(argument, binder, out);
            }
        }
        ExpressionKind::Atomic(operation) => {
            for operand in operation.inputs() {
                record_expression_binding_spans(operand, binder, out);
            }
        }
        ExpressionKind::RegisterAccess { inputs, .. } => {
            for input in inputs.iter() {
                record_expression_binding_spans(input, binder, out);
            }
        }
        ExpressionKind::DescriptorControl(operation) => {
            for (input, _) in operation.inputs() {
                record_expression_binding_spans(input, binder, out);
            }
        }
        ExpressionKind::SavedSubject(_)
        | ExpressionKind::Integer(_)
        | ExpressionKind::WideInteger(_)
        | ExpressionKind::Float(_)
        | ExpressionKind::ErasedApplication(_)
        | ExpressionKind::ScalarApplication { .. }
        | ExpressionKind::ByteLiteral(_)
        | ExpressionKind::MachineValue { .. }
        | ExpressionKind::NativeCodeLayout { .. }
        | ExpressionKind::MachineAddress { .. }
        | ExpressionKind::Zero
        | ExpressionKind::CpuSupports(_)
        | ExpressionKind::Boolean(_)
        | ExpressionKind::Slot(_) => {}
        ExpressionKind::CpuHint {
            operands: elements, ..
        }
        | ExpressionKind::PackedInteger {
            operands: elements, ..
        }
        | ExpressionKind::Array { elements } => {
            for element in elements.iter() {
                record_expression_binding_spans(element, binder, out);
            }
        }
        ExpressionKind::CollectionSubslice {
            base, start, end, ..
        } => {
            for operand in std::iter::once(base.as_ref())
                .chain(start.as_deref())
                .chain(end.as_deref())
            {
                record_expression_binding_spans(operand, binder, out);
            }
        }
        ExpressionKind::Index { base, index, .. }
        | ExpressionKind::ByteElement { base, index, .. }
        | ExpressionKind::ByteWordLoad { base, index, .. } => {
            record_expression_binding_spans(base, binder, out);
            record_expression_binding_spans(index, binder, out);
        }
        ExpressionKind::ByteWordStore {
            base, index, value, ..
        } => {
            record_expression_binding_spans(base, binder, out);
            record_expression_binding_spans(index, binder, out);
            record_expression_binding_spans(value, binder, out);
        }
        ExpressionKind::Record { fields, .. } | ExpressionKind::Case { fields, .. } => {
            for (_, field) in fields.iter() {
                record_expression_binding_spans(field, binder, out);
            }
        }
        ExpressionKind::Field { base, .. }
        | ExpressionKind::Payload { base, .. }
        | ExpressionKind::CollectionView { base, .. }
        | ExpressionKind::CollectionFixedArray { base, .. }
        | ExpressionKind::StorageLocation { place: base, .. }
        | ExpressionKind::CollectionMeasure { base, .. }
        | ExpressionKind::ByteSequencePredicate { base, .. } => {
            record_expression_binding_spans(base, binder, out);
        }
        ExpressionKind::IsCase { subject, .. }
        | ExpressionKind::IntegerBitOp {
            operand: subject, ..
        } => record_expression_binding_spans(subject, binder, out),
        ExpressionKind::Block { value, .. } => {
            if let Some(value) = value {
                record_expression_binding_spans(value, binder, out);
            }
        }
        ExpressionKind::Borrow {
            place,
            window: Some(crate::body::BorrowWindow::Runtime { start, end }),
            ..
        } => {
            for operand in [place, start, end] {
                record_expression_binding_spans(operand, binder, out);
            }
        }
        ExpressionKind::Borrow { place, .. }
        | ExpressionKind::EstablishAccessReference { place, .. } => {
            record_expression_binding_spans(place, binder, out);
        }
        ExpressionKind::Match {
            subjects,
            arms,
            default,
            ..
        } => {
            for subject in subjects.iter() {
                record_expression_binding_spans(&subject.value, binder, out);
            }
            for (_, arm) in arms.iter() {
                record_expression_binding_spans(arm, binder, out);
            }
            if let Some(default) = default {
                record_expression_binding_spans(default, binder, out);
            }
        }
        ExpressionKind::TestMembership {
            subject: left,
            predicate: right,
            ..
        }
        | ExpressionKind::Strict { left, right, .. }
        | ExpressionKind::ShortCircuit { left, right, .. } => {
            record_expression_binding_spans(left, binder, out);
            record_expression_binding_spans(right, binder, out);
        }
        ExpressionKind::NativeBorrow {
            operand,
            element_count,
            ..
        } => {
            record_expression_binding_spans(operand, binder, out);
            if let Some(count) = element_count {
                record_expression_binding_spans(count, binder, out);
            }
        }
        ExpressionKind::OwnedTemporary { value: operand, .. }
        | ExpressionKind::Not(operand)
        | ExpressionKind::BitwiseNot(operand)
        | ExpressionKind::Cast(operand)
        | ExpressionKind::Requalify(operand)
        | ExpressionKind::EstablishActivationClaim {
            committed: operand, ..
        }
        | ExpressionKind::ReleaseActivationClaim { claim: operand }
        | ExpressionKind::Referent(operand)
        | ExpressionKind::Establish { operand, .. }
        | ExpressionKind::RequireValueIndices { operand, .. } => {
            record_expression_binding_spans(operand, binder, out);
        }
        ExpressionKind::Call {
            callee, arguments, ..
        } => {
            if let Some(operand) = callee.operand() {
                record_expression_binding_spans(operand, binder, out);
            }
            for argument in arguments.iter() {
                record_expression_binding_spans(argument, binder, out);
            }
        }
    }
}
