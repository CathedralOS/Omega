// Lower user measures and loop distances into ranking expressions.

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
    let measure_definition = syntax.root_items().find_map(|item| {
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
    let Some(measure_definition) = measure_definition else {
        return Ok(None);
    };
    let body_expressions: Vec<ExpressionHandle> = lowerer
        .context
        .syntax
        .expressions
        .expression_handles(measure_definition.body)
        .to_vec();
    if measure_definition.lexicographic {
        let subject = lowerer.lower_expression(subject_handle)?;
        let unsupported = || {
            Unserved::Expression("lexicographic measure requires named scalar fields")
                .at_machine(lowerer.machine_id)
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
        let mut measures = Vec::with_capacity(body_expressions.len());
        for component in body_expressions {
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
    let [body_expression] = body_expressions.as_slice() else {
        return Ok(None);
    };
    let ExpressionNode::Call(call) = lowerer
        .context
        .syntax
        .expressions
        .expression(*body_expression)
        .clone()
    else {
        return Ok(None);
    };
    let parameter_name = lowerer
        .context
        .syntax
        .items
        .state_parameter(measure_definition.parameter)
        .name
        .as_str(lowerer.context.syntax)
        .to_owned();
    let call_arguments: Vec<ExpressionHandle> = lowerer
        .context
        .syntax
        .expressions
        .expression_handles(call.arguments)
        .to_vec();
    if call_arguments.len() != 1 {
        return Ok(None);
    }
    let passes_parameter = matches!(
        lowerer.context.syntax.expressions.expression(call_arguments[0]),
        ExpressionNode::Name { members, .. }
            if lowerer
                .context
                .syntax
                .expressions
                .identifier_path_members(*members)
                .last()
                .is_some_and(|ident| ident.as_str(lowerer.context.syntax) == parameter_name)
    );
    if !passes_parameter {
        return Ok(None);
    }
    let Some(callee_id) = lowerer.context.resolve_call_machine(
        lowerer.source,
        lowerer.active_spec,
        *body_expression,
        call.callee,
    ) else {
        return Ok(None);
    };
    let subject_expression = lowerer.lower_expression(subject_handle)?;
    let source = subject_expression.source;
    let callee_result = lowerer
        .signatures
        .get(callee_id)
        .and_then(|signature| signature.result);
    Ok(Some(vec![Expression::new(
        ExpressionKind::Call {
            callee: CallTarget::Machine(callee_id),
            arguments: std::sync::Arc::from([subject_expression]),
            proof_arguments: std::sync::Arc::from([]),
            required_contract: None,
            static_reach_binding: None,
            static_reach_arguments: std::sync::Arc::from([]),
            forwarded_binders: std::sync::Arc::from([]),
            designated: None,
        },
        callee_result,
        source,
    )]))
}

pub(super) fn ranking_distance(lower: Expression, upper: Expression) -> Expression {
    let result = lower
        .result
        .and_then(ValueType::scalar)
        .map(ValueType::plain);
    let source = lower.source;
    Expression::new(
        ExpressionKind::Strict {
            operation: Strict::Subtract,
            policy: Some(Policy::Saturating),
            left: std::sync::Arc::new(upper),
            right: std::sync::Arc::new(lower),
        },
        result,
        source,
    )
}
