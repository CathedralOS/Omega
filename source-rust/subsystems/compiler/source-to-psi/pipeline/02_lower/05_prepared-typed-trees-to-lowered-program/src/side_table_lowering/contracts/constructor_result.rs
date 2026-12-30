//! Project a resolved sum constructor in a contract onto the selected case
//! and the scalar fields of its payload. Keep both sides in their own scope.
use super::*;
use symbol_resolved_trees::side_table::{CallRouteKind, SymbolId};

pub(super) fn project_call(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expression: ExpressionHandle,
    expected: (SymbolId, u32),
    identity: Option<ExpressionHandle>,
) -> Checked<Option<Proposition>> {
    let syntax = context.syntax;
    let Some(call) = syntax.expressions.call_if_present(expression) else {
        return Ok(None);
    };
    let machine = if let Some(route) = context
        .resolved
        .call_route_for_expression(context.dense_index, expression)
        && let CallRouteKind::ParameterMember(parameter) = route.kind
    {
        let selected = context
            .resolved
            .expression_symbol(context.dense_index, expression);
        let method = selected.and_then(|symbol| context.resolved.trait_method(symbol));
        let argument = scope
            .type_param_bindings
            .iter()
            .find(|(bound, _)| *bound == parameter);
        method
            .zip(argument)
            .and_then(|((owner, index), (_, argument))| {
                let declaration = context.trait_definition(owner)?;
                let signature = syntax
                    .items
                    .state_signatures(declaration.machines)
                    .get(index as usize)?;
                static_conformance_method(context, argument.raw(), owner, *signature)
            })
    } else {
        resolved_inline_machine(
            context,
            scope.conformance,
            scope.spec_type_args,
            expression,
            call,
        )
    };
    let Some(machine) = machine else {
        return Ok(None);
    };
    // Projecting a constructor cannot discharge a separate precondition.
    let [entry] = syntax.items.state_handles(machine.states) else {
        return Ok(None);
    };
    let state = syntax.items.state(*entry);
    if !machine.contracts.is_empty() || !state.contracts.is_empty() {
        return Ok(None);
    }
    let arguments = syntax.expressions.expression_handles(call.arguments);
    check_inlined_machine_argument_domains(context, scope, machine, arguments)?;
    lower_inlined_result(context, scope, machine, arguments, None, |inner, result| {
        let symbol = context.effective_expression_symbol(None, result);
        let Some((owner, ordinal)) =
            symbol.and_then(|symbol| context.resolved.variant_owner(symbol))
        else {
            return Ok(None);
        };
        if owner != expected.0 {
            return Ok(None);
        }
        if ordinal != expected.1 {
            return Ok(Some(Proposition::Falsehood));
        }
        let Some(required) = identity else {
            return Ok(Some(Proposition::Truth));
        };
        let (
            ExpressionNode::StructLiteral(actual_handle),
            ExpressionNode::StructLiteral(required_handle),
        ) = (
            syntax.expressions.expression(result),
            syntax.expressions.expression(required),
        )
        else {
            return Ok(None);
        };
        let actual = syntax.expressions.struct_literal(*actual_handle);
        let required = syntax.expressions.struct_literal(*required_handle);
        let [actual_field] = syntax.expressions.struct_fields(actual.fields) else {
            return Ok(None);
        };
        let [expected_field] = syntax.expressions.struct_fields(required.fields) else {
            return Ok(None);
        };
        if actual_field.name.as_str(syntax) != expected_field.name.as_str(syntax) {
            return Ok(None);
        }
        if let Some((version, root, path, record_id)) =
            resolve_structural_place_with_version(context, scope, expected_field.value)
        {
            return record_literal(
                context,
                inner,
                (version, root, path, record_id),
                actual_field.value,
            );
        }
        if let (ExpressionNode::StructLiteral(_), ExpressionNode::StructLiteral(expected_handle)) = (
            syntax.expressions.expression(actual_field.value),
            syntax.expressions.expression(expected_field.value),
        ) {
            let expected = syntax.expressions.struct_literal(*expected_handle);
            let owner = context.effective_expression_symbol(None, actual_field.value);
            if owner.is_none()
                || owner != context.effective_expression_symbol(None, expected_field.value)
            {
                return Ok(None);
            }
            let Some(record_id) = owner.and_then(|owner| context.record_for_symbol(owner.raw()))
            else {
                return Ok(None);
            };
            return compare_record(
                context,
                inner,
                record_id,
                actual_field.value,
                RecordOperand::Literal(scope, expected),
            );
        }
        let variant = |value| {
            context
                .effective_expression_symbol(None, value)
                .and_then(|symbol| context.resolved.variant_owner(symbol))
        };
        if let (ExpressionNode::Name { .. }, ExpressionNode::Name { .. }) = (
            syntax.expressions.expression(actual_field.value),
            syntax.expressions.expression(expected_field.value),
        ) && let Some((actual, expected)) =
            variant(actual_field.value).zip(variant(expected_field.value))
            && actual.0 == expected.0
        {
            return Ok(Some(if actual == expected {
                Proposition::Truth
            } else {
                Proposition::Falsehood
            }));
        }
        Ok(None)
    })
}

pub(super) fn record_literal(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    place: (
        ContentPlaceVersion,
        PlaceId,
        Vec<CanonicalStructuralPathSegment>,
        StructuralTypeId,
    ),
    literal_expression: ExpressionHandle,
) -> Checked<Option<Proposition>> {
    let (version, root, path, record_id) = place;
    compare_record(
        context,
        scope,
        record_id,
        literal_expression,
        RecordOperand::Place(version, root, path),
    )
}

enum RecordOperand<'view, 'syntax> {
    Place(
        ContentPlaceVersion,
        PlaceId,
        Vec<CanonicalStructuralPathSegment>,
    ),
    Literal(
        &'view ClauseScope<'syntax>,
        &'view syntax_trees::expression::TableStructLiteral,
    ),
}

fn compare_record(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    record_id: StructuralTypeId,
    literal_expression: ExpressionHandle,
    expected: RecordOperand<'_, '_>,
) -> Checked<Option<Proposition>> {
    let syntax = context.syntax;
    let Some(record) = context.records.get(record_id) else {
        return Ok(None);
    };
    let StorageShape::Record(fields) = &record.shape else {
        return Ok(None);
    };
    let Some(metadata) = context.record_metadata_for(record_id) else {
        return Ok(None);
    };
    let ExpressionNode::StructLiteral(literal_handle) =
        syntax.expressions.expression(literal_expression)
    else {
        return Ok(None);
    };
    let literal = syntax.expressions.struct_literal(*literal_handle);
    if context.effective_expression_symbol(None, literal_expression) != metadata.owner
        || metadata.owner.is_none()
    {
        return Ok(None);
    }
    let supplied = syntax.expressions.struct_fields(literal.fields);
    if !record.erased.is_empty()
        || fields.is_empty()
        || fields.len() != supplied.len()
        || fields.len() != metadata.field_names.len()
    {
        return Ok(None);
    }
    let mut conditions = Vec::with_capacity(fields.len());
    for (field, name) in fields.iter().zip(&metadata.field_names) {
        let Some(value) = supplied
            .iter()
            .find(|value| value.name.as_str(syntax) == name.as_ref())
        else {
            return Ok(None);
        };
        let ValueType::Scalar(
            carrier @ (ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
            | ScalarType::Integer(_)
            | ScalarType::IeeeFloat(_)),
            _,
        ) = field.value_type
        else {
            return Ok(None);
        };
        let (left, actual_carrier) = lower_scalar_term(context, scope, value.value, Some(carrier))?;
        if actual_carrier != carrier {
            return Ok(None);
        }
        let right = match &expected {
            RecordOperand::Place(version, root, path) => {
                let mut projection = path.clone();
                projection.push(CanonicalStructuralPathSegment::Field(field.id));
                scalar_field_term(*version, *root, projection, carrier)
            }
            RecordOperand::Literal(caller, expected) => {
                let values = syntax.expressions.struct_fields(expected.fields);
                if values.len() != fields.len() {
                    return Ok(None);
                }
                let Some(value) = values
                    .iter()
                    .find(|value| value.name.as_str(syntax) == name.as_ref())
                else {
                    return Ok(None);
                };
                let (term, found) = lower_scalar_term(context, caller, value.value, Some(carrier))?;
                if found != carrier {
                    return Ok(None);
                }
                term
            }
        };
        conditions.push(crate::canonical::equal(left, right, scope.machine_id)?);
    }
    crate::canonical::conjunction(conditions, scope.machine_id).map(Some)
}

pub(super) fn place_identity(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    subject: ExpressionHandle,
    expected: (SymbolId, u32),
    literal: ExpressionHandle,
) -> Checked<Option<Proposition>> {
    let Some((version, root, path, record_id)) =
        resolve_structural_place_with_version(context, scope, subject)
    else {
        return Ok(None);
    };
    projected_identity(
        context,
        scope,
        (version, root, path, record_id),
        expected,
        literal,
    )
}

fn projected_identity(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    (version, root, mut path, record_id): (
        ContentPlaceVersion,
        PlaceId,
        Vec<CanonicalStructuralPathSegment>,
        StructuralTypeId,
    ),
    expected: (SymbolId, u32),
    literal: ExpressionHandle,
) -> Checked<Option<Proposition>> {
    let Some(metadata) = context.record_metadata_for(record_id) else {
        return Ok(None);
    };
    if metadata.owner != Some(expected.0) {
        return Ok(None);
    }
    let Some(record) = context.records.get(record_id) else {
        return Ok(None);
    };
    let StorageShape::Sum(cases) = &record.shape else {
        return Ok(None);
    };
    let Some(case) = cases.get(expected.1 as usize) else {
        return Ok(None);
    };
    let [field] = case.fields.as_ref() else {
        return Ok(None);
    };
    let ValueType::Record(payload, _, _) = field.value_type else {
        return Ok(None);
    };
    let ExpressionNode::StructLiteral(literal_handle) =
        context.syntax.expressions.expression(literal)
    else {
        return Ok(None);
    };
    let literal = context.syntax.expressions.struct_literal(*literal_handle);
    let [value] = context.syntax.expressions.struct_fields(literal.fields) else {
        return Ok(None);
    };
    if !record.erased.is_empty()
        || metadata
            .case_field_names
            .get(expected.1 as usize)
            .and_then(|names| names.first())
            .map(std::sync::Arc::as_ref)
            != Some(value.name.as_str(context.syntax))
    {
        return Ok(None);
    }
    let member = Proposition::StructuralCaseMembership {
        subject: semantic_vocabulary::StructuralCaseSubject::new(root, path.clone()),
        case: case.id,
    };
    path.push(CanonicalStructuralPathSegment::Case(case.id));
    path.push(CanonicalStructuralPathSegment::Field(field.id));
    let Some(identity) =
        record_literal(context, scope, (version, root, path, payload), value.value)?
    else {
        return Ok(None);
    };
    crate::canonical::conjunction(vec![member, identity], scope.machine_id).map(Some)
}

// A closed implementation returning a sum needs a checked relation between
// the selected case and the returned payload. Every synthesized fact becomes
// an exit obligation on the implementation before it can be used by a caller.
pub(super) fn result_summary(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    state: &State,
) -> Checked<Option<Proposition>> {
    if let Some((result, ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE))) =
        scope.result_value
        && let Some(expression) = inline_state_expression(context, state, None)
        && let ExpressionNode::Binary(binary) = context.syntax.expressions.expression(expression)
        && matches!(
            binary.operator,
            BinaryOperator::Equal | BinaryOperator::NotEqual
        )
        && [binary.left, binary.right].iter().all(|&operand| {
            matches!(
                context.syntax.expressions.expression(operand),
                ExpressionNode::Integer(_)
                    | ExpressionNode::Member(_)
                    | ExpressionNode::Name { .. }
            )
        })
    {
        let condition = lower_proposition(context, scope, expression)?;
        let mut clauses = Vec::new();
        for (outcome, conclusion) in [
            (true, condition.clone()),
            (false, negate_proposition(condition)),
        ] {
            let premise = crate::canonical::equal(
                ScalarTerm::value(
                    result,
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                ),
                ScalarTerm::Boolean(outcome),
                scope.machine_id,
            )?;
            clauses.push(Proposition::Implication {
                premise: Box::new(premise),
                conclusion: Box::new(conclusion),
            });
        }
        return crate::canonical::conjunction(clauses, scope.machine_id).map(Some);
    }
    let Some((root, record)) = scope.result_place else {
        return Ok(None);
    };
    if !matches!(
        context.records.get(record).map(|row| &row.shape),
        Some(StorageShape::Sum(_))
    ) || state.statements.len() != 1
    {
        return Ok(None);
    }
    project_state_result(context, scope.clone(), state, |inner, expression| {
        let Some(expected) = context
            .effective_expression_symbol(None, expression)
            .and_then(|symbol| context.resolved.variant_owner(symbol))
        else {
            return Ok(None);
        };
        if let Some(identity) = projected_identity(
            context,
            inner,
            (inner.place_version, root, Vec::new(), record),
            expected,
            expression,
        )? {
            return Ok(Some(identity));
        }
        if context
            .record_metadata_for(record)
            .and_then(|metadata| metadata.owner)
            != Some(expected.0)
        {
            return Ok(None);
        }
        let Some(StorageShape::Sum(cases)) = context.records.get(record).map(|row| &row.shape)
        else {
            return Ok(None);
        };
        Ok(cases
            .get(expected.1 as usize)
            .map(|case| Proposition::StructuralCaseMembership {
                subject: semantic_vocabulary::StructuralCaseSubject::new(root, Vec::new()),
                case: case.id,
            }))
    })
}
