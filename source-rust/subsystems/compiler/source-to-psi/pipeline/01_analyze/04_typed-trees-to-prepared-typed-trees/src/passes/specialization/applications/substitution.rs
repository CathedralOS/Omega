//! Width, scalar-value, const-expression, requirement, record-receiver, and static-argument substitution.

use arena::HandleSpan;
use symbols::SymbolHandle;
use typed_trees::static_operand_binding::{Operand, Served, Stop, Value, unserved};

use crate::source_state::expression::{
    ExpressionHandle, ExpressionNode, StaticMachineArgument, TableNamePath,
};
use crate::source_state::references::StaticArgumentCall;
use crate::source_state::statement::StatementNode;
use crate::source_state::static_applications::{
    StaticMachineApplicationHandle, StaticMachineBindingValue,
};
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use crate::source_state::{CopiedCallableBody, TypedTrees};

use super::requirements::Selection;
use super::sites::Site;
use super::symbol_order;

/// Replaces width-indexed integer types (`u<N>`, `i<N>`) written since
/// `type_start` with their fixed-width built-in types (numeric_values.md: `u13`
/// and `u<13>` "are exactly the same type"), installing new built-in symbols as
/// needed. Rejects zero or unsupported widths.
pub(super) fn substitute_widths(
    program: &mut TypedTrees,
    type_start: usize,
    operands: &[Operand],
) -> Served<()> {
    if type_start >= program.type_reference_table.type_reference_count() {
        return Ok(());
    }
    let integer_operands: Vec<_> = operands
        .iter()
        .filter_map(|operand| {
            operand
                .closed_value
                .as_ref()
                .and_then(Value::integer_literal)
                .map(|literal| (operand, literal))
        })
        .collect();
    if integer_operands.is_empty() {
        return Ok(());
    }
    let table = &program.type_reference_table;
    let occurrences = table
        .type_reference_rows_from(type_start)
        .filter_map(|(handle, node)| {
            let TypeReferenceNode::Generic {
                base_symbol,
                arguments,
                ..
            } = node
            else {
                return None;
            };
            let [argument] = table.type_reference_handles(*arguments) else {
                return None;
            };
            let sign = program.symbols.integer_family(*base_symbol)?;
            let argument_symbol = match table.type_reference(*argument) {
                TypeReferenceNode::Named { symbol, .. } => Some(*symbol),
                _ => None,
            };
            let (operand_index, _) =
                integer_operands
                    .iter()
                    .enumerate()
                    .find(|(_, (operand, _))| {
                        // Signature copying (`apply_copied_callable_interface`) may have
                        // already replaced the parameter with this operand's const reference.
                        matches!(
                            operand.value,
                            StaticMachineBindingValue::Const(actual) if actual == *argument
                        ) || argument_symbol == Some(operand.parameter)
                    })?;
            Some((handle, *base_symbol, sign, *argument, operand_index))
        })
        .collect::<Vec<_>>();
    for (occurrence, family, sign, argument, operand_index) in occurrences {
        let (operand, literal) = integer_operands[operand_index];
        let letter = match sign {
            numerics::integer_carrier::IntegerSign::Unsigned => 'u',
            numerics::integer_carrier::IntegerSign::Signed => 'i',
        };
        let Some(carrier) = literal
            .value_u64()
            .filter(|width| *width > 0)
            .and_then(|width| numerics::integer_carrier::FixedInteger::new(sign, width))
        else {
            let width = literal.canonical_spelling();
            return Err(Stop::Rejected(format!(
                "this application gives `{letter}<{}>` the width {width}: an integer width \
                 is a positive `u64`",
                program.symbols.name(operand.parameter),
            )));
        };
        let replacement = program
            .fixed_integer_reference(carrier)
            .map_err(Stop::Defect)?;
        program
            .type_reference_table
            .substitute_from(occurrence, replacement)
            .map_err(Stop::Defect)?;
        program
            .type_reference_table
            .retain_integer_family_argument(occurrence, family, argument)
            .map_err(Stop::Defect)?;
    }
    Ok(())
}

/// Declaration copying and value substitution share the original operand slice.
/// Repeated parameters keep their first binding, even when its value is open.
pub(super) struct ParameterBindings<'application> {
    operands: &'application [Operand],
    strictly_ordered: bool,
}

impl<'application> ParameterBindings<'application> {
    pub(super) fn new(operands: &'application [Operand]) -> Self {
        let strictly_ordered = operands
            .windows(2)
            .all(|pair| symbol_order(pair[0].parameter) < symbol_order(pair[1].parameter));
        Self {
            operands,
            strictly_ordered,
        }
    }

    pub(super) fn get(&self, symbol: SymbolHandle) -> Option<&'application Operand> {
        if !symbol.is_valid() {
            return None;
        }
        if let [single] = self.operands {
            return (single.parameter == symbol).then_some(single);
        }
        if self.strictly_ordered {
            let index = self
                .operands
                .binary_search_by_key(&symbol_order(symbol), |operand| {
                    symbol_order(operand.parameter)
                })
                .ok()?;
            return Some(&self.operands[index]);
        }
        self.operands
            .iter()
            .find(|operand| operand.parameter == symbol)
    }
}

/// Substitutes closed static values for value parameters in expressions written
/// since `expression_start` (contracts and body). Bare parameter names become
/// typed literals; struct and array projections over materialized literals are folded.
pub(super) fn substitute_values(
    program: &mut TypedTrees,
    expression_start: usize,
    bindings: &ParameterBindings<'_>,
) -> Served<()> {
    if expression_start > program.expression_table.expression_count()
        || bindings
            .operands
            .iter()
            .all(|operand| operand.closed_value.is_none())
    {
        return Ok(());
    }
    let mut named = Vec::new();
    let mut projection_candidates = Vec::new();
    for (handle, node) in program
        .expression_table
        .iter_expressions_from(expression_start)
    {
        match node {
            ExpressionNode::Name(path)
                if !path.static_application.is_valid() && path.members.count() == 1 =>
            {
                if let Some(value) = bindings
                    .get(path.symbol)
                    .and_then(|operand| operand.closed_value.as_ref())
                {
                    named.push((handle, value));
                }
            }
            ExpressionNode::Member(_) | ExpressionNode::Indexed(_) => {
                projection_candidates.push(handle);
            }
            _ => {}
        }
    }
    for (handle, value) in named {
        value.materialize_into(program, handle)?;
    }
    if projection_candidates.is_empty() {
        return Ok(());
    }
    // Fold field (`Setting.minimum`) and index (`Setting[1]`) projections over
    // materialized literals so contracts and bodies see projected values directly.
    let mut projections = Vec::new();
    loop {
        projections.clear();
        for (slot, &handle) in projection_candidates.iter().enumerate() {
            let projected = match program.expression_table.expression(handle) {
                ExpressionNode::Member(member) => {
                    let ExpressionNode::StructLiteral(literal) =
                        program.expression_table.expression(member.receiver)
                    else {
                        continue;
                    };
                    if literal.case_symbol.is_some() {
                        continue;
                    }
                    let field_symbol = member.selection.field_symbol();
                    let field_name = member.member.as_str();
                    program
                        .expression_table
                        .struct_fields(literal.fields)
                        .iter()
                        .find(|field| {
                            (field_symbol.is_valid() && field.field_symbol == field_symbol)
                                || (!field_name.is_empty() && field.name.as_str() == field_name)
                        })
                        .map(|field| field.value)
                }
                ExpressionNode::Indexed(indexed) => {
                    let ExpressionNode::ArrayLiteral(elements) =
                        program.expression_table.expression(indexed.collection)
                    else {
                        continue;
                    };
                    let ExpressionNode::Integer(literal) =
                        program.expression_table.expression(indexed.index)
                    else {
                        continue;
                    };
                    literal
                        .value_u64()
                        .and_then(|value| usize::try_from(value).ok())
                        .and_then(|index| {
                            program
                                .expression_table
                                .expression_handles(*elements)
                                .get(index)
                                .copied()
                        })
                }
                _ => None,
            };
            if let Some(projected_value) = projected {
                projections.push((slot, handle, projected_value));
            }
        }
        if projections.is_empty() {
            break;
        }
        for &(slot, handle, projected_value) in &projections {
            program.finalize_folded_builtin_index(handle);
            let copied = program.expression_table.copy_graph(None, projected_value);
            let plan = program
                .expression_table
                .resolved_domain_cast(copied.root)
                .cloned();
            let node = program.expression_table.expression(copied.root).clone();
            let remains_projection =
                matches!(node, ExpressionNode::Member(_) | ExpressionNode::Indexed(_));
            *program.expression_table.expression_mut(handle) = node;
            if let Some(plan) = plan {
                program
                    .expression_table
                    .set_resolved_domain_cast(handle, plan);
            }
            if !remains_projection {
                projection_candidates[slot] = ExpressionHandle::invalid();
            }
        }
        projection_candidates.retain(|handle| handle.is_valid());
        if projection_candidates.is_empty() {
            break;
        }
    }
    Ok(())
}

/// Evaluates closed `ConstExpression` type references written since `type_start`
/// (`Index<Count + 1>` -> `Index<4>`, `Reading<Configuration { minimum: Base + 4 }>` -> `7`)
/// in place. Rejects expressions that overflow or divide by zero.
pub(super) fn settle_const_expressions(
    program: &mut TypedTrees,
    type_start: usize,
    operands: &[Operand],
) -> Served<()> {
    if type_start >= program.type_reference_table.type_reference_count() {
        return Ok(());
    }
    let const_refs: Vec<_> = program
        .type_reference_table
        .type_reference_rows_from(type_start)
        .filter_map(|(handle, node)| match node {
            TypeReferenceNode::ConstExpression(expression) => Some((handle, *expression)),
            _ => None,
        })
        .collect();
    if const_refs.is_empty() {
        return Ok(());
    }
    let mut scalar_candidates = Vec::new();
    let mut aggregate_candidates = Vec::new();
    for (handle, expression) in const_refs {
        if let Some(value) = substituted_const_int(program, expression, operands)? {
            scalar_candidates.push((handle, value));
        } else if let Some(folded) = substituted_const_aggregate(program, expression, operands)? {
            aggregate_candidates.push((handle, folded));
        }
    }
    for (handle, value) in scalar_candidates {
        typed_trees::constant_arguments::settle_const_argument(
            program,
            handle,
            ExpressionNode::Integer(value),
        )
        .map_err(Stop::Rejected)?;
    }
    for (handle, folded) in aggregate_candidates {
        program
            .type_reference_table
            .substitute_node(handle, TypeReferenceNode::ConstExpression(folded));
    }
    Ok(())
}

fn operand_or_const_decoded(
    program: &TypedTrees,
    expression: ExpressionHandle,
    operands: &[Operand],
) -> Option<application_identity::const_value::DecodedCanonicalConstValue> {
    use application_identity::const_value::DecodedCanonicalConstValue;
    if !program.expression_table.expression_is_valid(expression) {
        return None;
    }
    match program.expression_table.expression(expression) {
        ExpressionNode::Name(path) if !path.static_application.is_valid() => {
            let symbol = path.resolved_symbol()?;
            let mut decoded = if let Some(operand) =
                operands.iter().find(|operand| operand.parameter == symbol)
            {
                match operand.closed_value.as_ref()? {
                    Value::Integer(literal) => DecodedCanonicalConstValue::Integer {
                        integer_type: literal.landing()?.landed_type,
                        value: literal.value_bignum()?,
                    },
                    Value::Boolean(flag) => DecodedCanonicalConstValue::Boolean(*flag),
                    Value::Aggregate { value, .. } => value.decode_encoding()?,
                    Value::QualifiedScalar { scalar, .. } => match scalar.as_ref() {
                        Value::Integer(literal) => DecodedCanonicalConstValue::Integer {
                            integer_type: literal.landing()?.landed_type,
                            value: literal.value_bignum()?,
                        },
                        Value::Boolean(flag) => DecodedCanonicalConstValue::Boolean(*flag),
                        _ => return None,
                    },
                    Value::SourceExpression { .. } => return None,
                }
            } else {
                crate::source_state::canonical_const_declaration_value(program, symbol)?
                    .decode_encoding()?
            };
            let members = program.expression_table.name_path_members(path.members);
            if members.len() > 1 {
                for segment in &members[1..] {
                    let DecodedCanonicalConstValue::Record { fields, .. } = decoded else {
                        return None;
                    };
                    let field_name = segment.as_str();
                    decoded = fields
                        .into_iter()
                        .find(|(name, _)| name == field_name)
                        .map(|(_, value)| value)?;
                }
            }
            Some(decoded)
        }
        ExpressionNode::Member(member) => {
            let DecodedCanonicalConstValue::Record { fields, .. } =
                operand_or_const_decoded(program, member.receiver, operands)?
            else {
                return None;
            };
            let field_name = member.member.as_str();
            fields
                .into_iter()
                .find(|(name, _)| name == field_name)
                .map(|(_, value)| value)
        }
        ExpressionNode::Indexed(indexed) => {
            let DecodedCanonicalConstValue::Array { values, .. } =
                operand_or_const_decoded(program, indexed.collection, operands)?
            else {
                return None;
            };
            let index = substituted_const_int(program, indexed.index, operands)
                .ok()
                .flatten()?
                .value_u64()
                .and_then(|value| usize::try_from(value).ok())?;
            values.into_iter().nth(index)
        }
        _ => None,
    }
}

/// Evaluates a const integer expression using substituted operands, constants,
/// and record/array projections (`const_integer::exact_value`). Returns `None`
/// if undecided and rejects closed overflow or division by zero.
pub(super) fn substituted_const_int(
    program: &TypedTrees,
    expression: ExpressionHandle,
    operands: &[Operand],
) -> Served<Option<numeric_literals::IntegerLiteral>> {
    use crate::source_state::const_integer::{ExactInteger, Operators, exact_value};
    use crate::source_state::expression::BinaryOperator;
    use application_identity::const_value::DecodedCanonicalConstValue;
    use numeric_literals::{IntegerLanding, IntegerLiteral};
    use numerics::arithmetic::ArithmeticDomain;

    if !program.expression_table.expression_is_valid(expression) {
        return Ok(None);
    }
    let operand_literal = |path: &TableNamePath| {
        if !path.symbol.is_valid()
            || path.static_application.is_valid()
            || path.members.count() != 1
        {
            return None;
        }
        if let Some(literal) = operands
            .iter()
            .find(|operand| operand.parameter == path.symbol)
            .and_then(|operand| operand.closed_value.as_ref())
            .and_then(Value::integer_literal)
            .cloned()
        {
            return Some(literal);
        }
        let canonical =
            crate::source_state::canonical_const_declaration_value(program, path.symbol)?;
        match canonical.decode_encoding()? {
            DecodedCanonicalConstValue::Integer {
                integer_type,
                value,
            } => Some(
                IntegerLiteral::from_integer(value).with_landing(IntegerLanding {
                    landed_type: integer_type,
                    domain: ArithmeticDomain::Exact,
                }),
            ),
            _ => None,
        }
    };
    match program.expression_table.expression(expression) {
        ExpressionNode::Member(_) | ExpressionNode::Indexed(_) => {
            if let Some(DecodedCanonicalConstValue::Integer {
                integer_type,
                value,
            }) = operand_or_const_decoded(program, expression, operands)
            {
                return Ok(Some(IntegerLiteral::from_integer(value).with_landing(
                    IntegerLanding {
                        landed_type: integer_type,
                        domain: ArithmeticDomain::Exact,
                    },
                )));
            }
            return Ok(None);
        }
        ExpressionNode::Name(path) if path.members.count() > 1 => {
            if let Some(DecodedCanonicalConstValue::Integer {
                integer_type,
                value,
            }) = operand_or_const_decoded(program, expression, operands)
            {
                return Ok(Some(IntegerLiteral::from_integer(value).with_landing(
                    IntegerLanding {
                        landed_type: integer_type,
                        domain: ArithmeticDomain::Exact,
                    },
                )));
            }
            return Ok(None);
        }
        ExpressionNode::Binary(binary)
            if binary.policy == ArithmeticDomain::Exact
                && matches!(
                    binary.operator,
                    BinaryOperator::Add | BinaryOperator::Subtract | BinaryOperator::Multiply
                ) =>
        {
            let Some(left) = substituted_const_int(program, binary.left, operands)? else {
                return Ok(None);
            };
            let Some(right) = substituted_const_int(program, binary.right, operands)? else {
                return Ok(None);
            };
            let (Some(left_val), Some(right_val)) = (left.value_bignum(), right.value_bignum())
            else {
                return Ok(None);
            };
            let landing = match (left.landing(), right.landing()) {
                (Some(l), Some(r)) if l != r => return Ok(None),
                (l, r) => l.or(r),
            };
            if let Some(carrier) = landing {
                if !carrier.landed_type.admits(&left_val) {
                    return Err(Stop::Rejected(format!(
                        "the constant argument `{}` of this application has no value: the value {left_val} is outside `{}`",
                        program.expression_table.display_name(expression),
                        carrier.landed_type,
                    )));
                }
                if !carrier.landed_type.admits(&right_val) {
                    return Err(Stop::Rejected(format!(
                        "the constant argument `{}` of this application has no value: the value {right_val} is outside `{}`",
                        program.expression_table.display_name(expression),
                        carrier.landed_type,
                    )));
                }
            }
            let value = match binary.operator {
                BinaryOperator::Add => left_val.add(&right_val),
                BinaryOperator::Subtract => left_val.sub(&right_val),
                BinaryOperator::Multiply => left_val.mul(&right_val),
                _ => return Ok(None),
            };
            if let Some(carrier) = landing
                && !carrier.landed_type.admits(&value)
            {
                return Err(Stop::Rejected(format!(
                    "the constant argument `{}` of this application has no value: the value {value} is outside `{}`",
                    program.expression_table.display_name(expression),
                    carrier.landed_type,
                )));
            }
            let literal = IntegerLiteral::from_integer(value);
            return Ok(Some(match landing {
                Some(landing) => literal.with_landing(landing),
                None => literal,
            }));
        }
        _ => {}
    }
    match exact_value(
        &program.expression_table,
        expression,
        Operators::Ring,
        &operand_literal,
    ) {
        ExactInteger::Value { value, landing } => {
            let literal = IntegerLiteral::from_integer(value);
            Ok(Some(match landing {
                Some(landing) => literal.with_landing(landing),
                None => literal,
            }))
        }
        ExactInteger::Undecided => Ok(None),
        ExactInteger::Refused(refusal) => Err(Stop::Rejected(format!(
            "the constant argument `{}` of this application has no value: {refusal}",
            program.expression_table.display_name(expression)
        ))),
    }
}

fn substituted_const_bool(
    program: &TypedTrees,
    expression: ExpressionHandle,
    operands: &[Operand],
) -> Option<bool> {
    use application_identity::const_value::DecodedCanonicalConstValue;
    if !program.expression_table.expression_is_valid(expression) {
        return None;
    }
    match program.expression_table.expression(expression) {
        ExpressionNode::Boolean(flag) => Some(*flag),
        ExpressionNode::Name(_) | ExpressionNode::Member(_) | ExpressionNode::Indexed(_) => {
            match operand_or_const_decoded(program, expression, operands)? {
                DecodedCanonicalConstValue::Boolean(flag) => Some(flag),
                _ => None,
            }
        }
        _ => None,
    }
}

fn substituted_const_element(
    program: &mut TypedTrees,
    expression: ExpressionHandle,
    operands: &[Operand],
) -> Served<Option<ExpressionHandle>> {
    if !program.expression_table.expression_is_valid(expression) {
        return Ok(None);
    }
    if let Some(integer) = substituted_const_int(program, expression, operands)? {
        let already_same = matches!(
            program.expression_table.expression(expression),
            ExpressionNode::Integer(existing) if existing == &integer
        );
        if already_same {
            return Ok(Some(expression));
        }
        let inserted = program
            .expression_table
            .insert(ExpressionNode::Integer(integer));
        return Ok(Some(inserted));
    }
    if let Some(flag) = substituted_const_bool(program, expression, operands) {
        if matches!(
            program.expression_table.expression(expression),
            ExpressionNode::Boolean(_)
        ) {
            return Ok(Some(expression));
        }
        let inserted = program
            .expression_table
            .insert(ExpressionNode::Boolean(flag));
        return Ok(Some(inserted));
    }
    if let Some(nested) = substituted_const_aggregate(program, expression, operands)? {
        return Ok(Some(nested));
    }
    if let ExpressionNode::Name(path) = program.expression_table.expression(expression)
        && path.symbol.is_valid()
        && !path.static_application.is_valid()
        && path.members.count() == 1
    {
        if let Some(value) = operands
            .iter()
            .find(|operand| operand.parameter == path.symbol)
            .and_then(|operand| operand.closed_value.as_ref())
        {
            return value.materialize_inserted(program).map(Some);
        }
        if program.const_declaration_by_symbol(path.symbol).is_some() {
            return Ok(Some(expression));
        }
    }
    Ok(None)
}

/// Folds a struct or array literal const expression (such as
/// `Configuration { minimum: Base + 4 }` or `[Base, Base + 4]`) once enclosing
/// value parameters are substituted.
pub(super) fn substituted_const_aggregate(
    program: &mut TypedTrees,
    expression: ExpressionHandle,
    operands: &[Operand],
) -> Served<Option<ExpressionHandle>> {
    use crate::source_state::expression::TableStructLiteralField;
    if !program.expression_table.expression_is_valid(expression) {
        return Ok(None);
    }
    enum AggregateKind {
        Struct(HandleSpan<TableStructLiteralField>),
        Array(HandleSpan<ExpressionHandle>),
    }
    let kind = match program.expression_table.expression(expression) {
        ExpressionNode::StructLiteral(literal) => AggregateKind::Struct(literal.fields),
        ExpressionNode::ArrayLiteral(elements) => AggregateKind::Array(*elements),
        _ => return Ok(None),
    };
    // Substitution can append nested literals to the same arenas. Keep only
    // handles across calls and copy the source span on the first change.
    match kind {
        AggregateKind::Struct(fields_span) => {
            let mut fields = None;
            for offset in 0..fields_span.count() {
                let original = program
                    .expression_table
                    .struct_field_at_offset(fields_span, offset)
                    .value;
                let Some(value) = substituted_const_element(program, original, operands)? else {
                    return Ok(None);
                };
                if value != original {
                    let updated = fields.get_or_insert_with(|| {
                        program.expression_table.struct_fields(fields_span).to_vec()
                    });
                    updated[offset as usize].value = value;
                }
            }
            let Some(fields) = fields else {
                return Ok(None);
            };
            let ExpressionNode::StructLiteral(literal) =
                program.expression_table.expression(expression)
            else {
                return Ok(None);
            };
            let mut folded = literal.clone();
            folded.fields = program.expression_table.insert_struct_fields(fields);
            Ok(Some(
                program
                    .expression_table
                    .insert(ExpressionNode::StructLiteral(folded)),
            ))
        }
        AggregateKind::Array(elements) => {
            let mut folded_elements = None;
            for offset in 0..elements.count() {
                let original = program
                    .expression_table
                    .expression_handle_at_offset(elements, offset);
                let Some(value) = substituted_const_element(program, original, operands)? else {
                    return Ok(None);
                };
                if value != original {
                    let updated = folded_elements.get_or_insert_with(|| {
                        program
                            .expression_table
                            .expression_handles(elements)
                            .to_vec()
                    });
                    updated[offset as usize] = value;
                }
            }
            let Some(folded_elements) = folded_elements else {
                return Ok(None);
            };
            let span = program
                .expression_table
                .insert_expression_handles(folded_elements);
            Ok(Some(
                program
                    .expression_table
                    .insert(ExpressionNode::ArrayLiteral(span)),
            ))
        }
    }
}

/// Redirects calls made through an implementation parameter to the concrete
/// operation selected for that requirement, dropping the now-bound parameter
/// qualifier while keeping the requirement dispatch metadata.
pub(super) fn select_requirements(
    program: &mut TypedTrees,
    body: &CopiedCallableBody,
    selections: &[Selection],
) {
    if selections.is_empty() {
        return;
    }
    let selected_index = |target: SymbolHandle| {
        if !target.is_valid() {
            return None;
        }
        if selections.len() == 1 {
            return (selections[0].placeholder == target).then_some(0);
        }
        selections
            .iter()
            .position(|selection| selection.placeholder == target)
    };
    let calls = program
        .expression_table
        .iter_expressions_from(body.first_expression)
        .take(body.expression_count)
        .filter_map(|(handle, node)| match node {
            ExpressionNode::Call(call) => {
                selected_index(call.target_symbol).map(|index| (handle, index))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    for (handle, selection_index) in calls {
        if let ExpressionNode::Call(call) = program.expression_table.expression_mut(handle) {
            let dispatch = selections[selection_index].dispatch.clone();
            call.target_symbol = dispatch.realization_state;
            call.receiver = ExpressionHandle::invalid();
            call.static_requirement_dispatch = Some(dispatch);
        }
    }
    for &handle in &body.statements {
        if let Some(call) = program.statement_table.call_mut(handle)
            && let Some(selection_index) = selected_index(call.target_symbol)
        {
            let dispatch = selections[selection_index].dispatch.clone();
            call.target_symbol = dispatch.realization_state;
            call.receiver_root_symbol = SymbolHandle::invalid();
            call.receiver_symbol = SymbolHandle::invalid();
            call.receiver = HandleSpan::empty();
            call.static_requirement_dispatch = Some(dispatch);
        }
    }
}

/// Records operation-record call receivers before const substitution replaces
/// parameter names, so later member substitution keeps receiver origin intact.
pub(super) fn copied_record_receivers<'a>(
    program: &TypedTrees,
    bodies: impl Iterator<Item = (SymbolHandle, &'a CopiedCallableBody)>,
    operands: &[Operand],
    substitutions: &[(SymbolHandle, TypeReferenceHandle)],
) -> Vec<(
    Site,
    SymbolHandle,
    SymbolHandle,
    SymbolHandle,
    TypeReferenceHandle,
)> {
    let mut records = operands
        .iter()
        .filter_map(|operand| {
            let StaticMachineBindingValue::Const(raw_reference) = operand.value else {
                return None;
            };
            let reference = substitutions
                .iter()
                .find_map(|&(parameter, substituted)| {
                    (parameter == operand.parameter).then_some(substituted)
                })
                .unwrap_or(raw_reference);
            let symbol = operand.argument.symbol;
            if !symbol.is_valid() {
                return None;
            }
            let resolved = match program.symbols.get(symbol).kind {
                symbols::SymbolKind::Conformance => {
                    program.conformance_by_symbol(symbol).map(|_| symbol)
                }
                symbols::SymbolKind::Trait => program
                    .trait_definition_by_symbol(symbol)
                    .filter(|trait_| trait_.is_boundary)
                    .map(|_| symbol),
                symbols::SymbolKind::Const => {
                    if program.const_declaration_by_symbol(symbol).is_some()
                        && let Ok(selected) = program.named_record_selection(symbol)
                    {
                        match selected.target {
                            crate::source_state::trait_definition::StaticRecordTarget::Implementation(
                                conformance,
                            ) => Some(conformance),
                            crate::source_state::trait_definition::StaticRecordTarget::BoundarySlotView {
                                slot,
                                ..
                            } => Some(slot),
                        }
                    } else {
                        None
                    }
                }
                _ => None,
            };
            resolved.map(|selected| (operand.parameter, selected, reference))
        })
        .collect::<Vec<_>>();
    let mut receivers = Vec::new();
    if records.is_empty() {
        return receivers;
    }
    if records.len() > 1 && !records.is_sorted_by_key(|(parameter, _, _)| symbol_order(*parameter))
    {
        records.sort_unstable_by_key(|(parameter, _, _)| symbol_order(*parameter));
    }
    let selected_record = |parameter| {
        if records.len() == 1 {
            return (records[0].0 == parameter).then_some(records[0]);
        }
        records
            .binary_search_by_key(&symbol_order(parameter), |(parameter, _, _)| {
                symbol_order(*parameter)
            })
            .ok()
            .map(|position| records[position])
    };
    for (copied_machine, body) in bodies {
        receivers.extend(
            program
                .expression_table
                .iter_expressions_from(body.first_expression)
                .take(body.expression_count)
                .filter_map(|(handle, node)| match node {
                    ExpressionNode::Call(call) if !call.build_selection.is_valid() => program
                        .expression_table
                        .name_path_node(call.receiver)
                        .and_then(|path| selected_record(path.symbol))
                        .map(|(binder, selected, reference)| {
                            (
                                Site::Expression(handle),
                                copied_machine,
                                binder,
                                selected,
                                reference,
                            )
                        }),
                    _ => None,
                }),
        );
        for &handle in &body.statements {
            let record = program
                .statement_table
                .statement(handle)
                .as_call()
                .filter(|call| call.receiver_root_symbol == call.receiver_symbol)
                .and_then(|call| {
                    selected_record(call.receiver_symbol).map(|(binder, selected, reference)| {
                        (
                            Site::Statement(handle),
                            copied_machine,
                            binder,
                            selected,
                            reference,
                        )
                    })
                });
            if let Some(record) = record {
                receivers.push(record);
            }
        }
    }
    receivers
}

pub(super) fn substitute_record_receivers(
    program: &mut TypedTrees,
    receivers: &[(
        Site,
        SymbolHandle,
        SymbolHandle,
        SymbolHandle,
        TypeReferenceHandle,
    )],
) -> Served<()> {
    for &(site, copied_machine, binder, selected, reference) in receivers {
        let call = site.call(program).ok_or(Stop::Defect(
            "a copied static record call changed its statement or expression kind",
        ))?;
        let target = match call {
            StaticArgumentCall::Expression(_, call) => call.target_symbol,
            StaticArgumentCall::Statement(call) => call.target_symbol,
        };
        program
            .static_record_bound_requirement(program.symbols.get(binder).parent, binder, target)
            .map_err(Stop::Rejected)?
            .ok_or(unserved("record receiver lost its declared schema"))?;
        let application = call.application();
        if !program
            .expression_table
            .static_machine_application_is_valid(application)
        {
            return Err(Stop::Defect("record receiver lost its source application"));
        }
        let source = program
            .expression_table
            .static_machine_application_mut(application);
        if source
            .source_record_receiver
            .is_some_and(|known| known != binder)
        {
            return Err(Stop::Defect("record call changed its original receiver"));
        }
        source.source_record_receiver = Some(binder);
        let requirement_application = if let Some(slot_decl) = program
            .trait_definition_by_symbol(selected)
            .filter(|trait_| trait_.is_boundary)
        {
            let (declaring_owner, _) = program.trait_machine_signature(target).ok_or(unserved(
                "a static record call lost its exact declared requirement",
            ))?;
            crate::source_state::trait_definition::AppliedTraitScope::abstract_scope(slot_decl)
                .declaring_scope(program, declaring_owner.symbol)
                .ok_or(unserved(
                    "boundary slot does not inherit the called requirement's declaring trait",
                ))?;
            TypeReferenceHandle::invalid()
        } else {
            let scope_owner = if program.machine_specialization(copied_machine).is_some() {
                copied_machine
            } else {
                program.symbols.get(binder).parent
            };
            let (is_generic_selected, is_named_selected) =
                match program.type_reference_table.type_reference(reference) {
                    crate::source_state::types::TypeReferenceNode::Generic {
                        base_symbol, ..
                    } => (*base_symbol == selected, false),
                    crate::source_state::types::TypeReferenceNode::Named { symbol, .. } => {
                        (false, *symbol == selected)
                    }
                    _ => (false, false),
                };
            if is_generic_selected {
                program
                    .prepare_applied_callable_signatures_for_application(scope_owner, reference)
                    .map_err(unserved)?;
            }
            let supplying_application = program
                .enclosing_invocation_frames(copied_machine)
                .ok()
                .and_then(|frames| {
                    frames.into_iter().find_map(|frame| {
                        let StaticMachineBindingValue::Const(raw_reference) = frame
                            .bindings
                            .iter()
                            .find(|binding| binding.parameter == binder)?
                            .value
                        else {
                            return None;
                        };
                        matches!(
                            program.type_reference_table.type_reference(raw_reference),
                            crate::source_state::types::TypeReferenceNode::Generic {
                                base_symbol,
                                ..
                            } if *base_symbol == selected
                        )
                        .then_some((frame.argument_owner, raw_reference))
                    })
                });
            if let Some((argument_owner, raw_reference)) = supplying_application {
                program
                    .prepare_applied_callable_signatures_for_application(
                        argument_owner,
                        raw_reference,
                    )
                    .map_err(unserved)?;
            }
            let applied_scope =
                crate::source_state::trait_definition::AppliedTraitScope::from_conformance_type_reference(
                    program,
                    reference,
                    scope_owner,
                );
            program
                .named_conformance_member_at(selected, target, applied_scope)
                .map_err(unserved)?
                .ok_or(unserved(
                    "a static record call lost its exact declared requirement",
                ))?;
            // Point `requirement_application` at the resolved conformance for a `const`
            // alias, while preserving applied generic conformances (`Selected<7>`).
            if is_named_selected || is_generic_selected {
                reference
            } else {
                let name = crate::source_state::name::Identifier::generated(
                    program.symbols.name(selected),
                );
                program.type_reference_table.insert(
                    crate::source_state::types::TypeReferenceNode::Named {
                        symbol: selected,
                        name,
                    },
                )
            }
        };
        match site {
            Site::Expression(handle) => {
                let ExpressionNode::Call(call) = program.expression_table.expression(handle) else {
                    return Err(Stop::Defect("a copied static record lost its exact call"));
                };
                let receiver = call.receiver;
                let ExpressionNode::Name(path) = program.expression_table.expression_mut(receiver)
                else {
                    return Err(Stop::Defect(
                        "a static record receiver changed its expression kind",
                    ));
                };
                path.head_symbol = selected;
                path.symbol = selected;
                if let ExpressionNode::Call(call) = program.expression_table.expression_mut(handle)
                {
                    call.requirement_application = requirement_application;
                }
            }
            Site::Statement(handle) => {
                let Some(call) = program.statement_table.call_mut(handle) else {
                    return Err(Stop::Defect("a copied static record lost its exact call"));
                };
                call.receiver_root_symbol = selected;
                call.receiver_symbol = selected;
            }
            Site::MachineValue(_) => {}
        }
    }
    Ok(())
}

fn static_arguments_need_replacement(
    program: &TypedTrees,
    arguments: &[StaticMachineArgument],
    operands: &[Operand],
) -> bool {
    arguments.iter().any(|argument| {
        argument.authored_machine_application.is_valid()
            || operands
                .iter()
                .any(|operand| operand.parameter == argument.symbol)
            || (argument.type_reference.is_valid()
                && matches!(
                    program
                        .type_reference_table
                        .type_reference(argument.type_reference),
                    TypeReferenceNode::ConstExpression(_)
                ))
            || argument.application.is_some()
    })
}

/// Replaces forwarded static parameters (`forward<T>`) in copied calls with the
/// supplied operands and resets the copied application so it re-binds under this
/// machine.
///
/// `Build::select_provider::<Reading<Tag>, Provider<Tag>>(..)` calls stay as
/// written: per provider_selection.md ("Declaration and choice"), helpers forward
/// the authored request and consumers read parameter values from
/// `MachineSpecialization::binding_application` (via
/// `crate::source_state::product_operand::capture_static_environment`).
fn replace_static_arguments(
    program: &mut TypedTrees,
    arguments: &mut [StaticMachineArgument],
    operands: &[Operand],
    substitutions: &[(SymbolHandle, TypeReferenceHandle)],
) -> Served<()> {
    for argument in arguments {
        argument.authored_machine_application = StaticMachineApplicationHandle::invalid();
        if let Some(operand) = operands
            .iter()
            .find(|operand| operand.parameter == argument.symbol)
        {
            if matches!(
                operand.value,
                StaticMachineBindingValue::RuntimeValue { .. }
            ) {
                if let Some((_, applied)) = substitutions
                    .iter()
                    .find(|(binder, _)| *binder == operand.parameter)
                    && let TypeReferenceNode::Named { symbol, .. } =
                        *program.type_reference_table.type_reference(*applied)
                {
                    argument.symbol = symbol;
                    argument.type_reference = *applied;
                }
                continue;
            }
            *argument = operand.argument.clone();
            if matches!(operand.value, StaticMachineBindingValue::Type(_))
                && let Some((_, applied)) = substitutions
                    .iter()
                    .find(|(binder, _)| *binder == operand.parameter)
            {
                argument.type_reference = *applied;
            } else if matches!(operand.value, StaticMachineBindingValue::Machine(_))
                && argument.is_lifetime_only_application()
                && let Some((_, applied)) = substitutions
                    .iter()
                    .find(|(binder, _)| *binder == operand.parameter)
                && let TypeReferenceNode::Generic {
                    lifetime_arguments, ..
                } = program.type_reference_table.type_reference(*applied)
            {
                let lifetimes = lifetime_arguments.clone().into_boxed_slice();
                if let Some(application) = &mut argument.application {
                    application.lifetime_arguments = lifetimes;
                }
                argument.type_reference = *applied;
            }
            continue;
        }
        if argument.type_reference.is_valid()
            && let TypeReferenceNode::ConstExpression(expression) = *program
                .type_reference_table
                .type_reference(argument.type_reference)
        {
            if let Some(literal) = substituted_const_int(program, expression, operands)? {
                argument.type_reference = TypeReferenceHandle::invalid();
                argument.const_literal = Some(literal);
                argument.symbol = SymbolHandle::invalid();
                argument.path = Box::default();
                argument.type_reference = program
                    .static_operand_type_reference(argument)
                    .map_err(Stop::Defect)?;
                continue;
            }
            if let Some(folded) = substituted_const_aggregate(program, expression, operands)? {
                argument.symbol = SymbolHandle::invalid();
                argument.path = Box::default();
                argument.const_literal = None;
                argument.type_reference = program
                    .type_reference_table
                    .insert(TypeReferenceNode::ConstExpression(folded));
                continue;
            }
        }
        if let Some(application) = &mut argument.application {
            replace_static_arguments(program, &mut application.arguments, operands, substitutions)?;
            if application.member.is_valid() {
                let mut member = std::mem::take(
                    program
                        .expression_table
                        .static_member_mut(application.member)
                        .ok_or(Stop::Defect(
                            "qualified static member has no owning expression record",
                        ))?,
                );
                let result = replace_static_arguments(
                    program,
                    std::slice::from_mut(&mut member),
                    operands,
                    substitutions,
                );
                *program
                    .expression_table
                    .static_member_mut(application.member)
                    .ok_or(Stop::Defect(
                        "qualified static member lost its owning expression record",
                    ))? = member;
                result?;
            } else if argument.type_reference.is_valid()
                && argument.symbol.is_valid()
                && program.conformance_by_symbol(argument.symbol).is_some()
            {
                argument.type_reference = TypeReferenceHandle::invalid();
                argument.type_reference = program
                    .static_operand_type_reference(argument)
                    .map_err(Stop::Defect)?;
            }
        }
    }
    Ok(())
}

pub(super) fn substitute_arguments(
    program: &mut TypedTrees,
    body: &CopiedCallableBody,
    holder: SymbolHandle,
    operands: &[Operand],
    substitutions: &[(SymbolHandle, TypeReferenceHandle)],
) -> Served<()> {
    let mut callables = operands
        .iter()
        .filter_map(|operand| match &operand.value {
            StaticMachineBindingValue::Machine(argument) => {
                Some((operand.parameter, argument.symbol))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    if callables.len() > 1 && !callables.is_sorted_by_key(|(binder, _)| symbol_order(*binder)) {
        callables.sort_unstable_by_key(|(binder, _)| symbol_order(*binder));
    }
    let selected_callable = |target| {
        if callables.is_empty() {
            return None;
        }
        if callables.len() == 1 {
            return (callables[0].0 == target).then_some(callables[0].1);
        }
        callables
            .binary_search_by_key(&symbol_order(target), |(binder, _)| symbol_order(*binder))
            .ok()
            .map(|position| callables[position].1)
    };
    let mut applications = Vec::new();
    let mut substitute_call = |program: &mut TypedTrees, site: Site| -> Served<()> {
        let Some(call) = site.call(program) else {
            return Ok(());
        };
        let (orig_target, call_application, raw_arguments, has_interrupt, callback_relation) =
            match call {
                StaticArgumentCall::Expression(_, call) => (
                    call.target_symbol,
                    call.authored_machine_application,
                    call.machine_arguments.as_ref(),
                    call.installed_interrupt_operation.is_some(),
                    call.callback_result_relation,
                ),
                StaticArgumentCall::Statement(call) => (
                    call.target_symbol,
                    call.authored_machine_application,
                    call.machine_arguments.as_ref(),
                    call.installed_interrupt_operation.is_some(),
                    SymbolHandle::invalid(),
                ),
            };
        let replaced_arguments = if !raw_arguments.is_empty()
            && static_arguments_need_replacement(program, raw_arguments, operands)
        {
            let mut arguments = raw_arguments.to_vec().into_boxed_slice();
            replace_static_arguments(program, &mut arguments, operands, substitutions)?;
            Some(arguments)
        } else {
            None
        };
        let target = if orig_target.is_valid() {
            program
                .closed_requirement_application(orig_target)
                .map_or(orig_target, |closed| closed.template)
        } else {
            orig_target
        };
        let mut interrupt = if has_interrupt {
            match site {
                Site::Expression(handle) => match program.expression_table.expression(handle) {
                    ExpressionNode::Call(call) => call.installed_interrupt_operation.clone(),
                    _ => None,
                },
                Site::Statement(handle) => match program.statement_table.statement(handle) {
                    StatementNode::Call(call) => call.installed_interrupt_operation.clone(),
                    _ => None,
                },
                Site::MachineValue(_) => None,
            }
        } else {
            None
        };
        if let Some(request) = &mut interrupt {
            request.prepared = None;
            replace_static_arguments(
                program,
                std::slice::from_mut(&mut request.registrar),
                operands,
                substitutions,
            )?;
            replace_static_arguments(
                program,
                std::slice::from_mut(&mut request.timer_slot),
                operands,
                substitutions,
            )?;
        }
        if let Site::Expression(handle) = site
            && callback_relation.is_valid()
        {
            if let Some(selected) = selected_callable(callback_relation) {
                let declaration = program
                    .unique_machine_by_entry_state_symbol(selected)
                    .map_or(selected, |(machine, _)| machine.symbol);
                if let ExpressionNode::Call(call) = program.expression_table.expression_mut(handle)
                {
                    call.callback_result_relation = declaration;
                    call.target_symbol = declaration;
                }
            }
            return Ok(());
        }
        let rebound = selected_callable(target);
        if replaced_arguments.is_some() || target != orig_target || rebound.is_some() {
            let call = site
                .static_fields_mut(program)
                .ok_or(Stop::Defect("a copied call lost its source occurrence"))?;
            if let Some(arguments) = replaced_arguments {
                *call.arguments = arguments;
            }
            *call.target = target;
            if let Some(selected) = rebound {
                *call.parameter = target;
                *call.target = selected;
            }
        }
        if call_application.is_valid() {
            applications.push((call_application, rebound.map(|selected| (target, selected))));
        }
        if let Some(request) = interrupt {
            match site {
                Site::Expression(handle) => {
                    if let ExpressionNode::Call(call) =
                        program.expression_table.expression_mut(handle)
                    {
                        call.installed_interrupt_operation = Some(request);
                    }
                }
                Site::Statement(handle) => {
                    if let Some(call) = program.statement_table.call_mut(handle) {
                        call.installed_interrupt_operation = Some(request);
                    }
                }
                Site::MachineValue(_) => {}
            }
        }
        Ok(())
    };
    let calls = program
        .expression_table
        .iter_expressions_from(body.first_expression)
        .take(body.expression_count)
        .filter_map(|(handle, node)| match node {
            ExpressionNode::Call(call) if !call.build_selection.is_valid() => {
                Some(Site::Expression(handle))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    for site in calls {
        substitute_call(program, site)?;
    }
    for &handle in &body.statements {
        match program.statement_table.statement(handle) {
            StatementNode::Call(_) => substitute_call(program, Site::Statement(handle))?,
            StatementNode::Transition(transition) => {
                let targets = transition.targets();
                for handle in targets {
                    if let crate::source_state::statement::TransitionTargetNode::Named {
                        path,
                        static_machine_parameter,
                        ..
                    } = program.statement_table.transition_target_mut(handle)
                        && let Some(target) = selected_callable(path.symbol)
                    {
                        *static_machine_parameter = path.symbol;
                        path.symbol = target;
                    }
                }
            }
            _ => {}
        }
    }
    for (application, rebound) in applications {
        let app_args = program
            .expression_table
            .static_machine_application_arguments(application);
        let forwarded = if app_args.is_empty() {
            Box::default()
        } else {
            let forwarded = if callables.is_empty() {
                Box::default()
            } else {
                app_args
                    .iter()
                    .enumerate()
                    .filter_map(|(position, argument)| {
                        selected_callable(argument.symbol)?;
                        Some((u32::try_from(position).ok()?, argument.symbol))
                    })
                    .collect::<Vec<_>>()
                    .into_boxed_slice()
            };
            if static_arguments_need_replacement(program, app_args, operands) {
                let mut arguments = app_args.to_vec();
                replace_static_arguments(program, &mut arguments, operands, substitutions)?;
                program
                    .expression_table
                    .static_machine_application_arguments_mut(application)
                    .swap_with_slice(&mut arguments);
            }
            forwarded
        };
        let table = &mut program.expression_table;
        table.set_static_machine_application_bindings(application, &[]);
        let entry = table.static_machine_application_mut(application);
        if let Some((old_target, new_target)) = rebound
            && entry.registration_operation == old_target
        {
            entry.registration_operation = new_target;
        }
        entry.lexical_owner = holder;
        entry.forwarded_machine_binders = forwarded;
    }
    Ok(())
}

/// A call the generic template could not select, because an operand had the
/// type of a bound parameter, is selected in the copy once that type is
/// closed: `to_bits(result)` in `infinity<T>` at `T = f32` names the `f32`
/// overload. Only plain operands whose types the copied header states (its
/// formals and its reserved `result`) are read, and only a unique
/// non-generic family member whose formals have exactly those types is
/// taken. Any other call stays as typing left it.
pub(super) fn select_closed_overloads(
    program: &mut TypedTrees,
    expression_start: usize,
    template_symbol: SymbolHandle,
    machine_symbol: SymbolHandle,
) -> Served<()> {
    use symbols::SymbolKind;
    if expression_start > program.expression_table.expression_count() {
        return Ok(());
    }
    let pending = program
        .expression_table
        .iter_expressions_from(expression_start)
        .filter_map(|(handle, node)| match node {
            ExpressionNode::Call(call)
                if !call.target_symbol.is_valid()
                    && !call.receiver.is_valid()
                    && call.runtime_call.is_none()
                    && call.machine_arguments.is_empty()
                    && call.evidence_arguments.is_empty()
                    && !call.target.as_str().contains("::") =>
            {
                Some(handle)
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    if pending.is_empty() {
        return Ok(());
    }
    let Some(machine) = program.machine_by_symbol(machine_symbol) else {
        return Ok(());
    };
    let Some(state) = program.machine_states(machine).first() else {
        return Ok(());
    };
    let result_type = state.return_type;
    let formals = program
        .state_parameters(state)
        .iter()
        .map(|formal| (formal.symbol, formal.type_reference))
        .collect::<Vec<_>>();
    let operand_type = |program: &TypedTrees, operand: ExpressionHandle| {
        let ExpressionNode::Name(path) = program.expression_table.expression(operand) else {
            return None;
        };
        if path.members.count() != 1 || path.static_application.is_valid() {
            return None;
        }
        if path.reserved_result_of.is_valid() {
            return Some(result_type);
        }
        formals
            .iter()
            .find(|(symbol, _)| *symbol == path.symbol)
            .map(|(_, type_reference)| *type_reference)
    };
    let mut actuals = Vec::new();
    for handle in pending {
        let ExpressionNode::Call(call) = program.expression_table.expression(handle) else {
            continue;
        };
        actuals.clear();
        let mut all_valid = true;
        for &argument in program.expression_table.expression_handles(call.arguments) {
            let Some(identity) = operand_type(program, argument)
                .map(|actual| program.normalized_type_identity(actual))
                .filter(|identity| identity.is_valid())
            else {
                all_valid = false;
                break;
            };
            actuals.push(identity);
        }
        if !all_valid {
            continue;
        }
        // The same visible family typing searched: lexical declarations
        // first, then the source file's top-level declarations.
        let mut candidates = program.symbols.lexical_declaration_candidates(
            template_symbol,
            call.target.as_str(),
            &[SymbolKind::Machine],
        );
        if candidates.is_empty() {
            candidates = program.symbols.top_level_candidates_from_source(
                call.target.as_str(),
                &[SymbolKind::Machine],
                program.expression_table.source_span(handle),
            );
        }
        let mut selected = None;
        let mut ambiguous = false;
        for candidate in candidates {
            let Some(machine) = program.machine_by_symbol(candidate) else {
                continue;
            };
            if !program.machine_type_parameters(machine).is_empty()
                || machine.has_data_owner()
                || program.symbols.get(candidate).declaration_owner.is_valid()
            {
                continue;
            }
            let Some(state) = program.machine_states(machine).first() else {
                continue;
            };
            let parameters = program.state_parameters(state);
            if parameters.len() != actuals.len()
                || !parameters.iter().zip(&actuals).all(|(formal, actual)| {
                    program.normalized_type_identity(formal.type_reference) == *actual
                })
            {
                continue;
            }
            if selected.replace(candidate).is_some() {
                ambiguous = true;
                break;
            }
        }
        if ambiguous {
            continue;
        }
        let Some(target) = selected else {
            continue;
        };
        // The template's late-bound selection is shared by every
        // specialization, and each copy selects its own member here, where
        // its operand types close. The copy records that choice as its own
        // resolved occurrence at the same source coordinate.
        let shared = call.authored_call_selection;
        let own = match shared {
            Some(shared) => {
                let row = *program
                    .authored_declaration_selections()
                    .get(shared)
                    .ok_or(Stop::Defect("a copied call lost its authored selection"))?;
                if !matches!(
                    row.target(),
                    source_declarations::declaration_selection::AuthoredDeclarationSelectionTarget::LateBound(_)
                ) {
                    continue;
                }
                let own = program
                    .record_resolved_authored_declaration_selection_once(
                        row.source_span(),
                        row.exposure(),
                        row.kind(),
                        target,
                    )
                    .map_err(|_| Stop::Defect("a copied call cannot record its own selection"))?;
                program
                    .expression_table
                    .replace_authored_selection_occurrence(handle, shared, own);
                Some(own)
            }
            None => None,
        };
        if let ExpressionNode::Call(call) = program.expression_table.expression_mut(handle) {
            call.target_symbol = target;
            call.authored_call_selection = own;
        }
    }
    Ok(())
}
