use crate::source_state::{
    TypedTrees,
    expression::{BinaryOperator, ExpressionHandle, ExpressionNode},
    types::{PrimitiveType, TypeReferenceHandle},
};
use bignum::{BigInt, BigRational};
use numeric_literals::LandedIntegerType;
use numerics::arithmetic::ArithmeticDomain;
use semantic_vocabulary::{IntegerType, IntegerValue};

pub struct AnonymousNumericValue {
    pub value: BigRational,
    pub fractional_origin: ExpressionHandle,
}

struct NumericValue {
    value: BigRational,
    primitive: Option<PrimitiveType>,
    type_reference: Option<TypeReferenceHandle>,
    fractional_origin: ExpressionHandle,
}

pub struct ClosedIntegerValue {
    pub value: BigInt,
    pub primitive: Option<PrimitiveType>,
    pub type_reference: Option<TypeReferenceHandle>,
}

impl NumericValue {
    fn anonymous(value: BigRational) -> Self {
        Self {
            value,
            primitive: None,
            type_reference: None,
            fractional_origin: ExpressionHandle::invalid(),
        }
    }
}

pub fn evaluate_anonymous_value<const ALLOW_DECIMAL_LITERALS: bool>(
    program: &TypedTrees,
    expression: ExpressionHandle,
    selected_arms: &[(ExpressionHandle, ExpressionHandle)],
    builtin: &mut impl FnMut(ExpressionHandle) -> bool,
) -> Option<AnonymousNumericValue> {
    let value = evaluate_value::<ALLOW_DECIMAL_LITERALS>(
        program,
        expression,
        selected_arms,
        None,
        builtin,
        &mut |_| None,
    )?;
    Some(AnonymousNumericValue {
        value: value.value,
        fractional_origin: value.fractional_origin,
    })
}

pub fn has_anonymous_numeric_results(program: &TypedTrees, expression: ExpressionHandle) -> bool {
    fn visit(
        program: &TypedTrees,
        expression: ExpressionHandle,
        active: &mut Vec<ExpressionHandle>,
    ) -> bool {
        if !program.expression_table.expression_is_valid(expression) || active.contains(&expression)
        {
            return false;
        }
        match program.expression_table.expression(expression) {
            ExpressionNode::Match(dispatch) => {
                let arms = program.expression_table.match_arms(dispatch.arms);
                if arms.is_empty() {
                    return false;
                }
                active.push(expression);
                let anonymous = arms.iter().all(|arm| visit(program, arm.value, active));
                active.pop();
                anonymous
            }
            // Direct leaves need no evaluator stacks. Preserve the exact parser
            // for magnitudes outside the inline representation.
            ExpressionNode::Integer(literal) => {
                literal.landing().is_none()
                    && (literal.bits_u64().is_some() || literal.value_bignum().is_some())
            }
            ExpressionNode::Float(literal) => {
                literal.landing().is_none()
                    && BigRational::from_decimal_str(literal.text()).is_some()
            }
            ExpressionNode::Binary(_) => {
                evaluate_anonymous_value::<true>(program, expression, &[], &mut |expression| {
                    has_anonymous_operator_meaning(program, expression)
                })
                .is_some()
            }
            _ => false,
        }
    }
    visit(program, expression, &mut Vec::new())
}

impl TypedTrees {
    pub fn closed_integer_expression_value_in(
        &self,
        expression: ExpressionHandle,
        machine: symbols::SymbolHandle,
    ) -> Option<BigInt> {
        let recipe = self.constant_recipe_for_contract_expression(expression);
        if let Some(value) = self.closed_constant_recipe_value(recipe) {
            return Some(value.clone());
        }
        Some(self.closed_integer_value_in(expression, machine)?.value)
    }

    pub fn closed_integer_value_in(
        &self,
        expression: ExpressionHandle,
        machine: symbols::SymbolHandle,
    ) -> Option<ClosedIntegerValue> {
        let value = evaluate_value::<true>(
            self,
            expression,
            &[],
            Some(machine),
            &mut |expression| has_anonymous_operator_meaning(self, expression),
            &mut |_| None,
        )?;
        Some(ClosedIntegerValue {
            value: value.value.to_integer_exact()?,
            primitive: value.primitive,
            type_reference: value.type_reference,
        })
    }
}

fn evaluate_value<const ALLOW_DECIMAL_LITERALS: bool>(
    program: &TypedTrees,
    expression: ExpressionHandle,
    selected_arms: &[(ExpressionHandle, ExpressionHandle)],
    typed_owner: Option<symbols::SymbolHandle>,
    builtin: &mut impl FnMut(ExpressionHandle) -> bool,
    binding: &mut impl FnMut(ExpressionHandle) -> Option<(BigInt, TypeReferenceHandle)>,
) -> Option<NumericValue> {
    enum Step {
        Enter(ExpressionHandle),
        Leave(ExpressionHandle),
        Binary(ExpressionHandle, BinaryOperator),
        Cast(TypeReferenceHandle),
    }
    let mut pending = vec![Step::Enter(expression)];
    let mut active = Vec::new();
    let mut values: Vec<NumericValue> = Vec::new();
    let mut fractional_origin = ExpressionHandle::invalid();
    while let Some(step) = pending.pop() {
        match step {
            Step::Enter(expression) => {
                if !program.expression_table.expression_is_valid(expression)
                    || active.contains(&expression)
                {
                    return None;
                }
                if let Some((value, type_reference)) = binding(expression) {
                    typed_owner?;
                    let primitive = program.primitive_type_reference(type_reference)?;
                    land_integer_big(&value, primitive)?;
                    values.push(NumericValue {
                        value: BigRational::from_integer(value),
                        primitive: Some(primitive),
                        type_reference: Some(type_reference),
                        fractional_origin: ExpressionHandle::invalid(),
                    });
                    continue;
                }
                match program.expression_table.expression(expression) {
                    ExpressionNode::Match(dispatch) => {
                        let mut selections = selected_arms
                            .iter()
                            .filter(|(owner, _)| *owner == expression);
                        let (_, selected) = selections.next()?;
                        if selections.any(|(_, other)| other != selected) {
                            return None;
                        }
                        let arms = program.expression_table.match_arms(dispatch.arms);
                        if arms.len() != dispatch.arms.len()
                            || !arms.iter().any(|arm| arm.value == *selected)
                        {
                            return None;
                        }
                        active.push(expression);
                        pending.push(Step::Leave(expression));
                        pending.push(Step::Enter(*selected));
                    }
                    ExpressionNode::Integer(literal) if literal.landing().is_none() => values.push(
                        NumericValue::anonymous(BigRational::from_integer(literal.value_bignum()?)),
                    ),
                    ExpressionNode::Float(literal)
                        if ALLOW_DECIMAL_LITERALS && literal.landing().is_none() =>
                    {
                        let value = BigRational::from_decimal_str(literal.text())?;
                        if !fractional_origin.is_valid() && value.to_integer_exact().is_none() {
                            fractional_origin = expression;
                        }
                        values.push(NumericValue::anonymous(value));
                    }
                    ExpressionNode::Integer(literal) if typed_owner.is_some() => {
                        let landing = literal.landing()?;
                        let (primitive, atom) = literal_carrier(landing.landed_type)?;
                        let symbol = program.symbols.builtin_atom_symbol(atom)?;
                        let type_reference = program
                            .type_reference_table
                            .find_arithmetic_result_type_reference(symbol, landing.domain)?;
                        let value = literal.value_bignum()?;
                        land_integer_big(&value, primitive)?;
                        values.push(NumericValue {
                            value: BigRational::from_integer(value),
                            primitive: Some(primitive),
                            type_reference: Some(type_reference),
                            fractional_origin: ExpressionHandle::invalid(),
                        });
                    }
                    ExpressionNode::Cast(cast)
                        if typed_owner.is_some() && !cast.form.is_recast() =>
                    {
                        if !program.contains_type_reference(cast.result_type)
                            || !program
                                .primitive_type_reference(cast.result_type)
                                .is_some_and(|primitive| {
                                    primitive.is_fixed_integer()
                                        || matches!(primitive, PrimitiveType::UnboundedInteger(_))
                                })
                        {
                            return None;
                        }
                        active.push(expression);
                        pending.push(Step::Leave(expression));
                        pending.push(Step::Cast(cast.result_type));
                        pending.push(Step::Enter(cast.value));
                    }
                    ExpressionNode::Name(path) if typed_owner.is_some() => {
                        let declaration = program.const_declaration_by_symbol(path.symbol)?;
                        active.push(expression);
                        pending.push(Step::Leave(expression));
                        pending.push(Step::Cast(declaration.declared_type));
                        pending.push(Step::Enter(declaration.materialized_initializer));
                    }
                    ExpressionNode::Binary(binary)
                        if typed_owner.is_some() || builtin(expression) =>
                    {
                        active.push(expression);
                        pending.push(Step::Leave(expression));
                        pending.push(Step::Binary(expression, binary.operator));
                        pending.push(Step::Enter(binary.right));
                        pending.push(Step::Enter(binary.left));
                    }
                    _ => return None,
                }
            }
            Step::Leave(expression) => {
                if active.pop() != Some(expression) {
                    return None;
                }
            }
            Step::Cast(reference) => {
                let source = values.pop()?;
                let value = source.value.to_integer_exact()?;
                let primitive = program.primitive_type_reference(reference)?;
                land_integer_big(&value, primitive)?;
                values.push(NumericValue {
                    value: BigRational::from_integer(value),
                    primitive: Some(primitive),
                    type_reference: Some(reference),
                    fractional_origin: source.fractional_origin,
                });
            }
            Step::Binary(expression, operator) => {
                let right = values.pop()?;
                let left = values.pop()?;
                let mut value = apply_numeric(
                    program,
                    typed_owner,
                    expression,
                    operator,
                    left,
                    right,
                    builtin,
                )?;
                if !fractional_origin.is_valid() && value.value.to_integer_exact().is_none() {
                    fractional_origin = expression;
                }
                value.fractional_origin = fractional_origin;
                values.push(value);
            }
        }
    }
    if values.len() != 1 {
        return None;
    }
    let mut value = values.pop()?;
    value.fractional_origin = fractional_origin;
    Some(value)
}

fn apply_numeric(
    program: &TypedTrees,
    typed_owner: Option<symbols::SymbolHandle>,
    expression: ExpressionHandle,
    operator: BinaryOperator,
    left: NumericValue,
    right: NumericValue,
    builtin: &mut impl FnMut(ExpressionHandle) -> bool,
) -> Option<NumericValue> {
    if left.primitive.is_none() && right.primitive.is_none() {
        if typed_owner.is_some() && !builtin(expression) {
            return None;
        }
        return Some(NumericValue::anonymous(match operator {
            BinaryOperator::Add => left.value.add(&right.value),
            BinaryOperator::Subtract => left.value.sub(&right.value),
            BinaryOperator::Multiply => left.value.mul(&right.value),
            BinaryOperator::Divide => left.value.div(&right.value)?,
            _ => return None,
        }));
    }
    let machine = typed_owner?;
    let spelling = match operator {
        BinaryOperator::Add => language_core::OperatorSpelling::Add,
        BinaryOperator::Subtract => language_core::OperatorSpelling::Subtract,
        BinaryOperator::Multiply => language_core::OperatorSpelling::Multiply,
        BinaryOperator::Divide => language_core::OperatorSpelling::Divide,
        BinaryOperator::Modulo => language_core::OperatorSpelling::Modulo,
        _ => return None,
    };
    let references = [left.type_reference, right.type_reference];
    if !machine.is_valid()
        && program
            .machine_specializations
            .iter()
            .any(|specialization| {
                !crate::source_state::operator::selected_trait_operator_meanings(
                    program,
                    specialization.instance,
                    spelling,
                    &references,
                )
                .is_empty()
            })
    {
        return None;
    }
    if !crate::source_state::operator::has_builtin_spelled_expression_meaning(
        program,
        machine,
        expression,
        spelling,
        &references,
    ) || left
        .primitive
        .zip(right.primitive)
        .is_some_and(|(left, right)| left != right)
    {
        return None;
    }
    let primitive = left.primitive.or(right.primitive)?;
    let left_policy = left
        .type_reference
        .map(|reference| program.type_reference_table.arithmetic_domain(reference));
    let right_policy = right
        .type_reference
        .map(|reference| program.type_reference_table.arithmetic_domain(reference));
    if left_policy
        .zip(right_policy)
        .is_some_and(|(left, right)| left != right)
    {
        return None;
    }
    let policy = left_policy.or(right_policy)?;
    let integer = integer_carrier(primitive)?;
    if integer.is_unbounded() && policy != ArithmeticDomain::Exact {
        return None;
    }
    let left_value = land_integer_big(&left.value.to_integer_exact()?, primitive)?;
    let right_value = land_integer_big(&right.value.to_integer_exact()?, primitive)?;
    let result = match (policy, operator) {
        (ArithmeticDomain::Exact | ArithmeticDomain::Trapping, BinaryOperator::Add) => {
            integer.exact_add_big(integer, &left_value, integer, &right_value)
        }
        (ArithmeticDomain::Exact | ArithmeticDomain::Trapping, BinaryOperator::Subtract) => {
            integer.exact_sub_big(integer, &left_value, integer, &right_value)
        }
        (ArithmeticDomain::Exact | ArithmeticDomain::Trapping, BinaryOperator::Multiply) => {
            integer.exact_mul_big(&left_value, &right_value)
        }
        (ArithmeticDomain::Exact | ArithmeticDomain::Trapping, BinaryOperator::Divide) => {
            integer.exact_div_big(&left_value, &right_value)
        }
        (ArithmeticDomain::Exact | ArithmeticDomain::Trapping, BinaryOperator::Modulo) => {
            integer.exact_rem_big(&left_value, &right_value)
        }
        (ArithmeticDomain::Wrapping, BinaryOperator::Add) => {
            integer.wrapping_add_big(&left_value, &right_value)
        }
        (ArithmeticDomain::Wrapping, BinaryOperator::Subtract) => {
            integer.wrapping_sub_big(&left_value, &right_value)
        }
        (ArithmeticDomain::Wrapping, BinaryOperator::Multiply) => {
            integer.wrapping_mul_big(&left_value, &right_value)
        }
        (ArithmeticDomain::Wrapping, BinaryOperator::Divide) => {
            integer.wrapping_div_big(&left_value, &right_value)
        }
        (ArithmeticDomain::Wrapping, BinaryOperator::Modulo) => {
            integer.wrapping_rem_big(&left_value, &right_value)
        }
        (ArithmeticDomain::Saturating, BinaryOperator::Add) => {
            integer.saturating_add_big(&left_value, &right_value)
        }
        (ArithmeticDomain::Saturating, BinaryOperator::Subtract) => {
            integer.saturating_sub_big(&left_value, &right_value)
        }
        (ArithmeticDomain::Saturating, BinaryOperator::Multiply) => {
            integer.saturating_mul_big(&left_value, &right_value)
        }
        (ArithmeticDomain::Saturating, BinaryOperator::Divide) => {
            integer.saturating_div_big(&left_value, &right_value)
        }
        (ArithmeticDomain::Saturating, BinaryOperator::Modulo) => {
            integer.saturating_rem_big(&left_value, &right_value)
        }
        _ => return None,
    }?;
    Some(NumericValue {
        value: BigRational::from_integer(result),
        primitive: Some(primitive),
        type_reference: left.type_reference.or(right.type_reference),
        fractional_origin: ExpressionHandle::invalid(),
    })
}

pub fn land_integer(value: &BigInt, primitive: PrimitiveType) -> Option<IntegerValue> {
    integer_carrier(primitive)?.compact_literal(value)
}

fn land_integer_big(value: &BigInt, primitive: PrimitiveType) -> Option<BigInt> {
    integer_carrier(primitive)?
        .admits_big(value)
        .then(|| value.clone())
}

fn integer_carrier(primitive: PrimitiveType) -> Option<IntegerType> {
    match primitive {
        PrimitiveType::Integer(fixed) => IntegerType::from_fixed(fixed),
        PrimitiveType::UnboundedInteger(sign) => Some(IntegerType::unbounded(sign)),
        _ => None,
    }
}

fn literal_carrier(
    landing: LandedIntegerType,
) -> Option<(PrimitiveType, symbols::BuiltinTypeAtom)> {
    match landing {
        LandedIntegerType::Fixed(carrier) => Some((
            PrimitiveType::Integer(carrier),
            symbols::BuiltinTypeAtom::Integer(carrier),
        )),
        LandedIntegerType::Unbounded(sign) => Some((
            PrimitiveType::UnboundedInteger(sign),
            symbols::BuiltinTypeAtom::UnboundedInteger(sign),
        )),
        LandedIntegerType::Addr => None,
    }
}
pub fn has_anonymous_operator_meaning(program: &TypedTrees, expression: ExpressionHandle) -> bool {
    let Some(binary) = program.expression_table.binary_node(expression) else {
        return false;
    };
    use language_core::OperatorSpelling;
    let spelling = match binary.operator {
        BinaryOperator::Add => OperatorSpelling::Add,
        BinaryOperator::Subtract => OperatorSpelling::Subtract,
        BinaryOperator::Multiply => OperatorSpelling::Multiply,
        BinaryOperator::Divide => OperatorSpelling::Divide,
        _ => return false,
    };
    has_builtin_anonymous_operands(program, expression, spelling)
}

pub fn has_builtin_anonymous_operands(
    program: &TypedTrees,
    expression: ExpressionHandle,
    _spelling: language_core::OperatorSpelling,
) -> bool {
    use crate::declaration_selection::AuthoredDeclarationSelectionIntrinsic as Intrinsic;
    use crate::declaration_selection::AuthoredDeclarationSelectionKind as Kind;
    use crate::declaration_selection::AuthoredDeclarationSelectionLateBinding as LateBinding;
    use crate::declaration_selection::AuthoredDeclarationSelectionTarget as Target;
    program
        .expression_table
        .authored_selection_occurrences(expression)
        .all(|occurrence| {
            program
                .authored_declaration_selections()
                .get(occurrence)
                .is_some_and(|selection| match selection.target() {
                    Target::Resolved(resolved) if selection.kind() == Kind::Call => matches!(
                        program.symbols.get(resolved.selected_symbol()).kind,
                        symbols::SymbolKind::Machine
                            | symbols::SymbolKind::State
                            | symbols::SymbolKind::Operator
                    ),
                    Target::Resolved(resolved) if selection.kind() == Kind::DomainMembership => {
                        program.symbols.get(resolved.selected_symbol()).kind
                            == symbols::SymbolKind::Domain
                    }
                    Target::Intrinsic(
                        Intrinsic::BuiltinOperator | Intrinsic::CoreIntegerOperator(_),
                    )
                    | Target::LateBound(LateBinding::CheckedOperator) => true,
                    Target::Resolved(resolved) => {
                        program.symbols.get(resolved.selected_symbol()).kind
                            == symbols::SymbolKind::Const
                    }
                    _ => false,
                })
        })
}
