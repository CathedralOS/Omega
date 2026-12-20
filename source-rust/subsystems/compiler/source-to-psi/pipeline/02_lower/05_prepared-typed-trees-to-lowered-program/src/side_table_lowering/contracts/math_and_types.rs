// Mathematical integer (`Int`/`Nat`/`embed`), callback contract calls, float semantics, and type-equality proposition lowering.

use super::*;

pub(super) const CORE_NAT_MODULE: &[&str] = &["language", "core", "math", "nat"];

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum CoreNatBinaryOp {
    Add,
    Multiply,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum MathIntegerCastTarget {
    Int,
    Nat,
}

pub(super) fn core_nat_binary_op(
    context: &SideTableContext<'_>,
    call: &syntax_trees::expression::TableCallExpression,
) -> Option<CoreNatBinaryOp> {
    if !call.callee.is_valid() {
        return None;
    }
    let ExpressionNode::Name { members, .. } = context.syntax.expressions.expression(call.callee)
    else {
        return None;
    };
    let path = context.syntax.expressions.identifier_path_members(*members);
    if super::super::access::library_member(context, path, CORE_NAT_MODULE, "add") {
        Some(CoreNatBinaryOp::Add)
    } else if super::super::access::library_member(context, path, CORE_NAT_MODULE, "mul") {
        Some(CoreNatBinaryOp::Multiply)
    } else {
        None
    }
}

pub(super) fn math_integer_cast_target(
    context: &SideTableContext<'_>,
    type_ref: syntax_trees::types::TypeReferenceHandle,
) -> Option<MathIntegerCastTarget> {
    if !type_ref.is_valid() {
        return None;
    }
    match context.syntax.type_references.type_reference(type_ref) {
        syntax_trees::types::TypeReferenceNode::Named(ident) => {
            if ident.as_str(context.syntax) == "Int" {
                Some(MathIntegerCastTarget::Int)
            } else if super::super::access::library_member(
                context,
                std::slice::from_ref(ident),
                CORE_NAT_MODULE,
                "Nat",
            ) {
                Some(MathIntegerCastTarget::Nat)
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(super) fn intrinsic_expression(
    context: &SideTableContext<'_>,
    expression: ExpressionHandle,
) -> Option<IntrinsicDeclaration> {
    let symbol = context.effective_expression_symbol(None, expression)?;
    context.resolved.intrinsic(symbol.raw())
}

pub(super) fn is_non_negative_integer_math_term(term: &IntegerMathTerm) -> bool {
    match term {
        IntegerMathTerm::IntegerLiteral(literal) => !literal.negative(),
        IntegerMathTerm::MathValue { source_type, .. } => {
            source_type.sign() == IntegerSign::Unsigned
        }
        IntegerMathTerm::Embed(scalar) => matches!(
            scalar.scalar_type(),
            ScalarType::Integer(int_type) if int_type.sign() == IntegerSign::Unsigned
        ),
        IntegerMathTerm::Add(left, right) | IntegerMathTerm::Multiply(left, right) => {
            is_non_negative_integer_math_term(left) && is_non_negative_integer_math_term(right)
        }
        IntegerMathTerm::Subtract(..)
        | IntegerMathTerm::ShiftLeft { .. }
        | IntegerMathTerm::Quotient(..)
        | IntegerMathTerm::Remainder(..) => false,
    }
}

pub(super) fn is_integer_math_expr(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expr_handle: ExpressionHandle,
) -> bool {
    if !expr_handle.is_valid() {
        return false;
    }
    if is_address_bound_expr(context, expr_handle) {
        return true;
    }
    match context.syntax.expressions.expression(expr_handle) {
        ExpressionNode::Call(call) => {
            matches!(
                intrinsic_expression(context, expr_handle),
                Some(
                    IntrinsicDeclaration::Embed
                        | IntrinsicDeclaration::IntegerQuotient
                        | IntrinsicDeclaration::IntegerRemainder
                )
            ) || core_nat_binary_op(context, call).is_some()
        }
        ExpressionNode::Cast(cast) => {
            cast.domain == numerics::arithmetic::ArithmeticDomain::Exact
                && math_integer_cast_target(context, cast.target_type).is_some()
        }
        ExpressionNode::Binary(bin) => {
            // Remainder follows its operands. An exact machine remainder
            // retains the carrier's divisor and signed overflow obligations.
            is_integer_math_expr(context, scope, bin.left)
                || is_integer_math_expr(context, scope, bin.right)
        }
        ExpressionNode::Unary(unary) => is_integer_math_expr(context, scope, unary.operand),
        ExpressionNode::StructLiteral(_) => matches!(
            intrinsic_expression(context, expr_handle),
            Some(IntrinsicDeclaration::NaturalZero | IntrinsicDeclaration::NaturalSuccessor)
        ),
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(*members);
            if idents.len() == 1
                && let Some((substituted, caller_scope)) =
                    scope.resolve_arg_substitution(idents[0].as_str(context.syntax))
            {
                return is_integer_math_expr(context, &caller_scope, substituted);
            }
            intrinsic_expression(context, expr_handle) == Some(IntrinsicDeclaration::NaturalZero)
        }
        _ => false,
    }
}

pub(super) fn lower_integer_math_comparison(
    machine_id: MachineId,
    operator: BinaryOperator,
    left: IntegerMathTerm,
    right: IntegerMathTerm,
) -> Checked<Proposition> {
    match operator {
        BinaryOperator::Equal => {
            let (left, right) = if left > right {
                (right, left)
            } else {
                (left, right)
            };
            Ok(Proposition::IntegerMathEqual(left, right))
        }
        BinaryOperator::NotEqual => crate::canonical::disjunction(
            vec![
                Proposition::IntegerMathLessThan(left.clone(), right.clone()),
                Proposition::IntegerMathLessThan(right, left),
            ],
            machine_id,
        ),
        BinaryOperator::Less => Ok(Proposition::IntegerMathLessThan(left, right)),
        BinaryOperator::LessOrEqual => Ok(Proposition::IntegerMathLessOrEqual(left, right)),
        BinaryOperator::Greater => Ok(Proposition::IntegerMathLessThan(right, left)),
        BinaryOperator::GreaterOrEqual => Ok(Proposition::IntegerMathLessOrEqual(right, left)),
        _ => Err(refuse(
            machine_id,
            Construct::Machine,
            Unserved::Expression("unsupported mathematical integer comparison"),
        )),
    }
}

#[derive(Clone)]
pub(super) struct RationalMathTerm {
    pub(super) numerator: IntegerMathTerm,
    denominator: IntegerMathTerm,
    is_rational: bool, // True when formed via `/` or decimal literal; never implicitly narrows to Int/Nat.
    nonzero_obligations: Vec<IntegerMathTerm>, // Every divisor formed inside this term.
}

impl RationalMathTerm {
    fn from_integer(term: IntegerMathTerm) -> Self {
        Self {
            numerator: term,
            denominator: IntegerMathTerm::literal(IntegerValue::Unsigned(1)),
            is_rational: false,
            nonzero_obligations: Vec::new(),
        }
    }
}

fn unlanded_decimal_rational(
    context: &SideTableContext<'_>,
    spelling: &syntax_trees::FloatSpelling,
) -> Option<bignum::BigRational> {
    let raw = spelling.as_str(context.syntax).trim();
    if raw.is_empty()
        || raw.ends_with("f32")
        || raw.ends_with("f64")
        || raw.eq_ignore_ascii_case("nan")
        || raw.eq_ignore_ascii_case("inf")
        || raw.eq_ignore_ascii_case("infinity")
    {
        return None;
    }
    bignum::BigRational::from_decimal_str(raw)
}

fn big_int_to_math_term(value: &bignum::BigInt) -> Option<IntegerMathTerm> {
    let magnitude = value.abs().to_u128()?;
    let negative = value.is_negative() && magnitude != 0;
    let literal = IntegerMathLiteral::new(negative, magnitude).ok()?;
    Some(IntegerMathTerm::IntegerLiteral(literal))
}

pub(super) fn eval_closed_math_int(term: &IntegerMathTerm) -> Option<bignum::BigInt> {
    proof_admission::ClosedIntegerEvaluator::default()
        .evaluate_closed(term)
        .ok()
        .flatten()
}

fn math_term_is_literal_one(term: &IntegerMathTerm) -> bool {
    matches!(
        term,
        IntegerMathTerm::IntegerLiteral(literal)
            if !literal.negative() && literal.magnitude() == 1
    )
}

fn negate_math_term(term: IntegerMathTerm) -> IntegerMathTerm {
    if let IntegerMathTerm::IntegerLiteral(literal) = &term {
        if literal.magnitude() == 0 {
            return term;
        }
        if let Ok(negated) = IntegerMathLiteral::new(!literal.negative(), literal.magnitude()) {
            return IntegerMathTerm::IntegerLiteral(negated);
        }
    }
    IntegerMathTerm::Subtract(
        Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(0))),
        Box::new(term),
    )
}

fn multiply_math_terms(left: IntegerMathTerm, right: IntegerMathTerm) -> IntegerMathTerm {
    if math_term_is_literal_one(&left) {
        return right;
    }
    if math_term_is_literal_one(&right) {
        return left;
    }
    if let (Some(left_val), Some(right_val)) =
        (eval_closed_math_int(&left), eval_closed_math_int(&right))
        && let Some(product) = big_int_to_math_term(&left_val.mul(&right_val))
    {
        return product;
    }
    IntegerMathTerm::Multiply(Box::new(left), Box::new(right))
}

fn reduce_constant_rational(
    mut numerator: IntegerMathTerm,
    mut denominator: IntegerMathTerm,
) -> (IntegerMathTerm, IntegerMathTerm) {
    if let Some(den_val) = eval_closed_math_int(&denominator)
        && !den_val.is_zero()
    {
        if let Some(num_val) = eval_closed_math_int(&numerator) {
            let common = num_val.gcd(&den_val);
            if let (Some((reduced_num, _)), Some((reduced_den, _))) =
                (num_val.div_rem(&common), den_val.div_rem(&common))
            {
                let (signed_num, signed_den) = if reduced_den.is_negative() {
                    (reduced_num.negate(), reduced_den.negate())
                } else {
                    (reduced_num, reduced_den)
                };
                if let (Some(num_term), Some(den_term)) = (
                    big_int_to_math_term(&signed_num),
                    big_int_to_math_term(&signed_den),
                ) {
                    return (num_term, den_term);
                }
            }
        }
        if den_val.is_negative() {
            numerator = negate_math_term(numerator);
            denominator = negate_math_term(denominator);
        }
    }
    (numerator, denominator)
}

/// Returns `Some(true)` if `expr_handle` is a pure anonymous expression containing
/// mathematical `/` or an unlanded decimal literal, `Some(false)` if it is purely
/// anonymous integer arithmetic, or `None` if it contains typed/runtime subexpressions.
pub(super) fn pure_anonymous_rational_marker(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expr_handle: ExpressionHandle,
) -> Option<bool> {
    if !expr_handle.is_valid() {
        return None;
    }
    match context.syntax.expressions.expression(expr_handle) {
        ExpressionNode::Integer(literal) => literal.landing().is_none().then_some(false),
        ExpressionNode::Float(spelling) => {
            unlanded_decimal_rational(context, spelling).map(|_| true)
        }
        ExpressionNode::Binary(bin) => match bin.operator {
            BinaryOperator::Add | BinaryOperator::Subtract | BinaryOperator::Multiply => {
                let left = pure_anonymous_rational_marker(context, scope, bin.left)?;
                let right = pure_anonymous_rational_marker(context, scope, bin.right)?;
                Some(left || right)
            }
            BinaryOperator::Divide => {
                pure_anonymous_rational_marker(context, scope, bin.left)?;
                pure_anonymous_rational_marker(context, scope, bin.right)?;
                Some(true)
            }
            _ => None,
        },
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(*members);
            if idents.len() == 1
                && let Some((substituted, caller_scope)) =
                    scope.resolve_arg_substitution(idents[0].as_str(context.syntax))
            {
                return pure_anonymous_rational_marker(context, &caller_scope, substituted);
            }
            None
        }
        _ => None,
    }
}

pub(super) fn should_lower_as_rational_comparison(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    left: ExpressionHandle,
    right: ExpressionHandle,
) -> bool {
    if is_integer_math_expr(context, scope, left) || is_integer_math_expr(context, scope, right) {
        return true;
    }
    matches!(
        (
            pure_anonymous_rational_marker(context, scope, left),
            pure_anonymous_rational_marker(context, scope, right),
        ),
        (Some(left_rat), Some(right_rat)) if left_rat || right_rat
    )
}

pub(super) fn lower_rational_math_term(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expr_handle: ExpressionHandle,
) -> Checked<RationalMathTerm> {
    let node = context.syntax.expressions.expression(expr_handle).clone();
    match node {
        ExpressionNode::Float(spelling) => {
            let rational = unlanded_decimal_rational(context, &spelling).ok_or_else(|| {
                refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression("unsupported float literal in mathematical rational term"),
                )
            })?;
            let numerator = big_int_to_math_term(rational.numerator()).ok_or_else(|| {
                refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression("mathematical rational numerator exceeds 128 bits"),
                )
            })?;
            let denominator = big_int_to_math_term(rational.denominator()).ok_or_else(|| {
                refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression("mathematical rational denominator exceeds 128 bits"),
                )
            })?;
            Ok(RationalMathTerm {
                numerator,
                denominator,
                is_rational: true,
                nonzero_obligations: Vec::new(),
            })
        }
        ExpressionNode::Binary(bin) => {
            let mut left = lower_rational_math_term(context, scope, bin.left)?;
            let right = lower_rational_math_term(context, scope, bin.right)?;
            left.nonzero_obligations.extend(right.nonzero_obligations);
            match bin.operator {
                BinaryOperator::Add | BinaryOperator::Subtract => {
                    let is_rational = left.is_rational || right.is_rational;
                    let (numerator, denominator) = if left.denominator == right.denominator {
                        let combined = if bin.operator == BinaryOperator::Add {
                            IntegerMathTerm::Add(
                                Box::new(left.numerator),
                                Box::new(right.numerator),
                            )
                        } else {
                            IntegerMathTerm::Subtract(
                                Box::new(left.numerator),
                                Box::new(right.numerator),
                            )
                        };
                        (combined, left.denominator)
                    } else {
                        let scaled_left =
                            multiply_math_terms(left.numerator, right.denominator.clone());
                        let scaled_right =
                            multiply_math_terms(right.numerator, left.denominator.clone());
                        let combined = if bin.operator == BinaryOperator::Add {
                            IntegerMathTerm::Add(Box::new(scaled_left), Box::new(scaled_right))
                        } else {
                            IntegerMathTerm::Subtract(Box::new(scaled_left), Box::new(scaled_right))
                        };
                        let common_den = multiply_math_terms(left.denominator, right.denominator);
                        (combined, common_den)
                    };
                    let (numerator, denominator) = reduce_constant_rational(numerator, denominator);
                    Ok(RationalMathTerm {
                        numerator,
                        denominator,
                        is_rational,
                        nonzero_obligations: left.nonzero_obligations,
                    })
                }
                BinaryOperator::Multiply => {
                    let is_rational = left.is_rational || right.is_rational;
                    let numerator = multiply_math_terms(left.numerator, right.numerator);
                    let denominator = multiply_math_terms(left.denominator, right.denominator);
                    let (numerator, denominator) = reduce_constant_rational(numerator, denominator);
                    Ok(RationalMathTerm {
                        numerator,
                        denominator,
                        is_rational,
                        nonzero_obligations: left.nonzero_obligations,
                    })
                }
                BinaryOperator::Divide => {
                    if let Some(divisor_value) = eval_closed_math_int(&right.numerator)
                        && divisor_value.is_zero()
                    {
                        return Err(refuse(
                            scope.machine_id,
                            Construct::Machine,
                            Unserved::Expression("division by zero in mathematical division"),
                        ));
                    }
                    left.nonzero_obligations.push(right.numerator.clone());
                    let numerator = multiply_math_terms(left.numerator, right.denominator);
                    let denominator = multiply_math_terms(left.denominator, right.numerator);
                    let (numerator, denominator) = reduce_constant_rational(numerator, denominator);
                    Ok(RationalMathTerm {
                        numerator,
                        denominator,
                        is_rational: true,
                        nonzero_obligations: left.nonzero_obligations,
                    })
                }
                BinaryOperator::Modulo => {
                    let left_invalid = left.is_rational
                        && !(pure_anonymous_rational_marker(context, scope, bin.left).is_some()
                            && math_term_is_literal_one(&left.denominator));
                    let right_invalid = right.is_rational
                        && !(pure_anonymous_rational_marker(context, scope, bin.right).is_some()
                            && math_term_is_literal_one(&right.denominator));
                    if left_invalid || right_invalid {
                        return Err(refuse(
                            scope.machine_id,
                            Construct::Machine,
                            Unserved::Expression(
                                "mathematical rational cannot implicitly narrow to an integer",
                            ),
                        ));
                    }
                    Ok(RationalMathTerm {
                        numerator: IntegerMathTerm::Remainder(
                            Box::new(left.numerator),
                            Box::new(right.numerator),
                        ),
                        denominator: IntegerMathTerm::literal(IntegerValue::Unsigned(1)),
                        is_rational: false,
                        nonzero_obligations: left.nonzero_obligations,
                    })
                }
                _ => Err(refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression("unsupported operator in mathematical rational term"),
                )),
            }
        }
        ExpressionNode::Call(call) => {
            let selected = intrinsic_expression(context, expr_handle);
            let args = context
                .syntax
                .expressions
                .expression_handles(call.arguments);
            if matches!(
                selected,
                Some(
                    IntrinsicDeclaration::IntegerQuotient | IntrinsicDeclaration::IntegerRemainder
                )
            ) && args.len() == 2
            {
                let mut dividend = lower_rational_math_term(context, scope, args[0])?;
                let divisor = lower_rational_math_term(context, scope, args[1])?;
                let dividend_invalid = dividend.is_rational
                    && !(pure_anonymous_rational_marker(context, scope, args[0]).is_some()
                        && math_term_is_literal_one(&dividend.denominator));
                let divisor_invalid = divisor.is_rational
                    && !(pure_anonymous_rational_marker(context, scope, args[1]).is_some()
                        && math_term_is_literal_one(&divisor.denominator));
                if dividend_invalid || divisor_invalid {
                    return Err(refuse(
                        scope.machine_id,
                        Construct::Machine,
                        Unserved::Expression(
                            "mathematical rational cannot implicitly narrow to an integer",
                        ),
                    ));
                }
                dividend
                    .nonzero_obligations
                    .extend(divisor.nonzero_obligations);
                let numerator = if selected == Some(IntrinsicDeclaration::IntegerQuotient) {
                    IntegerMathTerm::Quotient(
                        Box::new(dividend.numerator),
                        Box::new(divisor.numerator),
                    )
                } else {
                    IntegerMathTerm::Remainder(
                        Box::new(dividend.numerator),
                        Box::new(divisor.numerator),
                    )
                };
                return Ok(RationalMathTerm {
                    numerator,
                    denominator: IntegerMathTerm::literal(IntegerValue::Unsigned(1)),
                    is_rational: false,
                    nonzero_obligations: dividend.nonzero_obligations,
                });
            }
            if let Some(InlineBody {
                parameters: params,
                expression: body_expr,
                generics,
            }) = resolve_inline_callable_body(context, scope, expr_handle, &call)
                && params.len() == args.len()
            {
                let bindings: Vec<(String, ExpressionHandle)> =
                    params.into_iter().zip(args.iter().copied()).collect();
                if let Some(mut inlined_scope) = scope.push_arg_substitutions(bindings) {
                    bind_definition_constants(context, scope, &mut inlined_scope, generics, &call)?;
                    return lower_rational_math_term(context, &inlined_scope, body_expr);
                }
            }
            lower_integer_math_term(context, scope, expr_handle).map(RationalMathTerm::from_integer)
        }
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(members);
            if idents.len() == 1
                && let Some((substituted, caller_scope)) =
                    scope.resolve_arg_substitution(idents[0].as_str(context.syntax))
            {
                return lower_rational_math_term(context, &caller_scope, substituted);
            }
            lower_integer_math_term(context, scope, expr_handle).map(RationalMathTerm::from_integer)
        }
        _ => {
            lower_integer_math_term(context, scope, expr_handle).map(RationalMathTerm::from_integer)
        }
    }
}

fn flip_comparison_operator(operator: BinaryOperator) -> BinaryOperator {
    match operator {
        BinaryOperator::Less => BinaryOperator::Greater,
        BinaryOperator::LessOrEqual => BinaryOperator::GreaterOrEqual,
        BinaryOperator::Greater => BinaryOperator::Less,
        BinaryOperator::GreaterOrEqual => BinaryOperator::LessOrEqual,
        other => other,
    }
}

pub(super) fn lower_rational_math_comparison(
    scope: &ClauseScope<'_>,
    operator: BinaryOperator,
    left: RationalMathTerm,
    right: RationalMathTerm,
) -> Checked<Proposition> {
    let machine_id = scope.machine_id;
    let mut parts = Vec::new();
    let mut seen_nonzero: Vec<IntegerMathTerm> = Vec::new();
    let zero = IntegerMathTerm::literal(IntegerValue::Unsigned(0));
    for divisor in left
        .nonzero_obligations
        .into_iter()
        .chain(right.nonzero_obligations)
    {
        if let Some(value) = eval_closed_math_int(&divisor) {
            if value.is_zero() {
                return Err(refuse(
                    machine_id,
                    Construct::Machine,
                    Unserved::Expression("division by zero in mathematical division"),
                ));
            }
            continue;
        }
        if !seen_nonzero.contains(&divisor) {
            if scope.at_completion {
                parts.push(lower_integer_math_comparison(
                    machine_id,
                    BinaryOperator::NotEqual,
                    divisor.clone(),
                    zero.clone(),
                )?);
            } else if !scope.collects_clause_calls {
                return Err(refuse(
                    machine_id,
                    Construct::Machine,
                    Unserved::Expression(
                        "mathematical division in requires needs a prior nonzero premise",
                    ),
                ));
            }
            seen_nonzero.push(divisor);
        }
    }
    let (left_num, left_den) = reduce_constant_rational(left.numerator, left.denominator);
    let (right_num, right_den) = reduce_constant_rational(right.numerator, right.denominator);
    let comparison = if let (Some(left_den_val), Some(right_den_val)) = (
        eval_closed_math_int(&left_den),
        eval_closed_math_int(&right_den),
    ) && !left_den_val.is_negative()
        && !right_den_val.is_negative()
        && !left_den_val.is_zero()
        && !right_den_val.is_zero()
    {
        let common = left_den_val.gcd(&right_den_val);
        let scale_left = right_den_val
            .div_rem(&common)
            .and_then(|(q, _)| big_int_to_math_term(&q))
            .unwrap_or(right_den);
        let scale_right = left_den_val
            .div_rem(&common)
            .and_then(|(q, _)| big_int_to_math_term(&q))
            .unwrap_or(left_den);
        let lhs = multiply_math_terms(left_num, scale_left);
        let rhs = multiply_math_terms(right_num, scale_right);
        lower_integer_math_comparison(machine_id, operator, lhs, rhs)?
    } else if matches!(operator, BinaryOperator::Equal | BinaryOperator::NotEqual) {
        let lhs = multiply_math_terms(left_num, right_den);
        let rhs = multiply_math_terms(right_num, left_den);
        lower_integer_math_comparison(machine_id, operator, lhs, rhs)?
    } else {
        let lhs = multiply_math_terms(left_num, right_den.clone());
        let rhs = multiply_math_terms(right_num, left_den.clone());
        let sign_product = multiply_math_terms(left_den, right_den);
        let pos_branch = crate::canonical::conjunction(
            vec![
                Proposition::IntegerMathLessThan(zero.clone(), sign_product.clone()),
                lower_integer_math_comparison(machine_id, operator, lhs.clone(), rhs.clone())?,
            ],
            machine_id,
        )?;
        let neg_branch = crate::canonical::conjunction(
            vec![
                Proposition::IntegerMathLessThan(sign_product, zero),
                lower_integer_math_comparison(
                    machine_id,
                    flip_comparison_operator(operator),
                    lhs,
                    rhs,
                )?,
            ],
            machine_id,
        )?;
        crate::canonical::disjunction(vec![pos_branch, neg_branch], machine_id)?
    };
    if parts.is_empty() {
        Ok(comparison)
    } else {
        parts.push(comparison);
        crate::canonical::conjunction(parts, machine_id)
    }
}

pub(super) fn lower_integer_math_term(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expr_handle: ExpressionHandle,
) -> Checked<IntegerMathTerm> {
    if is_address_bound_expr(context, expr_handle) {
        let address_bits = u32::from(context.target.address_type.bits().unwrap_or(64));
        return Ok(IntegerMathTerm::literal(IntegerValue::Unsigned(
            1_u128 << address_bits,
        )));
    }
    if pure_anonymous_rational_marker(context, scope, expr_handle) == Some(true) {
        let rational = lower_rational_math_term(context, scope, expr_handle)?;
        if math_term_is_literal_one(&rational.denominator) {
            return Ok(rational.numerator);
        }
        return Err(refuse(
            scope.machine_id,
            Construct::Machine,
            Unserved::Expression("mathematical rational cannot implicitly narrow to an integer"),
        ));
    }
    let node = context.syntax.expressions.expression(expr_handle).clone();
    match node {
        ExpressionNode::Call(call) => {
            let selected = intrinsic_expression(context, expr_handle);
            let args = context
                .syntax
                .expressions
                .expression_handles(call.arguments);
            if selected == Some(IntrinsicDeclaration::Embed) {
                if args.len() != 1 {
                    return Err(refuse(
                        scope.machine_id,
                        Construct::Machine,
                        Unserved::Expression("embed requires exactly one argument"),
                    ));
                }
                let (scalar_term, scalar_ty) = lower_scalar_term(context, scope, args[0], None)?;
                if !matches!(scalar_ty, ScalarType::Integer(_)) {
                    return Err(refuse(
                        scope.machine_id,
                        Construct::Machine,
                        Unserved::Expression("embed requires an integer operand"),
                    ));
                }
                return IntegerMathTerm::embed(scalar_term).ok_or_else(|| {
                    refuse(
                        scope.machine_id,
                        Construct::Machine,
                        Unserved::Expression("embed requires an integer operand"),
                    )
                });
            }
            if matches!(
                selected,
                Some(
                    IntrinsicDeclaration::IntegerQuotient | IntrinsicDeclaration::IntegerRemainder
                )
            ) && args.len() == 2
            {
                let dividend = lower_integer_math_term(context, scope, args[0])?;
                let divisor = lower_integer_math_term(context, scope, args[1])?;
                return Ok(if selected == Some(IntrinsicDeclaration::IntegerQuotient) {
                    IntegerMathTerm::Quotient(Box::new(dividend), Box::new(divisor))
                } else {
                    IntegerMathTerm::Remainder(Box::new(dividend), Box::new(divisor))
                });
            }
            if let Some(nat_op) = core_nat_binary_op(context, &call)
                && args.len() == 2
            {
                let left = lower_integer_math_term(context, scope, args[0])?;
                let right = lower_integer_math_term(context, scope, args[1])?;
                return Ok(match nat_op {
                    CoreNatBinaryOp::Add => IntegerMathTerm::Add(Box::new(left), Box::new(right)),
                    CoreNatBinaryOp::Multiply => {
                        IntegerMathTerm::Multiply(Box::new(left), Box::new(right))
                    }
                });
            }
            if let Some(InlineBody {
                parameters: params,
                expression: body_expr,
                generics,
            }) = resolve_inline_callable_body(context, scope, expr_handle, &call)
                && params.len() == args.len()
            {
                let bindings: Vec<(String, ExpressionHandle)> =
                    params.into_iter().zip(args.iter().copied()).collect();
                if let Some(mut inlined_scope) = scope.push_arg_substitutions(bindings) {
                    bind_definition_constants(context, scope, &mut inlined_scope, generics, &call)?;
                    return lower_integer_math_term(context, &inlined_scope, body_expr);
                }
            }
            // Fail closed: runtime integers must cross into unbounded math via `embed(...)`
            // so machine-width semantics are never silently conflated with mathematical integers.
            Err(refuse(
                scope.machine_id,
                Construct::Machine,
                Unserved::Expression("unsupported call in mathematical integer term"),
            ))
        }
        ExpressionNode::Cast(cast) => {
            if cast.domain != numerics::arithmetic::ArithmeticDomain::Exact {
                return Err(refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression("unsupported cast in mathematical integer term"),
                ));
            }
            let Some(target) = math_integer_cast_target(context, cast.target_type) else {
                return Err(refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression("unsupported cast in mathematical integer term"),
                ));
            };
            let term = lower_integer_math_term(context, scope, cast.value)?;
            if target == MathIntegerCastTarget::Nat && !is_non_negative_integer_math_term(&term) {
                return Err(refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression(
                        "cast to Nat requires non-negative mathematical integer term",
                    ),
                ));
            }
            Ok(term)
        }
        ExpressionNode::StructLiteral(literal) => {
            let fields = context.syntax.expressions.struct_fields(literal.fields);
            if intrinsic_expression(context, expr_handle) == Some(IntrinsicDeclaration::NaturalZero)
                && fields.is_empty()
            {
                return Ok(IntegerMathTerm::literal(IntegerValue::Unsigned(0)));
            }
            if intrinsic_expression(context, expr_handle)
                == Some(IntrinsicDeclaration::NaturalSuccessor)
                && let [previous] = fields
                && previous.name.as_str(context.syntax) == "prev"
            {
                let inner = lower_integer_math_term(context, scope, previous.value)?;
                return Ok(IntegerMathTerm::Add(
                    Box::new(inner),
                    Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(1))),
                ));
            }
            // Fail closed: runtime integers must cross into unbounded math via `embed(...)`
            // so machine-width semantics are never silently conflated with mathematical integers.
            Err(refuse(
                scope.machine_id,
                Construct::Machine,
                Unserved::Expression("unsupported expression in mathematical integer term"),
            ))
        }
        ExpressionNode::Integer(literal) => {
            if literal.landing().is_some() {
                return Err(refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression("typed literal in mathematical term requires embed"),
                ));
            }
            let magnitude = literal.magnitude_u128().ok_or_else(|| {
                refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression("mathematical integer literal exceeds 128 bits"),
                )
            })?;
            let math_lit =
                IntegerMathLiteral::new(literal.is_negative() && magnitude != 0, magnitude)
                    .map_err(|_| {
                        refuse(
                            scope.machine_id,
                            Construct::Machine,
                            Unserved::Expression("invalid mathematical integer literal"),
                        )
                    })?;
            Ok(IntegerMathTerm::IntegerLiteral(math_lit))
        }
        ExpressionNode::Binary(bin) => {
            let left = lower_integer_math_term(context, scope, bin.left)?;
            let right = lower_integer_math_term(context, scope, bin.right)?;
            match bin.operator {
                BinaryOperator::Add => Ok(IntegerMathTerm::Add(Box::new(left), Box::new(right))),
                BinaryOperator::Subtract => {
                    Ok(IntegerMathTerm::Subtract(Box::new(left), Box::new(right)))
                }
                BinaryOperator::Multiply => {
                    Ok(IntegerMathTerm::Multiply(Box::new(left), Box::new(right)))
                }
                BinaryOperator::Modulo => {
                    Ok(IntegerMathTerm::Remainder(Box::new(left), Box::new(right)))
                }
                _ => Err(refuse(
                    scope.machine_id,
                    Construct::Machine,
                    Unserved::Expression("unsupported operator in mathematical integer term"),
                )),
            }
        }
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(members);
            if intrinsic_expression(context, expr_handle) == Some(IntrinsicDeclaration::NaturalZero)
            {
                return Ok(IntegerMathTerm::literal(IntegerValue::Unsigned(0)));
            }
            if idents.len() == 1 {
                let name = idents[0].as_str(context.syntax);
                if let Some((substituted, caller_scope)) = scope.resolve_arg_substitution(name) {
                    return lower_integer_math_term(context, &caller_scope, substituted);
                }
                if let Some((_, term, ScalarType::Integer(_))) = scope
                    .const_bindings
                    .iter()
                    .find(|(binding_name, _, _)| binding_name == name)
                    && let Some(embedded) = IntegerMathTerm::embed(term.clone())
                {
                    return Ok(embedded);
                }
            }
            if let Some(symbol_id) = context.effective_expression_symbol(None, expr_handle)
                && let Some(const_val) = context.prepared.symbol_const_value(symbol_id.raw())
            {
                match const_val {
                    prepared_source::side_table::PreparedConstValue::Uint(v) => {
                        return Ok(IntegerMathTerm::literal(IntegerValue::Unsigned(
                            u128::from(v),
                        )));
                    }
                    prepared_source::side_table::PreparedConstValue::Int(v) => {
                        return Ok(IntegerMathTerm::literal(IntegerValue::Signed(i128::from(
                            v,
                        ))));
                    }
                    _ => {}
                }
            }
            // Fail closed: runtime integers must cross into unbounded math via `embed(...)`
            // so machine-width semantics are never silently conflated with mathematical integers.
            Err(refuse(
                scope.machine_id,
                Construct::Machine,
                Unserved::Expression("runtime value in mathematical term without embed"),
            ))
        }
        _ => Err(refuse(
            scope.machine_id,
            Construct::Machine,
            Unserved::Expression("unsupported expression in mathematical integer term"),
        )),
    }
}

pub(super) fn negate_proposition(prop: Proposition) -> Proposition {
    match prop {
        Proposition::Truth => Proposition::Falsehood,
        Proposition::Falsehood => Proposition::Truth,
        other => Proposition::Implication {
            premise: Box::new(other),
            conclusion: Box::new(Proposition::Falsehood),
        },
    }
}

pub(super) fn negate_proposition_for_premise(prop: &Proposition) -> Proposition {
    match prop {
        Proposition::Truth => Proposition::Falsehood,
        Proposition::Falsehood => Proposition::Truth,
        Proposition::LessThan(left, right) => Proposition::LessOrEqual(right.clone(), left.clone()),
        Proposition::LessOrEqual(left, right) => Proposition::LessThan(right.clone(), left.clone()),
        Proposition::IntegerMathLessThan(left, right) => {
            Proposition::IntegerMathLessOrEqual(right.clone(), left.clone())
        }
        Proposition::IntegerMathLessOrEqual(left, right) => {
            Proposition::IntegerMathLessThan(right.clone(), left.clone())
        }
        Proposition::Equal(left, right) if matches!(left.scalar_type(), ScalarType::Integer(_)) => {
            Proposition::Disjunction(vec![
                Proposition::LessThan(left.clone(), right.clone()),
                Proposition::LessThan(right.clone(), left.clone()),
            ])
        }
        Proposition::IntegerMathEqual(left, right) => Proposition::Disjunction(vec![
            Proposition::IntegerMathLessThan(left.clone(), right.clone()),
            Proposition::IntegerMathLessThan(right.clone(), left.clone()),
        ]),
        Proposition::Disjunction(parts) => {
            Proposition::Conjunction(parts.iter().map(negate_proposition_for_premise).collect())
        }
        other => negate_proposition(other.clone()),
    }
}

pub(super) fn is_proposition_like_expr(
    context: &SideTableContext<'_>,
    expr_handle: ExpressionHandle,
) -> bool {
    match context.syntax.expressions.expression(expr_handle) {
        ExpressionNode::Call(_) | ExpressionNode::Membership(_) => true,
        ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => true,
        ExpressionNode::Binary(bin) => matches!(
            bin.operator,
            BinaryOperator::And
                | BinaryOperator::Or
                | BinaryOperator::Equal
                | BinaryOperator::NotEqual
                | BinaryOperator::Less
                | BinaryOperator::LessOrEqual
                | BinaryOperator::Greater
                | BinaryOperator::GreaterOrEqual
        ),
        _ => false,
    }
}

pub(super) fn try_lower_boolean_equality_proposition(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    operator: BinaryOperator,
    left: ExpressionHandle,
    right: ExpressionHandle,
) -> Checked<Option<Proposition>> {
    let left_bool = match context.syntax.expressions.expression(left) {
        ExpressionNode::Boolean(value) => Some(*value),
        _ => None,
    };
    let right_bool = match context.syntax.expressions.expression(right) {
        ExpressionNode::Boolean(value) => Some(*value),
        _ => None,
    };
    // A call can return a scalar. Typed non-Boolean operands belong to scalar equality.
    if [left, right].into_iter().any(|operand| {
        matches!(
            context.syntax.expressions.expression(operand),
            ExpressionNode::Call(_)
        ) && infer_operand_scalar_hint(context, scope, operand)
            .is_some_and(|scalar| scalar != ScalarType::Boolean)
    }) {
        return Ok(None);
    }
    let left_is_prop = is_proposition_like_expr(context, left);
    let right_is_prop = is_proposition_like_expr(context, right);
    let left_is_bool = !left_is_prop
        && left_bool.is_none()
        && infer_operand_scalar_hint(context, scope, left) == Some(ScalarType::Boolean);
    let right_is_bool = !right_is_prop
        && right_bool.is_none()
        && infer_operand_scalar_hint(context, scope, right) == Some(ScalarType::Boolean);
    if (left_is_prop && (right_is_prop || right_is_bool)) || (right_is_prop && left_is_bool) {
        let first = lower_proposition(context, scope, left)?;
        let second = lower_proposition(context, scope, right)?;
        let second = if operator == BinaryOperator::NotEqual {
            negate_proposition(second)
        } else {
            second
        };
        let implies = |premise, conclusion| Proposition::Implication {
            premise: Box::new(premise),
            conclusion: Box::new(conclusion),
        };
        return crate::canonical::conjunction(
            vec![
                implies(first.clone(), second.clone()),
                implies(second, first),
            ],
            scope.machine_id,
        )
        .map(Some);
    }
    let (bool_val, other_expr) = match (left_bool, right_bool) {
        (Some(val), None) if is_proposition_like_expr(context, right) => (val, right),
        (None, Some(val)) if is_proposition_like_expr(context, left) => (val, left),
        _ => return Ok(None),
    };
    let prop = lower_proposition(context, scope, other_expr)?;
    let keep_positive = match operator {
        BinaryOperator::Equal => bool_val,
        BinaryOperator::NotEqual => !bool_val,
        _ => return Ok(None),
    };
    Ok(Some(if keep_positive {
        prop
    } else {
        negate_proposition(prop)
    }))
}

pub(super) fn lower_dereferenced_scalar_term(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    operand: ExpressionHandle,
) -> Checked<(ScalarTerm, ScalarType)> {
    if let ExpressionNode::Cast(cast) = context.syntax.expressions.expression(operand)
        && let ExpressionNode::Borrow(borrow) = context.syntax.expressions.expression(cast.value)
        && borrow.access == language_core::ReferenceAccess::Shared
        && let Some(target_type_id) = context.type_reference_type(
            match *context
                .syntax
                .type_references
                .type_reference(cast.target_type)
            {
                syntax_trees::types::TypeReferenceNode::Reference {
                    referee,
                    access: language_core::ReferenceAccess::Shared,
                    ..
                } => referee,
                _ => cast.target_type,
            },
        )
        && let Some(ScalarType::Integer(target_int)) = scalar_type_from_type_id(
            context,
            substitute_generic_param_type(context, target_type_id, scope.spec_type_args),
        )
    {
        let (inner_term, inner_scalar) = lower_scalar_term(context, scope, borrow.target, None)?;
        if let ScalarType::IeeeFloat(format) = inner_scalar
            && target_int == format.bits_type()
            && let Ok(term) = ScalarTerm::ieee_float_bits(format, inner_term)
        {
            return Ok((term, ScalarType::Integer(target_int)));
        }
    }
    if let ExpressionNode::Borrow(borrow) = context.syntax.expressions.expression(operand) {
        return lower_scalar_term(context, scope, borrow.target, None);
    }
    if let ExpressionNode::Name { members, .. } = context.syntax.expressions.expression(operand) {
        let idents = context.syntax.expressions.identifier_path_members(*members);
        if idents.len() == 1 {
            let name = idents[0].as_str(context.syntax);
            if let Some((subst_expr, eval_scope)) = scope.resolve_arg_substitution(name) {
                return lower_dereferenced_scalar_term(context, &eval_scope, subst_expr);
            }
            if let Some(position) = scope.lookup_formal(name)
                && scope.formal_is_borrowed.get(position) == Some(&true)
                && let Some(value) = scope.formal_values.get(position).copied().flatten()
                && let Some(scalar) = scope.formal_types[position].scalar()
            {
                return Ok((ScalarTerm::value(value, scalar), scalar));
            }
            if let Some(pos) = scope.lookup_formal(name)
                && let Some(place_id) = scope.formal_places.get(pos).copied().flatten()
                && let Some(scalar_type) = scope.formal_types[pos].scalar()
            {
                return Ok((
                    scalar_field_term(scope.place_version, place_id, Vec::new(), scalar_type),
                    scalar_type,
                ));
            }
        }
    }
    if let ExpressionNode::Call(call) = context.syntax.expressions.expression(operand)
        && intrinsic_expression(context, operand) == Some(IntrinsicDeclaration::Old)
    {
        let args = context
            .syntax
            .expressions
            .expression_handles(call.arguments);
        if args.len() == 1 {
            let old_scope = scope.with_place_version(ContentPlaceVersion::Entry);
            return lower_dereferenced_scalar_term(context, &old_scope, args[0]);
        }
    }
    Err(refuse(
        scope.machine_id,
        Construct::Machine,
        Unserved::Expression("unsupported dereference in contract clause"),
    ))
}

// A dynamic subscript ends the static place prefix. Retain every selector
// from there to the scalar leaf so formation can check each array bound
// against the correct enclosing record.
pub(super) fn try_lower_indexed_read(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expression: ExpressionHandle,
) -> Checked<Option<(ScalarTerm, ScalarType)>> {
    let mut receiver = expression;
    let mut projections = Vec::new();
    let (root, prefix, owner) = loop {
        let projection = context.syntax.expressions.expression(receiver);
        receiver = match projection {
            ExpressionNode::Member(member) => member.receiver,
            ExpressionNode::Indexed(indexed) => indexed.collection,
            _ => return Ok(None),
        };
        projections.push(projection);
        if let Some((version, root, path, owner)) =
            resolve_structural_place_with_version(context, scope, receiver)
        {
            // StructuralRead has no entry-version field. Never substitute a
            // current read for a pre-state observation.
            if version != ContentPlaceVersion::Current {
                return Ok(None);
            }
            break (root, path, owner);
        }
    };
    let mut path: Vec<_> = prefix.into_iter().map(ScalarReadProjection::from).collect();
    let mut selected = ValueType::record(owner);
    for projection in projections.into_iter().rev() {
        let ValueType::Record(record, ..) = selected else {
            return Ok(None);
        };
        selected = match projection {
            ExpressionNode::Indexed(indexed) => {
                let Some(element) = context
                    .records
                    .get(record)
                    .and_then(|row| collection_element_type(context, &row.shape))
                else {
                    return Ok(None);
                };
                let u64_type =
                    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"));
                let (index, _) = lower_scalar_term(context, scope, indexed.index, Some(u64_type))?;
                path.push(ScalarReadProjection::Index(Box::new(index)));
                element
            }
            ExpressionNode::Member(member) => {
                let Some(field) = project_member(
                    context,
                    scope,
                    member.receiver,
                    &member.member,
                    record,
                    &mut path,
                ) else {
                    return Ok(None);
                };
                field
            }
            _ => return Ok(None),
        };
    }
    let Some(scalar_type) = selected.scalar() else {
        return Ok(None);
    };
    Ok(Some((
        ScalarTerm::StructuralRead {
            root,
            path,
            scalar_type,
        },
        scalar_type,
    )))
}

pub(super) fn resolve_static_type_arg_for_call(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    call: &syntax_trees::expression::TableCallExpression,
) -> Option<TypeId> {
    let first_static_arg = call.machine_arguments.first().or_else(|| {
        call.callee.is_valid().then(|| {
            if let ExpressionNode::Name {
                application: Some(app),
                ..
            } = context.syntax.expressions.expression(call.callee)
            {
                app.arguments.first()
            } else {
                None
            }
        })?
    });
    if let Some(first_arg) = first_static_arg {
        if first_arg.type_reference.is_valid() {
            if let Some(sym) = context
                .resolved
                .type_symbol(context.dense_index, first_arg.type_reference)
                && let Some(&(_, ty)) = scope
                    .type_param_bindings
                    .iter()
                    .find(|(parameter, _)| *parameter == sym)
            {
                return Some(ty);
            }
            if let Some(raw_ty) = context.type_reference_type(first_arg.type_reference) {
                return Some(substitute_generic_param_type(
                    context,
                    raw_ty,
                    scope.spec_type_args,
                ));
            }
        }
        if first_arg.path.len() == 1 {
            let symbol = context
                .resolved
                .static_argument_symbol(context.dense_index, first_arg)?;
            if let Some(&(_, ty)) = scope
                .type_param_bindings
                .iter()
                .find(|(parameter, _)| *parameter == symbol)
            {
                return Some(ty);
            }
        }
    }
    scope.spec_type_args.first().copied().and_then(TypeId::new)
}

pub(super) fn try_eval_carrier_or_bounds_member(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    receiver_expr: ExpressionHandle,
    member_name: &str,
    expected_scalar: Option<ScalarType>,
) -> Option<(ScalarTerm, ScalarType)> {
    let ExpressionNode::Call(call) = context.syntax.expressions.expression(receiver_expr) else {
        return None;
    };
    let query = intrinsic_expression(context, receiver_expr)?;
    if !matches!(
        query,
        IntrinsicDeclaration::IntegerCarrier | IntrinsicDeclaration::IntegerBounds
    ) {
        return None;
    }
    if let Some(&raw_spec) = scope.spec_type_args.first()
        && let Some(prepared_source::side_table::StaticSyntaxArgument::FixedWidthInt {
            signed,
            bits,
        }) = context.prepared.decode_syntax_argument(raw_spec)
    {
        let sign = if signed {
            IntegerSign::Signed
        } else {
            IntegerSign::Unsigned
        };
        let int_ty = IntegerType::new(sign, bits).ok()?;
        if query == IntrinsicDeclaration::IntegerCarrier {
            return match member_name {
                "integer" => Some((ScalarTerm::Boolean(true), ScalarType::Boolean)),
                "signed" => Some((ScalarTerm::Boolean(signed), ScalarType::Boolean)),
                "fixed_width" => Some((ScalarTerm::Boolean(true), ScalarType::Boolean)),
                "qualified" => Some((ScalarTerm::Boolean(false), ScalarType::Boolean)),
                "width_bits" => {
                    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).ok()?;
                    let term =
                        ScalarTerm::integer_literal(u64_ty, bignum::BigInt::from(bits)).ok()?;
                    Some((term, ScalarType::Integer(u64_ty)))
                }
                _ => None,
            };
        }
        if query == IntrinsicDeclaration::IntegerBounds {
            let target_int = match expected_scalar {
                Some(ScalarType::Integer(ty)) => ty,
                _ => int_ty,
            };
            let value_big = match member_name {
                "minimum" => int_ty.minimum_big()?,
                "maximum" => int_ty.maximum_big()?,
                _ => return None,
            };
            let term = ScalarTerm::integer_literal(target_int, value_big).ok()?;
            return Some((term, ScalarType::Integer(target_int)));
        }
    }
    let concrete_ty = resolve_static_type_arg_for_call(context, scope, call)?;
    let static_arg_ref = call
        .machine_arguments
        .first()
        .or_else(|| {
            call.callee.is_valid().then(|| {
                if let ExpressionNode::Name {
                    application: Some(app),
                    ..
                } = context.syntax.expressions.expression(call.callee)
                {
                    app.arguments.first()
                } else {
                    None
                }
            })?
        })
        .map(|arg| arg.type_reference)
        .unwrap_or_default();
    let type_ref_is_qualified = |mut tr: syntax_trees::types::TypeReferenceHandle| -> bool {
        let mut depth = 0usize;
        while tr.is_valid() && depth < 16 {
            depth += 1;
            match context.syntax.type_references.type_reference(tr) {
                syntax_trees::types::TypeReferenceNode::Constrained { .. } => return true,
                syntax_trees::types::TypeReferenceNode::Named(_) => {
                    if let Some(sym) = context.resolved.type_symbol(context.dense_index, tr)
                        && let Some(item) = context.item_for_symbol(sym.raw())
                        && let Item::TypeAlias(alias) = context.syntax.items.item(item)
                    {
                        tr = if alias.expansion.is_valid() {
                            alias.expansion
                        } else {
                            alias.authored_expansion
                        };
                        continue;
                    }
                    return false;
                }
                _ => return false,
            }
        }
        false
    };
    let qualified = context
        .typed
        .type_pool
        .row(concrete_ty)
        .is_some_and(|row| row.kind == TypeKind::PolicyInteger)
        || type_ref_is_qualified(static_arg_ref);
    let generic_width_info = context.typed.type_pool.row(concrete_ty).and_then(|row| {
        if row.kind != TypeKind::GenericInstance {
            return None;
        }
        let sign = match context.resolved.intrinsic(row.data_first) {
            Some(IntrinsicDeclaration::Unsigned) => IntegerSign::Unsigned,
            Some(IntrinsicDeclaration::Signed) => IntegerSign::Signed,
            _ if context
                .builtin_unsigned_width_symbols
                .contains(&row.data_first) =>
            {
                IntegerSign::Unsigned
            }
            _ if context
                .builtin_signed_width_symbols
                .contains(&row.data_first) =>
            {
                IntegerSign::Signed
            }
            _ => return None,
        };
        let args = context
            .typed
            .type_pool
            .arguments_slice(row.data_second, row.data_third);
        if args.len() != 1 {
            return None;
        }
        let raw_arg = specialized_type_argument(context, scope, args[0]).unwrap_or(args[0]);
        let width_bits = context.resolve_raw_const_arg_u64(raw_arg).or_else(|| {
            let arg_ty = TypeId::new(raw_arg)?;
            let arg_row = context.typed.type_pool.row(arg_ty)?;
            if arg_row.kind == TypeKind::GenericParam {
                scope
                    .const_bindings
                    .first()
                    .and_then(|(_, term, _)| match term {
                        ScalarTerm::Integer { value, .. } => integer_value_to_u64(value),
                        _ => None,
                    })
            } else {
                None
            }
        });
        let width_term = width_bits
            .and_then(|bits| {
                let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).ok()?;
                ScalarTerm::integer_literal(u64_ty, bignum::BigInt::from(bits)).ok()
            })
            .or_else(|| {
                let arg_ty = TypeId::new(raw_arg)?;
                let arg_row = context.typed.type_pool.row(arg_ty)?;
                if arg_row.kind == TypeKind::GenericParam {
                    scope
                        .const_bindings
                        .first()
                        .map(|(_, term, _)| term.clone())
                } else {
                    None
                }
            });
        Some((sign, width_bits, width_term))
    });
    let scalar = scalar_type_from_type_id(context, concrete_ty);
    let int_info = match scalar {
        Some(ScalarType::Integer(int_ty)) => Some(int_ty),
        _ => generic_width_info.as_ref().and_then(|(sign, bits, _)| {
            let b = u16::try_from((*bits)?).ok()?;
            IntegerType::new(*sign, b).ok()
        }),
    };
    if query == IntrinsicDeclaration::IntegerCarrier {
        let is_integer =
            int_info.is_some_and(|int_ty| !int_ty.is_address()) || generic_width_info.is_some();
        let is_signed = int_info
            .map(|int_ty| int_ty.sign() == IntegerSign::Signed)
            .or_else(|| {
                generic_width_info
                    .as_ref()
                    .map(|(sign, _, _)| *sign == IntegerSign::Signed)
            })
            .unwrap_or(false);
        let is_fixed_width = int_info
            .is_some_and(|int_ty| !int_ty.is_address() && int_ty.bits().is_some())
            || generic_width_info.is_some();
        let width_bits = int_info
            .filter(|int_ty| !int_ty.is_address())
            .and_then(|int_ty| int_ty.bits())
            .unwrap_or(0);
        return match member_name {
            "integer" => Some((ScalarTerm::Boolean(is_integer), ScalarType::Boolean)),
            "signed" => Some((ScalarTerm::Boolean(is_signed), ScalarType::Boolean)),
            "fixed_width" => Some((ScalarTerm::Boolean(is_fixed_width), ScalarType::Boolean)),
            "qualified" => Some((ScalarTerm::Boolean(qualified), ScalarType::Boolean)),
            "width_bits" => {
                let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).ok()?;
                if let Some((_, _, Some(term))) = generic_width_info {
                    return Some((term, ScalarType::Integer(u64_ty)));
                }
                let term =
                    ScalarTerm::integer_literal(u64_ty, bignum::BigInt::from(width_bits)).ok()?;
                Some((term, ScalarType::Integer(u64_ty)))
            }
            _ => None,
        };
    }
    if query == IntrinsicDeclaration::IntegerBounds {
        let int_ty = int_info?;
        let target_int = match expected_scalar {
            Some(ScalarType::Integer(ty)) => ty,
            _ => int_ty,
        };
        let value_big = match member_name {
            "minimum" => int_ty.minimum_big()?,
            "maximum" => int_ty.maximum_big()?,
            _ => return None,
        };
        let term = ScalarTerm::integer_literal(target_int, value_big).ok()?;
        return Some((term, ScalarType::Integer(target_int)));
    }
    None
}

pub(in super::super) fn static_callback<'syntax>(
    context: &SideTableContext<'syntax>,
    argument: u32,
) -> Option<&'syntax Machine> {
    context.machine_decl(context.static_machine_source(argument)?)
}

pub(super) fn static_conformance_method<'syntax>(
    context: &SideTableContext<'syntax>,
    argument: u32,
    owner: symbol_resolved_trees::side_table::SymbolId,
    signature: syntax_trees::item::StateSignatureHandle,
) -> Option<&'syntax Machine> {
    let item = context.static_conformance(argument)?;
    if !context.conformance_satisfies_trait(item, owner) {
        return None;
    }
    let definition = context.trait_definition(owner)?;
    let signature_index = context
        .syntax
        .items
        .state_signatures(definition.machines)
        .iter()
        .position(|&candidate| candidate == signature)?;
    let expected = typed_trees::side_table::TraitMethodId {
        trait_symbol: owner.raw(),
        signature_index: u32::try_from(signature_index).ok()?,
    };
    conformance_method(context, item, expected)
}

pub(super) fn conformance_method<'syntax>(
    context: &SideTableContext<'syntax>,
    item: syntax_trees::item::ItemHandle,
    expected: typed_trees::side_table::TraitMethodId,
) -> Option<&'syntax Machine> {
    let implementation = context.resolved.item_symbol(context.dense_index, item)?;
    let Item::Conformance(declaration) = context.syntax.items.item(item) else {
        return None;
    };
    let mut methods = context
        .syntax
        .items
        .conformance_members(declaration.members)
        .iter()
        .enumerate()
        .filter_map(|(ordinal, _)| {
            let member = context
                .resolved
                .conformance_member_symbol(implementation.raw(), ordinal)?;
            (context.typed.projected_method(member.raw()) == Some(expected)).then_some(member)
        });
    let member = methods.next()?;
    if methods.next().is_some() {
        return None;
    }
    let target = context.resolved.selected_machine(member).unwrap_or(member);
    context.machine_decl(context.machine_source_for_symbol(target.raw())?)
}

pub(in super::super) fn callback_result_relation_declaration(
    binder: symbol_resolved_trees::side_table::SymbolId,
) -> semantic_vocabulary::ClauseDeclaration {
    semantic_vocabulary::ClauseDeclaration::Source {
        supplier: Some((binder.raw(), 0)),
        member: (binder.raw(), u32::MAX),
    }
}

pub(in super::super) fn callback_subject_record_type(
    context: &SideTableContext<'_>,
    machine_id: MachineId,
    sig: &Signature,
    position: usize,
    value_type: ValueType,
) -> Checked<StructuralTypeId> {
    let unavailable = |what| refuse(machine_id, Construct::Machine, Unserved::Contract(what));
    match value_type {
        ValueType::Record(record, _, _) => Ok(record),
        ValueType::Scalar(scalar_type, qualification) if sig.borrowed(position).is_some() => {
            for (existing_id, rec) in context.records.iter() {
                if rec.shape
                    == (StorageShape::PrimitiveScalar {
                        scalar_type,
                        qualification,
                    })
                {
                    return Ok(existing_id);
                }
            }
            for (existing_id, rec) in context.records.iter() {
                if matches!(
                    rec.shape,
                    StorageShape::PrimitiveScalar {
                        scalar_type: existing_scalar,
                        ..
                    } if existing_scalar == scalar_type
                ) {
                    return Ok(existing_id);
                }
            }
            Err(unavailable("borrowed callback subject has no storage type"))
        }
        _ => Err(unavailable("borrowed callback subject has no storage type")),
    }
}

fn resolve_open_borrowed_clause_projection(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expr_handle: ExpressionHandle,
) -> Checked<(PlaceId, Vec<ScalarReadProjection>, ValueType)> {
    let unavailable = |what| {
        refuse(
            scope.machine_id,
            Construct::Machine,
            Unserved::Contract(what),
        )
    };
    match context.syntax.expressions.expression(expr_handle) {
        ExpressionNode::Borrow(borrow) => {
            if borrow.access != language_core::ReferenceAccess::Shared {
                return Err(unavailable(
                    "callback result relation over mutable or write-only borrow is not supported",
                ));
            }
            resolve_open_borrowed_clause_projection(context, scope, borrow.target)
        }
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(*members);
            if idents.len() != 1 {
                return Err(unavailable(
                    "borrowed argument in callback relation must name a formal",
                ));
            }
            let name = idents[0].as_str(context.syntax);
            if let Some((substituted, caller_scope)) = scope.resolve_arg_substitution(name) {
                return resolve_open_borrowed_clause_projection(
                    context,
                    &caller_scope,
                    substituted,
                );
            }
            let pos = scope.lookup_formal(name).ok_or_else(|| {
                unavailable("borrowed argument in callback relation must name a formal")
            })?;
            let place = scope
                .formal_places
                .get(pos)
                .copied()
                .flatten()
                .ok_or_else(|| unavailable("borrowed formal has no storage place"))?;
            Ok((place, Vec::new(), scope.formal_types[pos]))
        }
        ExpressionNode::Member(member) => {
            let (root, mut path, owner_ty) =
                resolve_open_borrowed_clause_projection(context, scope, member.receiver)?;
            let ValueType::Record(owner_record, _, _) = owner_ty else {
                return Err(unavailable(
                    "borrowed field projection requires a record subject",
                ));
            };
            let owner_record = match context.records.get(owner_record).map(|r| &r.shape) {
                Some(StorageShape::Reference {
                    referent,
                    access:
                        terminal_psi::StructuralAccess::SharedBorrow
                        | terminal_psi::StructuralAccess::MutableBorrow,
                }) => {
                    path.push(ScalarReadProjection::Referent);
                    *referent
                }
                _ => owner_record,
            };
            let field_name = member.member.as_str(context.syntax);
            let (extra, field_ty) =
                lookup_record_or_sum_field(context, owner_record, field_name, scope.active_case)
                    .ok_or_else(|| unavailable("borrowed callback field projection not found"))?;
            path.extend(extra.into_iter().map(ScalarReadProjection::Static));
            Ok((root, path, field_ty))
        }
        ExpressionNode::Indexed(indexed) => {
            if let ExpressionNode::Range(range) =
                context.syntax.expressions.expression(indexed.index)
                && !range.start.is_valid()
                && !range.end.is_valid()
            {
                return resolve_open_borrowed_clause_projection(context, scope, indexed.collection);
            }
            let (root, mut path, owner_ty) =
                resolve_open_borrowed_clause_projection(context, scope, indexed.collection)?;
            let ValueType::Record(owner_record, _, _) = owner_ty else {
                return Err(unavailable(
                    "borrowed indexed projection requires a collection subject",
                ));
            };
            let owner_record = match context.records.get(owner_record).map(|r| &r.shape) {
                Some(StorageShape::Reference {
                    referent,
                    access:
                        terminal_psi::StructuralAccess::SharedBorrow
                        | terminal_psi::StructuralAccess::MutableBorrow,
                }) => {
                    path.push(ScalarReadProjection::Referent);
                    *referent
                }
                _ => owner_record,
            };
            let (element, qualification) = match context.records.get(owner_record).map(|r| &r.shape)
            {
                Some(StorageShape::FixedArray {
                    element,
                    qualification,
                    ..
                }) => (*element, *qualification),
                Some(StorageShape::ElementView {
                    element,
                    qualification,
                    ..
                }) => (*element, *qualification),
                _ => {
                    return Err(unavailable(
                        "borrowed indexed projection requires an array or slice subject",
                    ));
                }
            };
            let projection = match context.syntax.expressions.expression(indexed.index) {
                ExpressionNode::Integer(literal) => literal
                    .value_u64()
                    .map(|idx| {
                        ScalarReadProjection::Static(CanonicalStructuralPathSegment::FixedIndex(
                            idx,
                        ))
                    })
                    .ok_or_else(|| unavailable("indexed borrow literal out of range"))?,
                _ => {
                    let (index_term, _) = lower_scalar_term(context, scope, indexed.index, None)?;
                    ScalarReadProjection::Index(Box::new(index_term))
                }
            };
            path.push(projection);
            let elem_ty = match context.records.get(element).map(|row| &row.shape) {
                Some(StorageShape::PrimitiveScalar {
                    scalar_type,
                    qualification: elem_qual,
                }) => ValueType::Scalar(
                    *scalar_type,
                    if qualification.is_none() {
                        *elem_qual
                    } else {
                        qualification
                    },
                ),
                _ => ValueType::Record(element, qualification, Regions::NONE),
            };
            Ok((root, path, elem_ty))
        }
        _ => Err(unavailable(
            "borrowed argument in callback relation must be a borrow of a formal or projection",
        )),
    }
}

fn lower_open_callback_result_relation(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    binder: symbol_resolved_trees::side_table::SymbolId,
    req_sig: &Signature,
    call: &syntax_trees::expression::TableCallExpression,
) -> Checked<Proposition> {
    use semantic_vocabulary::{
        ClauseCarrier, ClauseIdentity, ClauseOperand, ClauseValue, ProjectedClauseInput,
    };
    let unavailable = |what| {
        refuse(
            scope.machine_id,
            Construct::Machine,
            Unserved::Contract(what),
        )
    };
    if !req_sig.erased.is_empty() || req_sig.borrowed.iter().any(|b| b.access.is_exclusive()) {
        return Err(unavailable(
            "callback result relation over mutable or erased arguments is not supported yet",
        ));
    }
    let mut expected: Vec<ValueType> = req_sig.parameters.clone();
    if let Some(result) = req_sig.result {
        expected.push(result);
    }
    let actuals = context
        .syntax
        .expressions
        .expression_handles(call.arguments);
    if actuals.len() != expected.len() {
        return Err(unavailable(
            "callback result relation arity differs from its signature",
        ));
    }
    let mut values = Vec::with_capacity(actuals.len() + 2);
    let mut arg_indices = Vec::with_capacity(actuals.len());
    for (position, (ty, &actual)) in expected.into_iter().zip(actuals.iter()).enumerate() {
        let index =
            u32::try_from(values.len()).map_err(|_| unavailable("clause term table overflow"))?;
        if req_sig.borrowed(position).is_some() {
            let (root, path, _) = resolve_open_borrowed_clause_projection(context, scope, actual)?;
            let record =
                callback_subject_record_type(context, scope.machine_id, req_sig, position, ty)?;
            values.push(ClauseValue {
                carrier: ClauseCarrier::Structural(record),
                operand: ProjectedClauseInput { root, path }.operand(),
            });
        } else {
            match ty {
                ValueType::Scalar(scalar_type, _) => {
                    let (term, _) = lower_scalar_term(context, scope, actual, Some(scalar_type))?;
                    values.push(ClauseValue {
                        carrier: ClauseCarrier::Scalar(scalar_type),
                        operand: ClauseOperand::Scalar(term),
                    });
                }
                ValueType::Record(record, _, _) => {
                    let (root, path, _) = resolve_contract_place(context, scope, actual)
                        .ok_or_else(|| {
                            unavailable("callback result relation argument has no place")
                        })?;
                    values.push(ClauseValue {
                        carrier: ClauseCarrier::Structural(record),
                        operand: ClauseOperand::Input(
                            semantic_vocabulary::StructuralCaseSubject::new(root, path),
                        ),
                    });
                }
                ValueType::Rigid(_) => {
                    return Err(unavailable(
                        "callback result relation over rigid type parameter",
                    ));
                }
            }
        }
        arg_indices.push(index);
    }
    let left =
        u32::try_from(values.len()).map_err(|_| unavailable("clause term table overflow"))?;
    values.push(ClauseValue {
        carrier: ClauseCarrier::Scalar(ScalarType::Boolean),
        operand: ClauseOperand::Application {
            declaration: callback_result_relation_declaration(binder),
            arguments: arg_indices,
        },
    });
    let right =
        u32::try_from(values.len()).map_err(|_| unavailable("clause term table overflow"))?;
    values.push(ClauseValue {
        carrier: ClauseCarrier::Scalar(ScalarType::Boolean),
        operand: ClauseOperand::Scalar(ScalarTerm::Boolean(true)),
    });
    Ok(Proposition::DeclarationIdentity(ClauseIdentity {
        values,
        left,
        right,
    }))
}

pub(super) fn try_lower_callback_contract_call(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expression: ExpressionHandle,
    call: &syntax_trees::expression::TableCallExpression,
) -> Checked<Option<Proposition>> {
    use symbol_resolved_trees::side_table::CallRouteKind;
    let Some(route) = context
        .resolved
        .call_route_for_expression(context.dense_index, expression)
    else {
        return Ok(None);
    };
    let Some(selected) = context
        .resolved
        .expression_symbol(context.dense_index, expression)
    else {
        return Ok(None);
    };
    let parameter = match route.kind {
        CallRouteKind::Requires | CallRouteKind::Ensures => selected,
        CallRouteKind::ParameterMember(parameter) => parameter,
        _ => return Ok(None),
    };
    if route.kind == CallRouteKind::Ensures
        && let Some((_, _, req_sig)) = context
            .open_callback_binders
            .iter()
            .find(|(sym, _, _)| *sym == parameter)
    {
        return lower_open_callback_result_relation(context, scope, parameter, req_sig, call)
            .map(Some);
    }
    let Some(&(_, callback_ty)) = scope
        .type_param_bindings
        .iter()
        .find(|(symbol, _)| *symbol == parameter)
    else {
        return Ok(None);
    };
    let raw_arg = callback_ty.raw();
    if matches!(route.kind, CallRouteKind::ParameterMember(_)) {
        let Some((owner, ordinal)) = context.resolved.trait_method(selected) else {
            return Ok(None);
        };
        let Some(&signature) = context.trait_definition(owner).and_then(|definition| {
            context
                .syntax
                .items
                .state_signatures(definition.machines)
                .get(ordinal as usize)
        }) else {
            return Ok(None);
        };
        let Some(method_machine) = static_conformance_method(context, raw_arg, owner, signature)
        else {
            return Ok(None);
        };
        let call_args = context
            .syntax
            .expressions
            .expression_handles(call.arguments);
        return lower_inlined_machine_proposition(context, scope, method_machine, call_args, call);
    }
    let want_ensures = route.kind == CallRouteKind::Ensures;
    let callee_machine = if (raw_arg & 0x4000_0000) != 0 {
        static_callback(context, raw_arg)
    } else if let Some(row) = context.typed.type_pool.row(callback_ty)
        && matches!(row.kind, TypeKind::Machine | TypeKind::Data)
        && let Some(machine_source) = context.machine_source_for_symbol(row.data_first)
    {
        context.machine_decl(machine_source)
    } else {
        None
    };
    let Some(callee_machine) = callee_machine else {
        return Ok(None);
    };
    let state_handles = context.syntax.items.state_handles(callee_machine.states);
    let Some(&first_state_handle) = state_handles.first() else {
        return Ok(None);
    };
    let first_state = context.syntax.items.state(first_state_handle);
    let formal_params = context
        .syntax
        .items
        .state_parameters(first_state.parameters);
    let call_args = context
        .syntax
        .expressions
        .expression_handles(call.arguments);
    let expected_args = if want_ensures {
        formal_params.len() + 1
    } else {
        formal_params.len()
    };
    if call_args.len() != expected_args && call_args.len() != formal_params.len() {
        return Ok(None);
    }
    let mut bindings = Vec::with_capacity(call_args.len());
    for (&param_handle, &arg_expr) in formal_params.iter().zip(call_args.iter()) {
        let param = context.syntax.items.state_parameter(param_handle);
        bindings.push((param.name.as_str(context.syntax).to_owned(), arg_expr));
    }
    if want_ensures && call_args.len() == formal_params.len() + 1 {
        bindings.push(("result".to_owned(), call_args[formal_params.len()]));
    }
    let Some(mut inlined_scope) = scope.push_arg_substitutions(bindings) else {
        return Ok(None);
    };
    if let Some(selected) = prepared_source::side_table::decode_spec_callable(raw_arg) {
        let arguments = context.prepared.specialization_type_args(selected);
        let parameters = callee_machine.type_parameters;
        inlined_scope.const_bindings =
            const_bindings_from_type_params(context, parameters, arguments);
        inlined_scope.composite_const_bindings =
            composite_const_bindings_from_type_params(context, parameters, arguments);
        inlined_scope.type_param_bindings =
            type_param_bindings_from_type_params(context, parameters, arguments);
    }
    let mut parts = Vec::new();
    let mut all_contracts: Vec<CapabilityContract> = context
        .syntax
        .items
        .capability_contracts(callee_machine.contracts)
        .to_vec();
    all_contracts.extend(
        context
            .syntax
            .items
            .capability_contracts(first_state.contracts)
            .iter()
            .cloned(),
    );
    for contract in all_contracts {
        let matches_kind = if want_ensures {
            matches!(contract.kind, CapabilityContractKind::Ensures)
        } else {
            matches!(contract.kind, CapabilityContractKind::Requires)
        };
        if matches_kind {
            for fact in context.syntax.items.proof_facts(contract.facts).to_vec() {
                lower_proof_fact(context, &inlined_scope, fact, &mut parts)?;
            }
        }
    }
    if parts.is_empty() {
        Ok(Some(Proposition::Truth))
    } else {
        crate::canonical::conjunction(parts, scope.machine_id).map(Some)
    }
}

pub(super) fn is_float_meaning_wrapper(
    context: &SideTableContext<'_>,
    machine_decl: &Machine,
    state: Option<&State>,
) -> bool {
    let Some(state_node) = state else {
        return false;
    };
    if !state_node.return_type.is_valid() {
        return false;
    }
    context
        .resolved
        .core_float_operation_sources
        .contains(&machine_decl.name.source_span().source_id)
        && matches!(
            machine_decl.name.as_str(context.syntax),
            "Float::meaning32" | "Float::meaning64" | "F32::meaning" | "F64::meaning"
        )
        && context
            .resolved
            .type_symbol(context.dense_index, state_node.return_type)
            .and_then(|symbol| context.resolved.intrinsic(symbol.raw()))
            == Some(IntrinsicDeclaration::FloatMeaning)
}

pub(super) fn is_float_semantics_int_conversion_call(
    context: &SideTableContext<'_>,
    expr_handle: ExpressionHandle,
) -> bool {
    intrinsic_expression(context, expr_handle) == Some(IntrinsicDeclaration::FloatComparison)
}

pub(super) fn is_float_meaning_term(
    context: &SideTableContext<'_>,
    expr_handle: ExpressionHandle,
) -> bool {
    matches!(
        intrinsic_expression(context, expr_handle),
        Some(
            IntrinsicDeclaration::FloatSemantics
                | IntrinsicDeclaration::FloatComparison
                | IntrinsicDeclaration::FloatProjection32
                | IntrinsicDeclaration::FloatProjection64
        )
    )
}

pub(super) fn enclosing_conformance_type_parameters(
    context: &SideTableContext<'_>,
    machine_decl: &Machine,
) -> Option<arena::HandleSpan<syntax_trees::item::TypeParameter>> {
    let target_span = machine_decl.name.source_span();
    if let Some(default) = context
        .defaults
        .iter()
        .find(|entry| entry.machine.name.source_span() == target_span)
        && let syntax_trees::item::Item::Trait(definition) =
            context.syntax.items.item(default.trait_item)
    {
        return Some(definition.type_parameters);
    }
    for &item_handle in context.syntax.root_item_handles() {
        let syntax_trees::item::Item::Conformance(conf) = context.syntax.root_item(item_handle)
        else {
            continue;
        };
        for member in context.syntax.items.conformance_members(conf.members) {
            let member_machine = match member {
                syntax_trees::item::ConformanceMember::Machine(m)
                | syntax_trees::item::ConformanceMember::TraitDefault { machine: m, .. }
                | syntax_trees::item::ConformanceMember::Synthesized(m) => Some(m),
                syntax_trees::item::ConformanceMember::Selection { .. } => None,
            };
            if let Some(member_machine) = member_machine
                && member_machine.name.source_span() == target_span
            {
                return Some(conf.type_parameters);
            }
        }
    }
    None
}

pub(super) fn try_lower_boundary_float_semantics_equality(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    operator: BinaryOperator,
    left: ExpressionHandle,
    right: ExpressionHandle,
) -> Option<Proposition> {
    if !scope.is_boundary_ensures || operator != BinaryOperator::Equal {
        return None;
    }
    if is_float_semantics_int_conversion_call(context, left)
        || is_float_semantics_int_conversion_call(context, right)
    {
        return Some(Proposition::Truth);
    }
    None
}

pub(super) fn resolve_type_expr_to_type_id(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expr_handle: ExpressionHandle,
) -> Option<(TypeId, bool)> {
    match context.syntax.expressions.expression(expr_handle) {
        ExpressionNode::TypeExpression(type_ref) => {
            if let Some(raw) = context.type_reference_type(*type_ref) {
                return Some((
                    substitute_generic_param_type(context, raw, scope.spec_type_args),
                    true,
                ));
            }
            let peeled = match context.syntax.type_references.type_reference(*type_ref) {
                syntax_trees::types::TypeReferenceNode::Constrained { base_type, .. } => *base_type,
                _ => *type_ref,
            };
            if let Some(raw) = context.type_reference_type(peeled) {
                return Some((
                    substitute_generic_param_type(context, raw, scope.spec_type_args),
                    true,
                ));
            }
            if let syntax_trees::types::TypeReferenceNode::Named(ident) =
                context.syntax.type_references.type_reference(peeled)
            {
                let prim = match ident.as_str(context.syntax) {
                    "bool" => Some(TypeId::BOOL),
                    "i8" => Some(TypeId::I8),
                    "i16" => Some(TypeId::I16),
                    "i32" => Some(TypeId::I32),
                    "i64" => Some(TypeId::I64),
                    "u8" => Some(TypeId::U8),
                    "u16" => Some(TypeId::U16),
                    "u32" => Some(TypeId::U32),
                    "u64" => Some(TypeId::U64),
                    "f32" => Some(TypeId::F32),
                    "f64" => Some(TypeId::F64),
                    "address" => Some(TypeId::ADDRESS),
                    _ => None,
                };
                if let Some(ty) = prim {
                    return Some((ty, true));
                }
            }
            None
        }
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(*members);
            if idents.len() == 1 {
                let name = idents[0].as_str(context.syntax);
                if let Some(symbol) = context
                    .resolved
                    .expression_symbol(context.dense_index, expr_handle)
                    && let Some(&(_, bound_ty)) = scope
                        .type_param_bindings
                        .iter()
                        .find(|(parameter, _)| *parameter == symbol)
                {
                    return Some((bound_ty, true));
                }
                let primitive = match name {
                    "bool" => Some(TypeId::BOOL),
                    "i8" => Some(TypeId::I8),
                    "i16" => Some(TypeId::I16),
                    "i32" => Some(TypeId::I32),
                    "i64" => Some(TypeId::I64),
                    "u8" => Some(TypeId::U8),
                    "u16" => Some(TypeId::U16),
                    "u32" => Some(TypeId::U32),
                    "u64" => Some(TypeId::U64),
                    "f32" => Some(TypeId::F32),
                    "f64" => Some(TypeId::F64),
                    "address" => Some(TypeId::ADDRESS),
                    _ => None,
                };
                if let Some(prim_ty) = primitive {
                    return Some((prim_ty, false));
                }
            }
            if let Some(symbol) = context
                .resolved
                .expression_symbol(context.dense_index, expr_handle)
                && let Some(operand) = context.data_type_for_symbol(symbol)
            {
                return Some((operand, true));
            }
            if let Some(raw) = context.effective_expression_type(None, expr_handle) {
                return Some((
                    substitute_generic_param_type(context, raw, scope.spec_type_args),
                    false,
                ));
            }
            None
        }
        ExpressionNode::Borrow(borrow) => {
            if let Some(raw) = context.effective_expression_type(None, expr_handle) {
                return Some((
                    substitute_generic_param_type(context, raw, scope.spec_type_args),
                    true,
                ));
            }
            let (inner_ty, _) = resolve_type_expr_to_type_id(context, scope, borrow.target)?;
            // Match a Reference row in type_pool pointing to `inner_ty` if present.
            for idx in 1..=context.typed.type_pool.len() as u32 {
                if let Some(tid) = TypeId::new(idx)
                    && let Some(row) = context.typed.type_pool.row(tid)
                    && row.kind == TypeKind::Reference
                    && row.data_first == inner_ty.raw()
                {
                    return Some((tid, true));
                }
            }
            None
        }
        _ => None,
    }
}

pub(super) fn resolve_array_extent_u64(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    type_id: TypeId,
) -> Option<u64> {
    use prepared_source::side_table::PreparedConstValue;
    use typed_trees::side_table::FixedArrayExtent;

    match context.typed.type_pool.array_extent(type_id) {
        FixedArrayExtent::Literal(length) => Some(length),
        FixedArrayExtent::ConstParameter { symbol_slot } => context.extent_for_symbol(
            scope.machine_id,
            symbol_resolved_trees::side_table::SymbolId::new(symbol_slot)?,
            scope.spec_type_args,
        ),
        FixedArrayExtent::Expression {
            expression_slot, ..
        } => match context.prepared.expression_const_value(expression_slot)? {
            PreparedConstValue::Uint(length) => Some(length),
            PreparedConstValue::Int(length) => u64::try_from(length).ok(),
            _ => None,
        },
        FixedArrayExtent::Missing => None,
    }
}

/// Resolve the argument at its declared position. A prepared constant and
/// the type of its carrier occupy different namespaces.
pub(super) fn specialized_type_argument(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    raw: u32,
) -> Option<u32> {
    let row = context.typed.type_pool.row(TypeId::new(raw)?)?;
    match row.kind {
        TypeKind::GenericParam => scope.spec_type_args.get(row.data_second as usize).copied(),
        TypeKind::Data => Some(
            context
                .prepared
                .symbol_const_id(row.data_first)
                .map(prepared_source::side_table::encode_spec_const_value)
                .unwrap_or(raw),
        ),
        _ => Some(raw),
    }
}

// Explain a failed equality only when both operands apply the same
// constructor and its prepared constant arguments demonstrably differ.
pub(super) fn conflicting_constructor_constants(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expression: ExpressionHandle,
) -> bool {
    let ExpressionNode::Binary(binary) = context.syntax.expressions.expression(expression) else {
        return false;
    };
    let pool = &context.typed.type_pool;
    let application = |operand| {
        let (carrier, _) = resolve_type_expr_to_type_id(context, scope, operand)?;
        pool.row(carrier)
            .filter(|row| row.kind == TypeKind::GenericInstance)
    };
    let constant = |raw| {
        prepared_source::side_table::decode_spec_const_value(specialized_type_argument(
            context, scope, raw,
        )?)
    };
    binary.operator == BinaryOperator::Equal
        && application(binary.left)
            .zip(application(binary.right))
            .is_some_and(|(left, right)| {
                left.data_first == right.data_first
                    && left.data_third == right.data_third
                    && pool
                        .arguments_slice(left.data_second, left.data_third)
                        .iter()
                        .zip(pool.arguments_slice(right.data_second, right.data_third))
                        .any(|(&first, &second)| {
                            constant(first)
                                .zip(constant(second))
                                .is_some_and(|(first, second)| {
                                    !context.prepared.const_values_equal(first, second)
                                })
                        })
            })
}

pub(super) fn type_ids_equivalent(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    left: TypeId,
    right: TypeId,
    depth: usize,
) -> Option<bool> {
    if depth >= 32 {
        return None;
    }
    let pool = &context.typed.type_pool;
    let left_row = pool.row(left)?;
    let right_row = pool.row(right)?;
    if left == right {
        return Some(true);
    }
    if left_row.kind != right_row.kind {
        return Some(false);
    }
    let compare_inner = |left, right| {
        type_ids_equivalent(
            context,
            scope,
            TypeId::new(left)?,
            TypeId::new(right)?,
            depth + 1,
        )
    };
    match left_row.kind {
        TypeKind::Reference => Some(
            left_row.data_second == right_row.data_second
                && compare_inner(left_row.data_first, right_row.data_first)?,
        ),
        TypeKind::Array => Some(
            compare_inner(left_row.data_first, right_row.data_first)?
                && resolve_array_extent_u64(context, scope, left)?
                    == resolve_array_extent_u64(context, scope, right)?,
        ),
        TypeKind::GenericInstance => {
            if left_row.data_first != right_row.data_first
                || left_row.data_third != right_row.data_third
            {
                return Some(false);
            }
            let left_arguments = pool.arguments_slice(left_row.data_second, left_row.data_third);
            let right_arguments = pool.arguments_slice(right_row.data_second, right_row.data_third);
            if left_arguments.len() != left_row.data_third as usize
                || right_arguments.len() != left_arguments.len()
            {
                return None;
            }
            for (&left_argument, &right_argument) in left_arguments.iter().zip(right_arguments) {
                let left = specialized_type_argument(context, scope, left_argument)?;
                let right = specialized_type_argument(context, scope, right_argument)?;
                let equal = match (
                    prepared_source::side_table::decode_spec_const_value(left),
                    prepared_source::side_table::decode_spec_const_value(right),
                ) {
                    (Some(left_value), Some(right_value)) => {
                        context.prepared.const_value(left_value)?;
                        context.prepared.const_value(right_value)?;
                        context.prepared.const_values_equal(left_value, right_value)
                    }
                    (None, None) => compare_inner(left, right)?,
                    _ => {
                        context.resolve_raw_const_arg_u64(left)?
                            == context.resolve_raw_const_arg_u64(right)?
                    }
                };
                if !equal {
                    return Some(false);
                }
            }
            Some(true)
        }
        TypeKind::Data | TypeKind::Machine => Some(left_row.data_first == right_row.data_first),
        _ => Some(left_row == right_row),
    }
}

fn integer_value_to_u64(value: &semantic_vocabulary::IntegerValue) -> Option<u64> {
    match value {
        semantic_vocabulary::IntegerValue::Unsigned(v) => u64::try_from(*v).ok(),
        semantic_vocabulary::IntegerValue::Signed(v) => u64::try_from(*v).ok(),
    }
}

fn resolve_static_arg_u64(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    arg: &syntax_trees::expression::StaticMachineArgument,
) -> Option<u64> {
    if arg.type_reference.is_valid() {
        match context
            .syntax
            .type_references
            .type_reference(arg.type_reference)
        {
            syntax_trees::types::TypeReferenceNode::Named(ident) => {
                let name = ident.as_str(context.syntax);
                if let Some((_, ScalarTerm::Integer { value, .. }, _)) = scope
                    .const_bindings
                    .iter()
                    .find(|(bound, _, _)| bound == name)
                {
                    return integer_value_to_u64(value);
                }
            }
            syntax_trees::types::TypeReferenceNode::ConstExpression(expr_handle) => {
                if let ExpressionNode::Integer(lit) =
                    context.syntax.expressions.expression(*expr_handle)
                    && let Some(val) = lit.value_bignum()
                {
                    return u64::try_from(&val).ok();
                }
                if let ExpressionNode::Name { members, .. } =
                    context.syntax.expressions.expression(*expr_handle)
                    && let [ident] = context.syntax.expressions.identifier_path_members(*members)
                {
                    let name = ident.as_str(context.syntax);
                    if let Some((_, ScalarTerm::Integer { value, .. }, _)) = scope
                        .const_bindings
                        .iter()
                        .find(|(bound, _, _)| bound == name)
                    {
                        return integer_value_to_u64(value);
                    }
                }
            }
            _ => {}
        }
        if let Some(sym) = context
            .resolved
            .type_symbol(context.dense_index, arg.type_reference)
            && let Some(const_id) = context.prepared.symbol_const_id(sym.raw())
        {
            return match context.prepared.const_value(const_id)? {
                prepared_source::side_table::PreparedConstValue::Uint(v) => Some(v),
                prepared_source::side_table::PreparedConstValue::Int(v) => u64::try_from(v).ok(),
                _ => None,
            };
        }
        if let Some(raw_ty) = context.type_reference_type(arg.type_reference)
            && let Some(spec_raw) = specialized_type_argument(context, scope, raw_ty.raw())
            && let Some(val) = context.resolve_raw_const_arg_u64(spec_raw)
        {
            return Some(val);
        }
    }
    if arg.path.len() == 1 {
        let name = arg.path[0].as_str(context.syntax);
        if let Some((_, ScalarTerm::Integer { value, .. }, _)) = scope
            .const_bindings
            .iter()
            .find(|(bound, _, _)| bound == name)
        {
            return integer_value_to_u64(value);
        }
        if let Some(sym) = context
            .resolved
            .static_argument_symbol(context.dense_index, arg)
            && let Some(const_id) = context.prepared.symbol_const_id(sym.raw())
        {
            return match context.prepared.const_value(const_id)? {
                prepared_source::side_table::PreparedConstValue::Uint(v) => Some(v),
                prepared_source::side_table::PreparedConstValue::Int(v) => u64::try_from(v).ok(),
                _ => None,
            };
        }
    }
    None
}

fn try_compare_applied_type_expr(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    applied_expr: ExpressionHandle,
    other_expr: ExpressionHandle,
) -> Option<bool> {
    let ExpressionNode::Name {
        members,
        application: Some(app),
    } = context.syntax.expressions.expression(applied_expr)
    else {
        return None;
    };
    let (other_ty, _) = resolve_type_expr_to_type_id(context, scope, other_expr)?;
    let other_row = context.typed.type_pool.row(other_ty)?;
    let idents = context.syntax.expressions.identifier_path_members(*members);
    if idents.len() == 1 && matches!(idents[0].as_str(context.syntax), "u" | "i") {
        let want_signed = u32::from(idents[0].as_str(context.syntax) == "i");
        if app.arguments.len() != 1 {
            return None;
        }
        let want_bits = resolve_static_arg_u64(context, scope, &app.arguments[0])?;
        if other_row.kind == TypeKind::Int {
            return Some(
                other_row.data_first == want_signed
                    && u64::from(other_row.data_second) == want_bits,
            );
        }
        if other_row.kind == TypeKind::GenericInstance {
            let actual_signed = match context.resolved.intrinsic(other_row.data_first) {
                Some(IntrinsicDeclaration::Unsigned) => Some(0u32),
                Some(IntrinsicDeclaration::Signed) => Some(1u32),
                _ if context
                    .builtin_unsigned_width_symbols
                    .contains(&other_row.data_first) =>
                {
                    Some(0u32)
                }
                _ if context
                    .builtin_signed_width_symbols
                    .contains(&other_row.data_first) =>
                {
                    Some(1u32)
                }
                _ => None,
            };
            if let Some(actual_signed) = actual_signed {
                let other_args = context
                    .typed
                    .type_pool
                    .arguments_slice(other_row.data_second, other_row.data_third);
                if let [raw_width] = other_args {
                    let spec_width =
                        specialized_type_argument(context, scope, *raw_width).unwrap_or(*raw_width);
                    if let Some(actual_bits) = context.resolve_raw_const_arg_u64(spec_width) {
                        return Some(actual_signed == want_signed && actual_bits == want_bits);
                    }
                }
            }
        }
        return Some(false);
    }
    let owner_sym = context
        .resolved
        .expression_symbol(context.dense_index, applied_expr)?;
    if other_row.kind != TypeKind::GenericInstance || other_row.data_first != owner_sym.raw() {
        return Some(false);
    }
    let other_args = context
        .typed
        .type_pool
        .arguments_slice(other_row.data_second, other_row.data_third);
    if other_args.len() != app.arguments.len() {
        return Some(false);
    }
    for (arg, &other_raw) in app.arguments.iter().zip(other_args.iter()) {
        let other_spec = specialized_type_argument(context, scope, other_raw).unwrap_or(other_raw);
        if let Some(expected_val) = resolve_static_arg_u64(context, scope, arg) {
            let actual_val = context.resolve_raw_const_arg_u64(other_spec)?;
            if expected_val != actual_val {
                return Some(false);
            }
            continue;
        }
        let expected_ty = if arg.type_reference.is_valid() {
            let raw = context.type_reference_type(arg.type_reference)?;
            substitute_generic_param_type(context, raw, scope.spec_type_args)
        } else {
            return None;
        };
        let actual_ty = TypeId::new(other_spec)?;
        if !type_ids_equivalent(context, scope, expected_ty, actual_ty, 0)? {
            return Some(false);
        }
    }
    Some(true)
}

pub(super) fn try_lower_type_equality_proposition(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    operator: BinaryOperator,
    left: ExpressionHandle,
    right: ExpressionHandle,
) -> Option<Proposition> {
    if scope.type_param_bindings.is_empty() {
        return None;
    }
    if let Some(equal) = try_compare_applied_type_expr(context, scope, left, right)
        .or_else(|| try_compare_applied_type_expr(context, scope, right, left))
    {
        let holds = match operator {
            BinaryOperator::Equal => equal,
            BinaryOperator::NotEqual => !equal,
            _ => return None,
        };
        return Some(if holds {
            Proposition::Truth
        } else {
            Proposition::Falsehood
        });
    }
    if let Some(equal) = try_compare_fixed_array_type_expr(context, scope, left, right)
        .or_else(|| try_compare_fixed_array_type_expr(context, scope, right, left))
    {
        let holds = match operator {
            BinaryOperator::Equal => equal,
            BinaryOperator::NotEqual => !equal,
            _ => return None,
        };
        return Some(if holds {
            Proposition::Truth
        } else {
            Proposition::Falsehood
        });
    }
    let (left_ty, left_is_type) = resolve_type_expr_to_type_id(context, scope, left)?;
    let (right_ty, right_is_type) = resolve_type_expr_to_type_id(context, scope, right)?;
    // Require at least one side to be a genuine type expression so ordinary value
    // comparisons (`a == b`) are not misclassified as compile-time type equalities.
    if !left_is_type && !right_is_type {
        return None;
    }
    let equal = type_ids_equivalent(context, scope, left_ty, right_ty, 0)?;
    let holds = match operator {
        BinaryOperator::Equal => equal,
        BinaryOperator::NotEqual => !equal,
        _ => return None,
    };
    Some(if holds {
        Proposition::Truth
    } else {
        Proposition::Falsehood
    })
}

pub(super) fn type_equation_mismatch(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    fact: &ProofFact,
) -> Option<String> {
    if let Some(reason) = array_equation_mismatch(context, scope, fact) {
        return Some(reason);
    }
    let ProofFact::Expression(expression) = fact else {
        return None;
    };
    let mut disjuncts = Vec::new();
    fn collect_disjuncts(
        syntax: &syntax_trees::SyntaxTrees,
        expr: ExpressionHandle,
        out: &mut Vec<ExpressionHandle>,
    ) {
        if let ExpressionNode::Binary(binary) = syntax.expressions.expression(expr)
            && binary.operator == BinaryOperator::Or
        {
            collect_disjuncts(syntax, binary.left, out);
            collect_disjuncts(syntax, binary.right, out);
            return;
        }
        out.push(expr);
    }
    collect_disjuncts(context.syntax, *expression, &mut disjuncts);

    let mut all_type_equalities = !disjuncts.is_empty();
    for &arm in &disjuncts {
        let ExpressionNode::Binary(binary) = context.syntax.expressions.expression(arm) else {
            all_type_equalities = false;
            continue;
        };
        if binary.operator != BinaryOperator::Equal {
            all_type_equalities = false;
            continue;
        }
        // Check applied constructor const-arg mismatch: `T == Second::<N>` where
        // `T` is `Second<6>` and explicit `N` is `5`.
        for (subject, applied) in [(binary.left, binary.right), (binary.right, binary.left)] {
            let ExpressionNode::Name {
                members,
                application: Some(app),
            } = context.syntax.expressions.expression(applied)
            else {
                continue;
            };
            let Some((other_ty, true)) = resolve_type_expr_to_type_id(context, scope, subject)
            else {
                continue;
            };
            let Some(other_row) = context.typed.type_pool.row(other_ty) else {
                continue;
            };
            let idents = context.syntax.expressions.identifier_path_members(*members);
            if idents.len() == 1
                && matches!(idents[0].as_str(context.syntax), "u" | "i")
                && app.arguments.len() == 1
            {
                let want_signed = u32::from(idents[0].as_str(context.syntax) == "i");
                let actual_bits = if other_row.kind == TypeKind::Int
                    && other_row.data_first == want_signed
                    && other_row.data_second > 0
                {
                    Some(u64::from(other_row.data_second))
                } else {
                    None
                };
                if let Some(required) = actual_bits
                    && let Some(supplied) =
                        resolve_static_arg_u64(context, scope, &app.arguments[0])
                    && required != supplied
                    && let Some(param_name) = app.arguments[0]
                        .path
                        .first()
                        .map(|id| id.as_str(context.syntax))
                        .or_else(|| {
                            match context
                                .syntax
                                .type_references
                                .type_reference(app.arguments[0].type_reference)
                            {
                                syntax_trees::types::TypeReferenceNode::Named(id) => {
                                    Some(id.as_str(context.syntax))
                                }
                                _ => None,
                            }
                        })
                {
                    return Some(format!(
                        "requires equation binds `{param_name}` to {required} but its explicit argument is {supplied}"
                    ));
                }
                continue;
            }
            let Some(owner_sym) = context
                .resolved
                .expression_symbol(context.dense_index, applied)
            else {
                continue;
            };
            if other_row.kind != TypeKind::GenericInstance
                || other_row.data_first != owner_sym.raw()
            {
                continue;
            }
            let other_args = context
                .typed
                .type_pool
                .arguments_slice(other_row.data_second, other_row.data_third);
            if other_args.len() != app.arguments.len() {
                continue;
            }
            for (arg, &other_raw) in app.arguments.iter().zip(other_args.iter()) {
                let other_spec =
                    specialized_type_argument(context, scope, other_raw).unwrap_or(other_raw);
                let Some(required) = context.resolve_raw_const_arg_u64(other_spec) else {
                    continue;
                };
                let Some(supplied) = resolve_static_arg_u64(context, scope, arg) else {
                    continue;
                };
                if required != supplied {
                    let param_name = arg
                        .path
                        .first()
                        .map(|id| id.as_str(context.syntax))
                        .or_else(|| {
                            if arg.type_reference.is_valid() {
                                match context
                                    .syntax
                                    .type_references
                                    .type_reference(arg.type_reference)
                                {
                                    syntax_trees::types::TypeReferenceNode::Named(id) => {
                                        Some(id.as_str(context.syntax))
                                    }
                                    _ => None,
                                }
                            } else {
                                None
                            }
                        });
                    if let Some(param_name) = param_name {
                        return Some(format!(
                            "requires equation binds `{param_name}` to {required} but its explicit argument is {supplied}"
                        ));
                    }
                }
            }
        }
        let is_type_eq = try_compare_applied_type_expr(context, scope, binary.left, binary.right)
            .or_else(|| try_compare_applied_type_expr(context, scope, binary.right, binary.left))
            .is_some()
            || resolve_type_expr_to_type_id(context, scope, binary.left)
                .zip(resolve_type_expr_to_type_id(context, scope, binary.right))
                .is_some_and(|((_, left_is_type), (_, right_is_type))| {
                    left_is_type || right_is_type
                });
        if !is_type_eq {
            all_type_equalities = false;
        }
    }

    if !all_type_equalities {
        return None;
    }
    if disjuncts.len() > 1 {
        return Some("type predicate does not hold".to_owned());
    }
    if let [single] = disjuncts.as_slice()
        && let ExpressionNode::Binary(binary) = context.syntax.expressions.expression(*single)
        && binary.operator == BinaryOperator::Equal
    {
        for side in [binary.left, binary.right] {
            if let ExpressionNode::Name {
                members,
                application: None,
            } = context.syntax.expressions.expression(side)
                && let [ident] = context.syntax.expressions.identifier_path_members(*members)
                && let Some(sym) = context
                    .resolved
                    .expression_symbol(context.dense_index, side)
                && scope
                    .type_param_bindings
                    .iter()
                    .any(|(bound, _)| *bound == sym)
            {
                return Some(format!(
                    "requires equation on `{}` does not hold",
                    ident.as_str(context.syntax)
                ));
            }
        }
    }
    None
}

pub(super) fn array_equation_mismatch(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    fact: &ProofFact,
) -> Option<String> {
    let ProofFact::Expression(expression) = fact else {
        return None;
    };
    let ExpressionNode::Binary(binary) = context.syntax.expressions.expression(*expression) else {
        return None;
    };
    if binary.operator != BinaryOperator::Equal {
        return None;
    }
    use syntax_trees::types::{FixedArrayLength, TypeReferenceNode};
    for (subject, array) in [(binary.left, binary.right), (binary.right, binary.left)] {
        let ExpressionNode::TypeExpression(reference) =
            context.syntax.expressions.expression(array)
        else {
            continue;
        };
        let TypeReferenceNode::FixedArray {
            length: FixedArrayLength::ConstParameter(parameter),
            ..
        } = context.syntax.type_references.type_reference(*reference)
        else {
            continue;
        };
        let (carrier, true) = resolve_type_expr_to_type_id(context, scope, subject)? else {
            continue;
        };
        let required = resolve_array_extent_u64(context, scope, carrier)?;
        let symbol = context
            .resolved
            .type_symbol(context.dense_index, *reference)?;
        let supplied = context.extent_for_symbol(scope.machine_id, symbol, scope.spec_type_args)?;
        if required != supplied {
            return Some(format!(
                "requires equation binds `{}` to {required} but its explicit argument is {supplied}",
                parameter.as_str(context.syntax)
            ));
        }
    }
    None
}

pub(super) fn try_compare_fixed_array_type_expr(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    type_side: ExpressionHandle,
    array_expr_side: ExpressionHandle,
) -> Option<bool> {
    let ExpressionNode::TypeExpression(array_ref) =
        context.syntax.expressions.expression(array_expr_side)
    else {
        return None;
    };
    let syntax_trees::types::TypeReferenceNode::FixedArray {
        element_type,
        length,
    } = context.syntax.type_references.type_reference(*array_ref)
    else {
        return None;
    };
    let (lhs_ty, lhs_is_type) = resolve_type_expr_to_type_id(context, scope, type_side)?;
    if !lhs_is_type {
        return None;
    }
    let lhs_row = context.typed.type_pool.row(lhs_ty)?;
    if lhs_row.kind != TypeKind::Array {
        return Some(false);
    }
    let lhs_elem = TypeId::new(lhs_row.data_first)?;
    let rhs_elem = context
        .type_reference_type(*element_type)
        .map(|raw| substitute_generic_param_type(context, raw, scope.spec_type_args))
        .or_else(|| {
            let syntax_trees::types::TypeReferenceNode::Named(ident) =
                context.syntax.type_references.type_reference(*element_type)
            else {
                return None;
            };
            let name = ident.as_str(context.syntax);
            if let Some(symbol) = context
                .resolved
                .type_symbol(context.dense_index, *element_type)
                && let Some(&(_, bound_ty)) = scope
                    .type_param_bindings
                    .iter()
                    .find(|(parameter, _)| *parameter == symbol)
            {
                return Some(bound_ty);
            }
            match name {
                "bool" => Some(TypeId::BOOL),
                "i8" => Some(TypeId::I8),
                "i16" => Some(TypeId::I16),
                "i32" => Some(TypeId::I32),
                "i64" => Some(TypeId::I64),
                "u8" => Some(TypeId::U8),
                "u16" => Some(TypeId::U16),
                "u32" => Some(TypeId::U32),
                "u64" => Some(TypeId::U64),
                "f32" => Some(TypeId::F32),
                "f64" => Some(TypeId::F64),
                "address" => Some(TypeId::ADDRESS),
                _ => None,
            }
        })?;
    if !type_ids_equivalent(context, scope, lhs_elem, rhs_elem, 0)? {
        return Some(false);
    }
    let lhs_len = resolve_array_extent_u64(context, scope, lhs_ty)?;
    let rhs_len = match length {
        syntax_trees::types::FixedArrayLength::Literal(n) => u64::try_from(*n).ok()?,
        syntax_trees::types::FixedArrayLength::ConstParameter(_) => context.extent_for_symbol(
            scope.machine_id,
            context
                .resolved
                .type_symbol(context.dense_index, *array_ref)?,
            scope.spec_type_args,
        )?,
        syntax_trees::types::FixedArrayLength::Expression(len_ref) => {
            match context.syntax.type_references.type_reference(*len_ref) {
                syntax_trees::types::TypeReferenceNode::ConstExpression(len_expr) => {
                    let (term, _) = lower_scalar_term(context, scope, *len_expr, None).ok()?;
                    match term {
                        ScalarTerm::Integer {
                            value: IntegerValue::Unsigned(v),
                            ..
                        } => u64::try_from(v).ok()?,
                        ScalarTerm::Integer {
                            value: IntegerValue::Signed(v),
                            ..
                        } if v >= 0 => u64::try_from(v).ok()?,
                        _ => return None,
                    }
                }
                syntax_trees::types::TypeReferenceNode::Named(_) => context.extent_for_symbol(
                    scope.machine_id,
                    context
                        .resolved
                        .type_symbol(context.dense_index, *len_ref)?,
                    scope.spec_type_args,
                )?,
                _ => return None,
            }
        }
        syntax_trees::types::FixedArrayLength::ConstCall(_) => return None,
    };
    Some(lhs_len == rhs_len)
}
