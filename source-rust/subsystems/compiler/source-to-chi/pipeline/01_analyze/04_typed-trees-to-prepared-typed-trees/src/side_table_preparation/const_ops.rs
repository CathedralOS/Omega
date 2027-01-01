use super::*;
use symbol_resolved_trees::const_eval::{
    BinaryScalarOp, ConstFoldError, ConstScalar, ScalarCastTarget, UnsignedPolicyMode,
    eval_binary_scalar, eval_cast_scalar, eval_unary_scalar,
};

pub(super) use symbol_resolved_trees::const_eval::{
    evaluate_exact_rational_const, is_untyped_numeric_const_expr, unsigned_width_max,
};

pub(super) fn is_deferred_layout_query_const(
    prepared: &PreparedSideTable,
    value: PreparedConstValue,
) -> bool {
    let PreparedConstValue::EvaluatedRef { index } = value else {
        return false;
    };
    matches!(
        prepared.payload(index),
        Some(PreparedPayload::DeferredLayout { .. })
    )
}

pub(super) fn layout_type_operand<'a>(
    syntax: &'a SyntaxTrees,
    call: &'a syntax_trees::expression::TableCallExpression,
) -> Option<&'a StaticMachineArgument> {
    if call.receiver.is_valid()
        || !call.lifetime_arguments.is_empty()
        || !call.evidence_arguments.is_empty()
    {
        return None;
    }
    let arguments = if call.callee.is_valid()
        && let ExpressionNode::Name {
            application: Some(application),
            ..
        } = syntax.expressions.expression(call.callee)
    {
        if application.member.is_valid()
            || !application.lifetime_arguments.is_empty()
            || !call.machine_arguments.is_empty()
        {
            return None;
        }
        &application.arguments
    } else {
        &call.machine_arguments
    };
    let [operand] = arguments.as_ref() else {
        return None;
    };
    (operand.const_literal.is_none() && operand.evidence_projection.is_none()).then_some(operand)
}

#[inline]
pub(super) fn is_builtin_atomic_type_name(name: &str) -> bool {
    name.starts_with("Atomic")
        && matches!(
            name,
            "Atomic"
                | "AtomicBool"
                | "AtomicU8"
                | "AtomicU16"
                | "AtomicU32"
                | "AtomicU64"
                | "AtomicU128"
                | "AtomicI8"
                | "AtomicI16"
                | "AtomicI32"
                | "AtomicI64"
        )
}

#[inline]
pub(super) fn is_builtin_atomic_method(name: &str) -> bool {
    matches!(
        name,
        "store"
            | "load"
            | "swap"
            | "fetch_add"
            | "fetch_sub"
            | "fetch_and"
            | "fetch_or"
            | "fetch_xor"
            | "fetch_min"
            | "fetch_max"
            | "compare_exchange"
            | "compare_exchange_weak"
            | "compare_exchange_once"
            | "try_exchange"
            | "try_exchange_once"
    )
}

// Anonymous decimal arithmetic has a single rounding boundary. A named
// operand, suffix or cast selects its own arithmetic and must go through
// ordinary typed evaluation instead.
pub(super) fn anonymous_float_value(
    syntax: &SyntaxTrees,
    expression: ExpressionHandle,
) -> Option<bignum::ExactFloat> {
    use bignum::{BigRational, ExactFloat};
    match syntax.expressions.expression(expression) {
        ExpressionNode::Float(spelling) => {
            let literal = spelling.literal(syntax)?;
            if literal.landing().is_some() {
                return None;
            }
            ExactFloat::from_decimal_str(literal.text())
        }
        ExpressionNode::Integer(literal) if literal.landing().is_none() => Some(
            ExactFloat::Finite(BigRational::from_integer(literal.value_bignum()?)),
        ),
        ExpressionNode::Block(block) if block.statements.is_empty() && block.tail.is_valid() => {
            anonymous_float_value(syntax, block.tail)
        }
        ExpressionNode::Binary(binary) if binary.policy == ArithmeticDomain::Exact => {
            let left = anonymous_float_value(syntax, binary.left)?;
            let right = anonymous_float_value(syntax, binary.right)?;
            match binary.operator {
                BinaryOperator::Add => Some(left.add(&right)),
                BinaryOperator::Subtract => Some(left.sub(&right)),
                BinaryOperator::Multiply => Some(left.mul(&right)),
                BinaryOperator::Divide if !matches!(&right, ExactFloat::Finite(r) if r.is_zero()) => {
                    Some(left.div(&right))
                }
                BinaryOperator::And
                | BinaryOperator::BitwiseAnd
                | BinaryOperator::BitwiseOr
                | BinaryOperator::BitwiseXor
                | BinaryOperator::Divide
                | BinaryOperator::Equal
                | BinaryOperator::Greater
                | BinaryOperator::GreaterOrEqual
                | BinaryOperator::Less
                | BinaryOperator::LessOrEqual
                | BinaryOperator::Modulo
                | BinaryOperator::NotEqual
                | BinaryOperator::Or
                | BinaryOperator::ShiftLeft
                | BinaryOperator::ShiftRight => None,
            }
        }
        ExpressionNode::Match(_)
        | ExpressionNode::Block(_)
        | ExpressionNode::SavedSubject(_)
        | ExpressionNode::ArrayLiteral(_)
        | ExpressionNode::Atomic(_)
        | ExpressionNode::Binary(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::Cast(_)
        | ExpressionNode::Call(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Indexed(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::Membership(_)
        | ExpressionNode::Member(_)
        | ExpressionNode::Borrow(_)
        | ExpressionNode::Name { .. }
        | ExpressionNode::Range(_)
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::StructLiteral(_)
        | ExpressionNode::String(_)
        | ExpressionNode::Unary(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => None,
    }
}

// Only the final value must fit the carrier, but an implicit integer
// conversion also requires every intermediate quotient to be integral.
pub(super) fn integer_landing_refusal(
    typed: &TypedSideTable,
    slot: u32,
    value: i128,
    denominator: i128,
    fractional: bool,
) -> Option<(PrepareRefusalKind, String)> {
    use numerics::integer_carrier::FixedInteger;
    let coercion = typed.coercion_for_expression(slot)?;
    if coercion.kind != typed_trees::side_table::CoercionKind::UntypedIntMaterialize {
        return None;
    }
    let row = unwrap_carrier_type_row(coercion.target_type, typed)?;
    if row.kind != TypeKind::Int {
        return None;
    }
    let signed = row.data_first == 1;
    if fractional {
        let sign = if signed { "i" } else { "u" };
        let destination = match row.data_second {
            0 => sign.to_owned(),
            width => format!("{sign}{width}"),
        };
        let detail = if denominator == 1 {
            format!(
                "this part of an anonymous calculation is fractional, and the calculation lands its exact value {value} in `{destination}` without `as`. Implicit integer conversion requires integral arithmetic at every step. Use an explicit cast around the full calculation or type an operand for integer division."
            )
        } else {
            format!(
                "the exact value {value}/{denominator} is fractional and cannot land in `{destination}`. Type an operand for integer division. Typing only the destination does not request integer division."
            )
        };
        return Some((PrepareRefusalKind::NonConstExpression, detail));
    }
    let width = u64::from(integer_carrier_bit_width(coercion.target_type, typed)?);
    let carrier = if signed {
        FixedInteger::signed(width)
    } else {
        FixedInteger::unsigned(width)
    };
    let fits = match carrier.bounds_i128() {
        Some((minimum, maximum)) => (minimum..=maximum).contains(&value),
        None => carrier.admits(&bignum::BigInt::from_i128(value)),
    };
    (!fits).then(|| {
        (
            PrepareRefusalKind::ConstOverflow,
            format!(
                "this anonymous calculation has the exact value {value}, which does not fit in `{carrier}`"
            ),
        )
    })
}

pub(super) fn is_callable_type(type_id: u32, typed: &TypedSideTable) -> bool {
    unwrap_reference_carrier(type_id, typed)
        .and_then(|carrier| typed.type_pool.row(carrier))
        .is_some_and(|row| row.kind == TypeKind::Machine)
}

pub(super) fn data_symbol_has_callable_field(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    typed: &TypedSideTable,
    index: &DeclarationIndex,
    data_symbol_id: u32,
    field_name: &str,
) -> bool {
    for &(_, item_handle) in index.data_items_for_symbol(data_symbol_id) {
        let Item::Data(data) = syntax.items.item(item_handle) else {
            continue;
        };
        for member in syntax.items.data_members(data.members) {
            if let DataMember::Field(field) = member
                && field.name.as_str(syntax) == field_name
                && let Some(type_ref_slot) = dense_index.type_reference_slot(field.type_reference)
                && let Some(field_type) = typed.type_reference_type(type_ref_slot)
                && is_callable_type(field_type.raw(), typed)
            {
                return true;
            }
        }
    }
    false
}

pub(super) fn trait_symbol_has_method(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &symbol_resolved_trees::side_table::ResolvedSideTable,
    index: &DeclarationIndex,
    trait_symbol_id: u32,
    method_name: &str,
) -> bool {
    let mut visited = vec![trait_symbol_id];
    let mut cursor = 0;
    while let Some(&current_symbol) = visited.get(cursor) {
        cursor += 1;
        let Some(trait_item) = index.trait_by_symbol(current_symbol) else {
            continue;
        };
        let Item::Trait(definition) = syntax.items.item(trait_item) else {
            continue;
        };
        for &signature_handle in syntax.items.state_signatures(definition.machines) {
            if syntax
                .items
                .state_signature(signature_handle)
                .name
                .as_str(syntax)
                == method_name
            {
                return true;
            }
        }
        for field in syntax.items.trait_fields(definition.fields) {
            if field.name.as_str(syntax) == method_name {
                return true;
            }
        }
        let parents = syntax
            .type_references
            .type_reference_handles(definition.parents);
        for parent_ref in parents.iter().copied().chain(definition.refines) {
            if let Some(parent_symbol) = resolved.type_symbol(dense_index, parent_ref)
                && !visited.contains(&parent_symbol.raw())
            {
                visited.push(parent_symbol.raw());
            }
        }
    }
    false
}

pub(super) fn unwrap_reference_carrier(type_id: u32, typed: &TypedSideTable) -> Option<TypeId> {
    let mut current = TypeId::new(type_id)?;
    for _ in 0..8 {
        let row = typed.type_pool.row(current)?;
        if row.kind == TypeKind::Reference {
            current = TypeId::new(row.data_first)?;
        } else {
            return Some(current);
        }
    }
    Some(current)
}

#[inline]
pub(super) fn unwrap_carrier_type_row(
    type_id: TypeId,
    typed: &TypedSideTable,
) -> Option<typed_trees::side_table::TypeRow> {
    let row = typed.type_pool.row(type_id)?;
    match row.kind {
        TypeKind::PolicyInteger | TypeKind::ConstInteger => {
            TypeId::new(row.data_first).and_then(|carrier| typed.type_pool.row(carrier))
        }
        TypeKind::Unit
        | TypeKind::Bool
        | TypeKind::Never
        | TypeKind::Str
        | TypeKind::Int
        | TypeKind::Float
        | TypeKind::UntypedInt
        | TypeKind::UntypedFloat
        | TypeKind::Data
        | TypeKind::GenericParam
        | TypeKind::Reference
        | TypeKind::Slice
        | TypeKind::Array
        | TypeKind::Tuple
        | TypeKind::GenericInstance
        | TypeKind::Machine
        | TypeKind::MathematicalSort
        | TypeKind::MathematicalInteger
        | TypeKind::ClassifiedScalar => Some(row),
    }
}

#[inline]
pub(super) fn integer_carrier_bit_width(type_id: TypeId, typed: &TypedSideTable) -> Option<u32> {
    let row = unwrap_carrier_type_row(type_id, typed)?;
    if row.kind == TypeKind::Int && row.data_second > 0 {
        Some(row.data_second)
    } else {
        None
    }
}

pub(super) fn wide_integer_literal(
    literal: &numeric_literals::IntegerLiteral,
    is_signed: bool,
    bit_width: Option<u32>,
) -> Option<PreparedPayload> {
    let width = bit_width.or_else(|| {
        literal
            .landing()
            .and_then(|landing| landing.landed_type.bit_width())
            .and_then(|bits| u32::try_from(bits).ok())
    })?;
    if width <= 64 || width > 128 {
        return None;
    }
    let magnitude = literal.magnitude_u128()?;
    let signed = is_signed
        || literal.is_negative()
        || literal
            .landing()
            .is_some_and(|landing| landing.landed_type.is_signed());
    if signed {
        let signed_value = if literal.is_negative() {
            if magnitude == (i128::MAX as u128) + 1 {
                i128::MIN
            } else {
                -i128::try_from(magnitude).ok()?
            }
        } else {
            i128::try_from(magnitude).ok()?
        };
        if width < 128 {
            let minimum_value = -(1i128 << (width - 1));
            let maximum_value = (1i128 << (width - 1)) - 1;
            if signed_value < minimum_value || signed_value > maximum_value {
                return None;
            }
        }
        Some(PreparedPayload::Signed(signed_value))
    } else {
        if width < 128 && magnitude >= (1u128 << width) {
            return None;
        }
        Some(PreparedPayload::Unsigned(magnitude))
    }
}

pub(super) fn zero_value_const(
    type_id: TypeId,
    typed: &TypedSideTable,
) -> Option<PreparedConstValue> {
    let row = unwrap_carrier_type_row(type_id, typed)?;
    match row.kind {
        TypeKind::Bool => Some(PreparedConstValue::Bool(false)),
        TypeKind::Int => {
            if row.data_first == 1 {
                Some(PreparedConstValue::Int(0))
            } else {
                Some(PreparedConstValue::Uint(0))
            }
        }
        TypeKind::Float => Some(PreparedConstValue::FloatBits(0.0_f64.to_bits())),
        TypeKind::Unit
        | TypeKind::Never
        | TypeKind::Str
        | TypeKind::UntypedInt
        | TypeKind::UntypedFloat
        | TypeKind::Data
        | TypeKind::GenericParam
        | TypeKind::Reference
        | TypeKind::Slice
        | TypeKind::Array
        | TypeKind::Tuple
        | TypeKind::GenericInstance
        | TypeKind::Machine
        | TypeKind::MathematicalSort
        | TypeKind::MathematicalInteger
        | TypeKind::PolicyInteger
        | TypeKind::ConstInteger
        | TypeKind::ClassifiedScalar => None,
    }
}

pub(super) trait ConstRefusalSink {
    fn record_refusal_entry(&mut self, refusal: PrepareRefusal);
    fn record_detailed_refusal_entry(&mut self, refusal: PrepareRefusal, detail: String);
}

impl ConstRefusalSink for PreparedSideTable {
    #[inline]
    fn record_refusal_entry(&mut self, refusal: PrepareRefusal) {
        self.record_refusal(refusal);
    }

    #[inline]
    fn record_detailed_refusal_entry(&mut self, refusal: PrepareRefusal, detail: String) {
        self.record_detailed_refusal(refusal, detail);
    }
}

pub(super) struct NoopConstRefusalSink;

impl ConstRefusalSink for NoopConstRefusalSink {
    #[inline]
    fn record_refusal_entry(&mut self, _refusal: PrepareRefusal) {}

    #[inline]
    fn record_detailed_refusal_entry(&mut self, _refusal: PrepareRefusal, _detail: String) {}
}

#[inline]
fn prepared_to_const_scalar(value: PreparedConstValue) -> Option<ConstScalar> {
    match value {
        PreparedConstValue::Bool(flag) => Some(ConstScalar::Bool(flag)),
        PreparedConstValue::Uint(unsigned_value) => Some(ConstScalar::Uint(unsigned_value)),
        PreparedConstValue::Int(signed_value) => Some(ConstScalar::Int(signed_value)),
        PreparedConstValue::FloatBits(bits) => Some(ConstScalar::FloatBits(bits)),
        PreparedConstValue::NullaryCase { .. } | PreparedConstValue::EvaluatedRef { .. } => None,
    }
}

#[inline]
fn const_scalar_to_prepared(value: ConstScalar) -> PreparedConstValue {
    match value {
        ConstScalar::Bool(flag) => PreparedConstValue::Bool(flag),
        ConstScalar::Uint(unsigned_value) => PreparedConstValue::Uint(unsigned_value),
        ConstScalar::Int(signed_value) => PreparedConstValue::Int(signed_value),
        ConstScalar::FloatBits(bits) => PreparedConstValue::FloatBits(bits),
    }
}

#[inline]
fn zero_source_span() -> source_text::SourceSpan {
    source_text::SourceSpan {
        source_id: source_text::SourceId(0),
        span: source_text::Span { start: 0, end: 0 },
    }
}

fn record_const_fold_error(
    error: ConstFoldError,
    site: ConstDiagnosticSite,
    prepared: &mut impl ConstRefusalSink,
) {
    if !site.require_const {
        return;
    }
    match error {
        ConstFoldError::UnsignedOverflow {
            exact: Some(exact),
            maximum,
            ..
        } => record_unsigned_overflow(site, prepared, exact, maximum),
        ConstFoldError::UnsignedOverflow { exact: None, .. }
        | ConstFoldError::SignedOverflow(_)
        | ConstFoldError::ShiftOverflow(_)
        | ConstFoldError::CastOverflow(_) => record_const_refusal_if_required(
            true,
            PrepareRefusalKind::ConstOverflow,
            site.span_start,
            site.span_end,
            site.owner_symbol_id,
            prepared,
        ),
        ConstFoldError::ZeroDivisor(_) => record_const_refusal_if_required(
            true,
            PrepareRefusalKind::DivisionByZero,
            site.span_start,
            site.span_end,
            site.owner_symbol_id,
            prepared,
        ),
        ConstFoldError::FractionalUntypedDivision(_) => record_const_refusal_if_required(
            true,
            PrepareRefusalKind::NonConstExpression,
            site.span_start,
            site.span_end,
            site.owner_symbol_id,
            prepared,
        ),
    }
}

#[inline]
pub(super) fn evaluate_unary_const(
    operator: UnaryOperator,
    operand: PreparedConstValue,
) -> Option<PreparedConstValue> {
    eval_unary_scalar(operator, prepared_to_const_scalar(operand)?).map(const_scalar_to_prepared)
}

pub(super) fn evaluate_binary_const(
    operation: BinaryConstOperation,
    left: PreparedConstValue,
    right: PreparedConstValue,
    site: ConstDiagnosticSite,
    prepared: &mut impl ConstRefusalSink,
) -> Option<PreparedConstValue> {
    if let (
        PreparedConstValue::NullaryCase {
            symbol_id: left_symbol,
        },
        PreparedConstValue::NullaryCase {
            symbol_id: right_symbol,
        },
    ) = (left, right)
    {
        return match operation.operator {
            BinaryOperator::Equal => Some(PreparedConstValue::Bool(left_symbol == right_symbol)),
            BinaryOperator::NotEqual => Some(PreparedConstValue::Bool(left_symbol != right_symbol)),
            BinaryOperator::Add
            | BinaryOperator::And
            | BinaryOperator::BitwiseAnd
            | BinaryOperator::BitwiseOr
            | BinaryOperator::BitwiseXor
            | BinaryOperator::Divide
            | BinaryOperator::Greater
            | BinaryOperator::GreaterOrEqual
            | BinaryOperator::Less
            | BinaryOperator::LessOrEqual
            | BinaryOperator::Modulo
            | BinaryOperator::Multiply
            | BinaryOperator::Or
            | BinaryOperator::ShiftLeft
            | BinaryOperator::ShiftRight
            | BinaryOperator::Subtract => None,
        };
    }
    let left_scalar = prepared_to_const_scalar(left)?;
    let right_scalar = prepared_to_const_scalar(right)?;
    let span = zero_source_span();
    match eval_binary_scalar(
        BinaryScalarOp {
            operator: operation.operator,
            policy: operation.policy,
            negation: operation.negation,
            bit_width: operation.bit_width,
            unsigned_maximum: unsigned_width_max(operation.bit_width),
            untyped_division: operation.untyped_division,
            policy_mode: UnsignedPolicyMode::FullPolicies,
            expression_span: span,
            right_span: span,
        },
        left_scalar,
        right_scalar,
    ) {
        Ok(result) => result.map(const_scalar_to_prepared),
        Err(error) => {
            record_const_fold_error(error, site, prepared);
            None
        }
    }
}

pub(super) fn evaluate_cast_const(
    value: PreparedConstValue,
    target_type: Option<TypeId>,
    typed: &TypedSideTable,
    site: ConstDiagnosticSite,
    prepared: &mut impl ConstRefusalSink,
) -> Option<PreparedConstValue> {
    let target_type = target_type?;
    let row = unwrap_carrier_type_row(target_type, typed)?;
    let scalar_value = prepared_to_const_scalar(value)?;
    let bit_width = (row.kind == TypeKind::Int && row.data_second > 0).then_some(row.data_second);
    let target = match row.kind {
        TypeKind::Int if row.data_first == 1 => ScalarCastTarget::SignedInt(bit_width),
        TypeKind::Int => ScalarCastTarget::UnsignedInt(bit_width),
        TypeKind::Float if row.data_first == 32 => ScalarCastTarget::Float32,
        TypeKind::Float => ScalarCastTarget::Float64,
        TypeKind::Bool => ScalarCastTarget::Bool,
        TypeKind::Unit
        | TypeKind::Never
        | TypeKind::Str
        | TypeKind::UntypedInt
        | TypeKind::UntypedFloat
        | TypeKind::Data
        | TypeKind::GenericParam
        | TypeKind::Reference
        | TypeKind::Slice
        | TypeKind::Array
        | TypeKind::Tuple
        | TypeKind::GenericInstance
        | TypeKind::Machine
        | TypeKind::MathematicalSort
        | TypeKind::MathematicalInteger
        | TypeKind::PolicyInteger
        | TypeKind::ConstInteger
        | TypeKind::ClassifiedScalar => return None,
    };
    match eval_cast_scalar(scalar_value, target, zero_source_span()) {
        Ok(result) => result.map(const_scalar_to_prepared),
        Err(error) => {
            record_const_fold_error(error, site, prepared);
            None
        }
    }
}

#[inline]
fn record_unsigned_overflow(
    site: ConstDiagnosticSite,
    prepared: &mut impl ConstRefusalSink,
    exact: impl std::fmt::Display,
    maximum: u64,
) {
    prepared.record_detailed_refusal_entry(
        PrepareRefusal {
            kind: PrepareRefusalKind::ConstOverflow,
            span_start: site.span_start,
            span_end: site.span_end,
            related_symbol_id: site.owner_symbol_id,
            specialization: None,
        },
        format!(
            "constant checking: constant invocation prerequisite: scalar range condition 1: bounds [{exact}, {exact}] lie outside [0, {maximum}] (ConstOverflow)"
        ),
    );
}

pub(super) fn record_const_refusal_if_required(
    require_const: bool,
    kind: PrepareRefusalKind,
    span_start: u64,
    span_end: u64,
    related_symbol_id: u32,
    prepared: &mut impl ConstRefusalSink,
) {
    if require_const {
        prepared.record_refusal_entry(PrepareRefusal {
            kind,
            span_start,
            span_end,
            related_symbol_id,
            specialization: None,
        });
    }
}

// =============================================================================
// Pass 2.5: Domain predicate & schema preparation
// =============================================================================

pub(super) fn prepare_domain_predicates(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    index: &DeclarationIndex,
    prepared: &mut PreparedSideTable,
) {
    for (_, &(item_handle, symbol)) in index.domains.iter() {
        let Item::Domain(domain) = syntax.items.item(item_handle) else {
            continue;
        };
        let domain_symbol_id = symbol.map_or(NONE_SENTINEL, SymbolId::raw);

        // Validate that non-alias domain declarations have a resolved carrier type.
        if domain.alias.is_none() && domain.target_type.is_valid() {
            let carrier_resolved = dense_index
                .type_reference_slot(domain.target_type)
                .and_then(|slot| typed.type_reference_type(slot))
                .is_some();
            if !carrier_resolved {
                let span = domain.name.source_span();
                prepared.record_refusal(PrepareRefusal {
                    kind: PrepareRefusalKind::DomainApplication,
                    span_start: span.span.start as u64,
                    span_end: span.span.end as u64,
                    related_symbol_id: domain_symbol_id,
                    specialization: None,
                });
                continue;
            }
        }

        // Fold constant subexpressions inside domain predicate facts without requiring
        // the whole predicate (which typically references `self`) to be constant.
        for fact in syntax.items.proof_facts(domain.facts) {
            let root_expr = match fact {
                ProofFact::Expression(expression) => *expression,
                ProofFact::Membership(membership) => membership.value,
            };
            visit_expression_tree(syntax, root_expr, &mut |expr| {
                let _ = evaluate_const_expression_in_env(
                    IndexedPreparationInputs {
                        syntax,
                        dense_index,
                        resolved,
                        typed,
                        index,
                    },
                    prepared,
                    expr,
                    ConstEvalContext {
                        require_const: false,
                        owner_symbol_id: domain_symbol_id,
                        spec_const_env: &[],
                    },
                );
            });
            prepared.metrics.domain_checks_count =
                prepared.metrics.domain_checks_count.saturating_add(1);
        }
    }
}

#[cfg(test)]
mod wide_integer_const_tests {
    use super::{PreparedPayload, wide_integer_literal};
    use numeric_literals::{IntegerLanding, IntegerLiteral, IntegerRadix, LandedIntegerType};
    use numerics::arithmetic::ArithmeticDomain;

    fn landing(name: &str) -> IntegerLanding {
        IntegerLanding {
            landed_type: LandedIntegerType::from_name(name).expect("valid integer landing"),
            domain: ArithmeticDomain::Exact,
        }
    }

    #[test]
    fn encodes_wide_u128_and_i128_literals_and_rejects_narrow_or_overflowing_ones() {
        let opt_all_mask =
            IntegerLiteral::from_parts(false, IntegerRadix::Decimal, "1180591620717411303422")
                .expect("u128")
                .with_landing(landing("u128"));
        assert_eq!(
            wide_integer_literal(&opt_all_mask, false, Some(128)),
            Some(PreparedPayload::Unsigned(1180591620717411303422))
        );
        assert_eq!(
            wide_integer_literal(&opt_all_mask, false, None),
            Some(PreparedPayload::Unsigned(1180591620717411303422))
        );
        assert_eq!(wide_integer_literal(&opt_all_mask, false, Some(64)), None);

        let u128_max = IntegerLiteral::from_parts(
            false,
            IntegerRadix::Decimal,
            "340282366920938463463374607431768211455",
        )
        .expect("u128 max")
        .with_landing(landing("u128"));
        assert_eq!(
            wide_integer_literal(&u128_max, false, Some(128)),
            Some(PreparedPayload::Unsigned(u128::MAX))
        );

        let i128_min = IntegerLiteral::from_parts(
            true,
            IntegerRadix::Decimal,
            "170141183460469231731687303715884105728",
        )
        .expect("i128 min")
        .with_landing(landing("i128"));
        assert_eq!(
            wide_integer_literal(&i128_min, true, Some(128)),
            Some(PreparedPayload::Signed(i128::MIN))
        );

        let i128_pos_overflow = IntegerLiteral::from_parts(
            false,
            IntegerRadix::Decimal,
            "170141183460469231731687303715884105728",
        )
        .expect("i128 overflow")
        .with_landing(landing("i128"));
        assert_eq!(
            wide_integer_literal(&i128_pos_overflow, true, Some(128)),
            None
        );

        let u96_overflow = IntegerLiteral::from_parts(
            false,
            IntegerRadix::Decimal,
            "79228162514264337593543950336",
        )
        .expect("2^96");
        assert_eq!(wide_integer_literal(&u96_overflow, false, Some(96)), None);
    }
}
