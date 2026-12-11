//! Reading anonymous rational/integer expressions, float literals, and landed literal carriers.

use semantic_vocabulary::{IntegerType, IntegerValue, MachineId, ScalarType};
use terminal_check_tables::Checked;

use super::{foreign_at, landed_type};
use crate::body::Policy;
use crate::read::Program;
use crate::read::refuse_at;
use crate::source_state::closed_numeric;
use crate::source_state::expression::{ExpressionHandle, ExpressionNode};
use crate::{SourceOrigin, Unserved};

pub(in crate::read) struct AnonymousValue {
    pub value: bignum::BigInt,
    pub integer: IntegerType,
    pub operators: Vec<ExpressionHandle>,
}

/// How a wholly anonymous calculation reaches its integer destination.
///
/// `Implicit` is a destination that only types the value, such as
/// `let x: u8 = (5 / 2) * 2;`: a fractional intermediate is refused there.
/// `ExplicitAs` is the operand of `as` to a computational integer type,
/// `((5 / 2) * 2) as u8`, which "explicitly lands its complete operand" and so
/// acknowledges a fractional intermediate
/// (`wiki/spec/language/numeric_values.md#fractional-intermediate-diagnostics`).
/// Both still require an integral final value that fits the destination.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::read) enum AnonymousLanding {
    Implicit,
    ExplicitAs,
}

/// A Boolean or callable receiving type rules out every numeric value.
fn require_numeric_destination(
    id: MachineId,
    expected: Option<ScalarType>,
    source: SourceOrigin,
) -> Checked<()> {
    if let Some(destination @ (ScalarType::Boolean | ScalarType::Callable(_))) = expected {
        let destination = crate::read::rejections::scalar_named(destination);
        return Err(crate::reject(
            id,
            source,
            format!(
                "this numeric value cannot land in `{destination}`: it requires a numeric destination"
            ),
        ));
    }
    Ok(())
}

impl Program<'_> {
    /// An integer literal that stage 04 left without a landed type: it lands
    /// in the type its context expects (`wiki/spec/language/domains.md`,
    /// "Literals and expected types").
    /// Whether `expression` is wholly anonymous: an integer or decimal
    /// literal no suffix landed, or a binary operation over two such
    /// operands. numeric_values.md: "Decimal literals and wholly anonymous
    /// arithmetic denote exact rationals", so such a tree has no carrier of
    /// its own and lands, complete, in its context's type
    /// (`anonymous_value`). Its partner in a binary operation is therefore
    /// read first.
    pub(in crate::read) fn wholly_anonymous(&self, expression: ExpressionHandle) -> bool {
        if !expression.is_valid() {
            return false;
        }
        let table = &self.typed.expression_table;
        let (first_left, first_right) = match table.expression(expression) {
            ExpressionNode::Integer(literal) if literal.landing().is_none() => return true,
            ExpressionNode::Float(literal) if literal.landing().is_none() => return true,
            // A suffixed operator has no anonymous meaning
            // (numeric_values.md, "Policy operators": "A wholly
            // anonymous tree rejects"), so a tree holding one is read
            // operator by operator and refused there.
            ExpressionNode::Binary(binary)
                if binary.policy == numerics::arithmetic::ArithmeticDomain::Exact =>
            {
                (binary.left, binary.right)
            }
            _ => return false,
        };
        let mut inline_stack = [ExpressionHandle::invalid(); 16];
        inline_stack[0] = first_left;
        inline_stack[1] = first_right;
        let mut inline_len = 2usize;
        let mut overflow: Vec<ExpressionHandle> = Vec::new();
        while let Some(expression) = overflow.pop().or_else(|| {
            if inline_len > 0 {
                inline_len -= 1;
                Some(inline_stack[inline_len])
            } else {
                None
            }
        }) {
            if !expression.is_valid() {
                return false;
            }
            match table.expression(expression) {
                ExpressionNode::Integer(literal) if literal.landing().is_none() => {}
                ExpressionNode::Float(literal) if literal.landing().is_none() => {}
                ExpressionNode::Binary(binary)
                    if binary.policy == numerics::arithmetic::ArithmeticDomain::Exact =>
                {
                    if inline_len + 2 <= inline_stack.len() && overflow.is_empty() {
                        inline_stack[inline_len] = binary.left;
                        inline_stack[inline_len + 1] = binary.right;
                        inline_len += 2;
                    } else {
                        overflow.extend([binary.left, binary.right]);
                    }
                }
                _ => return false,
            }
        }
        true
    }

    /// Evaluate one exact rational and retain every admitted operator folded into it.
    pub(in crate::read) fn anonymous_calculation(
        &self,
        id: MachineId,
        expression: ExpressionHandle,
    ) -> Checked<(closed_numeric::AnonymousNumericValue, Vec<ExpressionHandle>)> {
        let typed = self.typed;
        let mut operators = Vec::new();
        let Some(evaluated) = closed_numeric::evaluate_anonymous_value::<true>(
            typed,
            expression,
            &[],
            &mut |expression| {
                let admitted = closed_numeric::has_anonymous_operator_meaning(typed, expression);
                if admitted
                    && typed
                        .expression_table
                        .authored_selection_occurrences(expression)
                        .next()
                        .is_some()
                {
                    operators.push(expression);
                }
                admitted
            },
        ) else {
            return Err(crate::reject(
                id,
                SourceOrigin::of(typed.expression_table.source_span(expression)),
                "anonymous operation has no exact rational meaning: type at least one operand to \
                 select an integer operation",
            ));
        };
        Ok((evaluated, operators))
    }

    /// The value a wholly anonymous binary tree lands as in `expected`.
    /// numeric_values.md: anonymous integer-literal division "is rational
    /// division, not truncation", and the tree keeps "exact rational
    /// intermediates until landing requires an integral, in-range value".
    /// So `7 / 2` is `7/2`, never an `i32` division by two that yields 3,
    /// and `(2147483647 + 1) - 1` is an `i32` value although its
    /// intermediate is not. The tree is evaluated exactly, by the same
    /// typed-tree evaluator stage 05 lands it with, and only a value that is
    /// an integer of `expected`, with no fractional intermediate, becomes a
    /// literal. Every other tree is refused: one whose operator has no anonymous meaning
    /// (remainder, bitwise, shift, comparison: "Builtin remainder requires
    /// integer operand meaning before folding"), one whose value is
    /// fractional, one with a fractional intermediate that no `as`
    /// acknowledges (`AnonymousLanding`), and one outside `expected`.
    /// Evaluates a wholly anonymous calculation for an integer destination,
    /// checking that the result is integral and respects fractional-intermediate
    /// landing rules without requiring a concrete bit width yet.
    fn evaluated_anonymous_integer(
        &self,
        id: MachineId,
        expression: ExpressionHandle,
        expected: Option<ScalarType>,
        landing: AnonymousLanding,
    ) -> Checked<(AnonymousValue, SourceOrigin)> {
        let typed = self.typed;
        let (evaluated, operators) = self.anonymous_calculation(id, expression)?;
        let at =
            |expression| crate::SourceOrigin::of(typed.expression_table.source_span(expression));
        require_numeric_destination(id, expected, at(expression))?;
        let Some(ScalarType::Integer(integer)) = expected else {
            return Err(match expected {
                None => crate::reject(
                    id,
                    at(expression),
                    "this anonymous calculation has no expected numeric type: add a type suffix or \
                     supply a numeric destination",
                ),
                Some(other) => crate::reject(
                    id,
                    at(expression),
                    format!(
                        "this anonymous integer calculation cannot land in `{}`: it requires an \
                         integer destination",
                        crate::read::rejections::scalar_named(other),
                    ),
                ),
            });
        };
        // numeric_values.md, "Fractional-intermediate diagnostics": "Integer
        // landing of a fractional final value rejects with its exact value and
        // destination type."
        let Some(value) = evaluated.value.to_integer_exact() else {
            let destination = crate::read::rejections::scalar_named(ScalarType::Integer(integer));
            return Err(crate::reject(
                id,
                at(expression),
                format!(
                    "this anonymous calculation has the exact value {} and lands in `{destination}`, which holds only integers; typing a computational integer operand asks for integer quotient, typing only the destination does not",
                    evaluated.value
                ),
            ));
        };
        // "An authored anonymous calculation with a fractional intermediate
        // rejects at an implicit computational integer landing", and the
        // diagnostic identifies that origin: `(7 / 2) * 2` is 7, but lands
        // only through an `as`.
        if evaluated.fractional_origin.is_valid() && landing == AnonymousLanding::Implicit {
            let destination = crate::read::rejections::scalar_named(ScalarType::Integer(integer));
            return Err(crate::reject(
                id,
                at(evaluated.fractional_origin),
                format!(
                    "this part of an anonymous calculation is fractional, and the calculation lands its exact value {value} in `{destination}` without `as`: write `as` around the whole calculation to land its exact value, or type an operand if integer arithmetic was intended"
                ),
            ));
        }
        Ok((
            AnonymousValue {
                value,
                integer,
                operators,
            },
            at(expression),
        ))
    }

    pub(in crate::read) fn anonymous_value(
        &self,
        id: MachineId,
        expression: ExpressionHandle,
        expected: Option<ScalarType>,
        landing: AnonymousLanding,
    ) -> Checked<AnonymousValue> {
        let unserved = |what| Err(refuse_at(id, Unserved::Expression(what)));
        let (landed, source) =
            self.evaluated_anonymous_integer(id, expression, expected, landing)?;
        if landed.integer.admits_big(&landed.value) {
            return Ok(landed);
        }
        if matches!(
            landed.integer.width(),
            Some(semantic_vocabulary::IntegerWidth::Parameter(_))
        ) {
            if landed.integer.sign() == semantic_vocabulary::IntegerSign::Unsigned
                && landed.value.is_negative()
            {
                return Err(crate::reject(
                    id,
                    source,
                    format!(
                        "this anonymous calculation has the exact value {}, which does not fit in `{}`",
                        landed.value,
                        crate::read::rejections::scalar_named(ScalarType::Integer(landed.integer)),
                    ),
                ));
            }
            return unserved("anonymous calculation needs a proved parametric width");
        }
        // "computational integer landing requires an integral result,
        // destination range where bounded".
        Err(crate::reject(
            id,
            source,
            format!(
                "this anonymous calculation has the exact value {}, which does not fit in `{}`",
                landed.value,
                crate::read::rejections::scalar_named(ScalarType::Integer(landed.integer)),
            ),
        ))
    }

    /// Chooses the concrete same-sign carrier needed to represent `exact`
    /// before casting into a parameter-width integer (`u<N>` or `i<N>`).
    pub(in crate::read) fn land_parametric_integer(
        &self,
        id: MachineId,
        exact: &bignum::BigInt,
        integer: IntegerType,
        source: SourceOrigin,
        subject: &str,
    ) -> Checked<IntegerType> {
        let out_of_range = || {
            crate::reject(
                id,
                source,
                format!(
                    "{subject} {exact}, which does not fit in `{}`",
                    crate::read::rejections::scalar_named(ScalarType::Integer(integer)),
                ),
            )
        };
        if integer.sign() == semantic_vocabulary::IntegerSign::Unsigned && exact.is_negative() {
            return Err(out_of_range());
        }
        [
            64_u16,
            128_u16,
            semantic_vocabulary::MAXIMUM_FIXED_INTEGER_WIDTH,
        ]
        .into_iter()
        .find_map(|bits| {
            let candidate = IntegerType::new(integer.sign(), bits).ok()?;
            candidate.admits_big(exact).then_some(candidate)
        })
        .ok_or_else(out_of_range)
    }

    /// Evaluates and lands a wholly anonymous calculation for either a concrete
    /// integer carrier (`source_type = None`) or a cast-proved parameter-width
    /// carrier (`source_type = Some(concrete_carrier)` for `u<N>`, `i<N>`).
    pub(in crate::read) fn land_anonymous_integer(
        &self,
        id: MachineId,
        expression: ExpressionHandle,
        expected: Option<ScalarType>,
        landing: AnonymousLanding,
    ) -> Checked<(
        Option<IntegerType>,
        IntegerType,
        bignum::BigInt,
        Vec<ExpressionHandle>,
    )> {
        let (landed, source) =
            self.evaluated_anonymous_integer(id, expression, expected, landing)?;
        if matches!(
            landed.integer.width(),
            Some(semantic_vocabulary::IntegerWidth::Parameter(_))
        ) {
            let source_type = self.land_parametric_integer(
                id,
                &landed.value,
                landed.integer,
                source,
                "this anonymous calculation has the exact value",
            )?;
            return Ok((
                Some(source_type),
                landed.integer,
                landed.value,
                landed.operators,
            ));
        }
        if !landed.integer.admits_big(&landed.value) {
            return Err(crate::reject(
                id,
                source,
                format!(
                    "this anonymous calculation has the exact value {}, which does not fit in `{}`",
                    landed.value,
                    crate::read::rejections::scalar_named(ScalarType::Integer(landed.integer)),
                ),
            ));
        }
        Ok((None, landed.integer, landed.value, landed.operators))
    }

    /// Forms an exact integer value targeting a parameter-width carrier (`u<N>`
    /// or `i<N>`) at a concrete carrier of the same sign and casts it so the
    /// checker proves the range obligation (`0 <= v < 2^N` or
    /// `-2^(N-1) <= v < 2^(N-1)`).
    pub(in crate::read) fn parametric_integer_expression(
        &self,
        id: MachineId,
        exact: &bignum::BigInt,
        integer: IntegerType,
        source: SourceOrigin,
        subject: &str,
    ) -> Checked<crate::body::ExpressionKind> {
        let formed = self.land_parametric_integer(id, exact, integer, source, subject)?;
        let concrete_kind = match formed.compact_literal(exact) {
            Some(value) => crate::body::ExpressionKind::Integer(value),
            None => crate::body::ExpressionKind::WideInteger(Box::new(exact.clone())),
        };
        let operand = crate::body::Expression {
            call_context: None,
            kind: concrete_kind,
            result: Some(crate::body::ValueType::plain(ScalarType::Integer(formed))),
            source,
        };
        Ok(crate::body::ExpressionKind::Cast(Box::new(operand)))
    }

    /// Lands a wholly anonymous calculation as either a compact, wide, or
    /// cast-proved parametric fixed-width integer expression.
    pub(in crate::read) fn anonymous_expression_value(
        &self,
        id: MachineId,
        expression: ExpressionHandle,
        expected: Option<ScalarType>,
        landing: AnonymousLanding,
    ) -> Checked<(
        crate::body::ExpressionKind,
        IntegerType,
        Vec<ExpressionHandle>,
    )> {
        let source = SourceOrigin::of(self.typed.expression_table.source_span(expression));
        let (source_type, target_type, value, operators) =
            self.land_anonymous_integer(id, expression, expected, landing)?;
        if let Some(source_type) = source_type {
            let concrete_kind = match source_type.compact_literal(&value) {
                Some(compact) => crate::body::ExpressionKind::Integer(compact),
                None => crate::body::ExpressionKind::WideInteger(Box::new(value)),
            };
            let operand = crate::body::Expression {
                call_context: None,
                kind: concrete_kind,
                result: Some(crate::body::ValueType::plain(ScalarType::Integer(
                    source_type,
                ))),
                source,
            };
            return Ok((
                crate::body::ExpressionKind::Cast(Box::new(operand)),
                target_type,
                operators,
            ));
        }
        let kind = match target_type.compact_literal(&value) {
            Some(compact) => crate::body::ExpressionKind::Integer(compact),
            None => crate::body::ExpressionKind::WideInteger(Box::new(value)),
        };
        Ok((kind, target_type, operators))
    }

    /// A wholly anonymous calculation has one exact rational value. Its float
    /// destination rounds that completed value once, including when a division
    /// introduced a fractional intermediate.
    pub(in crate::read) fn anonymous_float(
        &self,
        id: MachineId,
        expression: ExpressionHandle,
        format: semantic_vocabulary::IeeeFloatFormat,
    ) -> Checked<(semantic_vocabulary::IeeeFloatValue, Vec<ExpressionHandle>)> {
        let (evaluated, operators) = self.anonymous_calculation(id, expression)?;
        let value = round_float(format, bignum::ExactFloat::Finite(evaluated.value));
        Ok((value, operators))
    }

    /// A literal keeps its explicit format, or lands in its receiving format.
    /// Decimal spelling is rounded directly by FloatSemantics; reading a binary32
    /// literal through host binary64 first would round twice. Presented bits
    /// (including NaN payloads and signed zero) are already landed and stay exact.
    pub(in crate::read) fn float_literal(
        &self,
        id: MachineId,
        literal: &numeric_literals::FloatLiteral,
        expected: Option<ScalarType>,
        source: SourceOrigin,
    ) -> Checked<semantic_vocabulary::IeeeFloatValue> {
        use numeric_literals::FloatFormat as Landing;
        use numerics::float_semantics::{FloatFormat, FloatSemantics};
        use semantic_vocabulary::{IeeeFloatFormat, IeeeFloatValue};
        if literal.landing().is_none() {
            require_numeric_destination(id, expected, source)?;
        }
        let format = literal
            .landing()
            .or(match expected {
                Some(ScalarType::IeeeFloat(IeeeFloatFormat::Binary32)) => Some(Landing::F32),
                Some(ScalarType::IeeeFloat(IeeeFloatFormat::Binary64)) => Some(Landing::F64),
                _ => None,
            })
            .ok_or_else(|| match expected {
                None => crate::reject(
                    id,
                    source,
                    "this anonymous float literal has no expected float type: add a type suffix \
                     or supply a floating-point destination",
                ),
                Some(destination) => crate::reject(
                    id,
                    source,
                    format!(
                        "this float literal cannot land in `{}`: a float literal requires a \
                         floating-point destination",
                        crate::read::rejections::scalar_named(destination),
                    ),
                ),
            })?;
        if let Some((presented, bits)) = literal.presented_bits() {
            return match presented {
                Landing::F32 => u32::try_from(bits)
                    .map(IeeeFloatValue::Binary32)
                    .map_err(|_| foreign_at(id, "binary32 literal has excess representation bits")),
                Landing::F64 => Ok(IeeeFloatValue::Binary64(bits)),
            };
        }
        let semantic_format = match format {
            Landing::F32 => FloatFormat::BINARY32,
            Landing::F64 => FloatFormat::BINARY64,
        };
        let value = FloatSemantics::from_decimal(semantic_format, literal.text())
            .ok_or_else(|| foreign_at(id, "float literal has an unparseable decimal spelling"))?;
        Ok(match format {
            Landing::F32 => IeeeFloatValue::Binary32(value.to_f32().to_bits()),
            Landing::F64 => IeeeFloatValue::Binary64(value.to_f64().to_bits()),
        })
    }

    /// An integer literal's value and type: the type stage 04 landed it in,
    /// or else the type its context expects. Both, when present, must agree.
    pub(in crate::read) fn literal_carrier(
        &self,
        id: MachineId,
        literal: &numeric_literals::IntegerLiteral,
        expected: Option<ScalarType>,
        source: crate::SourceOrigin,
    ) -> Checked<IntegerType> {
        let landed = literal
            .landing()
            .map(|landing| landed_type(landing.landed_type, id))
            .transpose()?;
        let scalar_type = match (landed, expected) {
            (Some(landed), Some(expected)) if landed != expected => {
                return Err(crate::reject(
                    id,
                    source,
                    format!(
                        "this literal has scalar carrier `{}` but its context requires `{}`: \
                         there is no implicit scalar conversion at a receiving type",
                        crate::read::rejections::scalar_named(landed),
                        crate::read::rejections::scalar_named(expected),
                    ),
                ));
            }
            (Some(scalar_type), _) | (None, Some(scalar_type)) => scalar_type,
            (None, None) => {
                return Err(crate::reject(
                    id,
                    source,
                    "this anonymous integer literal has no expected integer type: add a type \
                     suffix or supply an integer destination",
                ));
            }
        };
        let ScalarType::Integer(integer) = scalar_type else {
            return Err(crate::reject(
                id,
                source,
                format!(
                    "this integer literal cannot land in `{}`: an integer literal requires an \
                     integer destination",
                    crate::read::rejections::scalar_named(scalar_type),
                ),
            ));
        };
        Ok(integer)
    }

    pub(in crate::read) fn require_exact_integer_literal(
        id: MachineId,
        literal: &numeric_literals::IntegerLiteral,
    ) -> Checked<()> {
        if literal
            .landing()
            .is_some_and(|landing| Policy::of_domain(landing.domain).is_some())
        {
            return Err(crate::reject(
                id,
                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                "integer literal cannot carry a non-exact arithmetic policy directly: apply the \
                 policy with `as`",
            ));
        }
        Ok(())
    }

    pub(in crate::read) fn literal(
        &self,
        id: MachineId,
        literal: &numeric_literals::IntegerLiteral,
        expected: Option<ScalarType>,
        source: crate::SourceOrigin,
    ) -> Checked<(IntegerValue, IntegerType)> {
        Self::require_exact_integer_literal(id, literal)?;
        self.integer_literal_value(id, literal, expected, source)
    }

    pub(in crate::read) fn integer_literal_expression(
        &self,
        id: MachineId,
        literal: &numeric_literals::IntegerLiteral,
        expected: Option<ScalarType>,
        source: crate::SourceOrigin,
    ) -> Checked<(crate::body::ExpressionKind, IntegerType)> {
        let integer = self.literal_carrier(id, literal, expected, source)?;
        let exact = literal
            .value_bignum()
            .ok_or_else(|| foreign_at(id, "integer literal has an unparseable value"))?;
        if let Some(value) = integer.compact_literal(&exact) {
            return Ok((crate::body::ExpressionKind::Integer(value), integer));
        }
        if integer.admits_big(&exact) {
            return Ok((
                crate::body::ExpressionKind::WideInteger(Box::new(exact)),
                integer,
            ));
        }
        Err(crate::reject(
            id,
            source,
            format!(
                "this integer literal has value {exact}, which does not fit in `{}`",
                crate::read::rejections::scalar_named(ScalarType::Integer(integer)),
            ),
        ))
    }

    pub(in crate::read) fn integer_literal_value(
        &self,
        id: MachineId,
        literal: &numeric_literals::IntegerLiteral,
        expected: Option<ScalarType>,
        source: crate::SourceOrigin,
    ) -> Checked<(IntegerValue, IntegerType)> {
        let unserved = |what| Err(refuse_at(id, Unserved::Expression(what)));
        let integer = self.literal_carrier(id, literal, expected, source)?;
        let exact = literal
            .value_bignum()
            .ok_or_else(|| foreign_at(id, "integer literal has an unparseable value"))?;
        if let Some(value) = integer.compact_literal(&exact) {
            return Ok((value, integer));
        }
        if integer.width().is_none() {
            return unserved(
                "integer literal requires an admitted unbounded runtime representation",
            );
        }
        Err(crate::reject(
            id,
            source,
            format!(
                "this integer literal has value {exact}, which does not fit in `{}`",
                crate::read::rejections::scalar_named(ScalarType::Integer(integer)),
            ),
        ))
    }
}

/// Format is a semantic type, independent of the host's floating registers.
fn round_float(
    format: semantic_vocabulary::IeeeFloatFormat,
    exact: bignum::ExactFloat,
) -> semantic_vocabulary::IeeeFloatValue {
    use numerics::float_semantics::{FloatFormat, FloatSemantics};
    use semantic_vocabulary::{IeeeFloatFormat, IeeeFloatValue};
    match format {
        IeeeFloatFormat::Binary32 => IeeeFloatValue::Binary32(
            FloatSemantics::round_exact(FloatFormat::BINARY32, exact)
                .to_f32()
                .to_bits(),
        ),
        IeeeFloatFormat::Binary64 => IeeeFloatValue::Binary64(
            FloatSemantics::round_exact(FloatFormat::BINARY64, exact)
                .to_f64()
                .to_bits(),
        ),
    }
}
