//! Reading anonymous rational/integer expressions, float literals, and landed literal carriers.

use semantic_vocabulary::{IntegerType, IntegerValue, MachineId, ScalarType};
use terminal_check_tables::Checked;

use super::landed_type;
use crate::body::Policy;
use crate::read::Program;
use crate::read::refuse_at;
use crate::source_state::closed_numeric;
use crate::source_state::expression::{ExpressionHandle, ExpressionNode};
use crate::{SourceOrigin, Unserved};

pub(in crate::read) struct AnonymousValue {
    pub value: IntegerValue,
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

/// Only authored destinations can establish a type error. An absent context leaves
/// the carrier open, and a scratch carrier used to construct a proof is internal.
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
        let table = &self.typed.expression_table;
        let mut pending = vec![expression];
        while let Some(expression) = pending.pop() {
            if !expression.is_valid() {
                return false;
            }
            match table.expression(expression) {
                ExpressionNode::Integer(literal) if literal.landing().is_none() => {}
                ExpressionNode::Float(literal) if literal.landing().is_none() => {}
                // A suffixed operator has no anonymous meaning
                // (numeric_values.md, "Policy operators": "A wholly
                // anonymous tree rejects"), so a tree holding one is read
                // operator by operator and refused there.
                ExpressionNode::Binary(binary)
                    if binary.policy == numerics::arithmetic::ArithmeticDomain::Exact =>
                {
                    pending.extend([binary.left, binary.right]);
                }
                _ => return false,
            }
        }
        true
    }

    /// Evaluate one exact rational and retain every admitted operator folded into it.
    fn anonymous_calculation(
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
            return Err(refuse_at(
                id,
                Unserved::Expression("anonymous operation without an exact meaning"),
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
    pub(in crate::read) fn anonymous_value(
        &self,
        id: MachineId,
        expression: ExpressionHandle,
        expected: Option<ScalarType>,
        landing: AnonymousLanding,
    ) -> Checked<AnonymousValue> {
        let unserved = |what| Err(refuse_at(id, Unserved::Expression(what)));
        let typed = self.typed;
        let (evaluated, operators) = self.anonymous_calculation(id, expression)?;
        require_numeric_destination(
            id,
            expected,
            SourceOrigin::of(typed.expression_table.source_span(expression)),
        )?;
        // Only an integer destination makes these errors in the program;
        // without one the reader cannot say what the value lands as.
        let Some(ScalarType::Integer(integer)) = expected else {
            return match evaluated.value.to_integer_exact() {
                None => unserved("fractional anonymous value"),
                Some(_) if evaluated.fractional_origin.is_valid() => {
                    unserved("anonymous value with a fractional intermediate")
                }
                Some(_) => unserved("anonymous value without an expected integer type"),
            };
        };
        let destination = format!(
            "`{}`",
            crate::read::rejections::scalar_named(ScalarType::Integer(integer))
        );
        let at =
            |expression| crate::SourceOrigin::of(typed.expression_table.source_span(expression));
        // numeric_values.md, "Fractional-intermediate diagnostics": "Integer
        // landing of a fractional final value rejects with its exact value and
        // destination type."
        let Some(value) = evaluated.value.to_integer_exact() else {
            return Err(crate::reject(
                id,
                at(expression),
                format!(
                    "this anonymous calculation has the exact value {} and lands in {destination}, which holds only integers; typing a computational integer operand asks for integer quotient, typing only the destination does not",
                    evaluated.value
                ),
            ));
        };
        // "An authored anonymous calculation with a fractional intermediate
        // rejects at an implicit computational integer landing", and the
        // diagnostic identifies that origin: `(7 / 2) * 2` is 7, but lands
        // only through an `as`.
        if evaluated.fractional_origin.is_valid() && landing == AnonymousLanding::Implicit {
            return Err(crate::reject(
                id,
                at(evaluated.fractional_origin),
                format!(
                    "this part of an anonymous calculation is fractional, and the calculation lands its exact value {value} in {destination} without `as`: write `as` around the whole calculation to land its exact value, or type an operand if integer arithmetic was intended"
                ),
            ));
        }
        if let Some(landed) = integer.compact_literal(&value) {
            return Ok(AnonymousValue {
                value: landed,
                integer,
                operators,
            });
        }
        if integer.admits_big(&value) {
            return unserved("anonymous value beyond compact 128-bit integer");
        }
        // "computational integer landing requires an integral result,
        // destination range where bounded".
        Err(crate::reject(
            id,
            at(expression),
            format!(
                "this anonymous calculation has the exact value {value}, which does not fit in {destination}"
            ),
        ))
    }

    /// Lands a wholly anonymous calculation as either a compact or wide
    /// fixed-width integer expression.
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
        let unserved = |what| Err(refuse_at(id, Unserved::Expression(what)));
        let typed = self.typed;
        let (evaluated, operators) = self.anonymous_calculation(id, expression)?;
        require_numeric_destination(
            id,
            expected,
            SourceOrigin::of(typed.expression_table.source_span(expression)),
        )?;
        let Some(ScalarType::Integer(integer)) = expected else {
            return match evaluated.value.to_integer_exact() {
                None => unserved("fractional anonymous value"),
                Some(_) if evaluated.fractional_origin.is_valid() => {
                    unserved("anonymous value with a fractional intermediate")
                }
                Some(_) => unserved("anonymous value without an expected integer type"),
            };
        };
        let destination = format!(
            "`{}`",
            crate::read::rejections::scalar_named(ScalarType::Integer(integer))
        );
        let at =
            |expression| crate::SourceOrigin::of(typed.expression_table.source_span(expression));
        let Some(value) = evaluated.value.to_integer_exact() else {
            return Err(crate::reject(
                id,
                at(expression),
                format!(
                    "this anonymous calculation has the exact value {} and lands in {destination}, which holds only integers; typing a computational integer operand asks for integer quotient, typing only the destination does not",
                    evaluated.value
                ),
            ));
        };
        if evaluated.fractional_origin.is_valid() && landing == AnonymousLanding::Implicit {
            return Err(crate::reject(
                id,
                at(evaluated.fractional_origin),
                format!(
                    "this part of an anonymous calculation is fractional, and the calculation lands its exact value {value} in {destination} without `as`: write `as` around the whole calculation to land its exact value, or type an operand if integer arithmetic was intended"
                ),
            ));
        }
        if let Some(landed) = integer.compact_literal(&value) {
            return Ok((
                crate::body::ExpressionKind::Integer(landed),
                integer,
                operators,
            ));
        }
        if integer.admits_big(&value) {
            return Ok((
                crate::body::ExpressionKind::WideInteger(Box::new(value)),
                integer,
                operators,
            ));
        }
        Err(crate::reject(
            id,
            at(expression),
            format!(
                "this anonymous calculation has the exact value {value}, which does not fit in {destination}"
            ),
        ))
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
            .ok_or_else(|| {
                refuse_at(
                    id,
                    Unserved::Expression("anonymous float literal without an expected float type"),
                )
            })?;
        if let Some((presented, bits)) = literal.presented_bits() {
            return match presented {
                Landing::F32 => u32::try_from(bits)
                    .map(IeeeFloatValue::Binary32)
                    .map_err(|_| {
                        refuse_at(
                            id,
                            Unserved::Expression("binary32 literal has excess representation bits"),
                        )
                    }),
                Landing::F64 => Ok(IeeeFloatValue::Binary64(bits)),
            };
        }
        let semantic_format = match format {
            Landing::F32 => FloatFormat::BINARY32,
            Landing::F64 => FloatFormat::BINARY64,
        };
        let value =
            FloatSemantics::from_decimal(semantic_format, literal.text()).ok_or_else(|| {
                refuse_at(
                    id,
                    Unserved::Expression("float literal has no exact numeric meaning"),
                )
            })?;
        Ok(match format {
            Landing::F32 => IeeeFloatValue::Binary32(value.to_f32().to_bits()),
            Landing::F64 => IeeeFloatValue::Binary64(value.to_f64().to_bits()),
        })
    }

    /// An integer literal's value and type: the type stage 04 landed it in,
    /// or else the type its context expects. Both, when present, must agree.
    /// A scratch carrier for a symbolic width is not an authored destination.
    pub(in crate::read) fn literal_carrier(
        &self,
        id: MachineId,
        literal: &numeric_literals::IntegerLiteral,
        expected: Option<ScalarType>,
        destination: Option<SourceOrigin>,
    ) -> Checked<IntegerType> {
        let unserved = |what| Err(refuse_at(id, Unserved::Expression(what)));
        let landed = literal
            .landing()
            .map(|landing| landed_type(landing.landed_type, id))
            .transpose()?;
        let scalar_type = match (landed, expected) {
            (Some(landed), Some(expected)) if landed != expected => {
                let Some(source) = destination else {
                    return Err(refuse_at(id, Unserved::Typing("literal landed type")));
                };
                return Err(crate::reject(
                    id,
                    source,
                    format!(
                        "this literal has scalar carrier `{}` but its context requires `{}`: there is no implicit scalar conversion at a receiving type",
                        crate::read::rejections::scalar_named(landed),
                        crate::read::rejections::scalar_named(expected),
                    ),
                ));
            }
            (Some(scalar_type), _) | (None, Some(scalar_type)) => scalar_type,
            (None, None) => return unserved("anonymous integer literal without an expected type"),
        };
        if let Some(source) = destination {
            require_numeric_destination(id, Some(scalar_type), source)?;
        }
        let ScalarType::Integer(integer) = scalar_type else {
            return Err(refuse_at(
                id,
                Unserved::Typing("integer literal in a non-integer place"),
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
            return Err(refuse_at(
                id,
                Unserved::Expression("integer literal in a non-exact domain"),
            ));
        }
        Ok(())
    }

    pub(in crate::read) fn literal(
        &self,
        id: MachineId,
        literal: &numeric_literals::IntegerLiteral,
        expected: Option<ScalarType>,
    ) -> Checked<(IntegerValue, IntegerType)> {
        Self::require_exact_integer_literal(id, literal)?;
        self.integer_literal_value(id, literal, expected)
    }

    pub(in crate::read) fn integer_literal_expression(
        &self,
        id: MachineId,
        literal: &numeric_literals::IntegerLiteral,
        expected: Option<ScalarType>,
        source: SourceOrigin,
    ) -> Checked<(crate::body::ExpressionKind, IntegerType)> {
        let integer = self.literal_carrier(id, literal, expected, Some(source))?;
        let exact = literal
            .value_bignum()
            .ok_or_else(|| refuse_at(id, Unserved::Expression("invalid integer literal")))?;
        if let Some(value) = integer.compact_literal(&exact) {
            return Ok((crate::body::ExpressionKind::Integer(value), integer));
        }
        if integer.admits_big(&exact) {
            return Ok((
                crate::body::ExpressionKind::WideInteger(Box::new(exact)),
                integer,
            ));
        }
        Err(Self::literal_out_of_range(id, source, integer, literal))
    }

    pub(in crate::read) fn literal_out_of_range(
        id: MachineId,
        source: SourceOrigin,
        integer: IntegerType,
        literal: &numeric_literals::IntegerLiteral,
    ) -> terminal_check_tables::Refusal {
        if matches!(
            integer.width(),
            Some(semantic_vocabulary::IntegerWidth::Parameter(_))
        ) {
            return refuse_at(
                id,
                Unserved::Expression("integer literal needs a proved parametric width"),
            );
        }
        let destination = crate::read::rejections::scalar_named(ScalarType::Integer(integer));
        crate::reject(
            id,
            source,
            format!(
                "integer literal `{}` is outside `{destination}`: the destination cannot represent this value",
                literal.canonical_spelling().as_str()
            ),
        )
    }

    pub(in crate::read) fn integer_literal_value(
        &self,
        id: MachineId,
        literal: &numeric_literals::IntegerLiteral,
        expected: Option<ScalarType>,
    ) -> Checked<(IntegerValue, IntegerType)> {
        let unserved = |what| Err(refuse_at(id, Unserved::Expression(what)));
        let integer = self.literal_carrier(id, literal, expected, None)?;
        let exact = literal
            .value_bignum()
            .ok_or_else(|| refuse_at(id, Unserved::Expression("invalid integer literal")))?;
        if let Some(value) = integer.compact_literal(&exact) {
            return Ok((value, integer));
        }
        if integer.width().is_none() {
            return unserved(
                "integer literal requires an admitted unbounded runtime representation",
            );
        }
        unserved("integer literal outside its type")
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
