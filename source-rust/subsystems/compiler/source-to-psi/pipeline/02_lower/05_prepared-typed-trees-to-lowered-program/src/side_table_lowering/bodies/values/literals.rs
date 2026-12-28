// Construct typed scalar bounds and convert integer literals at their use sites.

use super::*;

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
    let integer_type = match result_type.and_then(ValueType::scalar) {
        Some(ScalarType::Integer(ty)) => ty,
        _ => IntegerType::new(sign, bits).ok()?,
    };
    let integer_val = if integer_type.sign() == IntegerSign::Signed {
        IntegerValue::Signed(raw_val)
    } else {
        IntegerValue::Unsigned(raw_val as u128)
    };
    Some(Expression::new(
        ExpressionKind::Integer(integer_val),
        Some(result_type.unwrap_or_else(|| ValueType::plain(ScalarType::Integer(integer_type)))),
        source,
    ))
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
