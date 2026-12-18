// Shared helpers for reading and constructing 8/16/32/64-bit non-address fixed native integer carriers and their `i128` intervals.

use semantic_vocabulary::{IntegerType, IntegerValue, ScalarTerm};

pub(crate) fn has_native_width(integer_type: IntegerType) -> bool {
    matches!(integer_type.bits(), Some(8 | 16 | 32 | 64))
}

pub(crate) fn fixed_native(integer_type: IntegerType) -> bool {
    !integer_type.is_address() && has_native_width(integer_type)
}

pub(crate) fn fixed_native_interval(integer_type: IntegerType) -> Option<(i128, i128)> {
    if !fixed_native(integer_type) {
        return None;
    }
    Some((
        integer_value_as_i128(integer_type.minimum_value()?)?,
        integer_value_as_i128(integer_type.maximum_value()?)?,
    ))
}

pub(crate) fn integer_value_as_i128(value: IntegerValue) -> Option<i128> {
    match value {
        IntegerValue::Signed(value) => Some(value),
        IntegerValue::Unsigned(value) => i128::try_from(value).ok(),
    }
}

pub(crate) fn fixed_integer_as_i128(term: &ScalarTerm, integer_type: IntegerType) -> Option<i128> {
    let (actual_type, value) = term.integer_value()?;
    (actual_type == integer_type)
        .then(|| integer_value_as_i128(value))
        .flatten()
}

pub(crate) fn fixed_integer_term(integer_type: IntegerType, value: i128) -> Option<ScalarTerm> {
    let value = IntegerValue::for_sign(integer_type.sign(), value).ok()?;
    ScalarTerm::integer(integer_type, value).ok()
}
