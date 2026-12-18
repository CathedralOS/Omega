// Unit tests verifying unbounded integer endpoints, word-operation rejection,
// and `ScalarType::from_numeric_type` width bounds.

use super::ScalarType;
use numerics::{integer_carrier::FixedInteger, intrinsics::NumericType};

#[test]
fn unbounded_integers_have_only_their_numeric_endpoints_and_no_word_operations() {
    use crate::{IntegerSign, IntegerType, PropositionError, ScalarTerm};
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        let integer = IntegerType::unbounded(sign);
        assert_eq!(
            integer.minimum_value(),
            (sign == IntegerSign::Unsigned).then(|| integer.zero())
        );
        assert_eq!(integer.maximum_value(), None);
        let zero = ScalarTerm::integer(integer, integer.zero()).unwrap();
        for word in [
            ScalarTerm::integer_bitwise_not(integer, zero.clone()),
            ScalarTerm::wrapping_integer_add(integer, zero.clone(), zero.clone()),
            ScalarTerm::exact_integer_shift_left(integer, integer, zero.clone(), zero.clone()),
        ] {
            assert_eq!(word, Err(PropositionError::WordOperationRequiresWidth));
        }
    }
}

#[test]
fn numeric_signatures_convert_only_representable_scalar_widths() {
    assert!(
        ScalarType::from_numeric_type(NumericType::Integer(FixedInteger::unsigned(13))).is_some()
    );
    assert!(
        ScalarType::from_numeric_type(NumericType::Integer(FixedInteger::unsigned(257))).is_some()
    );
    assert!(
        ScalarType::from_numeric_type(NumericType::Integer(FixedInteger::unsigned(u64::from(
            crate::MAXIMUM_FIXED_INTEGER_WIDTH
        ))))
        .is_some()
    );
    assert!(
        ScalarType::from_numeric_type(NumericType::Integer(FixedInteger::unsigned(
            u64::from(crate::MAXIMUM_FIXED_INTEGER_WIDTH) + 1
        )))
        .is_none()
    );
}
