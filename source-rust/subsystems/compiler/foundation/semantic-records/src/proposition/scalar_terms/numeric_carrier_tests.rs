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

#[test]
fn boolean_field_observations_preserve_their_explicit_width() {
    use crate::{BooleanWidth, PlaceId, ScalarTerm, StructuralFieldId};
    use std::collections::hash_map::DefaultHasher;
    use std::hash::{Hash, Hasher};

    let root = PlaceId::new(1).unwrap();
    let field = StructuralFieldId::new(2).unwrap();
    let wide_width = BooleanWidth::new(16).unwrap();
    let byte_term = ScalarTerm::boolean_field(root, field, BooleanWidth::BYTE);
    let wide_term = ScalarTerm::boolean_field(root, field, wide_width);

    assert_eq!(
        byte_term.scalar_type(),
        ScalarType::BooleanBits(BooleanWidth::BYTE)
    );
    assert_eq!(wide_term.scalar_type(), ScalarType::BooleanBits(wide_width));
    assert_eq!(
        wide_term.validate_and_type(),
        Ok(ScalarType::BooleanBits(wide_width))
    );
    assert_eq!(wide_term.clone(), wide_term);
    assert_ne!(byte_term, wide_term);
    assert!(byte_term < wide_term);

    let hash_of = |term: &ScalarTerm| {
        let mut hasher = DefaultHasher::new();
        term.hash(&mut hasher);
        hasher.finish()
    };
    assert_eq!(hash_of(&wide_term), hash_of(&wide_term.clone()));
}
