// Support test module for `numerics::intrinsics`: verifies canonical wire
// round-trips and non-canonical byte rejection for `NumericType` and `FloatBuiltin`.

use super::*;

#[test]
fn integer_width_encoding_preserves_sign_and_refuses_malformed_types() {
    for width in [1, 13, 128, 257, u64::MAX] {
        for integer in [FixedInteger::signed(width), FixedInteger::unsigned(width)] {
            let value = NumericType::Integer(integer);
            let bytes = value.canonical_encoding();
            assert_eq!(NumericType::from_canonical_encoding(bytes), Some(value));
            let meaning = NumericIntrinsic::IntegerComparison {
                operation: PrimitiveIntegerComparisonOperation::Less,
                integer_type: value,
            };
            let encoded = meaning.canonical_encoding().unwrap();
            assert_eq!(
                NumericIntrinsic::from_canonical_encoding(encoded),
                Some(meaning)
            );
            let mut invalid = bytes;
            invalid[1] = 2;
            assert_eq!(NumericType::from_canonical_encoding(invalid), None);
            invalid = bytes;
            invalid[2..].fill(0);
            assert_eq!(NumericType::from_canonical_encoding(invalid), None);
        }
    }
    let mut padded_float = NumericType::F32.canonical_encoding();
    padded_float[9] = 1;
    assert_eq!(NumericType::from_canonical_encoding(padded_float), None);
}

#[test]
fn float_builtins_keep_their_wire_rows_and_reject_noncanonical_bytes() {
    for (row, builtin) in FloatBuiltin::ALL.iter().enumerate() {
        for (tag, format) in [(0, FloatFormat::F32), (1, FloatFormat::F64)] {
            let intrinsic = builtin.intrinsic(format);
            let mut bytes = [0; NumericIntrinsic::ENCODED_SIZE];
            bytes[..4].copy_from_slice(&[0, row as u8, tag, 0]);
            assert_eq!(intrinsic.canonical_encoding(), Some(bytes));
            assert_eq!(
                NumericIntrinsic::from_canonical_encoding(bytes),
                Some(intrinsic)
            );
            bytes[3] = 1;
            assert_eq!(NumericIntrinsic::from_canonical_encoding(bytes), None);
        }
    }
    assert_eq!(
        FloatBuiltin::from_name("is_nan")
            .unwrap()
            .intrinsic(FloatFormat::F64)
            .canonical_encoding()
            .unwrap()[..4],
        [0, 5, 1, 0]
    );
    for builtin in FloatBuiltin::ALL {
        assert_eq!(
            FloatBuiltin::from_name(builtin.name).map(|resolved_builtin| resolved_builtin.name),
            Some(builtin.name)
        );
        for format in [FloatFormat::F32, FloatFormat::F64] {
            let intrinsic = builtin.intrinsic(format);
            assert_eq!(intrinsic.float_operation_name(), Some(builtin.name));
            let mut trailing = intrinsic.canonical_encoding().unwrap();
            trailing[NumericIntrinsic::ENCODED_SIZE - 1] = 1;
            assert_eq!(NumericIntrinsic::from_canonical_encoding(trailing), None);
        }
    }
    assert!(FloatBuiltin::from_name("not_a_builtin").is_none());
}
