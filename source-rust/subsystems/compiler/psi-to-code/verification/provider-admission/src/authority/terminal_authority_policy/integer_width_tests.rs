// Unit tests verifying that parameterized integer-width comparison and float
// conversion intrinsics classify only valid numeric signatures.

use super::*;
use native_intrinsics::{
    CompilerNumericType as Numeric, CompilerPrimitiveIntegerComparisonOperation as Comparison,
};
use numerics::{arithmetic::ArithmeticDomain, integer_carrier::FixedInteger};

#[test]
fn integer_width_families_classify_only_valid_numeric_meanings() {
    let policy = current_terminal_authority_policy();
    for width in [1, 13, 257, u64::MAX] {
        for integer in [FixedInteger::signed(width), FixedInteger::unsigned(width)] {
            for mechanism in [
                CompilerIntrinsicExecutionIdentity::PrimitiveIntegerComparison {
                    operation: Comparison::Less,
                    integer_type: Numeric::Integer(integer),
                },
                CompilerIntrinsicExecutionIdentity::NamedFloatConversion {
                    source: Numeric::F64,
                    target: Numeric::Integer(integer),
                    domain: ArithmeticDomain::Saturating,
                },
            ] {
                assert!(policy.classify(mechanism).unwrap().classes().is_empty());
            }
        }
    }
    for mechanism in [
        CompilerIntrinsicExecutionIdentity::PrimitiveIntegerComparison {
            operation: Comparison::Less,
            integer_type: Numeric::F32,
        },
        CompilerIntrinsicExecutionIdentity::NamedFloatConversion {
            source: Numeric::F64,
            target: Numeric::Integer(FixedInteger::unsigned(13)),
            domain: ArithmeticDomain::Wrapping,
        },
        CompilerIntrinsicExecutionIdentity::NamedFloatConversion {
            source: Numeric::F32,
            target: Numeric::F32,
            domain: ArithmeticDomain::Exact,
        },
    ] {
        assert!(policy.classify(mechanism).is_err());
    }
}
