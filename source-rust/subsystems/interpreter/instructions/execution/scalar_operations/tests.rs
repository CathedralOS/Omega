// Unit tests verifying that compile-time undetermined NaNs cannot be observed as raw integer bits while runtime NaNs can.

use super::*;
use crate::storage::primitive_storage::scalar_reference_observation;
use semantic_vocabulary::{IeeeFloatValue, IntegerSign, IntegerType, IntegerValue, ScalarType};

#[test]
fn only_a_determined_nan_can_be_observed_as_integer_bits() {
    for presented in [
        IeeeFloatValue::Binary32(0xff80_0123),
        IeeeFloatValue::Binary64(0xfff0_0000_0000_0123),
    ] {
        let (width, bits) = match presented {
            IeeeFloatValue::Binary32(bits) => (32, u128::from(bits)),
            IeeeFloatValue::Binary64(bits) => (64, u128::from(bits)),
        };
        let format = presented.format();
        let integer = IntegerType::new(IntegerSign::Unsigned, width).unwrap();
        let presented = TerminalScalarValue::IeeeFloat(presented);
        assert_eq!(
            scalar_reference_observation(presented, ScalarType::Integer(integer)).unwrap(),
            TerminalScalarValue::Integer {
                scalar_type: integer,
                value: IntegerValue::Unsigned(bits)
            },
        );
        let fma = |evaluation| {
            nearest_ieee_float_fused_multiply_add(
                format,
                FloatMeaning::Zero { negative: false },
                FloatMeaning::Infinity { negative: false },
                FloatMeaning::Zero { negative: false },
                evaluation,
            )
        };
        let unknown = fma(float_result_policy::FloatEvaluation::CompileTime);
        assert_eq!(unknown, TerminalScalarValue::UndeterminedNaN(format));
        assert_eq!(
            scalar_reference_observation(unknown.clone(), ScalarType::IeeeFloat(format)).unwrap(),
            unknown,
        );
        assert!(
            scalar_reference_observation(unknown.clone(), ScalarType::Integer(integer)).is_err()
        );
        assert!(
            float_result_policy::operand_meaning(unknown.clone())
                .unwrap()
                .is_nan()
        );
        assert!(unknown.literal().is_none());
        assert!(
            scalar_reference_observation(
                fma(float_result_policy::FloatEvaluation::Runtime),
                ScalarType::Integer(integer)
            )
            .is_ok()
        );
    }
}
