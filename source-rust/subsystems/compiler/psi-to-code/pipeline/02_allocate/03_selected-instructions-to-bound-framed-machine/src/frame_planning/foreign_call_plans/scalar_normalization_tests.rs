// Unit tests verifying `scalar_result_normalization_kind` width mapping and
// rejection of parameterized integer widths.

use super::scalar_result_normalization_kind;
use selected_instructions::SelectedInstructionKind as Kind;
use semantic_vocabulary::{
    IntegerSign, IntegerType, MachineId, ScalarType, ValueId, WidthParameter,
};

#[test]
fn scalar_result_normalization_requires_a_known_supported_width() {
    for (sign, bits, expected) in [
        (IntegerSign::Unsigned, 8, Kind::ZeroExtendU8),
        (IntegerSign::Unsigned, 16, Kind::ZeroExtendU16),
        (IntegerSign::Unsigned, 32, Kind::ZeroExtendU32),
        (IntegerSign::Unsigned, 64, Kind::CopyI64),
        (IntegerSign::Signed, 8, Kind::SignExtendI8),
        (IntegerSign::Signed, 16, Kind::SignExtendI16),
        (IntegerSign::Signed, 32, Kind::SignExtendI32),
        (IntegerSign::Signed, 64, Kind::CopyI64),
    ] {
        let scalar = ScalarType::Integer(IntegerType::new(sign, bits).unwrap());
        assert_eq!(
            scalar_result_normalization_kind(scalar, false),
            Some(expected)
        );
    }
    assert_eq!(
        scalar_result_normalization_kind(
            ScalarType::Integer(IntegerType::address(64).unwrap()),
            false
        ),
        Some(Kind::CopyI64)
    );
    for sign in [IntegerSign::Unsigned, IntegerSign::Signed] {
        let unknown = ScalarType::Integer(IntegerType::parameterized(
            sign,
            WidthParameter {
                owner: MachineId::new(1).unwrap(),
                value: ValueId::new(1).unwrap(),
            },
        ));
        for indirect in [false, true] {
            assert_eq!(scalar_result_normalization_kind(unknown, indirect), None);
        }
    }
}
