// Unit tests verifying that foreign scalar result normalization requires a concrete supported width and rejects parameterized widths.

use super::*;
use semantic_vocabulary::{IntegerSign, IntegerType, MachineId, ValueId, WidthParameter};

#[test]
fn result_normalization_requires_a_known_supported_width() {
    let scalar = |sign, bits| ScalarType::Integer(IntegerType::new(sign, bits).unwrap());
    assert_eq!(
        scalar_result_normalization_kind(scalar(IntegerSign::Signed, 8), false),
        Some(selected_instructions::SelectedInstructionKind::SignExtendI8)
    );
    assert_eq!(
        scalar_result_normalization_kind(scalar(IntegerSign::Unsigned, 64), false),
        Some(selected_instructions::SelectedInstructionKind::CopyI64)
    );
    let parameter = ScalarType::Integer(IntegerType::parameterized(
        IntegerSign::Signed,
        WidthParameter {
            owner: MachineId::new(1).unwrap(),
            value: ValueId::new(1).unwrap(),
        },
    ));
    assert_eq!(scalar_result_normalization_kind(parameter, false), None);
    assert_eq!(scalar_result_normalization_kind(parameter, true), None);
}
