// Unit tests verifying exact definition matching for scalar call results, wide-scalar value slots, and per-position register limbs.

use super::definition_is_exact;
use selected_instructions::{
    SelectedInstructionId, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
};
use semantic_vocabulary::{ScalarType, ValueId};

#[test]
fn scalar_call_result_requires_the_exact_call_definition_and_value() {
    let instruction = SelectedInstructionId(7);
    let result = operation_operands::values::AbstractResult {
        value: ValueId::new(9).unwrap(),
        scalar_type: ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .unwrap(),
        ),
    };
    let register = VirtualRegister {
        id: VirtualRegisterId(2),
        scalar_type: result.scalar_type,
        class: register_model::RegisterClassId(0),
        origin: VirtualRegisterOrigin::InstructionResult {
            instruction,
            source_value: result.value,
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    assert!(definition_is_exact(&register, instruction, result));
    for mutation in 0..4 {
        let mut changed = register.clone();
        match mutation {
            0 => {
                changed.scalar_type =
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
            }
            1 => {
                changed.origin = VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(8),
                    source_value: result.value,
                }
            }
            2 => {
                changed.origin = VirtualRegisterOrigin::InstructionResult {
                    instruction,
                    source_value: ValueId::new(10).unwrap(),
                }
            }
            _ => {
                changed.origin = VirtualRegisterOrigin::EntryParameter {
                    source_value: result.value,
                    parameter_index: 0,
                }
            }
        }
        assert!(
            !definition_is_exact(&changed, instruction, result),
            "mutation {mutation}"
        );
    }
}

#[test]
fn wide_call_result_requires_the_value_slot_and_exact_internal_shape() {
    use calling_conventions::ValueShape;
    use selected_instructions::{LocalStorageSlotId, SelectedLocalStorageSlot};
    use semantic_vocabulary::{IntegerSign, IntegerType};

    let result = operation_operands::values::AbstractResult {
        value: ValueId::new(19).unwrap(),
        scalar_type: ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 128).unwrap()),
    };
    let shape = ValueShape::for_internal_scalar(result.scalar_type).unwrap();
    let slot = SelectedLocalStorageSlot {
        id: LocalStorageSlotId::WideScalar {
            value: result.value,
        },
        byte_size: shape.byte_size,
        alignment: shape.alignment,
        reason: selected_instructions::StackSlotReason::for_test_slot(
            LocalStorageSlotId::WideScalar {
                value: result.value,
            },
        ),
    };
    let matches = |slot| super::wide_slot_matches(&[slot], result, shape);
    assert!(matches(slot.clone()));
    assert!(!matches(SelectedLocalStorageSlot {
        id: LocalStorageSlotId::WideScalar {
            value: ValueId::new(20).unwrap()
        },
        reason: selected_instructions::StackSlotReason::for_test_slot(
            LocalStorageSlotId::WideScalar {
                value: ValueId::new(20).unwrap()
            }
        ),
        ..slot.clone()
    }));
    assert!(!matches(SelectedLocalStorageSlot {
        byte_size: 8,
        ..slot.clone()
    }));
    assert!(!matches(SelectedLocalStorageSlot {
        alignment: 4,
        ..slot.clone()
    }));
    assert!(!super::wide_slot_matches(&[], result, shape));
    assert!(!super::wide_slot_matches(
        &[slot],
        result,
        ValueShape::integer(8, 8)
    ));
}

#[test]
fn each_register_limb_belongs_to_its_call_and_its_own_position() {
    use semantic_vocabulary::{IntegerSign, IntegerType};
    let instruction = SelectedInstructionId(9);
    let mut limb = VirtualRegister {
        id: VirtualRegisterId(4),
        scalar_type: ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
        class: register_model::RegisterClassId(0),
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction,
            operand: 2,
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    assert!(super::limb_is_exact(&limb, instruction, 1));
    assert!(!super::limb_is_exact(&limb, instruction, 0));
    assert!(!super::limb_is_exact(&limb, SelectedInstructionId(8), 1));
    limb.scalar_type = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
    assert!(!super::limb_is_exact(&limb, instruction, 1));
}
