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
            0 => changed.scalar_type = ScalarType::Boolean,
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
