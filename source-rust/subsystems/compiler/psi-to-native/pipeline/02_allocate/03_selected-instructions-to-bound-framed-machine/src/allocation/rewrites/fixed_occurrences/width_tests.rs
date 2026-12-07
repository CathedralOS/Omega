use super::*;
use register_model::{RegisterConstraintId, RegisterConstraintKey, RegisterOperandConstraint};
use semantic_vocabulary::{IntegerSign, IntegerType, MachineId, ValueId, WidthParameter};

#[test]
fn suspension_calls_keep_the_execution_owners_incoming_register() {
    use selected_instructions::{SelectedCallTarget, SelectedOperand, calls::private_inputs};

    let environment = register_environment::baseline_target_register_environment(
        target::NativeTarget::linux_x64(),
    )
    .unwrap();
    let view = private_inputs::execution_owner(environment.physical()).unwrap();
    let row = environment
        .constraint(environment.selected_keys().copy_i64)
        .unwrap();
    let owner = VirtualRegister {
        id: VirtualRegisterId(0),
        scalar_type: private_inputs::owner_pointer_type(view).unwrap(),
        class: view.class,
        origin: VirtualRegisterOrigin::ActivationOwner,
        definition_site: None,
        entry_fixed_view: Some(view.id),
    };
    let mut call = SelectedInstruction {
        id: SelectedInstructionId(1),
        kind: SelectedInstructionKind::CallUnit {
            target: SelectedCallTarget::Machine(MachineId::new(1).unwrap()),
        },
        constraint: environment.selected_keys().call_unit[0],
        operands: vec![SelectedOperand {
            operand: 0,
            virtual_register: owner.id,
            access: RegisterOperandAccess::Use,
            class: view.class,
            fixed_view: Some(view.id),
            tied_to: None,
            early_clobber: false,
        }],
        implicit_uses: vec![],
        implicit_defs: vec![],
        clobbers: vec![],
        provenance: Default::default(),
    };
    let occurrences = OccurrencePlan {
        registers: vec![PreparedOccurrenceRegister {
            id: owner.id,
            source_index: 0,
            instruction_local: false,
        }],
        instructions: vec![PreparedInstruction {
            id: call.id,
            operands: vec![Some(0)],
        }],
    };
    let mut registers = vec![owner.clone()];
    let rewrite = |instruction: &mut SelectedInstruction, registers: &mut Vec<VirtualRegister>| {
        let mut next_register = 1;
        let mut next_instruction = 2;
        materialize(
            instruction,
            registers,
            &occurrences,
            &occurrences.instructions[0],
            row,
            None,
            &mut next_register,
            &mut next_instruction,
        )
    };
    let original = call.clone();
    let (before, after) = rewrite(&mut call, &mut registers).unwrap();
    assert!(before.is_empty() && after.is_empty());
    assert_eq!(registers, [owner]);
    assert_eq!(call, original);
    call.operands[0].fixed_view = None;
    assert_eq!(
        rewrite(&mut call, &mut registers),
        Err(FixedOccurrencesError::ConstraintMismatch)
    );
}

#[test]
fn copy_recovery_requires_a_known_supported_payload_width() {
    let row = RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: RegisterConstraintKey::instruction(0),
        operands: [RegisterOperandAccess::Use, RegisterOperandAccess::Def]
            .into_iter()
            .enumerate()
            .map(|(operand, access)| RegisterOperandConstraint {
                operand: operand as u16,
                access,
                class: RegisterClassId(0),
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            })
            .collect(),
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: Vec::new(),
    };
    let mut register = VirtualRegister {
        id: VirtualRegisterId(0),
        scalar_type: ScalarType::Boolean,
        class: RegisterClassId(0),
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(0),
            operand: 0,
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    for bits in 1..=64 {
        register.scalar_type =
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bits).unwrap());
        assert!(admit_copy(&row, &register).is_ok());
    }
    let symbolic = IntegerType::parameterized(
        IntegerSign::Unsigned,
        WidthParameter {
            owner: MachineId::new(1).unwrap(),
            value: ValueId::new(1).unwrap(),
        },
    );
    for integer in [
        symbolic,
        IntegerType::new(IntegerSign::Unsigned, 65).unwrap(),
    ] {
        register.scalar_type = ScalarType::Integer(integer);
        assert!(matches!(
            admit_copy(&row, &register),
            Err(FixedOccurrencesError::UnsupportedCarrier)
        ));
    }
    let is_i64 =
        crate::allocation::fixed_view_copy_recovery::fixed_view_copy::compute::apply::is_i64;
    assert!(!is_i64(ScalarType::Integer(symbolic)));
    assert!(is_i64(ScalarType::Integer(
        IntegerType::new(IntegerSign::Signed, 64).unwrap()
    )));
    assert!(is_i64(ScalarType::Integer(
        IntegerType::address(64).unwrap()
    )));
}
