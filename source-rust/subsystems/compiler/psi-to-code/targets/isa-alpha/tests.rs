use abstract_operations::{
    AbstractBlock, AbstractFunction, AbstractFunctionResult, AbstractOperation as Operation,
    AbstractParameter, AbstractResult, IntegerArithmetic, IntegerArithmeticOperator,
    IntegerOverflowPolicy,
};
use semantic_vocabulary::{
    EdgeId, IntegerSign, IntegerType, ObligationId, OperationId, ScalarType,
};

use super::{
    BlockId, Fixed, Instruction, Label, MachineId, Register::Value, ValueId, encoding::Tape,
    selection,
};

fn machine() -> MachineId {
    MachineId::new(1).unwrap()
}

#[test]
fn tape_patches_forward_and_backward_offsets_after_move_elision() {
    let entry = Label::Function(machine());
    let target = Label::Block(machine(), BlockId::new(1).unwrap());
    let mut tape = Tape::default();
    let value = ValueId::new(1).unwrap();
    tape.append(
        &[
            Instruction::Label(entry),
            Instruction::Call(target),
            Instruction::Mov(Value(value), Fixed(16)),
            Instruction::Halt(Fixed(0)),
            Instruction::Label(target),
            Instruction::JumpZero(Value(value), entry),
            Instruction::Trap,
        ],
        &[(value, 16)],
    )
    .unwrap();

    assert_eq!(
        tape.finish().unwrap(),
        [
            0x13, 11, 0, 0, 0, 0, 0, 0, 0, 0x00, 0, 0x0d, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0xff,
        ]
    );
}

#[test]
fn caller_saves_each_reused_register_once_and_restores_in_reverse_order() {
    let mut tape = Tape::default();
    tape.append(
        &[Instruction::SaveCaller, Instruction::RestoreCaller],
        &[
            (ValueId::new(1).unwrap(), 22),
            (ValueId::new(2).unwrap(), 17),
            (ValueId::new(3).unwrap(), 22),
        ],
    )
    .unwrap();
    assert_eq!(
        tape.finish().unwrap(),
        [
            0x0b, 1, 17, 0x03, 1, 2, 0x0b, 1, 22, 0x03, 1, 2, 0x04, 1, 2, 0x0a, 22, 1, 0x04, 1, 2,
            0x0a, 17, 1,
        ]
    );
}

#[test]
fn tape_rejects_invalid_placement_and_missing_or_duplicate_labels() {
    let value = ValueId::new(1).unwrap();
    let load = [Instruction::Imm(Value(value), 123)];
    assert!(Tape::default().append(&load, &[]).is_err());
    for reserved in [0, 1, 2, 15, 128, 239, 255] {
        assert!(Tape::default().append(&load, &[(value, reserved)]).is_err());
    }
    let mut tape = Tape::default();
    let label = Label::Function(machine());
    assert!(
        Tape::default()
            .append(&[Instruction::Label(label); 2], &[])
            .is_err()
    );
    tape.append(&[Instruction::Jump(label)], &[]).unwrap();
    assert!(tape.finish().is_err());
}

fn binary_function(scalar_type: ScalarType, operation: Operation) -> AbstractFunction {
    let first = ValueId::new(1).unwrap();
    let second = ValueId::new(2).unwrap();
    let result = ValueId::new(3).unwrap();
    let returned = ValueId::new(4).unwrap();
    let entry = BlockId::new(1).unwrap();
    AbstractFunction {
        machine: machine(),
        entry,
        attachment: None,
        parameters: [first, second]
            .map(|value| AbstractParameter { value, scalar_type })
            .to_vec(),
        structural_parameters: vec![],
        result: AbstractFunctionResult::Scalar(AbstractResult {
            value: returned,
            scalar_type,
        }),
        entry_claims: vec![],
        block_entry_claims: vec![],
        published_service_ceiling: vec![],
        blocks: vec![AbstractBlock {
            block: entry,
            parameters: vec![],
            structural_parameters: vec![],
            operations: vec![
                operation,
                Operation::Return {
                    psi_edge: EdgeId::new(1).unwrap(),
                    result: returned,
                    value: result,
                    scalar_type,
                    cleanup_actions: vec![],
                },
            ],
        }],
    }
}

#[test]
fn scalar_tail_call_stages_swapped_arguments_before_touching_parameter_registers() {
    let first = ValueId::new(1).unwrap();
    let second = ValueId::new(2).unwrap();
    let function = binary_function(
        ScalarType::Boolean,
        Operation::Call {
            psi_operation: OperationId::new(1).unwrap(),
            suspension_crossing: None,
            result: ValueId::new(3).unwrap(),
            scalar_type: ScalarType::Boolean,
            callee: machine(),
            arguments: vec![second, first],
            requirement_obligations: vec![],
            crash_continuations: vec![],
        },
    );
    let selected = selection::select(&function).unwrap();
    let tail = [
        Instruction::Mov(Fixed(128), Value(second)),
        Instruction::Mov(Fixed(129), Value(first)),
        Instruction::Mov(Fixed(16), Fixed(128)),
        Instruction::Mov(Fixed(17), Fixed(129)),
        Instruction::Jump(Label::Function(machine())),
    ];
    assert!(selected.code.ends_with(&tail));
    assert_eq!(selected.blocks[0].parameters, [first, second]);
    let accesses = &selected.blocks[0].instructions;
    assert_eq!(accesses.len(), 2);
    assert_eq!(accesses[0].reads, [second]);
    assert_eq!(accesses[1].reads, [first]);
    assert!(accesses.iter().all(|access| access.write.is_none()));
    assert!(!selected.code.contains(&Instruction::SaveCaller));
}

#[test]
fn signed_word_remainder_by_minus_one_bypasses_the_alpha_overflow_trap() {
    let integer = IntegerType::new(IntegerSign::Signed, 64).unwrap();
    let divisor = ValueId::new(2).unwrap();
    let function = binary_function(
        ScalarType::Integer(integer),
        Operation::IntegerArithmetic {
            psi_operation: OperationId::new(1).unwrap(),
            result: ValueId::new(3).unwrap(),
            left: ValueId::new(1).unwrap(),
            right: divisor,
            scalar_type: integer,
            arithmetic: IntegerArithmetic::new(
                IntegerOverflowPolicy::Exact,
                IntegerArithmeticOperator::Remainder,
                Some(ObligationId::new(1).unwrap()),
            )
            .unwrap(),
        },
    );
    let selected = selection::select(&function).unwrap();
    assert!(selected.code.windows(7).any(|sequence| matches!(sequence, [
        Instruction::Imm(flag, u64::MAX),
        Instruction::JumpEqual(Value(input), compare, special),
        Instruction::Mod(result, Value(operand)),
        Instruction::Jump(done),
        Instruction::Label(minus_one),
        Instruction::Imm(zero, 0),
        Instruction::Label(exit),
    ] if flag == compare && *input == divisor && input == operand
        && special == minus_one && result == zero && done == exit)));
}
