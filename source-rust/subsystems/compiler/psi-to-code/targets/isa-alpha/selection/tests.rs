use super::*;
use semantic_vocabulary::IntegerSign;

fn selector() -> Selector {
    Selector {
        machine: MachineId::new(1).unwrap(),
        locals: vec![],
        code: vec![],
        next_label: 0,
    }
}

#[test]
fn swapped_arguments_are_staged_before_touching_parameter_registers() {
    let mut selected = selector();
    let first = ValueId::new(1).unwrap();
    let second = ValueId::new(2).unwrap();
    selected
        .parallel_copy(
            [
                Ok((Fixed(16), Value(second))),
                Ok((Fixed(17), Value(first))),
            ]
            .into_iter(),
        )
        .unwrap();
    assert_eq!(
        selected.code,
        [
            Instruction::Mov(Fixed(128), Value(second)),
            Instruction::Mov(Fixed(129), Value(first)),
            Instruction::Mov(Fixed(16), Fixed(128)),
            Instruction::Mov(Fixed(17), Fixed(129)),
        ]
    );
}

#[test]
fn signed_word_remainder_by_minus_one_bypasses_the_alpha_overflow_trap() {
    let integer = IntegerType::new(IntegerSign::Signed, 64).unwrap();
    let divisor = ValueId::new(2).unwrap();
    let mut selected = selector();
    selected
        .arithmetic(
            Operator::Remainder,
            false,
            integer,
            ValueId::new(3).unwrap(),
            ValueId::new(1).unwrap(),
            divisor,
        )
        .unwrap();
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

#[test]
fn allocation_sees_rewritten_successors_and_preserves_parallel_copies() {
    let machine = selector().machine;
    let id = |index| BlockId::new(index).unwrap();
    let jump = |index| Instruction::Jump(Label::Block(machine, id(index)));
    let block = |index, target| Block {
        id: id(index),
        parameters: vec![],
        code: vec![
            Instruction::Label(Label::Block(machine, id(index))),
            jump(target),
        ],
    };
    let arg = ValueId::new(1).unwrap();
    let param = ValueId::new(2).unwrap();
    let mut entry = block(1, 2);
    entry.parameters.push(arg);
    let mut transfer = block(4, 5);
    transfer.code.splice(
        1..1,
        [
            Instruction::Mov(Fixed(128), Value(arg)),
            Instruction::Mov(Value(param), Fixed(128)),
        ],
    );
    let mut receiver = block(5, 1);
    receiver.parameters.push(param);
    let mut function = SelectedFunction {
        machine,
        locals: 0,
        entry: id(1),
        prologue: vec![],
        blocks: vec![entry, block(2, 3), block(3, 4), transfer, receiver],
    };
    function.optimize();
    let (code, accesses) = function.into_allocation_input();
    assert_eq!(code[1], jump(4));
    assert_eq!(accesses[0].successors, [id(4)]);
    assert_eq!(accesses[3].instructions[0].reads, [arg]);
    assert_eq!(accesses[3].successors, [id(5)]);
    assert_eq!(accesses[4].parameters, [param]);
    assert_eq!(accesses[4].successors, [id(1)]);
}
