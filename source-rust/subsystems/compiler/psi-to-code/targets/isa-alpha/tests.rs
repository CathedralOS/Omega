use abstract_operations::{
    AbstractBlock, AbstractFunction, AbstractFunctionResult, AbstractOperation as Operation,
    AbstractParameter, AbstractResult, IntegerArithmetic, IntegerArithmeticOperator,
    IntegerOverflowPolicy,
};
use allocation::{ScalarFrame, ScalarHome};
use register_environment::validated_alpha_physical_register_model;
use semantic_vocabulary::{
    EdgeId, IntegerSign, IntegerType, ObligationId, OperationId, ScalarType,
};

use super::{
    BlockId, Fixed, Instruction, Label, MachineId, Register::Value, ValueId, bind, encoding::Tape,
    selection,
};

fn machine() -> MachineId {
    MachineId::new(1).unwrap()
}

fn empty_frame() -> ScalarFrame {
    ScalarFrame {
        size_bytes: 0,
        local_offsets: vec![],
        spill_offsets: vec![],
        saved_registers: vec![],
    }
}

fn register_home(number: u8) -> ScalarHome {
    let model = validated_alpha_physical_register_model().model();
    ScalarHome::Register(model.views[usize::from(number)].id)
}

#[test]
fn tape_patches_forward_and_backward_offsets_after_move_elision() {
    let entry = Label::Function(machine());
    let target = Label::Block(machine(), BlockId::new(1).unwrap());
    let mut tape = Tape::default();
    let value = ValueId::new(1).unwrap();
    let bound = bind(
        &[
            Instruction::Label(entry),
            Instruction::Call(target),
            Instruction::Mov(Value(value), Fixed(16)),
            Instruction::Halt(Fixed(0)),
            Instruction::Label(target),
            Instruction::JumpZero(Value(value), entry),
            Instruction::Trap,
        ],
        &[(value, register_home(16))],
        &empty_frame(),
    )
    .unwrap();
    assert!(
        !bound
            .iter()
            .any(|instruction| matches!(instruction, Instruction::Mov(..)))
    );
    tape.append(&bound).unwrap();
    assert_eq!(
        tape.finish().unwrap(),
        [
            0x13, 11, 0, 0, 0, 0, 0, 0, 0, 0x00, 0, 0x0d, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0xff,
        ]
    );
}

#[test]
fn callee_restores_saved_registers_after_staging_the_tail_arguments() {
    use Instruction::*;
    let frame = ScalarFrame {
        size_bytes: 32,
        local_offsets: vec![0],
        saved_registers: vec![(24, 8), (31, 16)],
        ..empty_frame()
    };
    let outgoing = ValueId::new(1).unwrap();
    let target = super::Label::Function(machine());
    let bound = bind(
        &[
            EnterFrame,
            LocalAddress(0),
            Load(Value(outgoing), Fixed(3)),
            Mov(Fixed(16), Value(outgoing)),
            LeaveFrame,
            Jump(target),
        ],
        &[(outgoing, register_home(24))],
        &frame,
    )
    .unwrap();
    let frame_top = Fixed(1);
    let address = Fixed(8);
    assert_eq!(
        bound,
        [
            Imm(address, 32),
            Add(frame_top, address),
            Imm(address, 8u64.wrapping_sub(32)),
            Add(address, frame_top),
            Store(address, Fixed(24)),
            Imm(address, 16u64.wrapping_sub(32)),
            Add(address, frame_top),
            Store(address, Fixed(31)),
            Imm(Fixed(3), 0u64.wrapping_sub(32)),
            Add(Fixed(3), frame_top),
            Load(Fixed(24), Fixed(3)),
            Mov(Fixed(16), Fixed(24)),
            Imm(address, 16u64.wrapping_sub(32)),
            Add(address, frame_top),
            Load(Fixed(31), address),
            Imm(address, 8u64.wrapping_sub(32)),
            Add(address, frame_top),
            Load(Fixed(24), address),
            Imm(address, 32),
            Sub(frame_top, address),
            Jump(target),
        ]
    );
}

#[test]
fn two_spilled_operands_are_loaded_separately_and_the_updated_word_is_written_back() {
    use Instruction::*;
    let left = ValueId::new(1).unwrap();
    let right = ValueId::new(2).unwrap();
    let frame = ScalarFrame {
        size_bytes: 16,
        spill_offsets: vec![0, 8],
        ..empty_frame()
    };
    let bound = bind(
        &[
            EnterFrame,
            Imm(Value(left), 13),
            Imm(Value(right), 4),
            Sub(Value(left), Value(right)),
            Mov(Fixed(0), Value(left)),
            LeaveFrame,
            Return,
        ],
        &[(left, ScalarHome::Spill(0)), (right, ScalarHome::Spill(1))],
        &frame,
    )
    .unwrap();
    let address = Fixed(8);
    let first = Fixed(6);
    let second = Fixed(7);
    let frame_top = Fixed(1);
    let operation = [
        Imm(address, 0u64.wrapping_sub(16)),
        Add(address, frame_top),
        Load(first, address),
        Imm(address, 8u64.wrapping_sub(16)),
        Add(address, frame_top),
        Load(second, address),
        Sub(first, second),
        Imm(address, 0u64.wrapping_sub(16)),
        Add(address, frame_top),
        Store(address, first),
        Imm(address, 0u64.wrapping_sub(16)),
        Add(address, frame_top),
        Load(Fixed(0), address),
    ];
    assert!(
        bound
            .windows(operation.len())
            .any(|sequence| sequence == operation)
    );
    let mut tape = Tape::default();
    tape.append(&bound).unwrap();
    assert!(tape.finish().is_ok());
}

#[test]
fn binding_rejects_missing_slots_and_reserved_registers() {
    let value = ValueId::new(1).unwrap();
    let load = [Instruction::Imm(Value(value), 123)];
    let frame = empty_frame();
    assert!(bind(&load, &[], &frame).is_err());
    for reserved in [0, 1, 2, 6, 15, 32, 128, 239, 255] {
        assert!(bind(&load, &[(value, register_home(reserved))], &frame).is_err());
    }
    assert!(bind(&load, &[(value, ScalarHome::Spill(0))], &frame).is_err());
    assert!(bind(&[Instruction::LocalAddress(0)], &[], &frame).is_err());
}

#[test]
fn tape_rejects_symbolic_operands_and_missing_or_duplicate_labels() {
    let value = ValueId::new(1).unwrap();
    for unbound in [
        Instruction::Imm(Value(value), 123),
        Instruction::EnterFrame,
        Instruction::LeaveFrame,
        Instruction::LocalAddress(0),
    ] {
        assert!(Tape::default().append(&[unbound]).is_err());
    }
    let mut tape = Tape::default();
    let label = Label::Function(machine());
    assert!(
        Tape::default()
            .append(&[Instruction::Label(label); 2])
            .is_err()
    );
    tape.append(&[Instruction::Jump(label)]).unwrap();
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
        Instruction::LeaveFrame,
        Instruction::Jump(Label::Function(machine())),
    ];
    assert!(selected.code.ends_with(&tail));
    assert_eq!(selected.blocks[0].parameters, [first, second]);
    let accesses = &selected.blocks[0].instructions;
    assert_eq!(accesses.len(), 2);
    assert_eq!(accesses[0].reads, [second]);
    assert_eq!(accesses[1].reads, [first]);
    assert!(accesses.iter().all(|access| access.write.is_none()));
    assert!(selected.code.contains(&Instruction::EnterFrame));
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
