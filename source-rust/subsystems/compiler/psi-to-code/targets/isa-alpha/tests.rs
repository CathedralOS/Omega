// Unit tests for Alpha register binding, spill rewriting, frame expansion, and
// bytecode tape relocation/encoding.

use super::{
    BlockId, Fixed, Instruction, Label, MachineId, Register::Value, ValueId, bind, encoding::Tape,
};
use allocation::{ScalarFrame, ScalarHome};
use register_environment::validated_alpha_physical_register_model;

fn machine() -> MachineId {
    MachineId::new(1).unwrap()
}

fn empty_frame() -> ScalarFrame {
    allocation::plan_scalar_frame(0, 0, &[]).unwrap()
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
fn large_alpha_locals_bind_from_both_ends_of_the_frame() {
    use Instruction::*;
    let words = (1usize << 28) + 2;
    let size = 0x8000_0010u64;
    let frame = allocation::plan_scalar_frame(words, 0, &[]).unwrap();
    let code = bind(
        &[
            EnterFrame,
            LocalAddress(0),
            LocalAddress(words - 1),
            LeaveFrame,
        ],
        &[],
        &frame,
    )
    .unwrap();
    assert_eq!(
        code,
        [
            Imm(Fixed(8), size),
            Add(Fixed(1), Fixed(8)),
            Imm(Fixed(3), 0u64.wrapping_sub(size)),
            Add(Fixed(3), Fixed(1)),
            Imm(Fixed(3), 0u64.wrapping_sub(8)),
            Add(Fixed(3), Fixed(1)),
            Imm(Fixed(8), size),
            Sub(Fixed(1), Fixed(8)),
        ]
    );
    assert!(bind(&[LocalAddress(words)], &[], &frame).is_err());
}

#[test]
fn callee_restores_saved_registers_after_staging_the_tail_arguments() {
    use Instruction::*;
    let frame = allocation::plan_scalar_frame(1, 0, &[24, 31]).unwrap();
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
    let frame = allocation::plan_scalar_frame(0, 2, &[]).unwrap();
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

#[test]
fn tape_resolves_out_of_order_function_block_and_local_labels() {
    let machine_1 = MachineId::new(1).unwrap();
    let machine_2 = MachineId::new(2).unwrap();
    let b1 = Label::Block(machine_1, BlockId::new(1).unwrap());
    let b3 = Label::Block(machine_1, BlockId::new(3).unwrap());
    let l0 = Label::Local(machine_1, 0);
    let l2 = Label::Local(machine_1, 2);
    let f1 = Label::Function(machine_1);
    let f2 = Label::Function(machine_2);
    let mut tape = Tape::default();
    tape.append(&[
        Instruction::Label(f2),
        Instruction::Jump(f1),
        Instruction::Label(b3),
        Instruction::Jump(b1),
        Instruction::Label(l2),
        Instruction::Jump(l0),
        Instruction::Label(l0),
        Instruction::Label(b1),
        Instruction::Label(f1),
        Instruction::Halt(Fixed(0)),
    ])
    .unwrap();
    let bytes = tape.finish().unwrap();
    // Three 9-byte jumps at offsets 0, 9, 18 -> l0/b1/f1 all sit at offset 27.
    assert_eq!(bytes.len(), 29);
    for jump_start in [0usize, 9, 18] {
        assert_eq!(bytes[jump_start], 0x0c);
        let target = u64::from_le_bytes(bytes[jump_start + 1..jump_start + 9].try_into().unwrap());
        assert_eq!(target, 27);
    }
    assert_eq!(&bytes[27..29], &[0x00, 0]);
}

#[test]
fn load_byte_and_store_byte_bind_spills_and_encode_opcodes_08_09() {
    let address = ValueId::new(1).unwrap();
    let value = ValueId::new(2).unwrap();
    let out = ValueId::new(3).unwrap();
    let frame = allocation::plan_scalar_frame(0, 2, &[]).unwrap();
    let bound = bind(
        &[
            Instruction::StoreByte(Value(address), Value(value)),
            Instruction::LoadByte(Value(out), Value(address)),
        ],
        &[
            (address, ScalarHome::Spill(0)),
            (value, ScalarHome::Spill(1)),
            (out, register_home(16)),
        ],
        &frame,
    )
    .unwrap();
    assert!(bound.contains(&Instruction::StoreByte(Fixed(6), Fixed(7))));
    assert!(bound.contains(&Instruction::LoadByte(Fixed(16), Fixed(7))));

    let mut tape = Tape::default();
    tape.append(&[
        Instruction::StoreByte(Fixed(6), Fixed(7)),
        Instruction::LoadByte(Fixed(16), Fixed(7)),
    ])
    .unwrap();
    assert_eq!(tape.finish().unwrap(), [0x09, 6, 7, 0x08, 16, 7]);
}

#[test]
fn write_binds_spills_and_encodes_opcode_12() {
    let value = ValueId::new(1).unwrap();
    let frame = allocation::plan_scalar_frame(0, 1, &[]).unwrap();
    let bound = bind(
        &[
            Instruction::Write(Value(value)),
            Instruction::Halt(Fixed(0)),
        ],
        &[(value, ScalarHome::Spill(0))],
        &frame,
    )
    .unwrap();
    assert!(bound.contains(&Instruction::Write(Fixed(6))));
    let mut tape = Tape::default();
    tape.append(&[Instruction::Write(Fixed(6)), Instruction::Halt(Fixed(0))])
        .unwrap();
    assert_eq!(tape.finish().unwrap(), [0x12, 6, 0x00, 0]);
}

#[test]
fn read_binds_spills_and_encodes_opcode_11() {
    let value = ValueId::new(1).unwrap();
    let frame = allocation::plan_scalar_frame(0, 1, &[]).unwrap();
    let bound = bind(
        &[Instruction::Read(Value(value)), Instruction::Halt(Fixed(0))],
        &[(value, ScalarHome::Spill(0))],
        &frame,
    )
    .unwrap();
    assert!(bound.contains(&Instruction::Read(Fixed(6))));
    let mut tape = Tape::default();
    tape.append(&[Instruction::Read(Fixed(6)), Instruction::Halt(Fixed(0))])
        .unwrap();
    assert_eq!(tape.finish().unwrap(), [0x11, 6, 0x00, 0]);
}

#[test]
fn tape_relocates_runtime_helper_labels_and_rejects_duplicates() {
    use super::AlphaRuntimeHelper;
    let helper = Label::RuntimeHelper(AlphaRuntimeHelper::CopyWords);
    let local = Label::RuntimeHelperLocal(AlphaRuntimeHelper::CopyWords, 0);
    let mut tape = Tape::default();
    tape.append(&[
        Instruction::Call(helper),
        Instruction::Halt(Fixed(0)),
        Instruction::Label(helper),
        Instruction::Label(local),
        Instruction::JumpZero(Fixed(11), local),
        Instruction::Return,
    ])
    .unwrap();
    let bytes = tape.finish().unwrap();
    // Call(9) + Halt(2) = 11 -> helper sits at offset 11.
    assert_eq!(bytes[0], 0x13);
    assert_eq!(u64::from_le_bytes(bytes[1..9].try_into().unwrap()), 11);

    // Duplicate RuntimeHelper definition must fail closed.
    assert!(
        Tape::default()
            .append(&[Instruction::Label(helper), Instruction::Label(helper)])
            .is_err()
    );
    // Unresolved RuntimeHelper call must fail closed.
    let mut unresolved = Tape::default();
    unresolved.append(&[Instruction::Call(helper)]).unwrap();
    assert!(unresolved.finish().is_err());
}

#[test]
fn compact_code_pools_hot_constants_folds_straight_line_scratch_and_elides_fallthrough_jumps() {
    let machine_id = MachineId::new(1).expect("valid machine id");
    let function = Label::Function(machine_id);
    let next_block = Label::Block(machine_id, BlockId::new(2).expect("valid block id"));
    let far_block = Label::Block(machine_id, BlockId::new(3).expect("valid block id"));
    let code = vec![
        Instruction::Label(function),
        // Hot constant 42 appears 3 times; WORD_BYTES (8) reuses R2 with zero startup init.
        Instruction::Imm(Fixed(16), 42),
        // Straight-line scratch fold: R3 is immediately overwritten by Imm(R3, 8).
        Instruction::Imm(Fixed(3), 42),
        Instruction::Add(Fixed(16), Fixed(3)),
        Instruction::Imm(Fixed(3), 8),
        Instruction::Sub(Fixed(16), Fixed(3)),
        Instruction::Imm(Fixed(3), 42),
        // Must NOT fold across a conditional branch because the taken path skips index+2.
        Instruction::JumpEqual(Fixed(16), Fixed(3), far_block),
        Instruction::Imm(Fixed(3), 99),
        // Fallthrough jump to immediately following label must be elided.
        Instruction::Jump(next_block),
        Instruction::Label(next_block),
        Instruction::Mov(Fixed(0), Fixed(16)),
        Instruction::Return,
        Instruction::Label(far_block),
        Instruction::Mov(Fixed(0), Fixed(3)),
        Instruction::Return,
    ];

    let (startup, compacted) = Tape::compact_code(code);
    // Only 42 qualifies (count=3); 8 uses R2 (no startup init); 99 has count=1 (not pooled).
    assert_eq!(startup, vec![Instruction::Imm(Fixed(32), 42)]);
    assert_eq!(
        compacted,
        vec![
            Instruction::Label(function),
            Instruction::Mov(Fixed(16), Fixed(32)),
            Instruction::Add(Fixed(16), Fixed(32)),
            Instruction::Sub(Fixed(16), Fixed(2)),
            Instruction::Mov(Fixed(3), Fixed(32)),
            Instruction::JumpEqual(Fixed(16), Fixed(3), far_block),
            Instruction::Imm(Fixed(3), 99),
            Instruction::Label(next_block),
            Instruction::Mov(Fixed(0), Fixed(16)),
            Instruction::Return,
            Instruction::Label(far_block),
            Instruction::Mov(Fixed(0), Fixed(3)),
            Instruction::Return,
        ]
    );

    let mut tape = Tape::begin_entry_with_constants(machine_id, &startup)
        .expect("startup sequence should encode");
    tape.append(&compacted)
        .expect("compacted code should encode");
    let bytes = tape.finish().expect("fixups should resolve");
    assert!(!bytes.is_empty());
}

#[test]
fn compact_code_folds_frame_offsets_reuses_and_steps_r8_and_resets_on_label_or_frame_write() {
    let machine_id = MachineId::new(2).expect("valid machine id");
    let function = Label::Function(machine_id);
    let merge = Label::Block(machine_id, BlockId::new(2).expect("valid block id"));
    let neg32 = 0u64.wrapping_sub(32);
    let neg24 = 0u64.wrapping_sub(24);
    let neg16 = 0u64.wrapping_sub(16);
    let code = vec![
        Instruction::Label(function),
        // Consecutive R8 frame saves: first computes base, second steps +8, third reuses same slot.
        Instruction::Imm(Fixed(8), neg32),
        Instruction::Add(Fixed(8), Fixed(1)),
        Instruction::Store(Fixed(8), Fixed(24)),
        Instruction::Imm(Fixed(8), neg24),
        Instruction::Add(Fixed(8), Fixed(1)),
        Instruction::Store(Fixed(8), Fixed(25)),
        Instruction::Imm(Fixed(8), neg24),
        Instruction::Add(Fixed(8), Fixed(1)),
        Instruction::Load(Fixed(25), Fixed(8)),
        // Step back -8.
        Instruction::Imm(Fixed(8), neg32),
        Instruction::Add(Fixed(8), Fixed(1)),
        Instruction::Load(Fixed(24), Fixed(8)),
        // Label MUST clear R8 cache so identical displacement is recomputed.
        Instruction::Label(merge),
        Instruction::Imm(Fixed(8), neg32),
        Instruction::Add(Fixed(8), Fixed(1)),
        Instruction::Load(Fixed(24), Fixed(8)),
        // LocalAddress + dead offset + dead trailing move -> folded and retargeted directly to R16.
        Instruction::Imm(Fixed(3), neg32),
        Instruction::Add(Fixed(3), Fixed(1)),
        Instruction::Imm(Fixed(4), 16),
        Instruction::Add(Fixed(3), Fixed(4)),
        Instruction::Mov(Fixed(16), Fixed(3)),
        // Negative twin: R4 is read after Add(R3, R4), so offset MUST NOT be folded.
        Instruction::Imm(Fixed(3), neg32),
        Instruction::Add(Fixed(3), Fixed(1)),
        Instruction::Imm(Fixed(4), 16),
        Instruction::Add(Fixed(3), Fixed(4)),
        Instruction::Add(Fixed(17), Fixed(4)),
        Instruction::Mov(Fixed(0), Fixed(16)),
        Instruction::Return,
    ];

    let (_startup, compacted) = Tape::compact_code(code);
    // R8 stepping emits Add(R8, R2) and Sub(R8, R2).
    assert!(compacted.contains(&Instruction::Add(Fixed(8), Fixed(2))));
    assert!(compacted.contains(&Instruction::Sub(Fixed(8), Fixed(2))));
    // The folded+retargeted local address produces neg16 directly into R16 (not R3).
    assert!(compacted.contains(&Instruction::Imm(Fixed(16), neg16)));
    assert!(compacted.contains(&Instruction::Add(Fixed(16), Fixed(1))));
    // Negative twin keeps R4 live for `Add(R17, R4)` (either via Imm or pooled Mov).
    assert!(compacted.contains(&Instruction::Add(Fixed(17), Fixed(4))));
    // After `Label(merge)`, R8 address calculation is NOT elided (recomputed before Load(R24, R8)).
    let merge_pos = compacted
        .iter()
        .position(|inst| *inst == Instruction::Label(merge))
        .expect("merge label present");
    assert_eq!(
        compacted[merge_pos + 2],
        Instruction::Add(Fixed(8), Fixed(1))
    );
}

#[test]
fn compact_code_resolves_parallel_copies_and_preserves_live_staging_registers() {
    let machine_id = MachineId::new(3).expect("valid machine id");
    let function = Label::Function(machine_id);
    let next_block = Label::Block(machine_id, BlockId::new(2).expect("valid block id"));
    let code = vec![
        Instruction::Label(function),
        // Acyclic chain + identity move before block boundary: R16<-R16, R17<-R16, R18<-R17.
        Instruction::Mov(Fixed(128), Fixed(16)),
        Instruction::Mov(Fixed(129), Fixed(16)),
        Instruction::Mov(Fixed(130), Fixed(17)),
        Instruction::Mov(Fixed(16), Fixed(128)),
        Instruction::Mov(Fixed(17), Fixed(129)),
        Instruction::Mov(Fixed(18), Fixed(130)),
        Instruction::Label(next_block),
        // 2-cycle swap before Call: R16<-R17, R17<-R16.
        Instruction::Mov(Fixed(128), Fixed(17)),
        Instruction::Mov(Fixed(129), Fixed(16)),
        Instruction::Mov(Fixed(16), Fixed(128)),
        Instruction::Mov(Fixed(17), Fixed(129)),
        Instruction::Call(function),
        // Negative twin: R128 is read immediately after, so staging MUST remain intact.
        Instruction::Mov(Fixed(128), Fixed(16)),
        Instruction::Mov(Fixed(17), Fixed(128)),
        Instruction::Add(Fixed(18), Fixed(128)),
        Instruction::Return,
    ];

    let (_startup, compacted) = Tape::compact_code(code);
    assert_eq!(
        compacted,
        vec![
            Instruction::Label(function),
            // R18<-R17 must execute before R17<-R16; R16<-R16 is dropped; zero R128..R130 used.
            Instruction::Mov(Fixed(18), Fixed(17)),
            Instruction::Mov(Fixed(17), Fixed(16)),
            Instruction::Label(next_block),
            // Swap broken using only R128 (3 moves instead of 4, R129 freed).
            Instruction::Mov(Fixed(128), Fixed(16)),
            Instruction::Mov(Fixed(16), Fixed(17)),
            Instruction::Mov(Fixed(17), Fixed(128)),
            Instruction::Call(function),
            // Negative twin untouched because R128 is read by Add(R18, R128).
            Instruction::Mov(Fixed(128), Fixed(16)),
            Instruction::Mov(Fixed(17), Fixed(128)),
            Instruction::Add(Fixed(18), Fixed(128)),
            Instruction::Return,
        ]
    );
}

#[test]
fn compact_code_pools_into_unused_high_registers_and_respects_runtime_helper_returns() {
    use super::AlphaRuntimeHelper;
    let machine_id = MachineId::new(4).expect("valid machine id");
    let function = Label::Function(machine_id);
    let helper = Label::RuntimeHelper(AlphaRuntimeHelper::BitwiseAnd);

    let mut code = vec![
        Instruction::Label(function),
        // Keep R128 actively used so dynamic pooling must skip R128 and allocate R129+.
        Instruction::Mov(Fixed(128), Fixed(16)),
        Instruction::Add(Fixed(17), Fixed(128)),
    ];
    // Emit 100 distinct hot constants (each twice) so pooling exceeds the 96 slots in R32..R127.
    for value in 100u64..200u64 {
        code.push(Instruction::Imm(Fixed(16), value));
        code.push(Instruction::Add(Fixed(17), Fixed(16)));
        code.push(Instruction::Imm(Fixed(16), value));
        code.push(Instruction::Add(Fixed(17), Fixed(16)));
    }
    // Bounded multi-instruction deadness fold: R4 is overwritten 2 instructions later.
    code.extend([
        Instruction::Imm(Fixed(4), 100),
        Instruction::Add(Fixed(17), Fixed(4)),
        Instruction::Add(Fixed(18), Fixed(19)),
        Instruction::Imm(Fixed(4), 1),
        Instruction::Return,
        // Runtime helper returning value in R3: MUST NOT fold Imm(R3, 100) across Return!
        Instruction::Label(helper),
        Instruction::Imm(Fixed(3), 100),
        Instruction::Add(Fixed(9), Fixed(3)),
        Instruction::Return,
    ]);

    let (startup, compacted) = Tape::compact_code(code);
    assert_eq!(startup.len(), 100);
    // R128 must NEVER be assigned to the constant pool because the program uses R128.
    assert!(
        !startup
            .iter()
            .any(|inst| matches!(inst, Instruction::Imm(Fixed(128), _)))
    );
    // At least 4 constants spill cleanly into R129..=R132.
    assert!(
        startup
            .iter()
            .any(|inst| matches!(inst, Instruction::Imm(Fixed(129), _)))
    );
    assert!(
        startup
            .iter()
            .any(|inst| matches!(inst, Instruction::Imm(Fixed(132), _)))
    );
    // Multi-instruction deadness fold eliminated `Mov(R4, const_reg)` before `Add(R17, const_reg)`.
    let const_100 = startup
        .iter()
        .find_map(|inst| {
            if let Instruction::Imm(reg, 100) = *inst {
                Some(reg)
            } else {
                None
            }
        })
        .expect("100 should be pooled");
    assert!(compacted.contains(&Instruction::Add(Fixed(17), const_100)));
    // Inside the runtime helper, R3 must still be materialized before Return.
    let helper_pos = compacted
        .iter()
        .position(|inst| *inst == Instruction::Label(helper))
        .expect("helper label present");
    assert_eq!(
        compacted[helper_pos + 1..=helper_pos + 3],
        [
            Instruction::Mov(Fixed(3), const_100),
            Instruction::Add(Fixed(9), Fixed(3)),
            Instruction::Return,
        ]
    );
}

#[test]
fn compact_code_forwards_three_instruction_dead_scratch_alu_sequences() {
    let machine_id = MachineId::new(5).expect("valid machine id");
    let function = Label::Function(machine_id);
    let code = vec![
        Instruction::Label(function),
        // 1. In-place left (`dst == left`): 3 -> 1 instruction.
        Instruction::Mov(Fixed(3), Fixed(16)),
        Instruction::Add(Fixed(3), Fixed(17)),
        Instruction::Mov(Fixed(16), Fixed(3)),
        // 2. Commutative in-place right (`dst == right` on ADD): 3 -> 1 instruction.
        Instruction::Mov(Fixed(3), Fixed(17)),
        Instruction::Add(Fixed(3), Fixed(16)),
        Instruction::Mov(Fixed(16), Fixed(3)),
        // 3. Three distinct registers (`SUB`): 3 -> 2 instructions.
        Instruction::Mov(Fixed(3), Fixed(17)),
        Instruction::Sub(Fixed(3), Fixed(18)),
        Instruction::Mov(Fixed(16), Fixed(3)),
        // 4. Non-commutative with `dst == right` (`SUB`): MUST NOT fold!
        Instruction::Mov(Fixed(3), Fixed(17)),
        Instruction::Sub(Fixed(3), Fixed(16)),
        Instruction::Mov(Fixed(16), Fixed(3)),
        // 5. `Imm(R3, K); Sub(R3, src); Mov(dst, R3)` (`dst != src`): 3 -> 2 instructions.
        Instruction::Imm(Fixed(3), 1),
        Instruction::Sub(Fixed(3), Fixed(17)),
        Instruction::Mov(Fixed(16), Fixed(3)),
        // 6. Self-add (`Mov(R3, R16); Add(R3, R3); Mov(R16, R3)`): 3 -> 1 instruction.
        Instruction::Mov(Fixed(3), Fixed(16)),
        Instruction::Add(Fixed(3), Fixed(3)),
        Instruction::Mov(Fixed(16), Fixed(3)),
        Instruction::Return,
    ];

    let (_startup, compacted) = Tape::compact_code(code);
    assert_eq!(
        compacted,
        vec![
            Instruction::Label(function),
            Instruction::Add(Fixed(16), Fixed(17)),
            Instruction::Add(Fixed(16), Fixed(17)),
            Instruction::Mov(Fixed(16), Fixed(17)),
            Instruction::Sub(Fixed(16), Fixed(18)),
            Instruction::Mov(Fixed(3), Fixed(17)),
            Instruction::Sub(Fixed(3), Fixed(16)),
            Instruction::Mov(Fixed(16), Fixed(3)),
            Instruction::Imm(Fixed(16), 1),
            Instruction::Sub(Fixed(16), Fixed(17)),
            Instruction::Add(Fixed(16), Fixed(16)),
            Instruction::Return,
        ]
    );
}

#[test]
fn compact_code_folds_identities_imm_stride_load_alu_and_halt() {
    let machine_id = MachineId::new(6).expect("valid machine id");
    let function = Label::Function(machine_id);
    let code = vec![
        Instruction::Label(function),
        // 1. `Imm(R16, 40); Add(R16, R2); Sub(R16, R2); Add(R16, R2)` -> `Imm(R16, 48)`.
        Instruction::Imm(Fixed(16), 40),
        Instruction::Add(Fixed(16), super::STRIDE),
        Instruction::Sub(Fixed(16), super::STRIDE),
        Instruction::Add(Fixed(16), super::STRIDE),
        // 2. Dead-scratch identities: `+0`, `-0`, `*1`, `/1` elided; `*0`, `%1` -> `Imm(dst, 0)`.
        Instruction::Imm(Fixed(3), 0),
        Instruction::Add(Fixed(16), Fixed(3)),
        Instruction::Imm(Fixed(3), 0),
        Instruction::Sub(Fixed(16), Fixed(3)),
        Instruction::Imm(Fixed(3), 1),
        Instruction::Mul(Fixed(16), Fixed(3)),
        Instruction::Imm(Fixed(3), 1),
        Instruction::Div(Fixed(16), Fixed(3)),
        Instruction::Imm(Fixed(3), 0),
        Instruction::Mul(Fixed(17), Fixed(3)),
        Instruction::Imm(Fixed(3), 1),
        Instruction::Mod(Fixed(18), Fixed(3)),
        // 3. `Load(R3, R16); Add(R3, R17); Mov(R19, R3)` -> `Load(R19, R16); Add(R19, R17)`.
        Instruction::Load(Fixed(3), Fixed(16)),
        Instruction::Add(Fixed(3), Fixed(17)),
        Instruction::Mov(Fixed(19), Fixed(3)),
        // 4. Pooled `0` folded into `Halt`.
        Instruction::Imm(Fixed(3), 0),
        Instruction::Halt(Fixed(3)),
    ];

    let (startup, compacted) = Tape::compact_code(code);
    // `0` appears 3 times (`Mul` -> `Imm(17, 0)`, `Mod` -> `Imm(18, 0)`, `Imm(3, 0); Halt(3)`),
    // so it is pooled into `R32` and folded directly into `Halt(R32)`.
    assert_eq!(startup, vec![Instruction::Imm(Fixed(32), 0)]);
    assert_eq!(
        compacted,
        vec![
            Instruction::Label(function),
            Instruction::Imm(Fixed(16), 48),
            Instruction::Mov(Fixed(17), Fixed(32)),
            Instruction::Mov(Fixed(18), Fixed(32)),
            Instruction::Load(Fixed(19), Fixed(16)),
            Instruction::Add(Fixed(19), Fixed(17)),
            Instruction::Halt(Fixed(32)),
        ]
    );
}

#[test]
fn compact_code_preserves_copy_when_forwarding_self_alu_to_distinct_target() {
    let machine_id = MachineId::new(7).expect("valid machine id");
    let function = Label::Function(machine_id);
    let code = vec![
        Instruction::Label(function),
        // `target != left` with `op_src == scratch`: `R17 = R16 + R16` must initialize `R17`
        // from `R16` before doubling, never emitting a bare `Add(R17, R16)`.
        Instruction::Mov(Fixed(3), Fixed(16)),
        Instruction::Add(Fixed(3), Fixed(3)),
        Instruction::Mov(Fixed(17), Fixed(3)),
        // Same for commutative self-multiply: `R18 = R16 * R16`.
        Instruction::Mov(Fixed(3), Fixed(16)),
        Instruction::Mul(Fixed(3), Fixed(3)),
        Instruction::Mov(Fixed(18), Fixed(3)),
        // And non-commutative self-subtract: `R19 = R16 - R16`.
        Instruction::Mov(Fixed(3), Fixed(16)),
        Instruction::Sub(Fixed(3), Fixed(3)),
        Instruction::Mov(Fixed(19), Fixed(3)),
        Instruction::Return,
    ];

    let (_startup, compacted) = Tape::compact_code(code);
    assert_eq!(
        compacted,
        vec![
            Instruction::Label(function),
            Instruction::Mov(Fixed(17), Fixed(16)),
            Instruction::Add(Fixed(17), Fixed(17)),
            Instruction::Mov(Fixed(18), Fixed(16)),
            Instruction::Mul(Fixed(18), Fixed(18)),
            Instruction::Mov(Fixed(19), Fixed(16)),
            Instruction::Sub(Fixed(19), Fixed(19)),
            Instruction::Return,
        ]
    );
}
