//! Check each direct path from a System V entry to a joined byte difference.
//! Only acyclic prefixes with a fixed spill frame are admitted here.
use super::{Flow, stack_slot};
use iced_x86::{Code, FlowControl, Instruction, Mnemonic, OpKind, Register};

#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
enum Value {
    #[default]
    Unknown,
    Width,
    Stride,
    Row(u8),
    Descriptor,
    Data,
    Length,
    Zero,
    Difference(u8),
}
use Value::*;

struct State {
    registers: [Value; 16],
    slots: Vec<Value>,
}

impl State {
    fn entry(size: u64) -> Self {
        assert!((8..=4096).contains(&size) && size.is_multiple_of(8));
        let mut state = Self {
            registers: [Unknown; 16],
            slots: vec![Unknown; size as usize / 8],
        };
        for (register, value) in [
            (Register::RDI, Width),
            (Register::RSI, Stride),
            (Register::RDX, Row(0)),
            (Register::RCX, Descriptor),
        ] {
            state.registers[register.number()] = value;
        }
        state
    }
    fn read(&self, register: Register) -> Value {
        assert!(register.is_gpr64());
        self.registers[register.number()]
    }
    fn operand(&self, row: Instruction) -> Value {
        if row.op1_kind() == OpKind::Register {
            return self.read(row.op1_register());
        }
        assert_eq!(row.op1_kind(), OpKind::Memory);
        if row.memory_base() == Register::RSP {
            return self.slots[stack_slot(row, row.code()) as usize / 8];
        }
        assert_eq!(row.memory_index(), Register::None);
        assert_eq!(self.read(row.memory_base()), Descriptor);
        match row.memory_displacement64() {
            0 => Data,
            8 => Length,
            _ => panic!("unexpected descriptor field"),
        }
    }
    fn apply(&mut self, row: Instruction) {
        if row.mnemonic() == Mnemonic::Nop {
            return;
        }
        assert!(!row.has_segment_prefix());
        let destination = row.op0_register();
        let code = row.code();
        if matches!(code, Code::Cmp_rm64_r64 | Code::Cmp_r64_rm64) {
            return;
        }
        if code == Code::Mov_rm64_r64 && row.op0_kind() == OpKind::Memory {
            let slot = stack_slot(row, Code::Mov_rm64_r64) as usize / 8;
            self.slots[slot] = self.read(row.op1_register());
            return;
        }
        let result = if matches!(code, Code::Mov_rm64_r64 | Code::Mov_r64_rm64) {
            self.operand(row)
        } else if code == Code::Lea_r64_m {
            assert_eq!(row.memory_index_scale(), 1);
            assert_eq!(row.memory_displacement64(), 0);
            match (self.read(row.memory_base()), self.read(row.memory_index())) {
                (Row(lane), Stride) | (Stride, Row(lane)) => Row(lane.checked_add(1).unwrap()),
                _ => Unknown,
            }
        } else if matches!(code, Code::Sub_rm64_r64 | Code::Sub_r64_rm64) {
            match (self.read(destination), self.operand(row)) {
                (Row(lane), Width) => Difference(lane),
                _ => Unknown,
            }
        } else if code == Code::Xor_rm32_r32 && destination == row.op1_register() {
            Zero
        } else if matches!(code, Code::Mov_r32_imm32 | Code::Movzx_r32_rm8) {
            Unknown
        } else {
            panic!("unsupported address instruction {code:?}")
        };
        assert_eq!(row.op0_kind(), OpKind::Register);
        assert_ne!(destination.full_register(), Register::RSP);
        self.registers[destination.number()] = result;
    }
    fn address(&self, row: Instruction, index: Value) {
        assert!(!row.has_segment_prefix());
        assert_eq!(self.read(row.memory_base()), Data, "wrong byte base");
        assert_eq!(self.read(row.memory_index()), index, "wrong byte index");
    }
}

impl Flow<'_> {
    // Walk backwards so unrelated error exits need no instruction model.
    // Bound both the path length and the number of forks. Refuse cycles.
    pub(super) fn addresses(
        &self,
        first: usize,
        byte: usize,
        guard: usize,
        alternate: Option<usize>,
        lane: u8,
    ) {
        assert_eq!(alternate.is_some(), lane != 0);
        let frame = (0..guard)
            .rev()
            .find(|&position| {
                let row = self.rows[position];
                matches!(row.code(), Code::Sub_rm64_imm32 | Code::Sub_rm64_imm8)
                    && row.op0_register() == Register::RSP
            })
            .expect("missing index frame");
        for (offset, register) in [
            Register::RBX,
            Register::RBP,
            Register::R12,
            Register::R13,
            Register::R14,
            Register::R15,
        ]
        .into_iter()
        .enumerate()
        {
            let push = self.prior(frame - offset);
            assert_eq!(push.code(), Code::Push_r64);
            assert_eq!(push.op0_register(), register);
        }
        assert!(self.rows[frame - 6].ip().is_multiple_of(16));
        let mut pending = vec![vec![first]];
        // Per index, record primary fallback, bounds fallback and byte load.
        let mut outcomes = 0;
        let mut paths = 0;
        while let Some(mut path) = pending.pop() {
            loop {
                let cursor = *path.last().unwrap();
                assert!(
                    cursor > frame && path.len() <= 256 && pending.len() <= 128,
                    "unsupported index path"
                );
                let target = self.rows[cursor].ip();
                let start = self.branches.partition_point(|edge| edge.0 < target);
                let end = self.branches.partition_point(|edge| edge.0 <= target);
                if cursor == frame + 1 {
                    assert_eq!(start, end);
                    break;
                }
                let previous = cursor - 1;
                let fallthrough = matches!(
                    self.rows[previous].flow_control(),
                    FlowControl::Next | FlowControl::ConditionalBranch
                );
                let mut predecessors = fallthrough
                    .then_some(previous)
                    .into_iter()
                    .chain(self.branches[start..end].iter().map(|edge| edge.1));
                let before = predecessors.next().expect("missing address predecessor");
                for other in predecessors {
                    assert!(pending.len() < 128);
                    let mut fork = path.clone();
                    fork.push(other);
                    pending.push(fork);
                }
                assert!(!path.contains(&before), "cyclic index path");
                path.push(before);
            }
            paths += 1;
            assert!(paths <= 128, "too many index paths");
            let mut state = State::entry(self.rows[frame].immediate(1));
            let mut index = None;
            let mut taken = None;
            let mut loaded = false;
            let mut bounds_fallback = None;
            for pair in path.windows(2).rev() {
                let [next, position] = [pair[0], pair[1]];
                let row = self.rows[position];
                match row.flow_control() {
                    FlowControl::Next => {
                        if position == byte {
                            state.address(row, index.unwrap());
                            loaded = true;
                        }
                        state.apply(row);
                    }
                    FlowControl::UnconditionalBranch => (),
                    FlowControl::ConditionalBranch => {
                        let branch = next != position + 1;
                        assert_ne!(row.near_branch_target(), row.next_ip());
                        let compare = self.prior(position);
                        if position == guard {
                            assert_eq!(state.read(compare.op0_register()), Row(0));
                            assert_eq!(state.operand(compare), Width);
                            taken = Some(branch);
                            if lane == 0 {
                                index = Some(Difference(0))
                            }
                        } else if Some(position) == alternate {
                            assert_eq!(taken, Some(true));
                            assert_eq!(state.read(compare.op0_register()), index.unwrap());
                            assert_eq!(state.operand(compare), Length);
                            bounds_fallback = Some(branch);
                        } else if lane != 0
                            && compare.code() == Code::Cmp_rm64_r64
                            && compare.op0_kind() == OpKind::Register
                            && state.read(compare.op0_register()) == Row(lane)
                            && state.operand(compare) == Width
                        {
                            assert!(matches!(row.code(), Code::Jae_rel32_64 | Code::Jae_rel8_64));
                            assert!(
                                index
                                    .replace(if branch { Difference(lane) } else { Zero })
                                    .is_none()
                            );
                        }
                    }
                    FlowControl::IndirectBranch
                    | FlowControl::Return
                    | FlowControl::Call
                    | FlowControl::IndirectCall
                    | FlowControl::Interrupt
                    | FlowControl::XbeginXabortXend
                    | FlowControl::Exception => panic!("unsupported index control flow"),
                }
            }
            state.address(self.rows[first], Row(lane));
            let entered = taken.expect("bypassed index guard");
            assert_eq!(bounds_fallback.is_some(), entered && alternate.is_some());
            assert_eq!(loaded, entered && !bounds_fallback.unwrap_or(false));
            let outcome = if loaded { 2 } else { u8::from(entered) };
            outcomes |= 1 << (outcome + if index.unwrap() == Zero { 3 } else { 0 });
        }
        assert_eq!(
            outcomes,
            if lane == 0 { 0b101 } else { 0b111111 },
            "missing index path"
        );
    }
}
