// Support for `image::index`: symbolically tracks System V ABI arguments,
// stack spills, and byte-view descriptors from function prologue to indexed
// byte loads and loop headers.
#[path = "address/invariant.rs"]
mod invariant;
#[path = "address/stores.rs"]
mod stores;
use super::{Flow, stack_slot};
use iced_x86::{Code, FlowControl, Instruction, Mnemonic, OpKind, Register};

#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
enum Value {
    #[default]
    Unknown,
    Width,
    ParameterIndex, // Entry `rdi` index for masked word-array updates
    Masked,         // Freshly masked word, cleared after a store or re-read
    Adjacent(u8),   // `Row(lane) + Width`
    Sum(u8, u8),    // `(formal_bitmask, constant_offset)` inside loop address checks
    Stride,
    Row(u8),    // `base + lane * Stride`
    Descriptor, // Pointer to `{ data, length }` byte-view descriptor
    Data,       // Loaded `[Descriptor + 0]`
    Length,     // Loaded `[Descriptor + 8]`
    Zero,
    Difference(u8), // `Row(lane) - Width`
}
use Value::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct State {
    registers: [Value; 16],      // Indexed by `Register::number()` (x86-64 GPRs)
    slots: Vec<Value>,           // Local stack frame slots (`frame_bytes / 8`)
    allow_stack_arguments: bool, // True for loops/masked functions that read caller stack args
    stack_descriptor: Option<usize>, // Stack-slot index holding `Descriptor` when passed on stack
}

impl State {
    fn entry(size: u64) -> Self {
        assert!((8..=4096).contains(&size) && size.is_multiple_of(8));
        let mut state = Self {
            registers: [Unknown; 16],
            stack_descriptor: None,
            allow_stack_arguments: false,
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
            let slot = stack_slot(row, row.code()) as usize / 8;
            if Some(slot) == self.stack_descriptor {
                return Descriptor;
            }
            if self.allow_stack_arguments
                && (self.slots.len() + 7..=self.slots.len() + 11).contains(&slot)
            {
                return Unknown;
            }
            return self.slots[slot];
        }
        assert_eq!(row.memory_index(), Register::None);
        if self.read(row.memory_base()) != Descriptor {
            assert!(
                self.allow_stack_arguments
                    && self.read(row.memory_base()) == Unknown
                    && row.memory_displacement64() == 8,
                "unexpected descriptor base"
            );
            return Unknown;
        }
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
            if row.memory_index() == Register::None {
                assert!(self.allow_stack_arguments);
                let result = match (self.read(row.memory_base()), row.memory_displacement64()) {
                    (Sum(terms, 0), 1) => Sum(terms, 1),
                    _ => Unknown,
                };
                assert_ne!(destination, Register::RSP);
                self.registers[destination.number()] = result;
                return;
            }
            assert_eq!(row.memory_displacement64(), 0);
            match (self.read(row.memory_base()), self.read(row.memory_index())) {
                (Sum(first, offset), Sum(second, increment)) if first & second == 0 => {
                    Sum(first | second, offset.checked_add(increment).unwrap())
                }
                (Row(lane), Width) | (Width, Row(lane)) => Adjacent(lane),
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
            assert!(
                self.allow_stack_arguments && code == Code::Mov_r32_rm32,
                "unsupported address instruction {code:?}"
            );
            Unknown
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
    pub(super) fn masked_address(
        &self,
        position: usize,
        scalars: u8,
        update: super::Update,
        end: u64,
    ) {
        let frame = self.frame(position);
        let mut state = State::entry(self.rows[frame].immediate(1));
        state.registers.fill(Unknown);
        state.allow_stack_arguments = true;
        state.registers[Register::RDI.number()] = ParameterIndex;
        let registers = [
            Register::RDI,
            Register::RSI,
            Register::RDX,
            Register::RCX,
            Register::R8,
            Register::R9,
        ];
        let slot = usize::from(scalars);
        assert!(slot > 0);
        if let Some(register) = registers.get(slot) {
            state.registers[register.number()] = Descriptor;
        } else {
            // Six preserved registers and the return address precede stack arguments.
            state.stack_descriptor = Some(state.slots.len() + 7 + slot - registers.len());
        }
        self.guarded_store(frame, position, &state, update, end);
    }
    fn frame(&self, first: usize) -> usize {
        let frame = (0..first)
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
        frame
    }
    fn prefixes(&self, first: usize, mut visit: impl FnMut(State, &[usize])) {
        let frame = self.frame(first);
        let mut pending = vec![vec![first]];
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
            visit(State::entry(self.rows[frame].immediate(1)), &path);
        }
    }
    pub(super) fn direct(&mut self, first: usize, second: usize, inputs: super::Inputs) {
        match inputs {
            super::Inputs::Row { lane } => {
                self.prefixes(first.max(second), |mut state, path| {
                    assert!(path.contains(&first) && path.contains(&second));
                    for &position in path.iter().rev() {
                        let row = self.rows[position];
                        if position == first {
                            state.address(row, Adjacent(lane))
                        }
                        if position == second {
                            state.address(row, Row(lane))
                        }
                        if row.flow_control() == FlowControl::Next {
                            state.apply(row)
                        }
                    }
                });
            }
            super::Inputs::Loop { scalars, terms } => {
                self.loop_addresses(first, second, scalars, terms)
            }
            super::Inputs::Joined { .. } => panic!("expected direct inputs"),
        }
    }
    fn loop_addresses(&mut self, first: usize, second: usize, scalars: u8, terms: u8) {
        let frame = self.frame(first.min(second));
        let mut state = State::entry(self.rows[frame].immediate(1));
        state.allow_stack_arguments = true;
        state.registers.fill(Unknown);
        for (slot, register) in [
            Register::RDI,
            Register::RSI,
            Register::RDX,
            Register::RCX,
            Register::R8,
            Register::R9,
        ]
        .into_iter()
        .enumerate()
        {
            state.registers[register.number()] = if slot == usize::from(scalars) {
                Descriptor
            } else {
                Sum(1 << slot, 0)
            };
        }
        // The descriptor follows the scalar arguments. Stack arguments start
        // above six saved registers and the return address.
        state.stack_descriptor = scalars
            .checked_sub(6)
            .map(|extra| state.slots.len() + 7 + usize::from(extra));
        assert!(first.max(second) - frame <= 256);
        let mut position = frame + 1;
        let mut header = None;
        let mut guarded = false;
        let end = first.max(second);
        while position <= end {
            let row = self.rows[position];
            let start = self.branches.partition_point(|edge| edge.0 < row.ip());
            let stop = self.branches.partition_point(|edge| edge.0 <= row.ip());
            let mut incoming = self.branches[start..stop].iter().map(|edge| edge.1);
            // Only the forward jump initializes the loop. The invariant includes all back edges.
            if header == Some(position) {
                assert!(incoming.next().unwrap() < position);
                assert!(
                    incoming.all(|source| source > end),
                    "unexpected forward entry at loop header"
                );
            } else {
                assert_eq!(start, stop, "unexpected entry into loop prefix");
            }
            if position == first || position == second {
                assert!(guarded);
                state.address(row, Sum(terms, u8::from(position == first)));
            }
            match row.flow_control() {
                FlowControl::UnconditionalBranch => {
                    let target = self
                        .rows
                        .binary_search_by_key(&row.near_branch_target(), Instruction::ip)
                        .unwrap();
                    assert!(target > position && target < first.min(second));
                    assert!(header.replace(target).is_none());
                    state = self.invariant(position, target, &state);
                    position = target;
                    continue;
                }
                FlowControl::ConditionalBranch => {
                    assert!(row.near_branch_target() > self.rows[end].ip());
                    if !guarded {
                        assert!(header.is_some());
                        assert!(matches!(row.code(), Code::Jae_rel32_64 | Code::Jae_rel8_64));
                        let compare = self.prior(position);
                        assert!(matches!(
                            compare.code(),
                            Code::Cmp_rm64_r64 | Code::Cmp_r64_rm64
                        ));
                        assert_eq!(state.read(compare.op0_register()), Sum(1 << 4, 1));
                        assert_eq!(state.operand(compare), Sum(1 << 3, 0));
                        guarded = true;
                    }
                }
                FlowControl::Next => state.apply(row),
                FlowControl::IndirectBranch
                | FlowControl::Return
                | FlowControl::Call
                | FlowControl::IndirectCall
                | FlowControl::Interrupt
                | FlowControl::XbeginXabortXend
                | FlowControl::Exception => panic!("unsupported loop prefix"),
            }
            position += 1;
        }
    }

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
        let mut outcomes = 0;
        self.prefixes(first, |mut state, path| {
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
        });
        assert_eq!(
            outcomes,
            if lane == 0 { 0b101 } else { 0b111111 },
            "missing index path"
        );
    }
}

#[test]
fn byte_loop_addresses_require_guard_and_exact_arguments() {
    let code = [
        0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x55, 0x53, 0x48, 0x83, 0xec, 24, 0x4d,
        0x8b, 0x09, // data from descriptor in r9
        0xeb, 1, 0x90, // jump to loop header
        0x4d, 0x8d, 0x50, 1, // r10 = cursor + 1
        0x49, 0x39, 0xca, 0x73, 23, // unsigned limit
        0x4a, 0x8d, 0x04, 0x17, // rax = first row + r10
        0x41, 0x0f, 0xb6, 0x04, 0x01, // first byte
        0x4a, 0x8d, 0x14, 0x07, // rdx = first row + cursor
        0x41, 0x0f, 0xb6, 0x14, 0x11, // second byte
        0x4d, 0x89, 0xd0, 0xeb, 0xe0, 0xc3, // advance and repeat
    ];
    let check = |bytes: &[u8]| {
        let rows: Vec<_> = iced_x86::Decoder::new(64, bytes, iced_x86::DecoderOptions::NONE)
            .into_iter()
            .collect();
        Flow::new(&rows).loop_addresses(14, 16, 5, 17);
    };
    check(&code);
    let mut indirect = code.to_vec();
    indirect.splice(52..53, [0xff, 0xe0]); // indirect jump on apparent exit
    assert!(std::panic::catch_unwind(|| check(&indirect)).is_err());
    // The first return restores the correct row before corrupting
    // its saved copy. Only a subsequent return exposes the bad row.
    let mut delayed = code.to_vec();
    delayed[28] += 6;
    delayed[51] -= 6;
    delayed.splice(50..50, [0x4c, 0x89, 0xdf, 0x49, 0x89, 0xfb]); // rdi = r11, r11 = rdi
    delayed.splice(17..17, [0x49, 0x89, 0xfb]); // save rdi in r11
    let repeat = |bytes: &[u8]| {
        let rows: Vec<_> = iced_x86::Decoder::new(64, bytes, iced_x86::DecoderOptions::NONE)
            .into_iter()
            .collect();
        Flow::new(&rows).loop_addresses(15, 17, 5, 17);
    };
    repeat(&delayed);
    delayed[58] = 0xf3; // r11 = rsi
    assert!(std::panic::catch_unwind(|| repeat(&delayed)).is_err());
    for (position, change) in [
        (16, 8),
        (23, 2),
        (26, 0xc2),
        (27, 0x72),
        (32, 0x16),
        (37, 0x02),
        (41, 0x06),
        (46, 0x01),
        (49, 0xd8),
        (51, 0xe1),
        (27, 0xeb),
    ] {
        let mut changed = code;
        changed[position] = change;
        assert!(
            std::panic::catch_unwind(|| check(&changed)).is_err(),
            "accepted mutation at {position}"
        );
    }
}
