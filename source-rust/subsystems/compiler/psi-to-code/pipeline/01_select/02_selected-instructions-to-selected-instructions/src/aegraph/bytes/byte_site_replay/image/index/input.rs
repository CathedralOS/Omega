// Support for `image::index`: walks x86-64 register copies and fixed stack
// spill slots backwards across direct edges and calls to find the byte loads
// and guarded fallback constants feeding an index subtraction.
use super::{Flow, Inputs, stack_slot};
use iced_x86::{Code, FlowControl, InstructionInfoFactory, OpAccess, OpKind, Register};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Location {
    Register(Register), // Live 64-bit GPR
    Slot(u64),          // Fixed `rsp + offset` spill slot
}

fn writes(access: OpAccess) -> bool {
    !matches!(
        access,
        OpAccess::Read | OpAccess::CondRead | OpAccess::NoMemAccess
    )
}

impl Flow<'_> {
    fn origin(&self, position: usize, location: Location) -> usize {
        let [origin]: [usize; 1] = self
            .origins(position, location)
            .try_into()
            .expect("expected one index producer");
        origin
    }
    fn origins(&self, position: usize, location: Location) -> Vec<usize> {
        let mut pending = vec![(position, location)];
        let mut visited = vec![None; self.rows.len()];
        let mut factory = InstructionInfoFactory::new();
        let mut origins = Vec::new();
        while let Some((cursor, location)) = pending.pop() {
            if let Some(previous) = visited[cursor].replace(location) {
                assert_eq!(previous, location, "ambiguous index transfer");
                continue;
            }
            let target = self.rows[cursor].ip();
            let start = self.branches.partition_point(|edge| edge.0 < target);
            let end = self.branches.partition_point(|edge| edge.0 <= target);
            let previous = cursor.checked_sub(1).filter(|&before| {
                matches!(
                    self.rows[before].flow_control(),
                    FlowControl::Next | FlowControl::ConditionalBranch | FlowControl::Call
                )
            });
            // A jump stub immediately after another jump has no fallthrough.
            // Only exclude it when no direct edge or call enters the stub.
            if start == end
                && cursor > 0
                && self.rows[cursor - 1].flow_control() == FlowControl::UnconditionalBranch
                && self.rows[cursor].flow_control() == FlowControl::UnconditionalBranch
                && !self.rows.iter().any(|row| {
                    row.flow_control() == FlowControl::Call && row.near_branch_target() == target
                })
            {
                continue;
            }
            assert!(
                previous.is_some() || end > start,
                "no incoming index source at {target:x}"
            );
            for before in previous
                .into_iter()
                .chain(self.branches[start..end].iter().map(|edge| edge.1))
            {
                let row = self.rows[before];
                if row.flow_control() == FlowControl::Call {
                    if let Location::Register(register) = location {
                        assert!(
                            matches!(
                                register,
                                Register::RBX
                                    | Register::RBP
                                    | Register::R12
                                    | Register::R13
                                    | Register::R14
                                    | Register::R15
                            ),
                            "volatile index across call"
                        );
                    }
                    pending.push((before, location));
                    continue;
                }
                let info = factory.info(&row);
                let written = |register| {
                    info.used_registers().iter().any(|usage| {
                        usage.register().full_register() == register && writes(usage.access())
                    })
                };
                let source = match location {
                    Location::Register(register) if written(register) => {
                        assert!(!row.has_segment_prefix());
                        if (row.code() == Code::Mov_rm64_r64 && row.op0_register() == register)
                            || (row.code() == Code::Mov_r64_rm64
                                && row.op1_kind() == OpKind::Register)
                        {
                            Location::Register(row.op1_register())
                        } else if row.code() == Code::Mov_r64_rm64 {
                            Location::Slot(stack_slot(row, Code::Mov_r64_rm64))
                        } else {
                            if !origins.contains(&before) {
                                origins.push(before);
                            }
                            continue;
                        }
                    }
                    Location::Register(_) => location,
                    Location::Slot(slot) => {
                        assert!(!written(Register::RSP), "stack movement across index spill");
                        let mut source = location;
                        for access in info.used_memory() {
                            if !writes(access.access())
                                || access.base().full_register() != Register::RSP
                            {
                                continue;
                            }
                            assert_eq!(access.index(), Register::None);
                            let size = access.memory_size().size() as u64;
                            assert!(size > 0);
                            if access.displacement() < slot + 8
                                && access.displacement().checked_add(size).unwrap() > slot
                            {
                                assert!(!row.has_segment_prefix());
                                assert_eq!(stack_slot(row, Code::Mov_rm64_r64), slot);
                                source = Location::Register(row.op1_register());
                            }
                        }
                        source
                    }
                };
                pending.push((before, source));
            }
        }
        origins
    }

    pub(super) fn difference(
        &mut self,
        position: usize,
        register: Register,
        parameter: Inputs,
    ) -> usize {
        let source = self.origin(position, Location::Register(register));
        let subtract = self.rows[source];
        assert!(
            matches!(subtract.code(), Code::Sub_rm64_r64 | Code::Sub_r64_rm64)
                && subtract.op0_kind() == OpKind::Register,
            "expected difference at {:x}, got {:?}",
            subtract.ip(),
            subtract.code()
        );
        let left = subtract.op0_register();
        let right = if subtract.op1_kind() == OpKind::Register {
            assert_ne!(left, subtract.op1_register(), "self subtraction");
            Location::Register(subtract.op1_register())
        } else {
            Location::Slot(stack_slot(subtract, Code::Sub_r64_rm64))
        };
        let first = self.byte_input(source, Location::Register(left));
        let second = if let Inputs::Joined { fallback, lane } = parameter {
            let (byte, guard, alternate) = self.incoming_byte(source, right, fallback);
            self.addresses(first, byte, guard, alternate, lane);
            byte
        } else {
            let byte = self.byte_input(source, right);
            self.direct(first, byte, parameter);
            byte
        };
        assert_ne!(first, second, "aliased difference inputs");
        source
    }
    // A comparison sends the taken edge to the byte arm. An optional
    // second comparison can return to the constant on an out-of-range index.
    fn incoming_byte(
        &mut self,
        source: usize,
        right: Location,
        fallback: u32,
    ) -> (usize, usize, Option<usize>) {
        let mut origins = self.origins(source, right);
        origins.sort_unstable();
        let [constant, byte]: [usize; 2] =
            origins.try_into().expect("expected two incoming producers");
        let value = self.rows[constant];
        assert_eq!(value.code(), Code::Mov_r32_imm32);
        assert_eq!(value.immediate32(), fallback, "wrong parameter fallback");
        self.check_byte(byte, source);
        let mut guard_position = constant - 1;
        while self.rows[guard_position].mnemonic() == iced_x86::Mnemonic::Nop {
            assert!(
                self.branches
                    .binary_search_by_key(&self.rows[guard_position].ip(), |edge| edge.0)
                    .is_err(),
                "branch into guard padding"
            );
            guard_position -= 1;
        }
        let guard = self.rows[guard_position];
        assert!(
            matches!(guard.code(), Code::Jae_rel32_64 | Code::Jae_rel8_64),
            "wrong index guard"
        );
        assert_eq!(self.prior(guard_position).code(), Code::Cmp_rm64_r64);
        let start = self
            .rows
            .binary_search_by_key(&guard.near_branch_target(), iced_x86::Instruction::ip)
            .unwrap();
        assert!(start > constant && start <= byte);
        let mut alternate = None;
        for position in start..byte {
            let row = self.rows[position];
            if matches!(row.code(), Code::Jae_rel32_64 | Code::Jae_rel8_64) {
                assert_eq!(row.near_branch_target(), value.ip());
                assert!(alternate.replace(position).is_none());
                assert!(matches!(
                    self.prior(position).code(),
                    Code::Cmp_rm64_r64 | Code::Cmp_r64_rm64
                ));
            } else {
                assert_eq!(row.flow_control(), FlowControl::Next);
            }
        }
        let mut incoming = self
            .branches
            .iter()
            .filter(|(target, _)| *target == value.ip())
            .map(|edge| edge.1);
        assert_eq!(incoming.next(), alternate);
        assert!(incoming.next().is_none());
        for position in start..=byte {
            let mut entries = self
                .branches
                .iter()
                .filter(|edge| edge.0 == self.rows[position].ip())
                .map(|edge| edge.1);
            assert_eq!(
                entries.next(),
                (position == start).then_some(guard_position)
            );
            assert!(entries.next().is_none());
        }
        let save = |position: usize| {
            self.prior(position + 1);
            let store = self.rows[position + 1];
            assert_eq!(
                store.op1_register(),
                self.rows[position].op0_register().full_register()
            );
            stack_slot(store, Code::Mov_rm64_r64)
        };
        assert_eq!(save(constant), save(byte));
        self.prior(byte + 2);
        let join = self.rows[byte + 2];
        assert_eq!(join.flow_control(), FlowControl::UnconditionalBranch);
        let mut target = constant + 2;
        while self.rows[target].mnemonic() == iced_x86::Mnemonic::Nop {
            target += 1;
        }
        assert_eq!(
            join.near_branch_target(),
            self.rows[target].ip(),
            "wrong incoming edge"
        );
        let ordinal = self.joined.partition_point(|&(prior, _, _)| prior < source);
        if ordinal > 0 {
            let (_, prior_constant, prior_byte) = self.joined[ordinal - 1];
            assert!(
                prior_constant < constant && prior_byte < byte,
                "reused or reordered incoming index"
            );
        }
        if let Some(&(_, next_constant, next_byte)) = self.joined.get(ordinal) {
            assert!(
                constant < next_constant && byte < next_byte,
                "reused or reordered incoming index"
            );
        }
        self.joined.insert(ordinal, (source, constant, byte));
        (byte, guard_position, alternate)
    }
    fn byte_input(&self, source: usize, location: Location) -> usize {
        let position = self.origin(source, location);
        self.check_byte(position, source);
        position
    }
    fn check_byte(&self, position: usize, source: usize) {
        let byte = self.rows[position];
        assert_eq!(
            byte.code(),
            Code::Movzx_r32_rm8,
            "missing byte input at {:x}",
            self.rows[source].ip()
        );
        assert_eq!(byte.op1_kind(), OpKind::Memory);
        assert!(byte.memory_base().is_gpr64() && byte.memory_index().is_gpr64());
        assert_eq!(byte.memory_index_scale(), 1);
        assert_eq!(byte.memory_displacement64(), 0);
    }
}

#[test]
fn byte_difference_survives_only_preserved_registers_or_intact_slots() {
    let check = |bytes: &[u8], register| {
        let bytes = &super::direct_prefix(bytes);
        let rows: Vec<_> = iced_x86::Decoder::new(64, bytes, iced_x86::DecoderOptions::NONE)
            .into_iter()
            .collect();
        Flow::new(&rows).difference(rows.len() - 1, register, Inputs::Row { lane: 0 })
    };
    let mut code = vec![
        0x0f, 0xb6, 0x04, 0x32, // movzx eax,[rdx+rsi]
        0x0f, 0xb6, 0x1c, 0x0a, // movzx ebx,[rdx+rcx]
        0x48, 0x29, 0xc3, // sub rbx,rax
        0x48, 0x89, 0x5c, 0x24, 8, // save rbx
        0xe8, 0, 0, 0, 0, // call
        0x88, 0x44, 0x24, 16, // disjoint byte store
        0x48, 0x8b, 0x44, 0x24, 8, // restore rax
        0x90,
    ];
    assert_eq!(check(&code, Register::RBX), 13);
    assert_eq!(check(&code, Register::RAX), 13);
    assert!(std::panic::catch_unwind(|| check(&code, Register::RCX)).is_err());
    code[24] = 15;
    assert!(std::panic::catch_unwind(|| check(&code, Register::RAX)).is_err());
}

#[test]
fn byte_index_jump_stub_needs_an_incoming_edge() {
    let check = |code: &[u8]| {
        let rows: Vec<_> = iced_x86::Decoder::new(64, code, iced_x86::DecoderOptions::NONE)
            .into_iter()
            .collect();
        Flow::new(&rows).origin(3, Location::Register(Register::RAX))
    };
    let mut code = [0x31, 0xc0, 0xeb, 2, 0xeb, 0, 0x90];
    assert_eq!(check(&code), 0);
    code[2] = 0x74;
    assert_eq!(check(&code), 0);
    code[1] = 0xc9;
    assert!(std::panic::catch_unwind(|| check(&code)).is_err());
}

#[test]
fn byte_difference_requires_distinct_loads_after_copies() {
    let check = |code: &[u8]| {
        let code = &super::direct_prefix(code);
        let rows: Vec<_> = iced_x86::Decoder::new(64, code, iced_x86::DecoderOptions::NONE)
            .into_iter()
            .collect();
        Flow::new(&rows).difference(rows.len() - 1, Register::RAX, Inputs::Row { lane: 0 })
    };
    let mut code = [
        0x0f, 0xb6, 0x0c, 0x0a, 0x0f, 0xb6, 0x1c, 0x32, 0x48, 0x89, 0xc8, 0x48, 0x29, 0xd8, 0x90,
    ];
    assert_eq!(check(&code), 14);
    code[10] = 0xd8;
    assert!(std::panic::catch_unwind(|| check(&code)).is_err());
}

#[test]
fn byte_index_join_requires_two_producers_and_matching_guard() {
    let check = |bytes: &[u8]| {
        let rows: Vec<_> = iced_x86::Decoder::new(64, bytes, iced_x86::DecoderOptions::NONE)
            .into_iter()
            .collect();
        let mut flow = Flow::new(&rows);
        flow.difference(
            15,
            Register::RBX,
            Inputs::Joined {
                fallback: 128,
                lane: 0,
            },
        )
    };
    let code = [
        0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x55, 0x53, 0x48, 0x83, 0xec,
        24, // fixed frame
        0x48, 0x8b, 0x09, // descriptor data
        0x48, 0x39, 0xfa, // cmp rdx,rdi
        0x73, 23, // jae byte
        0xb8, 128, 0, 0, 0, 0x48, 0x89, 0x44, 0x24, 8, // fallback
        0x0f, 0xb6, 0x1c, 0x11, // joined path
        0x48, 0x8b, 0x44, 0x24, 8, 0x48, 0x29, 0xc3, 0xc3, 0x48, 0x89, 0xd6, 0x48, 0x29,
        0xfe, // rsi = row - width
        0x0f, 0xb6, 0x04, 0x31, // byte
        0x48, 0x89, 0x44, 0x24, 8, 0xeb, 0xe2,
    ];
    assert_eq!(check(&code), 14);
    for (position, change) in [
        (3, 0x72),
        (4, 10),
        (6, 127),
        (14, 16),
        (23, 16),
        (2, 0xf2),
        (18, 0x19),
        (30, 0xf6),
        (33, 0xd6),
        (35, 0xbe),
        (37, 0x72),
        (42, 16),
        (44, 0xea),
    ] {
        let mut changed = code;
        changed[17 + position] = change;
        assert!(
            std::panic::catch_unwind(|| check(&changed)).is_err(),
            "accepted mutation at {position}"
        );
    }
}
