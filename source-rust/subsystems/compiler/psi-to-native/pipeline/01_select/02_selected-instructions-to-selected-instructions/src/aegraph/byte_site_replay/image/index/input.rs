//! Follow copies and fixed stack slots backwards through direct edges.
//! Calls use the System V preserved registers and private spill slots.
//! This checks explicit stack writes, not stores through escaped pointers.
use super::{Flow, stack_slot};
use iced_x86::{Code, FlowControl, InstructionInfoFactory, OpAccess, OpKind, Register};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Location {
    Register(Register),
    Slot(u64),
}

fn writes(access: OpAccess) -> bool {
    !matches!(
        access,
        OpAccess::Read | OpAccess::CondRead | OpAccess::NoMemAccess
    )
}

impl Flow<'_> {
    fn origin(&self, position: usize, location: Location) -> usize {
        let mut pending = vec![(position, location)];
        let mut visited = vec![None; self.rows.len()];
        let mut factory = InstructionInfoFactory::new();
        let mut origin = None;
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
                            assert_eq!(
                                *origin.get_or_insert(before),
                                before,
                                "multiple index producers"
                            );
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
        origin.expect("no index producer")
    }

    pub(super) fn difference(&self, position: usize, register: Register, parameter: bool) -> usize {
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
        if !parameter {
            let second = self.byte_input(source, right);
            assert_ne!(first, second, "aliased difference inputs");
        }
        source
    }
    fn byte_input(&self, source: usize, location: Location) -> usize {
        let position = self.origin(source, location);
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
        position
    }
}

#[test]
fn byte_difference_survives_only_preserved_registers_or_intact_slots() {
    let check = |bytes: &[u8], register| {
        let rows: Vec<_> = iced_x86::Decoder::new(64, bytes, iced_x86::DecoderOptions::NONE)
            .into_iter()
            .collect();
        Flow::new(&rows).difference(rows.len() - 1, register, true)
    };
    let mut code = vec![
        0x0f, 0xb6, 0x1c, 0x0a, // movzx ebx,[rdx+rcx]
        0x48, 0x29, 0xc3, // sub rbx,rax
        0x48, 0x89, 0x5c, 0x24, 8, // save rbx
        0xe8, 0, 0, 0, 0, // call
        0x88, 0x44, 0x24, 16, // disjoint byte store
        0x48, 0x8b, 0x44, 0x24, 8, // restore rax
        0x90,
    ];
    assert_eq!(check(&code, Register::RBX), 1);
    assert_eq!(check(&code, Register::RAX), 1);
    assert!(std::panic::catch_unwind(|| check(&code, Register::RCX)).is_err());
    code[20] = 15;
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
        let rows: Vec<_> = iced_x86::Decoder::new(64, code, iced_x86::DecoderOptions::NONE)
            .into_iter()
            .collect();
        Flow::new(&rows).difference(rows.len() - 1, Register::RAX, false)
    };
    let mut code = [
        0x0f, 0xb6, 0x0c, 0x32, 0x0f, 0xb6, 0x1c, 0x3a, 0x48, 0x89, 0xc8, 0x48, 0x29, 0xd8, 0x90,
    ];
    assert_eq!(check(&code), 3);
    code[10] = 0xd8;
    assert!(std::panic::catch_unwind(|| check(&code)).is_err());
}
