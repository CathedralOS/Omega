// Support for `image`: tracks live literal-pointer registers via forward
// dataflow from a grouped `lea` run to verify loop and stack-view consumers.
use super::{Consumer, Literal, Reference, consumers};
use iced_x86::{
    Code, FlowControl, Instruction, InstructionInfoFactory, OpAccess, OpKind, Register,
};

fn mask(register: Register) -> u32 {
    assert!(register.is_gpr());
    1 << register.full_register().number()
}

#[derive(Default, Clone)]
struct Entry {
    available: Option<u32>, // Bitmask of GPRs holding their original `lea` value on all paths
    target: bool,           // True if any decoded branch targets this instruction
}

fn paths(rows: &[Instruction], initial: u32) -> Vec<Entry> {
    let mut entries = vec![Entry::default(); rows.len()];
    let mut pending = vec![(0, initial)];
    let mut factory = InstructionInfoFactory::new();
    while let Some((position, incoming)) = pending.pop() {
        let entry = &mut entries[position];
        let mut live = entry.available.unwrap_or(initial) & incoming;
        if entry.available == Some(live) {
            continue;
        }
        entry.available = Some(live);
        let row = &rows[position];
        for usage in factory.info(row).used_registers() {
            if usage.register().is_gpr()
                && !matches!(usage.access(), OpAccess::Read | OpAccess::CondRead)
            {
                live &= !mask(usage.register());
            }
        }
        match row.flow_control() {
            FlowControl::Next => pending.push((position + 1, live)),
            FlowControl::ConditionalBranch | FlowControl::UnconditionalBranch => {
                assert_eq!(row.op0_kind(), OpKind::NearBranch64);
                let destination = rows
                    .binary_search_by_key(&row.near_branch_target(), Instruction::ip)
                    .expect("branch outside grouped code or inside instruction");
                entries[destination].target = true;
                pending.push((destination, live));
                if row.flow_control() == FlowControl::ConditionalBranch {
                    pending.push((position + 1, live));
                }
            }
            FlowControl::Return => {}
            FlowControl::Call => pending.push((position + 1, 0)),
            FlowControl::IndirectBranch
            | FlowControl::IndirectCall
            | FlowControl::Interrupt
            | FlowControl::XbeginXabortXend
            | FlowControl::Exception => panic!("unsupported grouped control transfer"),
        }
    }
    entries
}

fn require_live(entries: &[Entry], register: Register) {
    for (index, entry) in entries.iter().enumerate() {
        assert!(index == 0 || !entry.target, "branch into literal consumer");
        assert_ne!(
            entry.available.unwrap() & mask(register),
            0,
            "clobbered literal register"
        );
    }
}

fn check_loop(rows: &[Instruction], entries: &[Entry], pointer: Register, length: usize) -> usize {
    let mut found = None;
    for (position, window) in rows.windows(4).enumerate() {
        let [bound, branch, first, second] = window else {
            unreachable!()
        };
        if entries[position].available.is_none()
            || bound.code() != Code::Cmp_rm64_imm8
            || first.code() != Code::Movzx_r32_rm8
            || first.memory_base() != pointer
        {
            continue;
        }
        assert!(found.replace(position).is_none(), "ambiguous literal loop");
        require_live(&entries[position..position + 4], pointer);
        assert_eq!(bound.op0_kind(), OpKind::Register);
        assert_eq!(bound.immediate8to64(), length as i64);
        assert!(matches!(
            branch.code(),
            Code::Jae_rel8_64 | Code::Jae_rel32_64
        ));
        assert!(branch.near_branch_target() >= second.next_ip());
        for load in [first, second] {
            assert!(!load.has_segment_prefix());
            consumers::load_operands(*load, pointer, 1);
            assert_eq!(load.memory_index(), bound.op0_register());
        }
        assert_ne!(first.op0_register().full_register(), bound.op0_register());
        assert_ne!(first.op0_register(), second.op0_register());
    }
    found.expect("missing grouped literal loop")
}

fn check_views(
    rows: &[Instruction],
    entries: &[Entry],
    pointer: Register,
    length: usize,
    required: usize,
) {
    let mut slots = Vec::new();
    for (position, window) in rows.windows(3).enumerate() {
        let [count, address, size] = window else {
            unreachable!()
        };
        if entries[position].available.is_none()
            || count.code() != Code::Mov_r32_imm32
            || address.code() != Code::Mov_rm64_r64
            || address.op1_register() != pointer
        {
            continue;
        }
        require_live(&entries[position..position + 3], pointer);
        require_live(&entries[position..position + 3], Register::RSP);
        assert_eq!(count.immediate32() as usize, length);
        assert!(!address.has_segment_prefix() && !size.has_segment_prefix());
        let slot = consumers::stack_slot(*address, Code::Mov_rm64_r64);
        assert_eq!(consumers::stack_slot(*size, Code::Mov_rm64_r64), slot + 8);
        assert_eq!(count.op0_register().full_register(), size.op1_register());
        assert!(
            slots
                .iter()
                .all(|previous: &u64| previous.abs_diff(slot) >= 16)
        );
        slots.push(slot);
    }
    assert_eq!(slots.len(), required, "missing or extra literal views");
}

pub(super) fn check(code: &[Instruction], addresses: &[Reference], literals: &[Literal]) {
    let start = addresses.last().unwrap().end;
    let rows = &code[code
        .binary_search_by_key(&(start as u64), Instruction::ip)
        .unwrap()..];
    let mut initial = mask(Register::RSP);
    for address in addresses {
        assert_ne!(address.register, Register::RSP);
        initial |= mask(address.register);
    }
    let entries = paths(rows, initial);
    let mut previous = None;
    for (address, literal) in addresses.iter().zip(literals) {
        match literal.consumer {
            Consumer::Loop { position, .. } => {
                let current = check_loop(rows, &entries, address.register, literal.bytes.len());
                if let Some((selected, decoded)) = previous {
                    assert!(
                        selected < position && decoded < current,
                        "reordered literal loops"
                    );
                }
                previous = Some((position, current));
            }
            Consumer::Views { uses, .. } => {
                check_views(rows, &entries, address.register, literal.bytes.len(), uses)
            }
            Consumer::Indexed(_) | Consumer::Descriptor(_) => {
                panic!("mixed grouped literal shapes")
            }
        }
    }
}

#[test]
fn byte_group_checks_guards_and_registers_at_joins() {
    let code = [
        0x74, 0x02, // one predecessor skips the xor
        0x31, 0xc9, 0x48, 0x83, 0xfd, 16, 0x73, 14, // cmp rbp,16 / jae done
        0x41, 0x0f, 0xb6, 0x34, 0x2b, // movzx esi,[r11+rbp]
        0x41, 0x0f, 0xb6, 0x1c, 0x2b, // movzx ebx,[r11+rbp]
        0x31, 0xc9, 0xeb, 0xec, // xor ecx,ecx / jump to comparison
        0xc3,
    ];
    let check_bytes = |bytes: &[u8]| {
        let rows: Vec<_> = iced_x86::Decoder::new(64, bytes, iced_x86::DecoderOptions::NONE)
            .into_iter()
            .collect();
        let entries = paths(&rows, mask(Register::R11));
        check_loop(&rows, &entries, Register::R11, 16)
    };
    assert_eq!(check_bytes(&code), 2);
    for (offset, value) in [(1, 8), (7, 17), (8, 0x72), (14, 0x2a), (19, 0x23)] {
        let mut changed = code;
        changed[offset] = value;
        assert!(std::panic::catch_unwind(|| check_bytes(&changed)).is_err());
    }
    // A write on one incoming path or only on the backedge kills the pointer.
    for offset in [2, 20] {
        let mut changed = code;
        changed[offset..offset + 2].copy_from_slice(&[0x41, 0x5b]); // pop r11
        assert!(std::panic::catch_unwind(|| check_bytes(&changed)).is_err());
    }
}
