//! WebAssembly Threads & Atomics (`0xFE` prefix, shared linear memory,
//! `memory.atomic.wait32`, `memory.atomic.wait64`, `memory.atomic.notify`,
//! and passive data segment init-once helpers).

use crate::wasm::codec::module::{BlockType, Instruction, MemArg};
use crate::wasm::memory::arena::GLOBAL_INIT_ONCE;

pub const SUBOP_MEMORY_ATOMIC_NOTIFY: u32 = 0x00;
pub const SUBOP_MEMORY_ATOMIC_WAIT32: u32 = 0x01;
pub const SUBOP_MEMORY_ATOMIC_WAIT64: u32 = 0x02;
pub const SUBOP_ATOMIC_FENCE: u32 = 0x03;

pub const SUBOP_I32_ATOMIC_LOAD: u32 = 0x10;
pub const SUBOP_I64_ATOMIC_LOAD: u32 = 0x11;
pub const SUBOP_I32_ATOMIC_LOAD8_U: u32 = 0x12;
pub const SUBOP_I32_ATOMIC_LOAD16_U: u32 = 0x13;
pub const SUBOP_I64_ATOMIC_LOAD8_U: u32 = 0x14;
pub const SUBOP_I64_ATOMIC_LOAD16_U: u32 = 0x15;
pub const SUBOP_I64_ATOMIC_LOAD32_U: u32 = 0x16;

pub const SUBOP_I32_ATOMIC_STORE: u32 = 0x17;
pub const SUBOP_I64_ATOMIC_STORE: u32 = 0x18;
pub const SUBOP_I32_ATOMIC_STORE8: u32 = 0x19;
pub const SUBOP_I32_ATOMIC_STORE16: u32 = 0x1A;
pub const SUBOP_I64_ATOMIC_STORE8: u32 = 0x1B;
pub const SUBOP_I64_ATOMIC_STORE16: u32 = 0x1C;
pub const SUBOP_I64_ATOMIC_STORE32: u32 = 0x1D;

pub const SUBOP_I32_ATOMIC_RMW_ADD: u32 = 0x1E;
pub const SUBOP_I64_ATOMIC_RMW_ADD: u32 = 0x1F;
pub const SUBOP_I32_ATOMIC_RMW8_ADD_U: u32 = 0x20;
pub const SUBOP_I32_ATOMIC_RMW16_ADD_U: u32 = 0x21;
pub const SUBOP_I64_ATOMIC_RMW8_ADD_U: u32 = 0x22;
pub const SUBOP_I64_ATOMIC_RMW16_ADD_U: u32 = 0x23;
pub const SUBOP_I64_ATOMIC_RMW32_ADD_U: u32 = 0x24;

pub const SUBOP_I32_ATOMIC_RMW_SUB: u32 = 0x25;
pub const SUBOP_I64_ATOMIC_RMW_SUB: u32 = 0x26;
pub const SUBOP_I32_ATOMIC_RMW8_SUB_U: u32 = 0x27;
pub const SUBOP_I32_ATOMIC_RMW16_SUB_U: u32 = 0x28;
pub const SUBOP_I64_ATOMIC_RMW8_SUB_U: u32 = 0x29;
pub const SUBOP_I64_ATOMIC_RMW16_SUB_U: u32 = 0x2A;
pub const SUBOP_I64_ATOMIC_RMW32_SUB_U: u32 = 0x2B;

pub const SUBOP_I32_ATOMIC_RMW_AND: u32 = 0x2C;
pub const SUBOP_I64_ATOMIC_RMW_AND: u32 = 0x2D;
pub const SUBOP_I32_ATOMIC_RMW8_AND_U: u32 = 0x2E;
pub const SUBOP_I32_ATOMIC_RMW16_AND_U: u32 = 0x2F;
pub const SUBOP_I64_ATOMIC_RMW8_AND_U: u32 = 0x30;
pub const SUBOP_I64_ATOMIC_RMW16_AND_U: u32 = 0x31;
pub const SUBOP_I64_ATOMIC_RMW32_AND_U: u32 = 0x32;

pub const SUBOP_I32_ATOMIC_RMW_OR: u32 = 0x33;
pub const SUBOP_I64_ATOMIC_RMW_OR: u32 = 0x34;
pub const SUBOP_I32_ATOMIC_RMW8_OR_U: u32 = 0x35;
pub const SUBOP_I32_ATOMIC_RMW16_OR_U: u32 = 0x36;
pub const SUBOP_I64_ATOMIC_RMW8_OR_U: u32 = 0x37;
pub const SUBOP_I64_ATOMIC_RMW16_OR_U: u32 = 0x38;
pub const SUBOP_I64_ATOMIC_RMW32_OR_U: u32 = 0x39;

pub const SUBOP_I32_ATOMIC_RMW_XOR: u32 = 0x3A;
pub const SUBOP_I64_ATOMIC_RMW_XOR: u32 = 0x3B;
pub const SUBOP_I32_ATOMIC_RMW8_XOR_U: u32 = 0x3C;
pub const SUBOP_I32_ATOMIC_RMW16_XOR_U: u32 = 0x3D;
pub const SUBOP_I64_ATOMIC_RMW8_XOR_U: u32 = 0x3E;
pub const SUBOP_I64_ATOMIC_RMW16_XOR_U: u32 = 0x3F;
pub const SUBOP_I64_ATOMIC_RMW32_XOR_U: u32 = 0x40;

pub const SUBOP_I32_ATOMIC_RMW_XCHG: u32 = 0x41;
pub const SUBOP_I64_ATOMIC_RMW_XCHG: u32 = 0x42;
pub const SUBOP_I32_ATOMIC_RMW8_XCHG_U: u32 = 0x43;
pub const SUBOP_I32_ATOMIC_RMW16_XCHG_U: u32 = 0x44;
pub const SUBOP_I64_ATOMIC_RMW8_XCHG_U: u32 = 0x45;
pub const SUBOP_I64_ATOMIC_RMW16_XCHG_U: u32 = 0x46;
pub const SUBOP_I64_ATOMIC_RMW32_XCHG_U: u32 = 0x47;

pub const SUBOP_I32_ATOMIC_RMW_CMPXCHG: u32 = 0x48;
pub const SUBOP_I64_ATOMIC_RMW_CMPXCHG: u32 = 0x49;
pub const SUBOP_I32_ATOMIC_RMW8_CMPXCHG_U: u32 = 0x4A;
pub const SUBOP_I32_ATOMIC_RMW16_CMPXCHG_U: u32 = 0x4B;
pub const SUBOP_I64_ATOMIC_RMW8_CMPXCHG_U: u32 = 0x4C;
pub const SUBOP_I64_ATOMIC_RMW16_CMPXCHG_U: u32 = 0x4D;
pub const SUBOP_I64_ATOMIC_RMW32_CMPXCHG_U: u32 = 0x4E;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct AtomicsCapabilities {
    pub shared_memory: bool,
    pub passive_segments: bool,
}

/// Encodes a `0xFE` Wasm atomic instruction through `Instruction::Prefixed`.
pub fn atomic_instruction(subopcode: u32, memarg: Option<MemArg>) -> Instruction {
    let lane_or_imm = if subopcode == SUBOP_ATOMIC_FENCE {
        Some(vec![0x00])
    } else {
        None
    };
    Instruction::Prefixed {
        prefix: 0xFE,
        subopcode,
        memarg,
        lane_or_imm,
    }
}

pub fn atomic_fence() -> Instruction {
    atomic_instruction(SUBOP_ATOMIC_FENCE, None)
}

/// Traps via `unreachable` if `addr_local` is not aligned to `align_bytes` (must be power of two).
pub fn emit_trap_if_unaligned(
    addr_local: u32,
    align_bytes: u64,
    is_memory64: bool,
    out: &mut Vec<Instruction>,
) {
    let mask = align_bytes.saturating_sub(1);
    if mask == 0 {
        return;
    }
    out.push(Instruction::LocalGet(addr_local));
    if is_memory64 {
        out.extend([
            Instruction::I64Const(mask as i64),
            Instruction::I64And,
            Instruction::I64Const(0),
            Instruction::I64Ne,
        ]);
    } else {
        out.extend([
            Instruction::I32Const(mask as i32),
            Instruction::I32And,
            Instruction::I32Const(0),
            Instruction::I32Ne,
        ]);
    }
    out.extend([
        Instruction::If(BlockType::Empty),
        Instruction::Unreachable,
        Instruction::End,
    ]);
}

pub fn emit_atomic_wait32(
    addr_local: u32,
    expected_local: u32,
    timeout_local: u32,
    is_memory64: bool,
    out: &mut Vec<Instruction>,
) {
    emit_trap_if_unaligned(addr_local, 4, is_memory64, out);
    out.extend([
        Instruction::LocalGet(addr_local),
        Instruction::LocalGet(expected_local),
        Instruction::LocalGet(timeout_local),
        atomic_instruction(SUBOP_MEMORY_ATOMIC_WAIT32, Some(MemArg::new(4, 0))),
    ]);
}

pub fn emit_atomic_wait64(
    addr_local: u32,
    expected_local: u32,
    timeout_local: u32,
    is_memory64: bool,
    out: &mut Vec<Instruction>,
) {
    emit_trap_if_unaligned(addr_local, 8, is_memory64, out);
    out.extend([
        Instruction::LocalGet(addr_local),
        Instruction::LocalGet(expected_local),
        Instruction::LocalGet(timeout_local),
        atomic_instruction(SUBOP_MEMORY_ATOMIC_WAIT64, Some(MemArg::new(8, 0))),
    ]);
}

pub fn emit_atomic_notify(
    addr_local: u32,
    count_local: u32,
    is_memory64: bool,
    out: &mut Vec<Instruction>,
) {
    emit_trap_if_unaligned(addr_local, 4, is_memory64, out);
    out.extend([
        Instruction::LocalGet(addr_local),
        Instruction::LocalGet(count_local),
        atomic_instruction(SUBOP_MEMORY_ATOMIC_NOTIFY, Some(MemArg::new(4, 0))),
    ]);
}

/// Generates `$__wasm_init_memory` instructions for shared linear memories:
/// uses an atomic CAS spinlock at `flag_addr` (`0` = uninit, `1` = initializing,
/// `2` = ready) plus `memory.init` and `data.drop` for each passive data segment,
/// and sets per-instance `GLOBAL_INIT_ONCE = 1`.
pub fn build_shared_memory_init_body(
    flag_addr: u64,
    passive_segments: &[(u64, u32)], // (dest_offset, byte_len)
    is_memory64: bool,
    status_local: u32,
) -> Vec<Instruction> {
    let push_flag_addr = |out: &mut Vec<Instruction>| {
        if is_memory64 {
            out.push(Instruction::I64Const(flag_addr as i64));
        } else {
            out.push(Instruction::I32Const(flag_addr as i32));
        }
    };
    let mut out = Vec::new();
    // Fast path: if *flag_addr == 2, already initialized.
    push_flag_addr(&mut out);
    out.extend([
        atomic_instruction(SUBOP_I32_ATOMIC_LOAD, Some(MemArg::new(4, 0))),
        Instruction::I32Const(2),
        Instruction::I32Eq,
        Instruction::If(BlockType::Empty),
        Instruction::I32Const(1),
        Instruction::GlobalSet(GLOBAL_INIT_ONCE),
        Instruction::Return,
        Instruction::End,
    ]);

    // Try CAS(0 -> 1) on flag_addr.
    push_flag_addr(&mut out);
    out.extend([
        Instruction::I32Const(0),
        Instruction::I32Const(1),
        atomic_instruction(SUBOP_I32_ATOMIC_RMW_CMPXCHG, Some(MemArg::new(4, 0))),
        Instruction::LocalSet(status_local),
        Instruction::LocalGet(status_local),
        Instruction::I32Eqz,
        Instruction::If(BlockType::Empty),
    ]);

    for (idx, &(dest_offset, byte_len)) in passive_segments.iter().enumerate() {
        let seg_idx = idx as u32;
        if byte_len > 0 {
            if is_memory64 {
                out.push(Instruction::I64Const(dest_offset as i64));
            } else {
                out.push(Instruction::I32Const(dest_offset as i32));
            }
            out.extend([
                Instruction::I32Const(0),
                Instruction::I32Const(byte_len as i32),
                memory_init_instruction(seg_idx),
            ]);
        }
        out.push(data_drop_instruction(seg_idx));
    }
    out.push(atomic_fence());
    push_flag_addr(&mut out);
    out.extend([
        Instruction::I32Const(2),
        atomic_instruction(SUBOP_I32_ATOMIC_STORE, Some(MemArg::new(4, 0))),
        Instruction::Else,
        // Another thread claimed initialization; spin until *flag_addr == 2.
        Instruction::Loop(BlockType::Empty),
    ]);
    push_flag_addr(&mut out);
    out.extend([
        atomic_instruction(SUBOP_I32_ATOMIC_LOAD, Some(MemArg::new(4, 0))),
        Instruction::I32Const(2),
        Instruction::I32Ne,
        Instruction::BrIf(0),
        Instruction::End,
        Instruction::End,
        Instruction::I32Const(1),
        Instruction::GlobalSet(GLOBAL_INIT_ONCE),
    ]);
    out
}

pub fn memory_init_instruction(data_idx: u32) -> Instruction {
    let mut imm = Vec::with_capacity(6);
    encode_leb_u32(data_idx, &mut imm);
    imm.push(0x00); // memory 0
    Instruction::Prefixed {
        prefix: 0xFC,
        subopcode: 8,
        memarg: None,
        lane_or_imm: Some(imm),
    }
}

pub fn data_drop_instruction(data_idx: u32) -> Instruction {
    let mut imm = Vec::with_capacity(5);
    encode_leb_u32(data_idx, &mut imm);
    Instruction::Prefixed {
        prefix: 0xFC,
        subopcode: 9,
        memarg: None,
        lane_or_imm: Some(imm),
    }
}

fn encode_leb_u32(mut v: u32, out: &mut Vec<u8>) {
    loop {
        let byte = (v & 0x7F) as u8;
        v >>= 7;
        if v == 0 {
            out.push(byte);
            break;
        }
        out.push(byte | 0x80);
    }
}
