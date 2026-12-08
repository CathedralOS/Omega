//! M3 support for `wasm64` (`memory64`) address types, checked `wasm32`
//! narrowing traps, and `$__heap_cursor`-synchronized `memory.grow 0`.

use crate::wasm::codec::module::{BlockType, Instruction, ValType};
use crate::wasm::memory::arena::GLOBAL_HEAP_CURSOR;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Memory64Config {
    pub is_memory64: bool,
    pub initial_pages: u64,
    pub maximum_pages: Option<u64>,
}

impl Memory64Config {
    pub const fn addr_val_type(self) -> ValType {
        if self.is_memory64 {
            ValType::I64
        } else {
            ValType::I32
        }
    }
}

pub fn memory_grow_instruction() -> Instruction {
    Instruction::MemoryGrow(0)
}

pub fn memory_size_instruction() -> Instruction {
    Instruction::MemorySize(0)
}

/// Converts a top-of-stack `i64` byte offset or length into the target's address
/// type (`i64` on `wasm64`, `i32` on `wasm32`), trapping via `unreachable` on
/// `wasm32` if the unsigned `u64` value exceeds `u32::MAX`.
pub fn emit_checked_u64_to_addr(is_memory64: bool, scratch_i64: u32, out: &mut Vec<Instruction>) {
    if is_memory64 {
        return;
    }
    emit_checked_u64_to_i32(scratch_i64, out);
}

/// Traps via `unreachable` if the top-of-stack `u64` exceeds `u32::MAX`, then wraps to `i32`.
pub fn emit_checked_u64_to_i32(scratch_i64: u32, out: &mut Vec<Instruction>) {
    out.extend([
        Instruction::LocalTee(scratch_i64),
        Instruction::I64Const(0xFFFF_FFFFu32 as i64),
        Instruction::I64GtU,
        Instruction::If(BlockType::Empty),
        Instruction::Unreachable,
        Instruction::End,
        Instruction::LocalGet(scratch_i64),
        Instruction::I32WrapI64,
    ]);
}

/// Lowers `WasmMemory::grow_pages(delta_pages: u64) -> i64` backed by
/// `memory.grow 0` and synchronized with `GLOBAL_HEAP_CURSOR`.
///
/// Expects `delta_pages` (`i64`) in `delta_local`; pushes `old_pages: i64`
/// (`-1` on failure).
pub fn emit_wasm_memory_grow(
    is_memory64: bool,
    delta_local: u32,
    old_pages_i64: u32,
    new_end_addr: u32,
    out: &mut Vec<Instruction>,
) {
    // if delta == 0: return memory.size 0 as i64
    out.extend([
        Instruction::LocalGet(delta_local),
        Instruction::I64Eqz,
        Instruction::If(BlockType::Val(ValType::I64)),
        Instruction::MemorySize(0),
    ]);
    if !is_memory64 {
        out.push(Instruction::I64ExtendI32U);
    }
    out.push(Instruction::Else);

    if !is_memory64 {
        // wasm32 max is 65536 pages (4 GiB); deltas > 65535 cannot succeed.
        out.extend([
            Instruction::LocalGet(delta_local),
            Instruction::I64Const(65535),
            Instruction::I64GtU,
            Instruction::If(BlockType::Val(ValType::I64)),
            Instruction::I64Const(-1),
            Instruction::Else,
            Instruction::LocalGet(delta_local),
            Instruction::I32WrapI64,
            Instruction::MemoryGrow(0),
            Instruction::I64ExtendI32S,
            Instruction::LocalTee(old_pages_i64),
            Instruction::I64Const(0),
            Instruction::I64GeS,
            Instruction::If(BlockType::Empty),
            // new_end_pages = old_pages + delta
            Instruction::LocalGet(old_pages_i64),
            Instruction::LocalGet(delta_local),
            Instruction::I64Add,
            Instruction::I64Const(16),
            Instruction::I64Shl,
            Instruction::LocalTee(old_pages_i64), // reuse temporarily for 64-bit byte end
            // Clamp at u32::MAX if exact 4 GiB (65536 pages) to avoid wrapping heap cursor to 0.
            Instruction::I64Const(0xFFFF_FFFFu32 as i64),
            Instruction::I64GtU,
            Instruction::If(BlockType::Empty),
            Instruction::I32Const(-1),
            Instruction::LocalSet(new_end_addr),
            Instruction::Else,
            Instruction::LocalGet(old_pages_i64),
            Instruction::I32WrapI64,
            Instruction::LocalSet(new_end_addr),
            Instruction::End,
            Instruction::LocalGet(new_end_addr),
            Instruction::GlobalGet(GLOBAL_HEAP_CURSOR),
            Instruction::I32GtU,
            Instruction::If(BlockType::Empty),
            Instruction::LocalGet(new_end_addr),
            Instruction::GlobalSet(GLOBAL_HEAP_CURSOR),
            Instruction::End,
            // Recover old_pages via memory.size - delta (always exact).
            Instruction::MemorySize(0),
            Instruction::I64ExtendI32U,
            Instruction::LocalGet(delta_local),
            Instruction::I64Sub,
            Instruction::LocalSet(old_pages_i64),
            Instruction::Else,
            Instruction::I64Const(-1),
            Instruction::LocalSet(old_pages_i64),
            Instruction::End,
            Instruction::LocalGet(old_pages_i64),
            Instruction::End,
        ]);
    } else {
        out.extend([
            Instruction::LocalGet(delta_local),
            Instruction::MemoryGrow(0),
            Instruction::LocalTee(old_pages_i64),
            Instruction::I64Const(0),
            Instruction::I64GeS,
            Instruction::If(BlockType::Empty),
            Instruction::LocalGet(old_pages_i64),
            Instruction::LocalGet(delta_local),
            Instruction::I64Add,
            Instruction::I64Const(16),
            Instruction::I64Shl,
            Instruction::LocalTee(new_end_addr),
            Instruction::GlobalGet(GLOBAL_HEAP_CURSOR),
            Instruction::I64GtU,
            Instruction::If(BlockType::Empty),
            Instruction::LocalGet(new_end_addr),
            Instruction::GlobalSet(GLOBAL_HEAP_CURSOR),
            Instruction::End,
            Instruction::End,
            Instruction::LocalGet(old_pages_i64),
        ]);
    }

    out.push(Instruction::End);
}
