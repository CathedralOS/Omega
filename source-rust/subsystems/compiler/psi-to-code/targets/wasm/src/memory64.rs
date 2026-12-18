// Support module in `wasm` for `wasm64` (`memory64`) address narrowing checks
// and `$__heap_cursor`-synchronized `memory.grow 0` lowering.

use crate::wasm::codec::module::{BlockType, Instruction, ValType};
use crate::wasm::memory::arena::GLOBAL_HEAP_CURSOR;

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
            // Keep memory.grow's result intact. Another agent may grow shared
            // memory before a subsequent memory.size observes it.
            Instruction::LocalGet(old_pages_i64),
            Instruction::LocalGet(delta_local),
            Instruction::I64Add,
            Instruction::I32WrapI64,
            Instruction::LocalTee(new_end_addr),
            // A full 65536-page wasm32 memory reaches byte end 2^32, which wraps
            // to 0 on `i32.shl 16`; clamp to `u32::MAX` (`-1` as `i32`) so
            // `$__heap_cursor` never moves backward.
            Instruction::I32Const(65536),
            Instruction::I32Eq,
            Instruction::If(BlockType::Val(ValType::I32)),
            Instruction::I32Const(-1),
            Instruction::Else,
            Instruction::LocalGet(new_end_addr),
            Instruction::I32Const(16),
            Instruction::I32Shl,
            Instruction::End,
            Instruction::LocalTee(new_end_addr),
            Instruction::GlobalGet(GLOBAL_HEAP_CURSOR),
            Instruction::I32GtU,
            Instruction::If(BlockType::Empty),
            Instruction::LocalGet(new_end_addr),
            Instruction::GlobalSet(GLOBAL_HEAP_CURSOR),
            Instruction::End,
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
