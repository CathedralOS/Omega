// Synthesizes the Canonical ABI `cabi_realloc` core function over `GLOBAL_HEAP_CURSOR` and `memory 0` for `wasm32` components.

use crate::wasm::codec::{BlockType, DefinedFunction, FuncType, Instruction, ValType};
use crate::wasm::memory::GLOBAL_HEAP_CURSOR;

pub fn cabi_realloc_func_type() -> FuncType {
    FuncType {
        params: vec![ValType::I32, ValType::I32, ValType::I32, ValType::I32],
        results: vec![ValType::I32],
    }
}

/// Builds the core Wasm function body for `cabi_realloc(old_ptr, old_size, align, new_size) -> i32`.
///
/// Only valid on `wasm32` linear memory (`memory 0` with `i32` addresses and `GLOBAL_HEAP_CURSOR`).
pub fn build_cabi_realloc_function(type_idx: u32) -> DefinedFunction {
    // Params: 0 = old_ptr, 1 = old_size, 2 = align, 3 = new_size
    let old_pointer = 0u32;
    let old_size = 1u32;
    let align = 2u32;
    let new_size = 3u32;

    // Locals:
    let eff_align = 4u32; // i32
    let aligned_pointer = 5u32; // i32
    let copy_len = 6u32; // i32
    let aligned_64 = 7u32; // i64
    let end_64 = 8u32; // i64
    let mem_bytes = 9u32; // i64
    let mask_64 = 10u32; // i64

    // @Volatile: advances `GLOBAL_HEAP_CURSOR` (`global 1`), which must stay synchronized with
    // `crate::wasm::memory::MemoryArena` so host Canonical ABI allocations never collide with
    // Omega's bump heap. All address arithmetic widens to u64 so 32-bit wraparound is caught
    // explicitly against `0xFFFF_FFFF` rather than silently aliasing low memory.
    let body = vec![
        // eff_align = if align <= 1 { 1 } else { align }
        Instruction::LocalGet(align),
        Instruction::I32Const(1),
        Instruction::I32LeS,
        Instruction::If(BlockType::Val(ValType::I32)),
        Instruction::I32Const(1),
        Instruction::Else,
        Instruction::LocalGet(align),
        Instruction::End,
        Instruction::LocalSet(eff_align),
        // If new_size == 0: return eff_align (valid aligned non-null dummy pointer).
        Instruction::LocalGet(new_size),
        Instruction::I32Eqz,
        Instruction::If(BlockType::Empty),
        Instruction::LocalGet(eff_align),
        Instruction::Return,
        Instruction::End,
        // If old_ptr != 0 && (new_size as u32) <= (old_size as u32): reuse old_ptr in place.
        Instruction::LocalGet(old_pointer),
        Instruction::I32Const(0),
        Instruction::I32Ne,
        Instruction::LocalGet(new_size),
        Instruction::LocalGet(old_size),
        Instruction::I32LeU,
        Instruction::I32And,
        Instruction::If(BlockType::Empty),
        Instruction::LocalGet(old_pointer),
        Instruction::Return,
        Instruction::End,
        // mask_64 = (eff_align as u64) - 1
        Instruction::LocalGet(eff_align),
        Instruction::I64ExtendI32U,
        Instruction::I64Const(1),
        Instruction::I64Sub,
        Instruction::LocalSet(mask_64),
        // aligned_64 = ((GLOBAL_HEAP_CURSOR as u64) + mask_64) & !mask_64
        Instruction::GlobalGet(GLOBAL_HEAP_CURSOR),
        Instruction::I64ExtendI32U,
        Instruction::LocalGet(mask_64),
        Instruction::I64Add,
        Instruction::LocalGet(mask_64),
        Instruction::I64Const(-1),
        Instruction::I64Xor,
        Instruction::I64And,
        Instruction::LocalTee(aligned_64),
        // end_64 = aligned_64 + (new_size as u64)
        Instruction::LocalGet(new_size),
        Instruction::I64ExtendI32U,
        Instruction::I64Add,
        Instruction::LocalTee(end_64),
        // Trap if end_64 exceeds 32-bit address space (0xFFFF_FFFF).
        Instruction::I64Const(0xFFFF_FFFFu32 as i64),
        Instruction::I64GtU,
        Instruction::If(BlockType::Empty),
        Instruction::Unreachable,
        Instruction::End,
        // mem_bytes = (memory.size 0 as u64) << 16
        Instruction::MemorySize(0),
        Instruction::I64ExtendI32U,
        Instruction::I64Const(16),
        Instruction::I64Shl,
        Instruction::LocalSet(mem_bytes),
        // If end_64 > mem_bytes: grow by ceil((end_64 - mem_bytes) / 65536) pages.
        Instruction::LocalGet(end_64),
        Instruction::LocalGet(mem_bytes),
        Instruction::I64GtU,
        Instruction::If(BlockType::Empty),
        Instruction::LocalGet(end_64),
        Instruction::LocalGet(mem_bytes),
        Instruction::I64Sub,
        Instruction::I64Const(65535),
        Instruction::I64Add,
        Instruction::I64Const(16),
        Instruction::I64ShrU,
        Instruction::I32WrapI64,
        Instruction::MemoryGrow(0),
        Instruction::I32Const(-1),
        Instruction::I32Eq,
        Instruction::If(BlockType::Empty),
        Instruction::Unreachable,
        Instruction::End,
        Instruction::End,
        // Advance GLOBAL_HEAP_CURSOR = end_64 as i32
        Instruction::LocalGet(end_64),
        Instruction::I32WrapI64,
        Instruction::GlobalSet(GLOBAL_HEAP_CURSOR),
        // aligned_ptr = aligned_64 as i32
        Instruction::LocalGet(aligned_64),
        Instruction::I32WrapI64,
        Instruction::LocalSet(aligned_pointer),
        // If old_ptr != 0 && old_size != 0: copy min(old_size, new_size) bytes.
        Instruction::LocalGet(old_pointer),
        Instruction::I32Const(0),
        Instruction::I32Ne,
        Instruction::LocalGet(old_size),
        Instruction::I32Const(0),
        Instruction::I32Ne,
        Instruction::I32And,
        Instruction::If(BlockType::Empty),
        Instruction::LocalGet(old_size),
        Instruction::LocalGet(new_size),
        Instruction::I32LtU,
        Instruction::If(BlockType::Val(ValType::I32)),
        Instruction::LocalGet(old_size),
        Instruction::Else,
        Instruction::LocalGet(new_size),
        Instruction::End,
        Instruction::LocalSet(copy_len),
        Instruction::LocalGet(aligned_pointer),
        Instruction::LocalGet(old_pointer),
        Instruction::LocalGet(copy_len),
        Instruction::MemoryCopy {
            dst_mem: 0,
            src_mem: 0,
        },
        Instruction::End,
        Instruction::LocalGet(aligned_pointer),
    ];

    DefinedFunction {
        type_idx,
        name: Some(std::sync::Arc::from("cabi_realloc")),
        locals: vec![
            ValType::I32,
            ValType::I32,
            ValType::I32,
            ValType::I64,
            ValType::I64,
            ValType::I64,
            ValType::I64,
        ],
        body,
    }
}
