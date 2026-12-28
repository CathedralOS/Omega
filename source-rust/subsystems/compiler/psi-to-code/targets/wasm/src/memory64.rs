// Support module in `wasm` for `wasm64` (`memory64`) address narrowing checks
// and `$__heap_cursor`-synchronized `memory.grow 0` lowering.

use crate::wasm::codec::module::{BlockType, Instruction, ValType};
use crate::wasm::memory::arena::GLOBAL_HEAP_CURSOR;

/// Converts a top-of-stack `i64` byte offset or length into the target's address
/// type (`i64` on `wasm64`, `i32` on `wasm32`), trapping via `unreachable` on
/// `wasm32` if the unsigned `u64` value exceeds `u32::MAX`.
pub fn emit_checked_u64_to_addr(
    is_memory64: bool,
    scratch_i64: u32,
    output_instructions: &mut Vec<Instruction>,
) {
    if is_memory64 {
        return;
    }
    emit_checked_u64_to_i32(scratch_i64, output_instructions);
}

/// Traps via `unreachable` if the top-of-stack `u64` exceeds `u32::MAX`, then wraps to `i32`.
pub fn emit_checked_u64_to_i32(scratch_i64: u32, output_instructions: &mut Vec<Instruction>) {
    output_instructions.extend([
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
    new_end_address: u32,
    output_instructions: &mut Vec<Instruction>,
) {
    // if delta == 0: return memory.size 0 as i64
    output_instructions.extend([
        Instruction::LocalGet(delta_local),
        Instruction::I64Eqz,
        Instruction::If(BlockType::Val(ValType::I64)),
        Instruction::MemorySize(0),
    ]);
    if !is_memory64 {
        output_instructions.push(Instruction::I64ExtendI32U);
    }
    output_instructions.push(Instruction::Else);

    if !is_memory64 {
        // wasm32 max is 65536 pages (4 GiB); deltas > 65535 cannot succeed.
        output_instructions.extend([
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
            Instruction::LocalTee(new_end_address),
            // A full 65536-page wasm32 memory reaches byte end 2^32, which wraps
            // to 0 on `i32.shl 16`; clamp to `u32::MAX` (`-1` as `i32`) so
            // `$__heap_cursor` never moves backward.
            Instruction::I32Const(65536),
            Instruction::I32Eq,
            Instruction::If(BlockType::Val(ValType::I32)),
            Instruction::I32Const(-1),
            Instruction::Else,
            Instruction::LocalGet(new_end_address),
            Instruction::I32Const(16),
            Instruction::I32Shl,
            Instruction::End,
            Instruction::LocalTee(new_end_address),
            Instruction::GlobalGet(GLOBAL_HEAP_CURSOR),
            Instruction::I32GtU,
            Instruction::If(BlockType::Empty),
            Instruction::LocalGet(new_end_address),
            Instruction::GlobalSet(GLOBAL_HEAP_CURSOR),
            Instruction::End,
            Instruction::End,
            Instruction::LocalGet(old_pages_i64),
            Instruction::End,
        ]);
    } else {
        output_instructions.extend([
            Instruction::LocalGet(delta_local),
            Instruction::MemoryGrow(0),
            Instruction::LocalTee(old_pages_i64),
            Instruction::I64Const(0),
            Instruction::I64GeS,
            Instruction::If(BlockType::Empty),
            Instruction::LocalGet(old_pages_i64),
            Instruction::LocalGet(delta_local),
            Instruction::I64Add,
            Instruction::LocalTee(new_end_address),
            // A full 2^48-page wasm64 memory reaches byte end 2^64, which wraps
            // to 0 on `i64.shl 16`; clamp to `u64::MAX` (`-1` as `i64`) so
            // `$__heap_cursor` never moves backward.
            Instruction::I64Const(1i64 << 48),
            Instruction::I64GeU,
            Instruction::If(BlockType::Val(ValType::I64)),
            Instruction::I64Const(-1),
            Instruction::Else,
            Instruction::LocalGet(new_end_address),
            Instruction::I64Const(16),
            Instruction::I64Shl,
            Instruction::End,
            Instruction::LocalTee(new_end_address),
            Instruction::GlobalGet(GLOBAL_HEAP_CURSOR),
            Instruction::I64GtU,
            Instruction::If(BlockType::Empty),
            Instruction::LocalGet(new_end_address),
            Instruction::GlobalSet(GLOBAL_HEAP_CURSOR),
            Instruction::End,
            Instruction::End,
            Instruction::LocalGet(old_pages_i64),
        ]);
    }

    output_instructions.push(Instruction::End);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wasm::codec::module::{
        ConstExpr, DefinedFunction, FuncType, Global, GlobalType, Limits, MemoryType, WasmModule,
    };
    use crate::wasm::validate::{ValidationContract, validate_wasm_binary};

    fn build_memory_grow_module(is_memory64: bool) -> (Vec<u8>, Vec<Instruction>) {
        let address_type = if is_memory64 {
            ValType::I64
        } else {
            ValType::I32
        };
        let make_zero_const = || {
            if is_memory64 {
                ConstExpr::i64(0)
            } else {
                ConstExpr::i32(0)
            }
        };
        let mut body = Vec::new();
        emit_wasm_memory_grow(is_memory64, 0, 1, 2, &mut body);
        let mut module = WasmModule::default();
        let function_type_index = module.intern_type(FuncType {
            params: vec![ValType::I64],
            results: vec![ValType::I64],
        });
        module.memories.push(MemoryType {
            limits: Limits {
                min: 1,
                max: None,
                is_memory64,
                is_shared: false,
            },
        });
        module.globals.push(Global {
            ty: GlobalType {
                val_type: address_type,
                mutable: true,
            },
            init: make_zero_const(),
        });
        module.globals.push(Global {
            ty: GlobalType {
                val_type: address_type,
                mutable: true,
            },
            init: make_zero_const(),
        });
        module.functions.push(DefinedFunction {
            type_idx: function_type_index,
            name: None,
            locals: vec![ValType::I64, address_type],
            body: body.clone(),
        });
        (module.encode(), body)
    }

    #[test]
    fn memory_grow_validates_and_clamps_wasm64_shift_wraparound() {
        let (wasm32_bytes, _wasm32_body) = build_memory_grow_module(false);
        let (wasm64_bytes, wasm64_body) = build_memory_grow_module(true);

        validate_wasm_binary(
            &wasm32_bytes,
            &ValidationContract {
                expect_memory64: false,
                expected_imports: Vec::new(),
            },
        )
        .expect("wasm32 memory.grow module must validate");
        validate_wasm_binary(
            &wasm64_bytes,
            &ValidationContract {
                expect_memory64: true,
                expected_imports: Vec::new(),
            },
        )
        .expect("wasm64 memory.grow module must validate");

        let clamp_position = wasm64_body
            .iter()
            .position(|instruction| *instruction == Instruction::I64Const(1i64 << 48))
            .expect("wasm64 memory.grow must compare page count against 1 << 48");
        let shift_position = wasm64_body
            .iter()
            .position(|instruction| *instruction == Instruction::I64Shl)
            .expect("wasm64 memory.grow must shift non-clamped page counts");
        assert!(
            clamp_position < shift_position,
            "wasm64 2^48-page clamp must run before i64.shl 16"
        );
        assert_eq!(wasm64_body[clamp_position + 1], Instruction::I64GeU);

        assert!(
            validate_wasm_binary(
                &wasm64_bytes,
                &ValidationContract {
                    expect_memory64: false,
                    expected_imports: Vec::new(),
                },
            )
            .is_err(),
            "wasm64 memory.grow module must be rejected under wasm32 contract"
        );
        assert!(
            validate_wasm_binary(
                &wasm32_bytes,
                &ValidationContract {
                    expect_memory64: true,
                    expected_imports: Vec::new(),
                },
            )
            .is_err(),
            "wasm32 memory.grow module must be rejected under wasm64 contract"
        );
    }
}
