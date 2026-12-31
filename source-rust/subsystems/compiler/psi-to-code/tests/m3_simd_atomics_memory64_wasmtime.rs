// We validate and execute `native_compiler::wasm` M3 SIMD (`0xFD`), atomics and
// `WaitWake` (`0xFE` shared memory), `memory64` page growth, and `wasm32`
// checked `u64 -> i32` range narrowing under `wasmtime`.

use std::path::{Path, PathBuf};
use std::process::Command;

use native_compiler::wasm::atomics::{
    SUBOP_I32_ATOMIC_LOAD, SUBOP_I32_ATOMIC_RMW_ADD, SUBOP_I32_ATOMIC_STORE,
    SUBOP_I64_ATOMIC_RMW_CMPXCHG, SUBOP_I64_ATOMIC_STORE, atomic_fence, atomic_instruction,
    build_shared_memory_init_body, emit_atomic_notify, emit_atomic_wait32, emit_atomic_wait64,
};
use native_compiler::wasm::codec::{
    BlockType, DefinedFunction, Export, ExportKind, FuncType, Instruction, MemArg, ValType,
    WasmModule,
};
use native_compiler::wasm::memory::{
    GLOBAL_HEAP_CURSOR, GLOBAL_INIT_ONCE, GLOBAL_STACK_POINTER, MemoryArena, NULL_GUARD_END,
};
use native_compiler::wasm::memory64::{emit_checked_u64_to_i32, emit_wasm_memory_grow};
use native_compiler::wasm::simd::{
    SimdScratchAlloc, emit_packed_float_binary, emit_packed_float_ternary, emit_packed_float_unary,
    emit_packed_integer_binary, emit_packed_integer_unary,
};
use native_compiler::wasm::validate::{ValidationContract, validate_wasm_binary};
use semantic_vocabulary::{
    PackedFloatBinaryOperation, PackedFloatTernaryOperation, PackedFloatUnaryOperation,
    PackedIntegerBinaryOperation, PackedIntegerUnaryOperation,
};

#[path = "support/wasmtime.rs"]
mod wasmtime;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "omega_wasm_m3_test_{}_{}_{:?}",
            tag,
            std::process::id(),
            std::thread::current().id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create temp test dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn wasmtime_invoke_with_flags(
    dir: &Path,
    wasm_bytes: &[u8],
    flags: &[&str],
    function_name: &str,
    arguments: &[&str],
) -> (bool, String, String) {
    let wasmtime_path = wasmtime::require_wasmtime("m3_simd_atomics_memory64_wasmtime");
    let wasm_path = dir.join("test.wasm");
    std::fs::write(&wasm_path, wasm_bytes).expect("write test.wasm");
    let mut command = Command::new(&wasmtime_path);
    command.arg("run");
    for flag in flags {
        command.arg(flag);
    }
    command.arg("--invoke").arg(function_name).arg(&wasm_path);
    for argument in arguments {
        command.arg(argument);
    }
    let out = command.output().expect("spawn wasmtime run");
    (
        out.status.success(),
        String::from_utf8_lossy(&out.stdout).trim().to_string(),
        String::from_utf8_lossy(&out.stderr).trim().to_string(),
    )
}

struct TestScratch {
    next_local: u32, // Starts at `param_count` so allocated locals follow parameters.
    locals: Vec<ValType>, // Extra locals appended by SIMD emitters for the `DefinedFunction`.
    is_memory64: bool, // Selects `i64` vs `i32` address types during SIMD emission.
}

impl TestScratch {
    fn new(parameter_count: u32, is_memory64: bool) -> Self {
        Self {
            next_local: parameter_count,
            locals: Vec::new(),
            is_memory64,
        }
    }
}

impl SimdScratchAlloc for TestScratch {
    fn alloc_local(&mut self, value_type: ValType) -> u32 {
        let idx = self.next_local;
        self.next_local += 1;
        self.locals.push(value_type);
        idx
    }

    fn is_memory64(&self) -> bool {
        self.is_memory64
    }
}

#[test]
fn simd_all_packed_variants_validate_and_execute_in_wasmtime() {
    // 1. Validate EVERY single PackedInteger* / PackedFloat* variant structurally.
    let int_unaries = [
        PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 { count: 3 },
        PackedIntegerUnaryOperation::WidenU8x8ToI16x8,
        PackedIntegerUnaryOperation::NarrowI16x8ToU8x8Saturating,
        PackedIntegerUnaryOperation::LoadI16x4ZeroExtend,
        PackedIntegerUnaryOperation::WidenU8x4ToI16x8,
        PackedIntegerUnaryOperation::NarrowI16x8ToU8x4Saturating,
        PackedIntegerUnaryOperation::AbsI16x8,
        PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { count: 2 },
        PackedIntegerUnaryOperation::WidenI16x4ToI32x4,
        PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating,
        PackedIntegerUnaryOperation::Deinterleave3U8x16,
        PackedIntegerUnaryOperation::Interleave3U8x16,
        PackedIntegerUnaryOperation::Deinterleave4U8x16,
        PackedIntegerUnaryOperation::Interleave4U8x16,
        PackedIntegerUnaryOperation::Interleave4U8x8,
        PackedIntegerUnaryOperation::WidenDupU8x4ToI16x8,
        PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 { count: 2 },
        PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4,
        PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4,
        PackedIntegerUnaryOperation::MovemaskU8x16,
        PackedIntegerUnaryOperation::MovemaskU32x4,
        PackedIntegerUnaryOperation::MovemaskU64x2,
        PackedIntegerUnaryOperation::ShiftLeftU32x4 { count: 4 },
        PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { count: 4 },
        PackedIntegerUnaryOperation::LoadLeU32x4,
        PackedIntegerUnaryOperation::ShiftLeftI16x8 { count: 3 },
        PackedIntegerUnaryOperation::ShiftRightLogicalI16x8 { count: 3 },
        PackedIntegerUnaryOperation::ShiftLeftU64x2 { count: 5 },
        PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { count: 5 },
        PackedIntegerUnaryOperation::AbsI8x16,
        PackedIntegerUnaryOperation::AbsI32x4,
        PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { count: 4 },
        PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { count: 4 },
    ];
    let int_binaries = [
        PackedIntegerBinaryOperation::WrappingAddI16x8,
        PackedIntegerBinaryOperation::WrappingSubI16x8,
        PackedIntegerBinaryOperation::ShuffleI16x8 {
            lanes: [0, 1, 2, 3, 8, 9, 10, 11],
        },
        PackedIntegerBinaryOperation::WrappingAddU8x16,
        PackedIntegerBinaryOperation::MinI16x8,
        PackedIntegerBinaryOperation::CmpGtI16x8,
        PackedIntegerBinaryOperation::BitAndI16x8,
        PackedIntegerBinaryOperation::BitAndNotI16x8,
        PackedIntegerBinaryOperation::WrappingAddU32x4,
        PackedIntegerBinaryOperation::UdotU8x16ToU32x4,
        PackedIntegerBinaryOperation::BitXorU64x2,
        PackedIntegerBinaryOperation::ClmulStepU64x2,
        PackedIntegerBinaryOperation::AbsDiffI16x8,
        PackedIntegerBinaryOperation::WrappingMulI16x8,
        PackedIntegerBinaryOperation::ShuffleBytesU8x16,
        PackedIntegerBinaryOperation::BitOrU8x16,
        PackedIntegerBinaryOperation::WrappingAddI32x4,
        PackedIntegerBinaryOperation::WrappingMulI32x4,
        PackedIntegerBinaryOperation::WrappingSubI32x4,
        PackedIntegerBinaryOperation::PackI32x4PairToI16x8Saturating,
        PackedIntegerBinaryOperation::ConcatU8x8,
        PackedIntegerBinaryOperation::NarrowPairI16x8ToU8x16Saturating,
        PackedIntegerBinaryOperation::CmpEqU8x16,
        PackedIntegerBinaryOperation::CmpGtI8x16,
        PackedIntegerBinaryOperation::BitAndU8x16,
        PackedIntegerBinaryOperation::BitAndU32x4,
        PackedIntegerBinaryOperation::BitAndNotU32x4,
        PackedIntegerBinaryOperation::BitXorU32x4,
        PackedIntegerBinaryOperation::BitOrU32x4,
        PackedIntegerBinaryOperation::UnpackLowDoublewordsU32x4,
        PackedIntegerBinaryOperation::UnpackHighDoublewordsU32x4,
        PackedIntegerBinaryOperation::UnpackLowQuadwordsU32x4,
        PackedIntegerBinaryOperation::UnpackHighQuadwordsU32x4,
        PackedIntegerBinaryOperation::UnpackLowDoublewordsI32x4,
        PackedIntegerBinaryOperation::UnpackHighDoublewordsI32x4,
        PackedIntegerBinaryOperation::UnpackLowQuadwordsI32x4,
        PackedIntegerBinaryOperation::UnpackHighQuadwordsI32x4,
        PackedIntegerBinaryOperation::WrappingSubU8x16,
        PackedIntegerBinaryOperation::MinU8x16,
        PackedIntegerBinaryOperation::MaxU8x16,
        PackedIntegerBinaryOperation::CmpEqU32x4,
        PackedIntegerBinaryOperation::CmpGtI32x4,
        PackedIntegerBinaryOperation::MulHighI16x8,
        PackedIntegerBinaryOperation::MulHighRoundScaleI16x8,
        PackedIntegerBinaryOperation::WrappingAddU64x2,
        PackedIntegerBinaryOperation::WrappingSubU64x2,
        PackedIntegerBinaryOperation::MaxI16x8,
        PackedIntegerBinaryOperation::CmpEqI16x8,
        PackedIntegerBinaryOperation::WrappingSubU32x4,
        PackedIntegerBinaryOperation::SaturatingAddU8x16,
        PackedIntegerBinaryOperation::SaturatingSubU8x16,
        PackedIntegerBinaryOperation::SaturatingAddI8x16,
        PackedIntegerBinaryOperation::SaturatingSubI8x16,
        PackedIntegerBinaryOperation::SaturatingAddI16x8,
        PackedIntegerBinaryOperation::SaturatingSubI16x8,
        PackedIntegerBinaryOperation::SaturatingAddU16x8,
        PackedIntegerBinaryOperation::SaturatingSubU16x8,
        PackedIntegerBinaryOperation::MinI8x16,
        PackedIntegerBinaryOperation::MaxI8x16,
        PackedIntegerBinaryOperation::MinU16x8,
        PackedIntegerBinaryOperation::MaxU16x8,
        PackedIntegerBinaryOperation::MinI32x4,
        PackedIntegerBinaryOperation::MaxI32x4,
        PackedIntegerBinaryOperation::MinU32x4,
        PackedIntegerBinaryOperation::MaxU32x4,
        PackedIntegerBinaryOperation::AvgU8x16,
        PackedIntegerBinaryOperation::AvgU16x8,
        PackedIntegerBinaryOperation::MulHighU16x8,
        PackedIntegerBinaryOperation::MulAddWordsToI32x4,
        PackedIntegerBinaryOperation::CmpEqU64x2,
        PackedIntegerBinaryOperation::CmpGtI64x2,
    ];
    let float_unaries = [
        PackedFloatUnaryOperation::SplatF32x8,
        PackedFloatUnaryOperation::HsumF32x8,
        PackedFloatUnaryOperation::SqrtF32x4,
        PackedFloatUnaryOperation::SqrtF64x2,
        PackedFloatUnaryOperation::ShuffleF32x4 { control: 0x1b },
    ];
    let float_binaries = [
        PackedFloatBinaryOperation::AddF32x4,
        PackedFloatBinaryOperation::SubF32x4,
        PackedFloatBinaryOperation::MulF32x4,
        PackedFloatBinaryOperation::DivF32x4,
        PackedFloatBinaryOperation::AddF32x8,
        PackedFloatBinaryOperation::SubF32x8,
        PackedFloatBinaryOperation::MulF32x8,
        PackedFloatBinaryOperation::AddF64x2,
        PackedFloatBinaryOperation::SubF64x2,
        PackedFloatBinaryOperation::MulF64x2,
        PackedFloatBinaryOperation::DivF64x2,
        PackedFloatBinaryOperation::CmpEqF32x4,
        PackedFloatBinaryOperation::CmpLtF32x4,
        PackedFloatBinaryOperation::CmpLeF32x4,
        PackedFloatBinaryOperation::CmpEqF64x2,
        PackedFloatBinaryOperation::CmpLtF64x2,
        PackedFloatBinaryOperation::CmpLeF64x2,
    ];
    let float_ternaries = [
        PackedFloatTernaryOperation::FmaF32x4,
        PackedFloatTernaryOperation::FmaF32x8,
        PackedFloatTernaryOperation::FmaF64x2,
    ];

    let arena = MemoryArena::new(false, false, None);
    let layout = arena.finalize_layout();
    let ptr3_type = FuncType {
        params: vec![ValType::I32, ValType::I32, ValType::I32],
        results: Vec::new(),
    };
    let ptr4_type = FuncType {
        params: vec![ValType::I32, ValType::I32, ValType::I32, ValType::I32],
        results: Vec::new(),
    };
    let ptr2_type = FuncType {
        params: vec![ValType::I32, ValType::I32],
        results: Vec::new(),
    };

    for (idx, op) in int_unaries.iter().copied().enumerate() {
        let mut sc = TestScratch::new(2, false);
        let mut body = Vec::new();
        emit_packed_integer_unary(&mut sc, op, 0, 1, &mut body).unwrap();
        let m = WasmModule {
            types: vec![ptr2_type.clone()],
            imports: Vec::new(),
            functions: vec![DefinedFunction {
                type_idx: 0,
                name: None,
                locals: sc.locals,
                body,
            }],
            tables: Vec::new(),
            memories: vec![arena.memory_type(&layout)],
            globals: arena.globals(&layout),
            exports: Vec::new(),
            start: None,
            elements: Vec::new(),
            data: Vec::new(),
            emit_name_section: false,
            custom_sections: Vec::new(),
        };
        validate_wasm_binary(
            &m.encode(),
            &ValidationContract {
                expect_memory64: false,
                expected_imports: Vec::new(),
            },
        )
        .unwrap_or_else(|e| panic!("int_unary[{idx}] {op:?} failed validation: {e:?}"));
    }
    for (idx, op) in int_binaries.iter().copied().enumerate() {
        let mut sc = TestScratch::new(3, false);
        let mut body = Vec::new();
        emit_packed_integer_binary(&mut sc, op, 0, 1, 2, &mut body).unwrap();
        let m = WasmModule {
            types: vec![ptr3_type.clone()],
            imports: Vec::new(),
            functions: vec![DefinedFunction {
                type_idx: 0,
                name: None,
                locals: sc.locals,
                body,
            }],
            tables: Vec::new(),
            memories: vec![arena.memory_type(&layout)],
            globals: arena.globals(&layout),
            exports: Vec::new(),
            start: None,
            elements: Vec::new(),
            data: Vec::new(),
            emit_name_section: false,
            custom_sections: Vec::new(),
        };
        validate_wasm_binary(
            &m.encode(),
            &ValidationContract {
                expect_memory64: false,
                expected_imports: Vec::new(),
            },
        )
        .unwrap_or_else(|e| panic!("int_binary[{idx}] {op:?} failed validation: {e:?}"));
    }
    for (idx, op) in float_unaries.iter().copied().enumerate() {
        let mut sc = TestScratch::new(2, false);
        let mut body = Vec::new();
        emit_packed_float_unary(&mut sc, op, 0, 1, &mut body);
        let m = WasmModule {
            types: vec![ptr2_type.clone()],
            imports: Vec::new(),
            functions: vec![DefinedFunction {
                type_idx: 0,
                name: None,
                locals: sc.locals,
                body,
            }],
            tables: Vec::new(),
            memories: vec![arena.memory_type(&layout)],
            globals: arena.globals(&layout),
            exports: Vec::new(),
            start: None,
            elements: Vec::new(),
            data: Vec::new(),
            emit_name_section: false,
            custom_sections: Vec::new(),
        };
        validate_wasm_binary(
            &m.encode(),
            &ValidationContract {
                expect_memory64: false,
                expected_imports: Vec::new(),
            },
        )
        .unwrap_or_else(|e| panic!("float_unary[{idx}] {op:?} failed validation: {e:?}"));
    }
    for (idx, op) in float_binaries.iter().copied().enumerate() {
        let mut sc = TestScratch::new(3, false);
        let mut body = Vec::new();
        emit_packed_float_binary(&mut sc, op, 0, 1, 2, &mut body);
        let m = WasmModule {
            types: vec![ptr3_type.clone()],
            imports: Vec::new(),
            functions: vec![DefinedFunction {
                type_idx: 0,
                name: None,
                locals: sc.locals,
                body,
            }],
            tables: Vec::new(),
            memories: vec![arena.memory_type(&layout)],
            globals: arena.globals(&layout),
            exports: Vec::new(),
            start: None,
            elements: Vec::new(),
            data: Vec::new(),
            emit_name_section: false,
            custom_sections: Vec::new(),
        };
        validate_wasm_binary(
            &m.encode(),
            &ValidationContract {
                expect_memory64: false,
                expected_imports: Vec::new(),
            },
        )
        .unwrap_or_else(|e| panic!("float_binary[{idx}] {op:?} failed validation: {e:?}"));
    }
    for (idx, op) in float_ternaries.iter().copied().enumerate() {
        let mut sc = TestScratch::new(4, false);
        let mut body = Vec::new();
        emit_packed_float_ternary(&mut sc, op, 0, 1, 2, 3, &mut body);
        let m = WasmModule {
            types: vec![ptr4_type.clone()],
            imports: Vec::new(),
            functions: vec![DefinedFunction {
                type_idx: 0,
                name: None,
                locals: sc.locals,
                body,
            }],
            tables: Vec::new(),
            memories: vec![arena.memory_type(&layout)],
            globals: arena.globals(&layout),
            exports: Vec::new(),
            start: None,
            elements: Vec::new(),
            data: Vec::new(),
            emit_name_section: false,
            custom_sections: Vec::new(),
        };
        validate_wasm_binary(
            &m.encode(),
            &ValidationContract {
                expect_memory64: false,
                expected_imports: Vec::new(),
            },
        )
        .unwrap_or_else(|e| panic!("float_ternary[{idx}] {op:?} failed validation: {e:?}"));
    }

    // 2. Real execution check in Wasmtime for AddU32x4, UdotU8x16ToU32x4, FmaF32x4, HsumF32x8.
    let run_type = FuncType {
        params: Vec::new(),
        results: vec![ValType::I32],
    };
    let mut sc = TestScratch::new(0, false);
    let a = sc.alloc_local(ValType::I32);
    let b = sc.alloc_local(ValType::I32);
    let c = sc.alloc_local(ValType::I32);
    let destination = sc.alloc_local(ValType::I32);
    let mut body = vec![
        Instruction::I32Const(0x1000),
        Instruction::LocalSet(a),
        Instruction::I32Const(0x1100),
        Instruction::LocalSet(b),
        Instruction::I32Const(0x1200),
        Instruction::LocalSet(c),
        Instruction::I32Const(0x1300),
        Instruction::LocalSet(destination),
        // u32x4 add: [10,20,30,40] + [1,2,3,4] -> lane 2 == 33
        Instruction::LocalGet(a),
        Instruction::I32Const(10),
        Instruction::I32Store(MemArg::new(4, 0)),
        Instruction::LocalGet(a),
        Instruction::I32Const(20),
        Instruction::I32Store(MemArg::new(4, 4)),
        Instruction::LocalGet(a),
        Instruction::I32Const(30),
        Instruction::I32Store(MemArg::new(4, 8)),
        Instruction::LocalGet(a),
        Instruction::I32Const(40),
        Instruction::I32Store(MemArg::new(4, 12)),
        Instruction::LocalGet(b),
        Instruction::I32Const(1),
        Instruction::I32Store(MemArg::new(4, 0)),
        Instruction::LocalGet(b),
        Instruction::I32Const(2),
        Instruction::I32Store(MemArg::new(4, 4)),
        Instruction::LocalGet(b),
        Instruction::I32Const(3),
        Instruction::I32Store(MemArg::new(4, 8)),
        Instruction::LocalGet(b),
        Instruction::I32Const(4),
        Instruction::I32Store(MemArg::new(4, 12)),
    ];
    emit_packed_integer_binary(
        &mut sc,
        PackedIntegerBinaryOperation::WrappingAddU32x4,
        a,
        b,
        destination,
        &mut body,
    )
    .unwrap();
    let lane2_sum = sc.alloc_local(ValType::I32);
    body.extend([
        Instruction::LocalGet(destination),
        Instruction::I32Load(MemArg::new(4, 8)),
        Instruction::LocalSet(lane2_sum),
        // udot_u8x16: lane0 bytes [200, 10, 2, 3] dot [2, 3, 4, 5] = 400+30+8+15 = 453
        Instruction::LocalGet(a),
        Instruction::I32Const(0x03020AC8),
        Instruction::I32Store(MemArg::new(4, 0)),
        Instruction::LocalGet(b),
        Instruction::I32Const(0x05040302),
        Instruction::I32Store(MemArg::new(4, 0)),
    ]);
    emit_packed_integer_binary(
        &mut sc,
        PackedIntegerBinaryOperation::UdotU8x16ToU32x4,
        a,
        b,
        destination,
        &mut body,
    )
    .unwrap();
    let udot0 = sc.alloc_local(ValType::I32);
    body.extend([
        Instruction::LocalGet(destination),
        Instruction::I32Load(MemArg::new(4, 0)),
        Instruction::LocalSet(udot0),
        // f32x4 FMA: lane0 = 2.0 * 3.0 + 4.0 = 10.0 -> truncated i32 == 10
        Instruction::LocalGet(a),
        Instruction::F32Const(2.0f32.to_bits()),
        Instruction::F32Store(MemArg::new(4, 0)),
        Instruction::LocalGet(b),
        Instruction::F32Const(3.0f32.to_bits()),
        Instruction::F32Store(MemArg::new(4, 0)),
        Instruction::LocalGet(c),
        Instruction::F32Const(4.0f32.to_bits()),
        Instruction::F32Store(MemArg::new(4, 0)),
    ]);
    emit_packed_float_ternary(
        &mut sc,
        PackedFloatTernaryOperation::FmaF32x4,
        a,
        b,
        c,
        destination,
        &mut body,
    );
    body.extend([
        Instruction::LocalGet(destination),
        Instruction::F32Load(MemArg::new(4, 0)),
        Instruction::I32TruncF32S,
        Instruction::LocalGet(lane2_sum),
        Instruction::I32Add,
        Instruction::LocalGet(udot0),
        Instruction::I32Add,
        Instruction::Return,
    ]);

    let exec_mod = WasmModule {
        types: vec![run_type],
        imports: Vec::new(),
        functions: vec![DefinedFunction {
            type_idx: 0,
            name: Some("simd_smoke".into()),
            locals: sc.locals,
            body,
        }],
        tables: Vec::new(),
        memories: vec![arena.memory_type(&layout)],
        globals: arena.globals(&layout),
        exports: vec![Export {
            name: "simd_smoke".into(),
            kind: ExportKind::Func,
            index: 0,
        }],
        start: None,
        elements: Vec::new(),
        data: Vec::new(),
        emit_name_section: true,
        custom_sections: Vec::new(),
    };
    let exec_bytes = exec_mod.encode();
    validate_wasm_binary(
        &exec_bytes,
        &ValidationContract {
            expect_memory64: false,
            expected_imports: Vec::new(),
        },
    )
    .expect("exec simd module validates");

    let tmp = TempDirGuard::new("simd_exec");
    let (ok, stdout, stderr) =
        wasmtime_invoke_with_flags(tmp.path(), &exec_bytes, &[], "simd_smoke", &[]);
    assert!(
        ok,
        "wasmtime simd failed:\nstdout: {stdout}\nstderr: {stderr}"
    );
    // 33 + 453 + 10 = 496
    assert_eq!(stdout, "496");
}

#[test]
fn atomics_wait_wake_shared_memory_and_unaligned_trap_execute_in_wasmtime() {
    let mut arena = MemoryArena::new(false, true, Some(4));
    let str_address = arena.intern_static(b"ATOMIC_OK", 4);
    assert_eq!(str_address, NULL_GUARD_END);
    let layout = arena.finalize_layout();
    let flag_address = arena.shared_init_flag_addr(&layout);
    let passive_targets = arena.passive_segment_targets();

    let init_type = FuncType {
        params: Vec::new(),
        results: Vec::new(),
    };
    let atomic_type = FuncType {
        params: Vec::new(),
        results: vec![ValType::I32],
    };

    let init_body = build_shared_memory_init_body(flag_address, &passive_targets, false, 0);

    // Function 1: atomic store + fetch_add + cmpxchg + wait32(not-equal=1, timed-out=2) + notify(0) + passive byte check
    let test_body = vec![
        // Verify passive data initialized byte[0] == 'A' (65)
        Instruction::I32Const(str_address as i32),
        Instruction::I32Load8U(MemArg::new(1, 0)),
        // Store 100 at 0x2000, fetch_add 23 -> old=100, load == 123
        Instruction::I32Const(0x2000),
        Instruction::I32Const(100),
        atomic_instruction(SUBOP_I32_ATOMIC_STORE, Some(MemArg::new(4, 0))),
        Instruction::I32Const(0x2000),
        Instruction::I32Const(23),
        atomic_instruction(SUBOP_I32_ATOMIC_RMW_ADD, Some(MemArg::new(4, 0))),
        Instruction::Drop,
        atomic_fence(),
        Instruction::I32Const(0x2000),
        atomic_instruction(SUBOP_I32_ATOMIC_LOAD, Some(MemArg::new(4, 0))),
        Instruction::I32Add, // 65 + 123 = 188
        // Store i64 50 at 0x2008, cmpxchg 50 -> 77 returns prior=50
        Instruction::I32Const(0x2008),
        Instruction::I64Const(50),
        atomic_instruction(SUBOP_I64_ATOMIC_STORE, Some(MemArg::new(8, 0))),
        Instruction::I32Const(0x2008),
        Instruction::I64Const(50),
        Instruction::I64Const(77),
        atomic_instruction(SUBOP_I64_ATOMIC_RMW_CMPXCHG, Some(MemArg::new(8, 0))),
        Instruction::I32WrapI64,
        Instruction::I32Add, // 188 + 50 = 238
        // wait32(0x2000, expected=999, timeout=0) -> 1 (not-equal)
        Instruction::I32Const(0x2000),
        Instruction::LocalSet(0),
        Instruction::I32Const(999),
        Instruction::LocalSet(1),
        Instruction::I64Const(0),
        Instruction::LocalSet(2),
    ];
    let mut full_body = test_body;
    emit_atomic_wait32(0, 1, 2, false, &mut full_body);
    full_body.push(Instruction::I32Add); // 238 + 1 = 239

    // wait64(0x2008, expected=77, timeout=0) -> 2 (timed-out)
    full_body.extend([
        Instruction::I32Const(0x2008),
        Instruction::LocalSet(0),
        Instruction::I64Const(77),
        Instruction::LocalSet(2),
        Instruction::I64Const(0),
        Instruction::LocalSet(3),
    ]);
    emit_atomic_wait64(0, 2, 3, false, &mut full_body);
    full_body.push(Instruction::I32Add); // 239 + 2 = 241

    // notify(0x2000, 1) -> 0
    full_body.extend([
        Instruction::I32Const(0x2000),
        Instruction::LocalSet(0),
        Instruction::I32Const(1),
        Instruction::LocalSet(1),
    ]);
    emit_atomic_notify(0, 1, false, &mut full_body);
    full_body.push(Instruction::I32Add); // 241 + 0 = 241
    full_body.push(Instruction::Return);

    // Function 2 (negative twin): unaligned wait32 MUST trap
    let mut unaligned_body = vec![
        Instruction::I32Const(0x2002), // misaligned!
        Instruction::LocalSet(0),
        Instruction::I32Const(0),
        Instruction::LocalSet(1),
        Instruction::I64Const(0),
        Instruction::LocalSet(2),
    ];
    emit_atomic_wait32(0, 1, 2, false, &mut unaligned_body);
    unaligned_body.push(Instruction::Return);

    let module = WasmModule {
        types: vec![init_type, atomic_type],
        imports: Vec::new(),
        functions: vec![
            DefinedFunction {
                type_idx: 0,
                name: Some("__wasm_init_memory".into()),
                locals: vec![ValType::I32],
                body: init_body,
            },
            DefinedFunction {
                type_idx: 1,
                name: Some("atomics_ok".into()),
                locals: vec![ValType::I32, ValType::I32, ValType::I64, ValType::I64],
                body: full_body,
            },
            DefinedFunction {
                type_idx: 1,
                name: Some("atomics_unaligned_trap".into()),
                locals: vec![ValType::I32, ValType::I32, ValType::I64],
                body: unaligned_body,
            },
        ],
        tables: Vec::new(),
        memories: vec![arena.memory_type(&layout)],
        globals: arena.globals(&layout),
        exports: vec![
            Export {
                name: "memory".into(),
                kind: ExportKind::Memory,
                index: 0,
            },
            Export {
                name: "atomics_ok".into(),
                kind: ExportKind::Func,
                index: 1,
            },
            Export {
                name: "atomics_unaligned_trap".into(),
                kind: ExportKind::Func,
                index: 2,
            },
        ],
        start: Some(0),
        elements: Vec::new(),
        data: arena.data_segments(),
        emit_name_section: true,
        custom_sections: Vec::new(),
    };
    let bytes = module.encode();
    validate_wasm_binary(
        &bytes,
        &ValidationContract {
            expect_memory64: false,
            expected_imports: Vec::new(),
        },
    )
    .expect("shared atomics module validates");

    let tmp = TempDirGuard::new("atomics_shared");
    let flags = ["-W", "threads=y", "-W", "shared-memory=y"];
    let (ok, stdout, stderr) =
        wasmtime_invoke_with_flags(tmp.path(), &bytes, &flags, "atomics_ok", &[]);
    assert!(
        ok,
        "wasmtime atomics failed:\nstdout: {stdout}\nstderr: {stderr}"
    );
    assert_eq!(stdout, "241");

    let (ok_trap, _, stderr_trap) =
        wasmtime_invoke_with_flags(tmp.path(), &bytes, &flags, "atomics_unaligned_trap", &[]);
    assert!(!ok_trap, "unaligned wait32 MUST trap, got ok");
    assert!(
        stderr_trap.contains("unreachable") || stderr_trap.contains("trap"),
        "expected unreachable trap, got: {stderr_trap}"
    );
    // Double check GLOBAL_INIT_ONCE exists when shared
    assert_eq!(GLOBAL_INIT_ONCE, 2);
}

#[test]
fn memory64_grow_and_wasm32_checked_narrowing_execute_in_wasmtime() {
    // 1. wasm64 (`memory64`): verify memory64 limits, i64 heap cursor sync on memory.grow, and i64 load/store.
    let arena64 = MemoryArena::new(true, false, None);
    let layout64 = arena64.finalize_layout();
    let fn_ty64 = FuncType {
        params: Vec::new(),
        results: vec![ValType::I64],
    };
    let mut grow_body = vec![
        Instruction::I64Const(2),
        Instruction::LocalSet(0), // delta_pages = 2
    ];
    emit_wasm_memory_grow(true, 0, 1, 2, &mut grow_body);
    // Write 0x1234_5678_9ABC_DEF0 at new_end - 8, read it back and add old_pages + new heap cursor
    grow_body.extend([
        Instruction::LocalGet(2), // new_end (initial_pages + 2) * 65536
        Instruction::I64Const(8),
        Instruction::I64Sub,
        Instruction::I64Const(42),
        Instruction::I64Store(MemArg::new(8, 0)),
        Instruction::LocalGet(2),
        Instruction::I64Const(8),
        Instruction::I64Sub,
        Instruction::I64Load(MemArg::new(8, 0)),
        Instruction::GlobalGet(GLOBAL_HEAP_CURSOR),
        Instruction::I64Add,
        Instruction::LocalGet(1), // old_pages
        Instruction::I64Add,
        Instruction::Return,
    ]);

    let mod64 = WasmModule {
        types: vec![fn_ty64],
        imports: Vec::new(),
        functions: vec![DefinedFunction {
            type_idx: 0,
            name: Some("mem64_grow".into()),
            locals: vec![ValType::I64, ValType::I64, ValType::I64],
            body: grow_body,
        }],
        tables: Vec::new(),
        memories: vec![arena64.memory_type(&layout64)],
        globals: arena64.globals(&layout64),
        exports: vec![
            Export {
                name: "memory".into(),
                kind: ExportKind::Memory,
                index: 0,
            },
            Export {
                name: "mem64_grow".into(),
                kind: ExportKind::Func,
                index: 0,
            },
        ],
        start: None,
        elements: Vec::new(),
        data: Vec::new(),
        emit_name_section: true,
        custom_sections: Vec::new(),
    };
    let bytes64 = mod64.encode();
    validate_wasm_binary(
        &bytes64,
        &ValidationContract {
            expect_memory64: true,
            expected_imports: Vec::new(),
        },
    )
    .expect("memory64 module validates");

    let tmp = TempDirGuard::new("mem64_and_narrow");
    let flags64 = ["-W", "memory64=y"];
    let (ok64, out64, err64) =
        wasmtime_invoke_with_flags(tmp.path(), &bytes64, &flags64, "mem64_grow", &[]);
    assert!(
        ok64,
        "wasmtime memory64 failed:\nstdout: {out64}\nstderr: {err64}"
    );
    let expected64 = 42 + ((layout64.initial_pages + 2) * 65536) + layout64.initial_pages;
    assert_eq!(out64, expected64.to_string());

    // 2. wasm32 checked u64 -> i32 range narrowing positive & negative twins.
    let arena32 = MemoryArena::new(false, false, None);
    let layout32 = arena32.finalize_layout();
    let check_type = FuncType {
        params: vec![ValType::I64],
        results: vec![ValType::I32],
    };
    let mut narrow_body = vec![Instruction::LocalGet(0)];
    emit_checked_u64_to_i32(1, &mut narrow_body);
    narrow_body.push(Instruction::Return);

    let mod32 = WasmModule {
        types: vec![check_type],
        imports: Vec::new(),
        functions: vec![DefinedFunction {
            type_idx: 0,
            name: Some("narrow_u64".into()),
            locals: vec![ValType::I64],
            body: narrow_body,
        }],
        tables: Vec::new(),
        memories: vec![arena32.memory_type(&layout32)],
        globals: arena32.globals(&layout32),
        exports: vec![Export {
            name: "narrow_u64".into(),
            kind: ExportKind::Func,
            index: 0,
        }],
        start: None,
        elements: Vec::new(),
        data: Vec::new(),
        emit_name_section: false,
        custom_sections: Vec::new(),
    };
    let bytes32 = mod32.encode();
    validate_wasm_binary(
        &bytes32,
        &ValidationContract {
            expect_memory64: false,
            expected_imports: Vec::new(),
        },
    )
    .expect("wasm32 checked narrowing validates");

    let (ok_in_range, out_in, err_in) =
        wasmtime_invoke_with_flags(tmp.path(), &bytes32, &[], "narrow_u64", &["123456"]);
    assert!(ok_in_range, "in-range u64 should succeed: {err_in}");
    assert_eq!(out_in, "123456");

    let (ok_oob, _, err_oob) =
        wasmtime_invoke_with_flags(tmp.path(), &bytes32, &[], "narrow_u64", &["4294967296"]);
    assert!(!ok_oob, "u64 > u32::MAX must trap on wasm32");
    assert!(
        err_oob.contains("unreachable") || err_oob.contains("trap"),
        "expected unreachable trap, got: {err_oob}"
    );
    let _ = GLOBAL_STACK_POINTER;
}

#[test]
fn wasm32_shared_grow_returns_its_own_previous_page_count() {
    let arena = MemoryArena::new(false, true, None);
    let layout = arena.finalize_layout();
    let mut body = Vec::new();
    emit_wasm_memory_grow(false, 0, 1, 2, &mut body);

    // Model a second agent growing the same memory before the first resumes.
    // Leave the first result on the stack and require the second grow to succeed.
    let resume = body
        .iter()
        .position(|instruction| *instruction == Instruction::MemoryGrow(0))
        .expect("grow instruction")
        + 1;
    body.splice(
        resume..resume,
        [
            Instruction::I32Const(1),
            Instruction::MemoryGrow(0),
            Instruction::I32Const(-1),
            Instruction::I32Eq,
            Instruction::If(BlockType::Empty),
            Instruction::Unreachable,
            Instruction::End,
        ],
    );
    body.push(Instruction::Return);

    let module = WasmModule {
        types: vec![FuncType {
            params: vec![ValType::I64],
            results: vec![ValType::I64],
        }],
        functions: vec![DefinedFunction {
            type_idx: 0,
            name: Some("grow".into()),
            locals: vec![ValType::I64, ValType::I32],
            body,
        }],
        memories: vec![arena.memory_type(&layout)],
        globals: arena.globals(&layout),
        exports: vec![Export {
            name: "grow".into(),
            kind: ExportKind::Func,
            index: 0,
        }],
        ..Default::default()
    };
    let bytes = module.encode();
    validate_wasm_binary(
        &bytes,
        &ValidationContract {
            expect_memory64: false,
            expected_imports: Vec::new(),
        },
    )
    .expect("shared wasm32 module validates");

    let directory = TempDirGuard::new("shared_grow");
    let flags = ["-W", "threads=y", "-W", "shared-memory=y"];
    for (delta, expected) in [
        ("0", layout.initial_pages as i64),
        ("2", layout.initial_pages as i64),
        ("65535", -1),
    ] {
        let (success, output, error) =
            wasmtime_invoke_with_flags(directory.path(), &bytes, &flags, "grow", &[delta]);
        assert!(success, "grow({delta}) failed: {error}");
        assert_eq!(output, expected.to_string(), "grow({delta})");
    }
}
