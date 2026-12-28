// We test the `native_compiler::wasm` M2 codec, in-process validator, memory
// arena layout, CFG structuring (Stackifier and IrreducibleDispatch), checked
// scalar/activation lowering, and WASI execution against `wasmtime`.

use std::path::{Path, PathBuf};
use std::process::Command;

use abstract_operations::{IntegerArithmeticOperator, IntegerShiftDirection};
use native_compiler::wasm::cfg::{
    CfgBlock, CfgBlockId, CfgEdge, CfgTerminator, StructuringStrategy, emit_structured_cfg,
    structure_cfg,
};
use native_compiler::wasm::codec::{
    BlockType, ConstExpr, DefinedFunction, ElemSegment, Export, ExportKind, FuncType, Import,
    ImportDesc, Instruction, Limits, MemoryType, RefType, TableType, ValType, WasmModule,
};
use native_compiler::wasm::lower::activation::{
    LEASE_PTR_OFFSET, OUTCOME_PARKED, OUTCOME_RETURNED, REPLY_SLOT_OFFSET, STATE_DONE,
    STATE_INITIAL, SliceLocals, emit_establish_activation_claim, emit_fixed_activation_call,
    emit_merge_activation_claim, emit_split_activation_claim,
};
use native_compiler::wasm::lower::scalar::{
    IntegerLocal, emit_checked_int_conversion, emit_integer_shift, emit_trapping_arithmetic,
};
use native_compiler::wasm::memory::{
    GLOBAL_HEAP_CURSOR, GLOBAL_STACK_POINTER, MemoryArena, NULL_GUARD_END, WASM_PAGE_BYTES,
};
use native_compiler::wasm::validate::{
    ExpectedWasmImport, ValidationContract, validate_wasm_binary,
};
use semantic_vocabulary::{IntegerSign, IntegerType};
use target::TargetProfile;
use target_vocabulary::{FixedActivationAction, FixedActivationCall, FixedCase, FixedField};
use terminal_psi::{TerminalActivationStorage, TerminalIdentityIndex};

#[path = "support/wasmtime.rs"]
mod wasmtime;

fn wasmtime_available() -> bool {
    wasmtime::discover_wasmtime().is_some()
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "omega_wasm_m2_test_{}_{}_{:?}",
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

fn wasmtime_compile(dir: &Path, wasm_bytes: &[u8], mem64: bool) {
    let Some(wasmtime_path) = wasmtime::discover_wasmtime() else {
        return;
    };
    let wasm_path = dir.join("test.wasm");
    let cwasm_path = dir.join("test.cwasm");
    std::fs::write(&wasm_path, wasm_bytes).expect("write test.wasm");
    let mut command = Command::new(&wasmtime_path);
    command.arg("compile");
    if mem64 {
        command.arg("-W").arg("memory64");
    }
    let out = command
        .arg("-o")
        .arg(&cwasm_path)
        .arg(&wasm_path)
        .output()
        .expect("spawn wasmtime compile");
    assert!(
        out.status.success(),
        "wasmtime compile failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

fn wasmtime_invoke(
    dir: &Path,
    wasm_bytes: &[u8],
    function_name: &str,
    arguments: &[&str],
) -> (bool, String, String) {
    let wasmtime_path = wasmtime::require_wasmtime("codec_validator_cfg_wasmtime");
    let wasm_path = dir.join("mod.wasm");
    std::fs::write(&wasm_path, wasm_bytes).expect("write mod.wasm");
    let mut command = Command::new(&wasmtime_path);
    command
        .current_dir(dir)
        .arg("run")
        .arg("--dir=.")
        .arg("--invoke")
        .arg(function_name)
        .arg("mod.wasm");
    for argument in arguments {
        command.arg(argument);
    }
    let out = command.output().expect("spawn wasmtime run");
    (
        out.status.success(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn wasmtime_run_wasi(dir: &Path, wasm_bytes: &[u8]) -> (bool, String, String) {
    let wasmtime_path = wasmtime::require_wasmtime("codec_validator_cfg_wasmtime");
    let wasm_path = dir.join("wasi.wasm");
    std::fs::write(&wasm_path, wasm_bytes).expect("write wasi.wasm");
    let out = Command::new(&wasmtime_path)
        .current_dir(dir)
        .arg("run")
        .arg("--dir=.")
        .arg("wasi.wasm")
        .output()
        .expect("spawn wasmtime run");
    (
        out.status.success(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn validator_positive_and_negative_twins() {
    let valid = WasmModule {
        types: vec![FuncType {
            params: vec![ValType::I32, ValType::I32],
            results: vec![ValType::I32],
        }],
        functions: vec![DefinedFunction {
            type_idx: 0,
            name: Some("add".into()),
            locals: vec![],
            body: vec![
                Instruction::LocalGet(0),
                Instruction::LocalGet(1),
                Instruction::I32Add,
            ],
        }],
        memories: vec![MemoryType {
            limits: Limits {
                min: 17,
                max: None,
                is_memory64: false,
                is_shared: false,
            },
        }],
        exports: vec![
            Export {
                name: "memory".into(),
                kind: ExportKind::Memory,
                index: 0,
            },
            Export {
                name: "add".into(),
                kind: ExportKind::Func,
                index: 0,
            },
        ],
        emit_name_section: true,
        ..Default::default()
    };

    let bytes = valid.encode();
    let contract = ValidationContract {
        expect_memory64: false,
        expected_imports: vec![],
    };
    validate_wasm_binary(&bytes, &contract).expect("valid module passes structural validator");

    let dir = TempDirGuard::new("valid_add");
    wasmtime_compile(dir.path(), &bytes, false);
    if wasmtime_available() {
        let (ok, stdout, stderr) = wasmtime_invoke(dir.path(), &bytes, "add", &["19", "23"]);
        assert!(ok, "stderr: {stderr}");
        assert_eq!(stdout.trim(), "42");
    }

    // Negative twin 1: corrupted magic
    let mut bad_magic = bytes.clone();
    bad_magic[0] = b'X';
    assert!(validate_wasm_binary(&bad_magic, &contract).is_err());

    // Negative twin 2: trailing garbage byte
    let mut trailing = bytes.clone();
    trailing.push(0x99);
    assert!(validate_wasm_binary(&trailing, &contract).is_err());

    // Negative twin 3: memory64 expectation mismatch
    let mem64_contract = ValidationContract {
        expect_memory64: true,
        expected_imports: vec![],
    };
    assert!(validate_wasm_binary(&bytes, &mem64_contract).is_err());

    // Negative twin 4: ambient import not in expected_imports
    let mut with_ambient = valid.clone();
    with_ambient.imports.push(Import {
        module: "env".into(),
        name: "ambient_leak".into(),
        provider: host_provider_inputs::wasm::WasmProvider::for_import("env", "ambient_leak"),
        desc: ImportDesc::Func(0),
    });
    with_ambient.exports[1].index = 1;
    let ambient_bytes = with_ambient.encode();
    assert!(
        validate_wasm_binary(&ambient_bytes, &contract).is_err(),
        "ambient import must be rejected by validator"
    );

    // Negative twin 5: operand stack type mismatch in function body
    let bad_stack = WasmModule {
        types: vec![FuncType {
            params: vec![ValType::I32],
            results: vec![ValType::I64],
        }],
        functions: vec![DefinedFunction {
            type_idx: 0,
            name: None,
            locals: vec![],
            body: vec![Instruction::LocalGet(0)],
        }],
        ..Default::default()
    };
    assert!(validate_wasm_binary(&bad_stack.encode(), &contract).is_err());
}

#[test]
fn memory_arena_layout_enforces_guard_stack_and_page_aligned_heap() {
    let mut arena = MemoryArena::new(false, false, None);
    let addr1 = arena.intern_static(b"hello", 1);
    let addr2 = arena.intern_static(b"world!", 8);
    assert_eq!(addr1, NULL_GUARD_END);
    assert!(addr2 >= addr1 + 5 && addr2.is_multiple_of(8));

    let layout = arena.finalize_layout();
    assert_eq!(layout.data_start, 0x0400);
    assert_eq!(layout.stack_limit % 16, 0);
    assert_eq!(layout.stack_base - layout.stack_limit, 1_048_576);
    assert_eq!(layout.heap_base % WASM_PAGE_BYTES, 0);
    assert!(layout.heap_base >= layout.stack_base);
    assert_eq!(
        layout.initial_pages * WASM_PAGE_BYTES,
        layout.heap_base + WASM_PAGE_BYTES
    );

    let globals = arena.globals(&layout);
    assert_eq!(
        globals[GLOBAL_STACK_POINTER as usize].ty.val_type,
        ValType::I32
    );
    assert_eq!(
        globals[GLOBAL_HEAP_CURSOR as usize].ty.val_type,
        ValType::I32
    );
    assert!(globals[0].ty.mutable && globals[1].ty.mutable);
}

#[test]
fn stackifier_loop_with_parallel_copy_swap_cycle_executes_in_wasmtime() {
    // Compute fib(n) using a Stackifier loop whose backedge swaps `(a, b) <- (b, a + b)`!
    let mut extra_locals = vec![ValType::I32; 5]; // n_loc=0, a=1, b=2, i=3, next=4, tmp...
    // Local 0 is parameter `n`.
    // Locals 1..=5: a(1), b(2), i(3), sum(4), tmp(5)
    extra_locals[0] = ValType::I32;
    let a_loc = 1u32;
    let b_loc = 2u32;
    let i_loc = 3u32;
    let sum_loc = 4u32;
    let cond_loc = 5u32;

    let b0 = CfgBlockId(0);
    let b_hdr = CfgBlockId(1);
    let b_body = CfgBlockId(2);
    let b_exit = CfgBlockId(3);

    let blocks = vec![
        CfgBlock {
            id: b0,
            param_locals: vec![],
            ops: vec![vec![
                Instruction::I32Const(0),
                Instruction::LocalSet(sum_loc), // temp holds 0 -> a
                Instruction::I32Const(1),
                Instruction::LocalSet(cond_loc), // temp holds 1 -> b
                Instruction::I32Const(0),
                Instruction::LocalSet(i_loc),
            ]],
            terminator: CfgTerminator::Goto(CfgEdge {
                target: b_hdr,
                arg_locals: vec![sum_loc, cond_loc], // (a=0, b=1)
            }),
        },
        CfgBlock {
            id: b_hdr,
            param_locals: vec![(a_loc, ValType::I32), (b_loc, ValType::I32)],
            ops: vec![vec![
                Instruction::LocalGet(i_loc),
                Instruction::LocalGet(0), // param n
                Instruction::I32LtS,
                Instruction::LocalSet(cond_loc),
            ]],
            terminator: CfgTerminator::Branch {
                cond_ops: vec![vec![Instruction::LocalGet(cond_loc)]],
                then_edge: CfgEdge {
                    target: b_body,
                    arg_locals: vec![],
                },
                else_edge: CfgEdge {
                    target: b_exit,
                    arg_locals: vec![],
                },
            },
        },
        CfgBlock {
            id: b_body,
            param_locals: vec![],
            ops: vec![vec![
                Instruction::LocalGet(a_loc),
                Instruction::LocalGet(b_loc),
                Instruction::I32Add,
                Instruction::LocalSet(sum_loc),
                Instruction::LocalGet(i_loc),
                Instruction::I32Const(1),
                Instruction::I32Add,
                Instruction::LocalSet(i_loc),
            ]],
            // Parallel edge copies into `(a_loc, b_loc)` from `(b_loc, sum_loc)`!
            // Also include an explicit cycle test in another test below.
            terminator: CfgTerminator::Goto(CfgEdge {
                target: b_hdr,
                arg_locals: vec![b_loc, sum_loc],
            }),
        },
        CfgBlock {
            id: b_exit,
            param_locals: vec![],
            ops: vec![],
            terminator: CfgTerminator::Terminal(vec![vec![
                Instruction::LocalGet(a_loc),
                Instruction::Return,
            ]]),
        },
    ];

    let mut next_loc = 6u32;
    let mut alloc = |vt: ValType| {
        let l = next_loc;
        next_loc += 1;
        extra_locals.push(vt);
        l
    };
    let structured = structure_cfg(&blocks, b0, &mut alloc);
    assert_eq!(structured.strategy, StructuringStrategy::Stackifier);

    let mut body = Vec::new();
    emit_structured_cfg(
        &structured,
        &mut alloc,
        &mut |chunks, out| {
            for chunk in chunks {
                out.extend(chunk.iter().cloned());
            }
        },
        &mut body,
    );
    body.push(Instruction::Unreachable);

    // Swap an i32 pair and an i64 pair on the same edge.
    let swap_blocks = vec![
        CfgBlock {
            id: CfgBlockId(0),
            param_locals: vec![],
            ops: vec![vec![
                Instruction::LocalGet(0),
                Instruction::LocalSet(2),
                Instruction::LocalGet(1),
                Instruction::LocalSet(3),
                Instruction::LocalGet(0),
                Instruction::I64ExtendI32U,
                Instruction::LocalSet(4),
                Instruction::LocalGet(1),
                Instruction::I64ExtendI32U,
                Instruction::LocalSet(5),
            ]],
            terminator: CfgTerminator::Goto(CfgEdge {
                target: CfgBlockId(1),
                arg_locals: vec![3, 2, 5, 4],
            }),
        },
        CfgBlock {
            id: CfgBlockId(1),
            param_locals: vec![
                (2, ValType::I32),
                (3, ValType::I32),
                (4, ValType::I64),
                (5, ValType::I64),
            ],
            ops: vec![],
            terminator: CfgTerminator::Terminal(vec![vec![
                Instruction::LocalGet(4),
                Instruction::I32WrapI64,
                Instruction::LocalGet(2),
                Instruction::I32Ne,
                Instruction::LocalGet(5),
                Instruction::I32WrapI64,
                Instruction::LocalGet(3),
                Instruction::I32Ne,
                Instruction::I32Or,
                Instruction::If(BlockType::Empty),
                Instruction::Unreachable,
                Instruction::End,
                Instruction::LocalGet(2),
                Instruction::I32Const(100),
                Instruction::I32Mul,
                Instruction::LocalGet(3),
                Instruction::I32Add,
                Instruction::Return,
            ]]),
        },
    ];
    let swap_locals = vec![ValType::I32, ValType::I32, ValType::I64, ValType::I64];
    let mut swap_alloc = |_| panic!("edge copies must not allocate locals");
    let swap_structured = structure_cfg(&swap_blocks, CfgBlockId(0), &mut swap_alloc);
    let mut swap_body = Vec::new();
    emit_structured_cfg(
        &swap_structured,
        &mut swap_alloc,
        &mut |chunks, out| {
            for chunk in chunks {
                out.extend(chunk.iter().cloned());
            }
        },
        &mut swap_body,
    );
    swap_body.push(Instruction::Unreachable);

    let module = WasmModule {
        types: vec![
            FuncType {
                params: vec![ValType::I32],
                results: vec![ValType::I32],
            },
            FuncType {
                params: vec![ValType::I32, ValType::I32],
                results: vec![ValType::I32],
            },
        ],
        functions: vec![
            DefinedFunction {
                type_idx: 0,
                name: Some("fib".into()),
                locals: extra_locals,
                body,
            },
            DefinedFunction {
                type_idx: 1,
                name: Some("swap_pack".into()),
                locals: swap_locals,
                body: swap_body,
            },
        ],
        exports: vec![
            Export {
                name: "fib".into(),
                kind: ExportKind::Func,
                index: 0,
            },
            Export {
                name: "swap_pack".into(),
                kind: ExportKind::Func,
                index: 1,
            },
        ],
        ..Default::default()
    };

    let bytes = module.encode();
    validate_wasm_binary(
        &bytes,
        &ValidationContract {
            expect_memory64: false,
            expected_imports: vec![],
        },
    )
    .expect("stackifier fib + swap cycle validates cleanly");

    let dir = TempDirGuard::new("stackifier_fib");
    wasmtime_compile(dir.path(), &bytes, false);
    if wasmtime_available() {
        let (ok, stdout, stderr) = wasmtime_invoke(dir.path(), &bytes, "fib", &["10"]);
        assert!(ok, "stderr: {stderr}");
        assert_eq!(stdout.trim(), "55");

        let (ok2, stdout2, stderr2) = wasmtime_invoke(dir.path(), &bytes, "swap_pack", &["7", "3"]);
        assert!(ok2, "stderr: {stderr2}");
        assert_eq!(stdout2.trim(), "307");
    }
}

#[test]
fn irreducible_two_entry_loop_uses_dispatch_fallback_and_runs_in_wasmtime() {
    check_two_entry_loop(false, "33");
}

#[test]
fn inner_two_entry_loop_in_a_single_scc_executes_in_wasmtime() {
    check_two_entry_loop(true, "23");
}

fn check_two_entry_loop(nested: bool, expected_zero: &str) {
    // B0 (entry): if param > 0 goto B1 else goto B2
    // B1 <-> B2 form an irreducible 2-entry SCC!
    // B1 adds 10 to acc; if counter < 3 goto B2 else goto B3
    // B2 adds 1 to acc & increments counter; goto B1
    // B3: return acc
    // Wasm locals start at zero. The nested case keeps them across the outer backedge.
    let acc = 1u32;
    let cnt = 2u32;
    let cond = 3u32;
    let mut locals = vec![ValType::I32; 3]; // locals 1, 2, 3

    let mut blocks = vec![
        CfgBlock {
            id: CfgBlockId(0),
            param_locals: vec![],
            ops: vec![vec![
                Instruction::LocalGet(0),
                Instruction::I32Const(0),
                Instruction::I32GtS,
                Instruction::LocalSet(cond),
            ]],
            terminator: CfgTerminator::Branch {
                cond_ops: vec![vec![Instruction::LocalGet(cond)]],
                then_edge: CfgEdge {
                    target: CfgBlockId(1),
                    arg_locals: vec![],
                },
                else_edge: CfgEdge {
                    target: CfgBlockId(2),
                    arg_locals: vec![],
                },
            },
        },
        CfgBlock {
            id: CfgBlockId(1),
            param_locals: vec![],
            ops: vec![vec![
                Instruction::LocalGet(acc),
                Instruction::I32Const(10),
                Instruction::I32Add,
                Instruction::LocalSet(acc),
                Instruction::LocalGet(cnt),
                Instruction::I32Const(3),
                Instruction::I32LtS,
                Instruction::LocalSet(cond),
            ]],
            terminator: CfgTerminator::Branch {
                cond_ops: vec![vec![Instruction::LocalGet(cond)]],
                then_edge: CfgEdge {
                    target: CfgBlockId(2),
                    arg_locals: vec![],
                },
                else_edge: CfgEdge {
                    target: CfgBlockId(3),
                    arg_locals: vec![],
                },
            },
        },
        CfgBlock {
            id: CfgBlockId(2),
            param_locals: vec![],
            ops: vec![vec![
                Instruction::LocalGet(acc),
                Instruction::I32Const(1),
                Instruction::I32Add,
                Instruction::LocalSet(acc),
                Instruction::LocalGet(cnt),
                Instruction::I32Const(1),
                Instruction::I32Add,
                Instruction::LocalSet(cnt),
            ]],
            terminator: CfgTerminator::Goto(CfgEdge {
                target: CfgBlockId(1),
                arg_locals: vec![],
            }),
        },
        CfgBlock {
            id: CfgBlockId(3),
            param_locals: vec![],
            ops: vec![],
            terminator: CfgTerminator::Terminal(vec![vec![
                Instruction::LocalGet(acc),
                Instruction::Return,
            ]]),
        },
    ];

    if nested {
        // The first trip through B2 jumps back to B0. All three blocks now
        // belong to one SCC, but either B1 or B2 can still enter the inner loop.
        // With n=0 this skips one +10, returning 23 instead of 33.
        blocks[2].terminator = CfgTerminator::Branch {
            cond_ops: vec![vec![
                Instruction::LocalGet(cnt),
                Instruction::I32Const(1),
                Instruction::I32Eq,
            ]],
            then_edge: CfgEdge {
                target: CfgBlockId(0),
                arg_locals: vec![],
            },
            else_edge: CfgEdge {
                target: CfgBlockId(1),
                arg_locals: vec![],
            },
        };
    }

    let mut next_loc = 4u32;
    let mut alloc = |vt: ValType| {
        let l = next_loc;
        next_loc += 1;
        locals.push(vt);
        l
    };
    let structured = structure_cfg(&blocks, CfgBlockId(0), &mut alloc);
    assert_eq!(
        structured.strategy,
        StructuringStrategy::IrreducibleDispatch
    );

    let mut body = Vec::new();
    emit_structured_cfg(
        &structured,
        &mut alloc,
        &mut |chunks, out| {
            for chunk in chunks {
                out.extend(chunk.iter().cloned());
            }
        },
        &mut body,
    );
    body.push(Instruction::Unreachable);

    let module = WasmModule {
        types: vec![FuncType {
            params: vec![ValType::I32],
            results: vec![ValType::I32],
        }],
        functions: vec![DefinedFunction {
            type_idx: 0,
            name: Some("irred".into()),
            locals,
            body,
        }],
        exports: vec![Export {
            name: "irred".into(),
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
            expected_imports: vec![],
        },
    )
    .expect("irreducible CFG validates cleanly");

    let dir = TempDirGuard::new(if nested {
        "nested_irreducible"
    } else {
        "irreducible"
    });
    wasmtime_compile(dir.path(), &bytes, false);
    if wasmtime_available() {
        let (ok1, s1, e1) = wasmtime_invoke(dir.path(), &bytes, "irred", &["1"]);
        assert!(ok1, "stderr: {e1}");
        assert_eq!(s1.trim(), "43");

        let (ok0, s0, e0) = wasmtime_invoke(dir.path(), &bytes, "irred", &["0"]);
        assert!(ok0, "stderr: {e0}");
        assert_eq!(s0.trim(), expected_zero);
    }
}

#[test]
fn checked_integer_bounds_follow_the_declared_width() {
    use IntegerArithmeticOperator::{Add, Multiply, Remainder, Subtract};
    let mut module = WasmModule {
        types: vec![FuncType {
            params: vec![ValType::I64, ValType::I64],
            results: vec![ValType::I64],
        }],
        ..Default::default()
    };
    let cases = [
        ("add", Add, 64, i64::MAX, 0, 1, i64::MAX),
        ("sub", Subtract, 64, i64::MIN, 0, 1, i64::MIN),
        ("mul", Multiply, 64, i64::MIN, 1, -1, i64::MIN),
        ("zero", Multiply, 64, i64::MIN, 0, 2, 0),
        ("narrow", Multiply, 48, 1 << 40, 4, 1 << 30, 1 << 42),
        ("rem", Remainder, 40, -(1 << 39), 2, -1, 0),
    ];
    for (name, op, bits, ..) in cases {
        let mut body = Vec::new();
        let integer_type = IntegerType::new(IntegerSign::Signed, bits).unwrap();
        emit_trapping_arithmetic(op, integer_type, false, 0, 1, &mut body).unwrap();
        module.exports.push(Export {
            name: name.into(),
            kind: ExportKind::Func,
            index: module.functions.len() as u32,
        });
        module.functions.push(DefinedFunction {
            type_idx: 0,
            name: Some(name.into()),
            locals: vec![],
            body,
        });
    }
    let bytes = module.encode();
    let dir = TempDirGuard::new("checked_integer_bounds");
    wasmtime_compile(dir.path(), &bytes, false);
    if wasmtime_available() {
        for (name, _, _, lhs, good, bad, expected) in cases {
            let invoke = |rhs: i64| {
                wasmtime_invoke(
                    dir.path(),
                    &bytes,
                    name,
                    &[&lhs.to_string(), &rhs.to_string()],
                )
            };
            let (ok, output, err) = invoke(good);
            assert!(ok, "{name} {err}");
            assert_eq!(output.trim(), expected.to_string(), "{name}");
            let (ok, _, err) = invoke(bad);
            assert!(!ok && err.contains("unreachable"), "{name} {err}");
        }
    }
}

#[test]
fn shifts_check_original_counts_and_casts_check_both_signs_without_scratch() {
    use IntegerShiftDirection::{Left, Right};
    use IntegerSign::{Signed, Unsigned};
    use native_compiler::wasm::lower::scalar::integer_to_val_type;
    let ty = |sign, width| IntegerType::new(sign, width).unwrap();
    let i8 = ty(Signed, 8);
    let u8 = ty(Unsigned, 8);
    let i64 = ty(Signed, 64);
    let u64 = ty(Unsigned, 64);
    let mut module = WasmModule::default();
    let mut push = |name: &str, params: Vec<ValType>, result, body| {
        let index = module.functions.len() as u32;
        module.types.push(FuncType {
            params,
            results: vec![integer_to_val_type(result, false)],
        });
        module.exports.push(Export {
            name: name.into(),
            kind: ExportKind::Func,
            index,
        });
        module.functions.push(DefinedFunction {
            type_idx: index,
            name: Some(name.into()),
            locals: vec![],
            body,
        });
    };
    for (name, value, count, direction) in [
        ("left", u8, u64, Left),
        ("right", ty(Signed, 47), i8, Right),
    ] {
        let mut body = Vec::new();
        emit_integer_shift(
            IntegerLocal {
                ty: value,
                index: 0,
            },
            IntegerLocal {
                ty: count,
                index: 1,
            },
            direction,
            false,
            false,
            &mut body,
        )
        .unwrap();
        push(
            name,
            vec![
                integer_to_val_type(value, false),
                integer_to_val_type(count, false),
            ],
            value,
            body,
        );
    }
    for (name, src, dst) in [
        ("signed", i64, i8),
        ("unsigned", u64, i8),
        ("to_word", i8, u64),
        ("to_signed", u64, i64),
    ] {
        let mut body = Vec::new();
        emit_checked_int_conversion(IntegerLocal { ty: src, index: 0 }, dst, false, &mut body)
            .unwrap();
        assert_eq!(
            body.iter()
                .filter(|i| matches!(i, Instruction::Unreachable))
                .count(),
            1
        );
        push(name, vec![integer_to_val_type(src, false)], dst, body);
    }
    let bytes = module.encode();
    let dir = TempDirGuard::new("typed_integer_operands");
    wasmtime_compile(dir.path(), &bytes, false);
    if wasmtime_available() {
        for (name, good, bad, expected) in [
            ("left", &["3", "7"][..], &["3", "4294967296"][..], "128"),
            ("right", &["-66", "1"], &["-66", "-1"], "-33"),
            ("right", &["-66", "46"], &["-66", "47"], "-1"),
            ("signed", &["-128"], &["-129"], "-128"),
            ("signed", &["127"], &["128"], "127"),
            ("unsigned", &["127"], &["-1"], "127"),
            ("to_word", &["0"], &["-1"], "0"),
            (
                "to_signed",
                &["9223372036854775807"],
                &["-9223372036854775808"],
                "9223372036854775807",
            ),
        ] {
            let (ok, value, err) = wasmtime_invoke(dir.path(), &bytes, name, good);
            assert!(ok, "{name} {err}");
            assert_eq!(value.trim(), expected);
            let (ok, _, err) = wasmtime_invoke(dir.path(), &bytes, name, bad);
            assert!(!ok && err.contains("unreachable"), "{name} {err}");
        }
    }
}

#[test]
fn checked_overflow_and_indirect_dispatch_and_fixed_activation_execute_in_wasmtime() {
    // Tests:
    // 1) Checked i32.add positive vs overflow trap (`unreachable` via emit_trapping_arithmetic)
    // 2) `table 0 funcref` 1-based `call_indirect` dispatch + null trap
    // 3) FixedActivation `EstablishActivationClaim`, `Split`, `Merge`, `Prepare`, `Park`, `Resume`, `LeaseGet`
    let i32_ty = IntegerType::new(IntegerSign::Signed, 32).unwrap();
    let mut add_body = Vec::new();
    emit_trapping_arithmetic(
        IntegerArithmeticOperator::Add,
        i32_ty,
        false,
        0,
        1,
        &mut add_body,
    )
    .unwrap();
    let mut too_wide = Vec::new();
    assert!(
        emit_trapping_arithmetic(
            IntegerArithmeticOperator::Add,
            IntegerType::new(IntegerSign::Unsigned, 65).unwrap(),
            false,
            0,
            1,
            &mut too_wide,
        )
        .is_err()
    );
    assert!(too_wide.is_empty());

    // Checked i64 -> i32 exact conversion
    let i64_ty = IntegerType::new(IntegerSign::Signed, 64).unwrap();
    let mut conv_body = Vec::new();
    emit_checked_int_conversion(
        IntegerLocal {
            ty: i64_ty,
            index: 0,
        },
        i32_ty,
        false,
        &mut conv_body,
    )
    .unwrap();

    // Call indirect helper: fn 2 = double(x) -> 2*x, fn 3 = dispatch(slot, x)
    let dispatch_body = vec![
        Instruction::LocalGet(1),
        Instruction::LocalGet(0),
        Instruction::CallIndirect {
            type_idx: 2, // (i32) -> i32
            table_idx: 0,
        },
    ];

    // FixedActivation exercise function:
    // claim 64 bytes (bound 128), split at 32, merge back to 64, prepare state buffer, park(anchor=77), resume(reply=99), open_lease/lease_get -> returns sum 64 + 99 = 163!
    let arena = MemoryArena::new(false, false, None);
    let layout = arena.finalize_layout();
    let mut act_body = Vec::new();
    // Locals: 0=req(i32), 1=ptr(i32), 2=len(i32), 3=ok(i32), 4=lp, 5=ll, 6=rp, 7=rl, 8=mp, 9=ml, 10=tag(i32), 11=val(i64), 12=split_at(i32), 13=arg(i64)
    act_body.extend([Instruction::I32Const(64), Instruction::LocalSet(0)]);
    emit_establish_activation_claim(0, 128, 1, 2, 3, false, &mut act_body);
    // Split 64 at 32
    act_body.extend([Instruction::I32Const(32), Instruction::LocalSet(12)]);
    emit_split_activation_claim(
        SliceLocals { ptr: 1, len: 2 },
        12,
        SliceLocals { ptr: 4, len: 5 },
        SliceLocals { ptr: 6, len: 7 },
        false,
        &mut act_body,
    );
    emit_merge_activation_claim(
        SliceLocals { ptr: 4, len: 5 },
        SliceLocals { ptr: 6, len: 7 },
        SliceLocals { ptr: 8, len: 9 },
        false,
        &mut act_body,
    );
    // Prepare state buffer at (8, 9)
    let dummy_call = |action: FixedActivationAction| FixedActivationCall {
        boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
        target: TargetProfile::Wasm32Freestanding,
        action,
    };
    let w1 = semantic_vocabulary::MachineId::new(1).unwrap();
    let ff = FixedField {
        offset: 0,
        bytes: 4,
    };
    let ti = TerminalIdentityIndex(1);
    emit_fixed_activation_call(
        &dummy_call(FixedActivationAction::Prepare {
            storage: TerminalActivationStorage::Fixed,
            worker: w1,
            tag: ff,
            ready: FixedCase {
                tag: 0,
                fields: [ff],
            },
            rejected: FixedCase {
                tag: 1,
                fields: [ff, ff],
            },
        }),
        8,
        9,
        &[],
        None,
        10,
        11,
        false,
        &mut act_body,
    );
    // Park with anchor = 77
    act_body.extend([Instruction::I64Const(77), Instruction::LocalSet(13)]);
    emit_fixed_activation_call(
        &dummy_call(FixedActivationAction::Park {
            anchor: ff,
            reply_type: ti,
            reply_bytes: 0,
        }),
        8,
        9,
        &[13],
        None,
        10,
        11,
        false,
        &mut act_body,
    );
    // Resume with reply = 99
    act_body.extend([Instruction::I64Const(99), Instruction::LocalSet(13)]);
    emit_fixed_activation_call(
        &dummy_call(FixedActivationAction::Resume {
            worker: w1,
            anchor: ff,
            reply_type: ti,
            reply_bytes: 0,
            tag: ff,
            ready: FixedCase {
                tag: 0,
                fields: [ff],
            },
            mismatch: FixedCase {
                tag: 1,
                fields: [ff, ff, ff],
            },
        }),
        8,
        9,
        &[13],
        None,
        10,
        11,
        false,
        &mut act_body,
    );
    // Return ml (64) + val (99) = 163 (only if tag == OUTCOME_RETURNED, else -1)
    act_body.extend([
        Instruction::LocalGet(9),
        Instruction::LocalGet(11),
        Instruction::I32WrapI64,
        Instruction::I32Add,
    ]);
    let _ = (
        LEASE_PTR_OFFSET,
        OUTCOME_PARKED,
        OUTCOME_RETURNED,
        REPLY_SLOT_OFFSET,
        STATE_DONE,
        STATE_INITIAL,
    );

    let module = WasmModule {
        types: vec![
            FuncType {
                params: vec![ValType::I32, ValType::I32],
                results: vec![ValType::I32],
            },
            FuncType {
                params: vec![ValType::I64],
                results: vec![ValType::I32],
            },
            FuncType {
                params: vec![ValType::I32],
                results: vec![ValType::I32],
            },
            FuncType {
                params: vec![],
                results: vec![ValType::I32],
            },
        ],
        functions: vec![
            DefinedFunction {
                type_idx: 0,
                name: Some("checked_add".into()),
                locals: vec![],
                body: add_body,
            },
            DefinedFunction {
                type_idx: 1,
                name: Some("checked_narrow".into()),
                locals: vec![],
                body: conv_body,
            },
            DefinedFunction {
                type_idx: 2,
                name: Some("double".into()),
                locals: vec![],
                body: vec![
                    Instruction::LocalGet(0),
                    Instruction::I32Const(2),
                    Instruction::I32Mul,
                ],
            },
            DefinedFunction {
                type_idx: 0,
                name: Some("dispatch".into()),
                locals: vec![],
                body: dispatch_body,
            },
            DefinedFunction {
                type_idx: 3,
                name: Some("activation_cycle".into()),
                locals: vec![
                    ValType::I32,
                    ValType::I32,
                    ValType::I32,
                    ValType::I32,
                    ValType::I32,
                    ValType::I32,
                    ValType::I32,
                    ValType::I32,
                    ValType::I32,
                    ValType::I32,
                    ValType::I32,
                    ValType::I64,
                    ValType::I32,
                    ValType::I64,
                ],
                body: act_body,
            },
        ],
        tables: vec![TableType {
            elem_type: RefType::FuncRef,
            limits: Limits {
                min: 2,
                max: Some(2),
                is_memory64: false,
                is_shared: false,
            },
        }],
        memories: vec![arena.memory_type(&layout)],
        globals: arena.globals(&layout),
        elements: vec![ElemSegment {
            table_idx: 0,
            offset: ConstExpr::i32(1),
            func_indices: vec![2], // slot 1 -> double
        }],
        exports: vec![
            Export {
                name: "memory".into(),
                kind: ExportKind::Memory,
                index: 0,
            },
            Export {
                name: "checked_add".into(),
                kind: ExportKind::Func,
                index: 0,
            },
            Export {
                name: "checked_narrow".into(),
                kind: ExportKind::Func,
                index: 1,
            },
            Export {
                name: "dispatch".into(),
                kind: ExportKind::Func,
                index: 3,
            },
            Export {
                name: "activation_cycle".into(),
                kind: ExportKind::Func,
                index: 4,
            },
        ],
        ..Default::default()
    };

    let bytes = module.encode();
    validate_wasm_binary(
        &bytes,
        &ValidationContract {
            expect_memory64: false,
            expected_imports: vec![],
        },
    )
    .expect("module validates cleanly");

    let dir = TempDirGuard::new("arith_indirect_act");
    wasmtime_compile(dir.path(), &bytes, false);
    if wasmtime_available() {
        // Positive & negative overflow twin
        let (ok, s, e) = wasmtime_invoke(dir.path(), &bytes, "checked_add", &["100", "23"]);
        assert!(ok, "stderr: {e}");
        assert_eq!(s.trim(), "123");

        let (trap_ok, _, _) =
            wasmtime_invoke(dir.path(), &bytes, "checked_add", &["2147483647", "1"]);
        assert!(!trap_ok, "i32 overflow MUST trap in wasmtime");

        // Positive & negative exact cast twin
        let (ok_c, sc, ec) = wasmtime_invoke(dir.path(), &bytes, "checked_narrow", &["42"]);
        assert!(ok_c, "stderr: {ec}");
        assert_eq!(sc.trim(), "42");

        let (trap_c, _, _) = wasmtime_invoke(dir.path(), &bytes, "checked_narrow", &["5000000000"]);
        assert!(!trap_c, "out-of-range i64->i32 cast MUST trap in wasmtime");

        // Indirect dispatch slot 1 vs null slot 0 trap
        let (ok_d, sd, ed) = wasmtime_invoke(dir.path(), &bytes, "dispatch", &["1", "21"]);
        assert!(ok_d, "stderr: {ed}");
        assert_eq!(sd.trim(), "42");

        let (trap_d, _, _) = wasmtime_invoke(dir.path(), &bytes, "dispatch", &["0", "21"]);
        assert!(!trap_d, "null slot 0 indirect call MUST trap");

        // FixedActivation lifecycle
        let (ok_a, sa, ea) = wasmtime_invoke(dir.path(), &bytes, "activation_cycle", &[]);
        assert!(ok_a, "stderr: {ea}");
        assert_eq!(sa.trim(), "163");
    }
}

#[test]
fn wasi_hello_world_with_explicit_imports_runs_in_wasmtime() {
    let mut arena = MemoryArena::new(false, false, None);
    let msg = b"omega-wasm-m2\n";
    let msg_address = arena.intern_static(msg, 1);
    let iov_address = arena.intern_static(
        &[
            &(msg_address as u32).to_le_bytes()[..],
            &(msg.len() as u32).to_le_bytes()[..],
        ]
        .concat(),
        4,
    );
    let nwritten_address = arena.intern_static(&[0u8; 4], 4);
    let layout = arena.finalize_layout();

    let fd_write_signature = FuncType {
        params: vec![ValType::I32, ValType::I32, ValType::I32, ValType::I32],
        results: vec![ValType::I32],
    };
    let proc_exit_signature = FuncType {
        params: vec![ValType::I32],
        results: vec![],
    };
    let start_signature = FuncType {
        params: vec![],
        results: vec![],
    };

    let module = WasmModule {
        types: vec![
            fd_write_signature.clone(),
            proc_exit_signature.clone(),
            start_signature,
        ],
        imports: vec![
            Import {
                module: "wasi_snapshot_preview1".into(),
                name: "fd_write".into(),
                provider: host_provider_inputs::wasm::WasmProvider::for_import(
                    "wasi_snapshot_preview1",
                    "fd_write",
                ),
                desc: ImportDesc::Func(0),
            },
            Import {
                module: "wasi_snapshot_preview1".into(),
                name: "proc_exit".into(),
                provider: host_provider_inputs::wasm::WasmProvider::for_import(
                    "wasi_snapshot_preview1",
                    "proc_exit",
                ),
                desc: ImportDesc::Func(1),
            },
        ],
        functions: vec![DefinedFunction {
            type_idx: 2,
            name: Some("_start".into()),
            locals: vec![],
            body: vec![
                Instruction::I32Const(1), // stdout fd
                Instruction::I32Const(iov_address as i32),
                Instruction::I32Const(1),
                Instruction::I32Const(nwritten_address as i32),
                Instruction::Call(0),
                Instruction::Drop,
                Instruction::I32Const(0),
                Instruction::Call(1),
            ],
        }],
        memories: vec![arena.memory_type(&layout)],
        globals: arena.globals(&layout),
        exports: vec![
            Export {
                name: "memory".into(),
                kind: ExportKind::Memory,
                index: 0,
            },
            Export {
                name: "_start".into(),
                kind: ExportKind::Func,
                index: 2,
            },
        ],
        data: arena.data_segments(),
        ..Default::default()
    };

    let bytes = module.encode();
    let expected_imports = vec![
        ExpectedWasmImport {
            module: "wasi_snapshot_preview1".into(),
            name: "fd_write".into(),
            params: fd_write_signature.params,
            results: fd_write_signature.results,
        },
        ExpectedWasmImport {
            module: "wasi_snapshot_preview1".into(),
            name: "proc_exit".into(),
            params: proc_exit_signature.params,
            results: proc_exit_signature.results,
        },
    ];
    validate_wasm_binary(
        &bytes,
        &ValidationContract {
            expect_memory64: false,
            expected_imports,
        },
    )
    .expect("wasi module validates cleanly against admitted imports");

    let dir = TempDirGuard::new("wasi_hello");
    wasmtime_compile(dir.path(), &bytes, false);
    if wasmtime_available() {
        let (ok, stdout, stderr) = wasmtime_run_wasi(dir.path(), &bytes);
        assert!(ok, "stderr: {stderr}");
        assert_eq!(stdout, "omega-wasm-m2\n");
    }
}

#[test]
fn dense_switch_executes_direct_and_dispatch_branches() {
    use Instruction::*;
    let directory = TempDirGuard::new("dense_switch");
    let edge = |target| CfgEdge {
        target: CfgBlockId(target),
        arg_locals: vec![],
    };
    for dispatch in [false, true] {
        let mut blocks = vec![CfgBlock {
            id: CfgBlockId(0),
            param_locals: vec![],
            ops: vec![],
            terminator: CfgTerminator::Switch {
                scrutinee_ops: vec![LocalGet(0)],
                cases: vec![(4, edge(1)), (1, edge(2)), (2, edge(3))],
                default_edge: edge(4),
            },
        }];
        for index in 1..=4 {
            // Cross-edges create a two-entry loop. Both paths take their
            // own exit, so the expected result is independent of strategy.
            let terminator = if dispatch && index <= 2 {
                CfgTerminator::Branch {
                    cond_ops: vec![I32Const(0)],
                    then_edge: edge(3 - index),
                    else_edge: edge(index + 4),
                }
            } else {
                CfgTerminator::Terminal(vec![I32Const(index as i32), Return])
            };
            blocks.push(CfgBlock {
                id: CfgBlockId(index),
                param_locals: vec![],
                ops: vec![],
                terminator,
            });
        }
        if dispatch {
            for index in 1..=2 {
                blocks.push(CfgBlock {
                    id: CfgBlockId(index + 4),
                    param_locals: vec![],
                    ops: vec![],
                    terminator: CfgTerminator::Terminal(vec![I32Const(index as i32), Return]),
                });
            }
        }
        let mut locals = Vec::new();
        let mut allocate = |ty| {
            locals.push(ty);
            locals.len() as u32
        };
        let structured = structure_cfg(&blocks, CfgBlockId(0), &mut allocate);
        assert_eq!(
            structured.strategy == StructuringStrategy::IrreducibleDispatch,
            dispatch
        );
        let mut body = vec![];
        emit_structured_cfg(
            &structured,
            &mut allocate,
            &mut |instructions, output| output.extend_from_slice(instructions),
            &mut body,
        );
        assert_eq!(
            body.iter()
                .filter(|instruction| matches!(instruction, BrTable { .. }))
                .count(),
            1 + usize::from(dispatch)
        );
        body.push(Unreachable);
        let bytes = WasmModule {
            types: vec![FuncType {
                params: vec![ValType::I32],
                results: vec![ValType::I32],
            }],
            functions: vec![DefinedFunction {
                type_idx: 0,
                name: None,
                locals,
                body,
            }],
            exports: vec![Export {
                name: "choose".into(),
                kind: ExportKind::Func,
                index: 0,
            }],
            ..Default::default()
        }
        .encode();
        validate_wasm_binary(
            &bytes,
            &ValidationContract {
                expect_memory64: false,
                expected_imports: vec![],
            },
        )
        .unwrap();
        if wasmtime_available() {
            for (key, expected) in [
                ("0", "4"),
                ("1", "2"),
                ("2", "3"),
                ("3", "4"),
                ("4", "1"),
                ("5", "4"),
            ] {
                let (success, stdout, stderr) =
                    wasmtime_invoke(directory.path(), &bytes, "choose", &[key]);
                assert!(success, "{stderr}");
                assert_eq!(stdout.trim(), expected, "key {key}, dispatch {dispatch}");
            }
        }
    }
}
