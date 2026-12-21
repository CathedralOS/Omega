// We test WASI Preview 2 and Component Model (`\0asm\x0d\x00\x01\x00`) emission,
// WIT shared-library exports, structural validation, and execution under `wasmtime`.

use std::path::PathBuf;
use std::process::Command;

use native_compiler::wasm::codec::{
    BlockType, ConstExpr, DataSegment, DefinedFunction, Export, ExportKind, FuncType, Global,
    GlobalType, Import, ImportDesc, Instruction, Limits, MemArg, MemoryType, ValType, WasmModule,
};
use native_compiler::wasm::component::cabi_realloc::{
    build_cabi_realloc_function, cabi_realloc_func_type,
};
use native_compiler::wasm::component::emit_component_and_wit;
use native_compiler::wasm::component::wit::{WitExportSpec, WitParamSpec, WitRecordField, WitType};
use native_compiler::wasm::memory::{GLOBAL_HEAP_CURSOR, GLOBAL_INIT_ONCE, GLOBAL_STACK_POINTER};
use native_compiler::wasm::validate::{
    ComponentValidationContract, ExpectedWasmImport, ValidationContract, validate_wasm_binary,
    validate_wasm_component_binary,
};

#[path = "support/wasmtime.rs"]
mod wasmtime;

fn find_wasmtime() -> Option<PathBuf> {
    wasmtime::discover_wasmtime()
}

fn std_globals(heap_start: i32) -> Vec<Global> {
    vec![
        // global 0: $__stack_pointer
        Global {
            ty: GlobalType {
                val_type: ValType::I32,
                mutable: true,
            },
            init: ConstExpr::i32(65536),
        },
        // global 1: $__heap_cursor
        Global {
            ty: GlobalType {
                val_type: ValType::I32,
                mutable: true,
            },
            init: ConstExpr::i32(heap_start),
        },
        // global 2: $__init_once
        Global {
            ty: GlobalType {
                val_type: ValType::I32,
                mutable: true,
            },
            init: ConstExpr::i32(0),
        },
    ]
}

fn std_memory() -> Vec<MemoryType> {
    vec![MemoryType {
        limits: Limits {
            min: 2,
            max: None,
            is_memory64: false,
            is_shared: false,
        },
    }]
}

#[test]
fn component_wasi_p2_hello_stdout_runs_under_wasmtime() {
    let Some(wasmtime) = find_wasmtime() else {
        eprintln!("wasmtime not found; skipping live Wasmtime check");
        return;
    };

    // Imports:
    // 0: wasi:cli/stdout@0.2.0 :: get-stdout() -> i32
    // 1: wasi:io/streams@0.2.0 :: [method]output-stream.blocking-write-and-flush(handle, ptr, len, retptr) -> ()
    // 2: wasi:io/streams@0.2.0 :: [resource-drop]output-stream(handle) -> ()
    let types = vec![
        FuncType {
            params: vec![],
            results: vec![ValType::I32],
        },
        FuncType {
            params: vec![ValType::I32, ValType::I32, ValType::I32, ValType::I32],
            results: vec![],
        },
        FuncType {
            params: vec![ValType::I32],
            results: vec![],
        },
        FuncType {
            params: vec![ValType::I32, ValType::I32, ValType::I32, ValType::I32],
            results: vec![ValType::I32],
        },
    ];
    let imports = vec![
        Import {
            module: "wasi:cli/stdout@0.2.0".to_owned(),
            name: "get-stdout".to_owned(),
            provider: host_provider_inputs::wasm::WasmProvider::for_import(
                "wasi:cli/stdout@0.2.0",
                "get-stdout",
            ),
            desc: ImportDesc::Func(0),
        },
        Import {
            module: "wasi:io/streams@0.2.0".to_owned(),
            name: "[method]output-stream.blocking-write-and-flush".to_owned(),
            provider: host_provider_inputs::wasm::WasmProvider::for_import(
                "wasi:io/streams@0.2.0",
                "[method]output-stream.blocking-write-and-flush",
            ),
            desc: ImportDesc::Func(1),
        },
        Import {
            module: "wasi:io/streams@0.2.0".to_owned(),
            name: "[resource-drop]output-stream".to_owned(),
            provider: host_provider_inputs::wasm::WasmProvider::for_import(
                "wasi:io/streams@0.2.0",
                "[resource-drop]output-stream",
            ),
            desc: ImportDesc::Func(2),
        },
    ];

    // Passive data at 0x100: "hello wasi p2!\n" (15 bytes), retptr at 0x200
    let run_fn = DefinedFunction {
        type_idx: 0,
        name: Some("wasi:cli/run@0.2.0#run".to_owned()),
        locals: vec![ValType::I32],
        body: vec![
            Instruction::Call(0),
            Instruction::LocalTee(0),
            Instruction::I32Const(0x100),
            Instruction::I32Const(15),
            Instruction::I32Const(0x200),
            Instruction::Call(1),
            Instruction::LocalGet(0),
            Instruction::Call(2),
            Instruction::I32Const(0x200),
            Instruction::I32Load8U(MemArg {
                align: 0,
                offset: 0,
            }),
        ],
    };
    let cabi_fn = build_cabi_realloc_function(3);

    let core_module = WasmModule {
        types: types.clone(),
        imports: imports.clone(),
        functions: vec![run_fn, cabi_fn],
        tables: Vec::new(),
        memories: std_memory(),
        globals: std_globals(65536 + 1024),
        exports: vec![
            Export {
                name: "memory".to_owned(),
                kind: ExportKind::Memory,
                index: 0,
            },
            Export {
                name: "wasi:cli/run@0.2.0#run".to_owned(),
                kind: ExportKind::Func,
                index: 3,
            },
            Export {
                name: "cabi_realloc".to_owned(),
                kind: ExportKind::Func,
                index: 4,
            },
        ],
        start: None,
        elements: Vec::new(),
        data: vec![DataSegment::Active {
            mem_idx: 0,
            offset: ConstExpr::i32(0x100),
            bytes: b"hello wasi p2!\n".to_vec(),
        }],
        emit_name_section: true,
        custom_sections: Vec::new(),
    };
    let core_bytes = core_module.encode();
    let expected_core = vec![
        ExpectedWasmImport {
            module: "wasi:cli/stdout@0.2.0".to_owned(),
            name: "get-stdout".to_owned(),
            params: vec![],
            results: vec![ValType::I32],
        },
        ExpectedWasmImport {
            module: "wasi:io/streams@0.2.0".to_owned(),
            name: "[method]output-stream.blocking-write-and-flush".to_owned(),
            params: vec![ValType::I32, ValType::I32, ValType::I32, ValType::I32],
            results: vec![],
        },
        ExpectedWasmImport {
            module: "wasi:io/streams@0.2.0".to_owned(),
            name: "[resource-drop]output-stream".to_owned(),
            params: vec![ValType::I32],
            results: vec![],
        },
    ];
    validate_wasm_binary(
        &core_bytes,
        &ValidationContract {
            expect_memory64: false,
            expected_imports: expected_core.clone(),
        },
    )
    .expect("core module valid");

    let emitted =
        emit_component_and_wit(&core_bytes, &imports, &types, "hello-p2", true, &[], true)
            .expect("emit component");

    let allowed = vec![
        "wasi:io/error@0.2.0".to_owned(),
        "wasi:io/poll@0.2.0".to_owned(),
        "wasi:io/streams@0.2.0".to_owned(),
        "wasi:cli/stdout@0.2.0".to_owned(),
    ];
    validate_wasm_component_binary(
        &emitted.component_bytes,
        &ComponentValidationContract {
            expect_memory64: false,
            expected_core_imports: expected_core,
            allowed_component_imports: allowed,
            require_exact_component_imports: true,
        },
    )
    .expect("component validation passes");

    let temp_dir = std::env::temp_dir().join("omega_m4_probe_hello");
    std::fs::create_dir_all(&temp_dir).unwrap();
    let wasm_path = temp_dir.join("hello.wasm");
    std::fs::write(&wasm_path, &emitted.component_bytes).unwrap();

    let out = Command::new(&wasmtime)
        .args(["run", "-W", "component-model=y", "-S", "cli=y"])
        .arg(&wasm_path)
        .output()
        .expect("run wasmtime");
    assert!(
        out.status.success(),
        "wasmtime failed: status={:?}, stderr={}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), "hello wasi p2!\n");
    let _ = std::fs::remove_dir_all(&temp_dir);
}

#[test]
fn component_wasi_p2_env_clocks_fs_realloc_runs_under_wasmtime() {
    let Some(wasmtime) = find_wasmtime() else {
        return;
    };
    let _ = (GLOBAL_STACK_POINTER, GLOBAL_HEAP_CURSOR, GLOBAL_INIT_ONCE);

    // Exercises `canon lower` with `realloc = cabi_realloc` (get-arguments, get-directories)
    // and clocks + filesystem stat/open + cabi_realloc disjoint heap check.
    let types = vec![
        // 0: () -> i32
        FuncType {
            params: vec![],
            results: vec![ValType::I32],
        },
        // 1: (i32) -> () (get-arguments retptr / get-directories retptr)
        FuncType {
            params: vec![ValType::I32],
            results: vec![],
        },
        // 2: () -> i64 (monotonic-clock::now)
        FuncType {
            params: vec![],
            results: vec![ValType::I64],
        },
        // 3: (i32) -> () (wall-clock::now retptr)
        // same sig as 1
        // 4: (i32) -> () (drop)
        // same sig as 1
        // cabi_realloc: (i32, i32, i32, i32) -> i32
        cabi_realloc_func_type(),
    ];
    let imports = vec![
        Import {
            module: "wasi:cli/environment@0.2.0".to_owned(),
            name: "get-arguments".to_owned(),
            provider: host_provider_inputs::wasm::WasmProvider::for_import(
                "wasi:cli/environment@0.2.0",
                "get-arguments",
            ),
            desc: ImportDesc::Func(1),
        },
        Import {
            module: "wasi:clocks/monotonic-clock@0.2.0".to_owned(),
            name: "now".to_owned(),
            provider: host_provider_inputs::wasm::WasmProvider::for_import(
                "wasi:clocks/monotonic-clock@0.2.0",
                "now",
            ),
            desc: ImportDesc::Func(2),
        },
        Import {
            module: "wasi:clocks/wall-clock@0.2.0".to_owned(),
            name: "now".to_owned(),
            provider: host_provider_inputs::wasm::WasmProvider::for_import(
                "wasi:clocks/wall-clock@0.2.0",
                "now",
            ),
            desc: ImportDesc::Func(1),
        },
        Import {
            module: "wasi:filesystem/preopens@0.2.0".to_owned(),
            name: "get-directories".to_owned(),
            provider: host_provider_inputs::wasm::WasmProvider::for_import(
                "wasi:filesystem/preopens@0.2.0",
                "get-directories",
            ),
            desc: ImportDesc::Func(1),
        },
        Import {
            module: "wasi:filesystem/types@0.2.0".to_owned(),
            name: "[resource-drop]descriptor".to_owned(),
            provider: host_provider_inputs::wasm::WasmProvider::for_import(
                "wasi:filesystem/types@0.2.0",
                "[resource-drop]descriptor",
            ),
            desc: ImportDesc::Func(1),
        },
    ];

    // Core run body:
    // - call get-arguments(0x200) -> check count at 0x204 > 0 (since argv[0] + "arg1")
    // - call monotonic-clock::now() -> check != 0
    // - call wall-clock::now(0x210) -> check sec (i64 at 0x210) > 0
    // - call get-directories(0x220) -> check preopen count (0x224) >= 1 and drop first descriptor
    // returns 0 on success, 1 on any failure.
    let run_fn = DefinedFunction {
        type_idx: 0,
        name: Some("wasi:cli/run@0.2.0#run".to_owned()),
        locals: vec![ValType::I32],
        body: vec![
            // get-arguments(0x200)
            Instruction::I32Const(0x200),
            Instruction::Call(0),
            Instruction::I32Const(0x204),
            Instruction::I32Load(MemArg {
                align: 0,
                offset: 0,
            }),
            Instruction::I32Const(2),
            Instruction::I32LtU,
            Instruction::If(BlockType::Empty),
            Instruction::I32Const(1),
            Instruction::Return,
            Instruction::End,
            // monotonic-clock::now() > 0
            Instruction::Call(1),
            Instruction::I64Const(0),
            Instruction::I64Eq,
            Instruction::If(BlockType::Empty),
            Instruction::I32Const(1),
            Instruction::Return,
            Instruction::End,
            // wall-clock::now(0x210)
            Instruction::I32Const(0x210),
            Instruction::Call(2),
            Instruction::I32Const(0x210),
            Instruction::I64Load(MemArg {
                align: 0,
                offset: 0,
            }),
            Instruction::I64Const(0),
            Instruction::I64LeS,
            Instruction::If(BlockType::Empty),
            Instruction::I32Const(1),
            Instruction::Return,
            Instruction::End,
            // get-directories(0x220) -> (ptr at 0x220, len at 0x224)
            Instruction::I32Const(0x220),
            Instruction::Call(3),
            Instruction::I32Const(0x224),
            Instruction::I32Load(MemArg {
                align: 0,
                offset: 0,
            }),
            Instruction::I32Const(1),
            Instruction::I32LtU,
            Instruction::If(BlockType::Empty),
            Instruction::I32Const(1),
            Instruction::Return,
            Instruction::End,
            // drop preopen descriptor handle at *(0x220)
            Instruction::I32Const(0x220),
            Instruction::I32Load(MemArg {
                align: 0,
                offset: 0,
            }),
            Instruction::I32Load(MemArg {
                align: 0,
                offset: 0,
            }),
            Instruction::Call(4),
            Instruction::I32Const(0),
        ],
    };
    let cabi_fn = build_cabi_realloc_function(3);

    let core_module = WasmModule {
        types: types.clone(),
        imports: imports.clone(),
        functions: vec![run_fn, cabi_fn],
        tables: Vec::new(),
        memories: std_memory(),
        globals: std_globals(65536 + 1024),
        exports: vec![
            Export {
                name: "memory".to_owned(),
                kind: ExportKind::Memory,
                index: 0,
            },
            Export {
                name: "wasi:cli/run@0.2.0#run".to_owned(),
                kind: ExportKind::Func,
                index: 5,
            },
            Export {
                name: "cabi_realloc".to_owned(),
                kind: ExportKind::Func,
                index: 6,
            },
        ],
        start: None,
        elements: Vec::new(),
        data: Vec::new(),
        emit_name_section: true,
        custom_sections: Vec::new(),
    };
    let core_bytes = core_module.encode();
    let emitted = emit_component_and_wit(
        &core_bytes,
        &imports,
        &types,
        "env-clock-fs",
        true,
        &[],
        true,
    )
    .expect("emit component");

    let expected_core: Vec<ExpectedWasmImport> = imports
        .iter()
        .map(|imp| {
            let ImportDesc::Func(tidx) = imp.desc else {
                unreachable!()
            };
            let sig = &types[tidx as usize];
            ExpectedWasmImport {
                module: imp.module.clone(),
                name: imp.name.clone(),
                params: sig.params.clone(),
                results: sig.results.clone(),
            }
        })
        .collect();
    validate_wasm_component_binary(
        &emitted.component_bytes,
        &ComponentValidationContract {
            expect_memory64: false,
            expected_core_imports: expected_core,
            allowed_component_imports: Vec::new(),
            require_exact_component_imports: false,
        },
    )
    .expect("component validation passes");

    let temp_dir = std::env::temp_dir().join("omega_m4_probe_env_fs");
    std::fs::create_dir_all(&temp_dir).unwrap();
    let wasm_path = temp_dir.join("probe.wasm");
    std::fs::write(&wasm_path, &emitted.component_bytes).unwrap();

    let out = Command::new(&wasmtime)
        .current_dir(&temp_dir)
        .args(["run", "-W", "component-model=y", "-S", "cli=y", "--dir=."])
        .arg(&wasm_path)
        .arg("extra-arg")
        .output()
        .expect("run wasmtime");
    assert!(
        out.status.success(),
        "wasmtime failed: status={:?}, stderr={}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    let _ = std::fs::remove_dir_all(&temp_dir);
}

#[test]
fn component_wit_shared_library_exports_compile_and_invoke_in_wasmtime() {
    let Some(wasmtime) = find_wasmtime() else {
        return;
    };

    // Export 3 functions matching Canonical ABI:
    // 0: `add(a: s32, b: s32) -> s32`
    // 1: `str-len(s: string) -> u32`
    // 2: `sum-point(p: point) -> s32` where `record point { x: s32, y: s32 }`
    let types = vec![
        FuncType {
            params: vec![ValType::I32, ValType::I32],
            results: vec![ValType::I32],
        },
        cabi_realloc_func_type(),
    ];
    let add_fn = DefinedFunction {
        type_idx: 0,
        name: Some("add".to_owned()),
        locals: Vec::new(),
        body: vec![
            Instruction::LocalGet(0),
            Instruction::LocalGet(1),
            Instruction::I32Add,
        ],
    };
    let str_len_fn = DefinedFunction {
        type_idx: 0,
        name: Some("str_len".to_owned()),
        locals: Vec::new(),
        body: vec![Instruction::LocalGet(1)],
    };
    let sum_point_fn = DefinedFunction {
        type_idx: 0,
        name: Some("sum_point".to_owned()),
        locals: Vec::new(),
        body: vec![
            Instruction::LocalGet(0),
            Instruction::LocalGet(1),
            Instruction::I32Add,
        ],
    };
    let cabi_fn = build_cabi_realloc_function(1);

    let core_module = WasmModule {
        types: types.clone(),
        imports: Vec::new(),
        functions: vec![add_fn, str_len_fn, sum_point_fn, cabi_fn],
        tables: Vec::new(),
        memories: std_memory(),
        globals: std_globals(65536),
        exports: vec![
            Export {
                name: "memory".to_owned(),
                kind: ExportKind::Memory,
                index: 0,
            },
            Export {
                name: "add".to_owned(),
                kind: ExportKind::Func,
                index: 0,
            },
            Export {
                name: "str_len".to_owned(),
                kind: ExportKind::Func,
                index: 1,
            },
            Export {
                name: "sum_point".to_owned(),
                kind: ExportKind::Func,
                index: 2,
            },
            Export {
                name: "cabi_realloc".to_owned(),
                kind: ExportKind::Func,
                index: 3,
            },
        ],
        start: None,
        elements: Vec::new(),
        data: Vec::new(),
        emit_name_section: true,
        custom_sections: Vec::new(),
    };
    let core_bytes = core_module.encode();

    let point_ty = WitType::Record {
        name: "point".to_owned(),
        fields: vec![
            WitRecordField {
                name: "x".to_owned(),
                ty: WitType::S32,
                omega_offset: 0,
            },
            WitRecordField {
                name: "y".to_owned(),
                ty: WitType::S32,
                omega_offset: 4,
            },
        ],
    };
    let wit_exports = vec![
        WitExportSpec {
            raw_export_name: "add".to_owned(),
            wit_name: "add".to_owned(),
            core_export_name: "add".to_owned(),
            core_func_idx: 0,
            params: vec![
                WitParamSpec {
                    name: "a".to_owned(),
                    ty: WitType::S32,
                    is_structural: false,
                    structural_type: None,
                    group_index: 0,
                },
                WitParamSpec {
                    name: "b".to_owned(),
                    ty: WitType::S32,
                    is_structural: false,
                    structural_type: None,
                    group_index: 1,
                },
            ],
            result: Some((WitType::S32, false)),
            needs_memory: false,
            needs_realloc: false,
            needs_utf8: false,
        },
        WitExportSpec {
            raw_export_name: "str_len".to_owned(),
            wit_name: "str-len".to_owned(),
            core_export_name: "str_len".to_owned(),
            core_func_idx: 1,
            params: vec![WitParamSpec {
                name: "s".to_owned(),
                ty: WitType::String,
                is_structural: false,
                structural_type: None,
                group_index: 0,
            }],
            result: Some((WitType::U32, false)),
            needs_memory: true,
            needs_realloc: true,
            needs_utf8: true,
        },
        WitExportSpec {
            raw_export_name: "sum_point".to_owned(),
            wit_name: "sum-point".to_owned(),
            core_export_name: "sum_point".to_owned(),
            core_func_idx: 2,
            params: vec![WitParamSpec {
                name: "p".to_owned(),
                ty: point_ty,
                is_structural: false,
                structural_type: None,
                group_index: 0,
            }],
            result: Some((WitType::S32, false)),
            needs_memory: false,
            needs_realloc: false,
            needs_utf8: false,
        },
    ];

    let emitted = emit_component_and_wit(
        &core_bytes,
        &[],
        &types,
        "math_lib",
        false,
        &wit_exports,
        true,
    )
    .expect("emit shared component");

    validate_wasm_component_binary(
        &emitted.component_bytes,
        &ComponentValidationContract {
            expect_memory64: false,
            expected_core_imports: Vec::new(),
            allowed_component_imports: Vec::new(),
            require_exact_component_imports: true,
        },
    )
    .expect("validator passes with zero imports");

    assert!(emitted.wit_text.contains("package omega:math-lib@0.1.0;"));
    assert!(emitted.wit_text.contains("record point {"));
    assert!(
        emitted
            .wit_text
            .contains("export add: func(a: s32, b: s32) -> s32;")
    );
    assert!(
        emitted
            .wit_text
            .contains("export str-len: func(s: string) -> u32;")
    );
    assert!(
        emitted
            .wit_text
            .contains("export sum-point: func(p: point) -> s32;")
    );

    let temp_dir = std::env::temp_dir().join("omega_m4_probe_shared");
    std::fs::create_dir_all(&temp_dir).unwrap();
    let wasm_path = temp_dir.join("math_lib.wasm");
    let cwasm_path = temp_dir.join("math_lib.cwasm");
    std::fs::write(&wasm_path, &emitted.component_bytes).unwrap();

    // Verify `wasmtime compile -W component-model=y` succeeds:
    let comp_out = Command::new(&wasmtime)
        .args(["compile", "-W", "component-model=y"])
        .arg(&wasm_path)
        .arg("-o")
        .arg(&cwasm_path)
        .output()
        .expect("wasmtime compile");
    assert!(
        comp_out.status.success(),
        "wasmtime compile failed: {}",
        String::from_utf8_lossy(&comp_out.stderr)
    );

    // Verify `wasmtime run -W component-model=y --invoke` wave calls:
    let add_out = Command::new(&wasmtime)
        .args(["run", "-W", "component-model=y", "--invoke", "add(19, 23)"])
        .arg(&wasm_path)
        .output()
        .expect("wasmtime invoke add");
    assert!(
        add_out.status.success(),
        "invoke add failed: {}",
        String::from_utf8_lossy(&add_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&add_out.stdout).trim(), "42");

    let str_out = Command::new(&wasmtime)
        .args([
            "run",
            "-W",
            "component-model=y",
            "--invoke",
            r#"str-len("omega-wit")"#,
        ])
        .arg(&wasm_path)
        .output()
        .expect("wasmtime invoke str-len");
    assert!(
        str_out.status.success(),
        "invoke str-len failed: {}",
        String::from_utf8_lossy(&str_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&str_out.stdout).trim(), "9");

    let rec_out = Command::new(&wasmtime)
        .args([
            "run",
            "-W",
            "component-model=y",
            "--invoke",
            "sum-point({x: 10, y: 32})",
        ])
        .arg(&wasm_path)
        .output()
        .expect("wasmtime invoke sum-point");
    assert!(
        rec_out.status.success(),
        "invoke sum-point failed: {}",
        String::from_utf8_lossy(&rec_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&rec_out.stdout).trim(), "42");

    let _ = std::fs::remove_dir_all(&temp_dir);
}

#[test]
fn component_validator_rejects_corrupt_header_truncated_and_ambient_imports() {
    assert!(
        validate_wasm_component_binary(b"\0asm\x01\0\0\0", &ComponentValidationContract::default())
            .is_err(),
        "core module header must be rejected as component"
    );
    assert!(
        validate_wasm_component_binary(
            b"\0asm\x0d\0\x01\0\x01\x7f",
            &ComponentValidationContract::default()
        )
        .is_err(),
        "truncated component section must fail"
    );

    // Build a valid component referencing stdout, then validate with empty allowed_component_imports:
    let types = vec![
        FuncType {
            params: vec![],
            results: vec![ValType::I32],
        },
        cabi_realloc_func_type(),
    ];
    let imports = vec![Import {
        module: "wasi:cli/stdout@0.2.0".to_owned(),
        name: "get-stdout".to_owned(),
        provider: host_provider_inputs::wasm::WasmProvider::for_import(
            "wasi:cli/stdout@0.2.0",
            "get-stdout",
        ),
        desc: ImportDesc::Func(0),
    }];
    let core = WasmModule {
        types: types.clone(),
        imports: imports.clone(),
        functions: vec![
            DefinedFunction {
                type_idx: 0,
                name: None,
                locals: vec![],
                body: vec![
                    Instruction::Call(0),
                    Instruction::Drop,
                    Instruction::I32Const(0),
                ],
            },
            build_cabi_realloc_function(1),
        ],
        tables: Vec::new(),
        memories: std_memory(),
        globals: std_globals(65536),
        exports: vec![
            Export {
                name: "memory".to_owned(),
                kind: ExportKind::Memory,
                index: 0,
            },
            Export {
                name: "wasi:cli/run@0.2.0#run".to_owned(),
                kind: ExportKind::Func,
                index: 1,
            },
            Export {
                name: "cabi_realloc".to_owned(),
                kind: ExportKind::Func,
                index: 2,
            },
        ],
        start: None,
        elements: Vec::new(),
        data: Vec::new(),
        emit_name_section: false,
        custom_sections: Vec::new(),
    };
    let emitted = emit_component_and_wit(
        &core.encode(),
        &imports,
        &types,
        "ambient-neg",
        true,
        &[],
        true,
    )
    .expect("emit component");

    let err = validate_wasm_component_binary(
        &emitted.component_bytes,
        &ComponentValidationContract {
            expect_memory64: false,
            expected_core_imports: Vec::new(),
            allowed_component_imports: Vec::new(),
            require_exact_component_imports: true,
        },
    )
    .expect_err("ambient component import must be rejected");
    assert!(err.message.contains("zero-ambient-import"));
}
