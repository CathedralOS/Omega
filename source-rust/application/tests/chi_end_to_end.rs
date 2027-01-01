#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

use chi::{
    ChiBinaryOp, ChiBorrowMode, ChiBuilder, ChiCallTarget, ChiCompareOp, ChiCrashCause, ChiModule,
    ChiMultiplicity, ChiOrigin, ChiOverflowPolicy, ChiPattern, ChiRanking, ChiScalarType,
    ChiSecrecy, ChiSimdOp, MachineSpec,
};
use chi_admission::{HostRecordSpec, ReceivingEnvironment, admit_external_chi};
use chi_wire::encode_chi;
use compiler::chi_to_psi::{
    ChiCompileDiagnostic, ChiCompiledProgram, check_admitted_chi, compile_admitted_chi,
    compile_chi_bytes,
};
use compiler::{
    Artifact, CompileRequest, NativeTarget, Program, TargetProviderInstallation,
    authorize_chi_program,
};
use platform_custody::temporary_directory::TemporaryDirectory;
use semantic_vocabulary::{IeeeFloatValue, IntegerSign, IntegerType, IntegerValue};
use std::path::PathBuf;
use std::process::Command;
use std::sync::{Arc, OnceLock};
use target::{
    ForeignSharedLibraryExportRequest, ForeignSharedLibraryExportTarget,
    ForeignSharedLibraryRequest, NativeApplicationMetadata, TargetProfile,
};
use terminal_interpreter::{
    TerminalBoundaryStorageValue, TerminalExecutionResult, TerminalExecutionStatus,
    TerminalInstantiation, TerminalProgram, TerminalScalarValue, TerminalStorageContents,
    TerminalStructuralContents, TerminalStructuralInputs, TerminalStructuralValue,
};

/// Exact 373-byte `CHI\0` v1 golden vector from `chi/wire/tests/wire_suite.rs`.
const EXPECTED_READ_BYTE_HEX: &str = concat!(
    "434849000100000000000000",
    "04000000030000006c627a05000000627974657305000000696e64657809000000726561645f62797465",
    "0300000002020000020e00000401000000",
    "000000000000000000000000",
    "0300000002000000000200100080000000000300000001000000",
    "04010000000200100080000000000300000001000000",
    "02010000000200100080000000000300000001000000",
    "01000000020303000000020000000200100080000000000300000001000000",
    "0300000004000000000200100080000000000300000001000000",
    "04010000000200100080000000000300000001000000",
    "0d01000000020000000200100080000000000300000001000000",
    "0100000007030000000200100080000000000300000001000000",
    "010000000100000004000000010000000002000000020000000300000001030000000200000000",
    "010000000100000001000000000000000000000000000000000100000001000000",
    "0200100080000000000300000001000000"
);

fn decode_hex_bytes(hex_text: &str) -> Vec<u8> {
    let raw_bytes = hex_text.as_bytes();
    assert_eq!(raw_bytes.len() % 2, 0);
    let mut output = Vec::with_capacity(raw_bytes.len() / 2);
    let mut offset = 0usize;
    while offset < raw_bytes.len() {
        let pair = std::str::from_utf8(&raw_bytes[offset..offset + 2]).expect("ascii hex");
        output.push(u8::from_str_radix(pair, 16).expect("valid hex byte"));
        offset += 2;
    }
    output
}

fn format_diagnostics(diagnostics: &[ChiCompileDiagnostic]) -> String {
    diagnostics
        .iter()
        .map(|entry| entry.formatted.as_str())
        .collect::<Vec<_>>()
        .join("\n")
}

/// Build a tiny native C host runner once per test process that `dlopen`s a
/// compiled Chi shared library and invokes its exported `void chi_entry(void)`
/// symbol. Running inside a child process cleanly observes both normal exit 0
/// and hardware trap signals (`SIGTRAP`/`SIGILL`) while keeping Rust 100% safe.
fn native_dylib_runner_path() -> &'static PathBuf {
    static RUNNER: OnceLock<(TemporaryDirectory, PathBuf)> = OnceLock::new();
    let (_, binary_path) = RUNNER.get_or_init(|| {
        let scratch = TemporaryDirectory::create("chi-native-runner", false)
            .expect("create runner scratch dir");
        let source_path = scratch.path().join("runner.c");
        let binary_path = scratch.path().join("runner");
        let c_source = r#"
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(int argc, char **argv) {
    if (argc != 3 && argc != 4) {
        fprintf(stderr, "usage: runner <dylib> <symbol> [expected_f32_bits_hex]\n");
        return 2;
    }
    void *handle = dlopen(argv[1], RTLD_NOW);
    if (!handle) {
        fprintf(stderr, "dlopen failed: %s\n", dlerror());
        return 3;
    }
    if (argc == 4) {
        typedef float (*f32_entry_fn)(void);
        f32_entry_fn fn = (f32_entry_fn)dlsym(handle, argv[2]);
        if (!fn) {
            fprintf(stderr, "dlsym(%s) failed: %s\n", argv[2], dlerror());
            return 4;
        }
        float actual = fn();
        uint32_t actual_bits = 0;
        memcpy(&actual_bits, &actual, sizeof(actual_bits));
        uint32_t expected_bits = (uint32_t)strtoul(argv[3], NULL, 16);
        if (actual_bits != expected_bits) {
            fprintf(stderr, "f32 mismatch: got 0x%08x (%f), expected 0x%08x\n",
                    actual_bits, actual, expected_bits);
            return 5;
        }
        return 0;
    }
    typedef void (*entry_fn)(void);
    entry_fn fn = (entry_fn)dlsym(handle, argv[2]);
    if (!fn) {
        fprintf(stderr, "dlsym(%s) failed: %s\n", argv[2], dlerror());
        return 4;
    }
    fn();
    return 0;
}
"#;
        std::fs::write(&source_path, c_source).expect("write runner.c");
        let compile_out = Command::new("cc")
            .arg("-O2")
            .arg(&source_path)
            .arg("-o")
            .arg(&binary_path)
            .output()
            .expect("invoke cc for native runner");
        assert!(
            compile_out.status.success(),
            "failed to build C runner:\n{}",
            String::from_utf8_lossy(&compile_out.stderr)
        );
        (scratch, binary_path)
    });
    binary_path
}

/// Helper: execute a compiled `ChiCompiledProgram` (whose entry machine `main`
/// has signature `() -> ()` with optional `Trap` crash ceiling) on BOTH:
/// 1. The **Psi interpreter** (`terminal_interpreter::TerminalProgram`), AND
/// 2. **Native host machine code** emitted via `psi-to-code` (`CompileRequest::Native`
///    with `Program::Psi` -> real signed Mach-O `.dylib` on `macos_arm64`) and
///    executed directly on host silicon!
fn assert_psi_and_native_agree(
    case_name: &str,
    compiled: &ChiCompiledProgram,
    expect_success: bool,
) {
    let profile =
        TargetProfile::host_if_supported().expect("current host must be a supported native target");
    let authorized_for_psi = authorize_chi_program(compiled)
        .unwrap_or_else(|errors| panic!("{case_name}: authorize_chi_program failed: {errors:?}"));
    let authorized_for_native = authorize_chi_program(compiled)
        .unwrap_or_else(|errors| panic!("{case_name}: authorize_chi_program failed: {errors:?}"));

    // 1. Execute on the Psi interpreter directly.
    let psi_program = TerminalProgram::admit(&authorized_for_psi);
    let mut psi_instance = psi_program
        .instantiate(TerminalInstantiation::default())
        .unwrap_or_else(|error| panic!("{case_name}: Psi instantiate failed: {error:?}"));
    let mut work_meter = terminal_work::WorkMeter::with_budget(200_000);
    let psi_status = psi_instance
        .invoke(&mut work_meter)
        .unwrap_or_else(|error| panic!("{case_name}: Psi execution failed: {error:?}"));

    // 2. Compile through `psi-to-code` to a real native host shared library and execute it!
    let installation = TargetProviderInstallation::new(
        compiled.psi().manifest().identity(),
        profile,
        Default::default(),
    );
    let is_macos = matches!(profile, TargetProfile::MacosArm64 | TargetProfile::MacosX64);
    let lib_file_name = if is_macos {
        format!("libchi_{case_name}.dylib")
    } else {
        format!("libchi_{case_name}.so")
    };
    let symbol_name = if is_macos {
        b"_chi_entry".to_vec()
    } else {
        b"chi_entry".to_vec()
    };
    let application = NativeApplicationMetadata {
        foreign_shared_library: Some(ForeignSharedLibraryRequest {
            library_name: format!("chi_{case_name}").into_bytes(),
            file_name: lib_file_name,
            exports: vec![ForeignSharedLibraryExportRequest {
                declaration_path: "main".to_owned(),
                target: ForeignSharedLibraryExportTarget::Function {
                    machine_id: compiled.entry().get(),
                },
                export_name: symbol_name,
                ordinal: None,
                section: Vec::new(),
            }],
        }),
        ..Default::default()
    };

    let Artifact::Native(native_report) = compiler::compile(
        CompileRequest::Native {
            program: Program::Psi {
                program: authorized_for_native,
                target: NativeTarget {
                    profile,
                    installation,
                    requested_boundaries: Vec::new(),
                    application,
                    optimizations: &Default::default(),
                    behavior_exclusions: &[],
                    x86_features: target::X86FeatureSet::EMPTY,
                    x86_scalar_fma_provider: None,
                },
            },
            entry_memory: &[],
        },
        compiler::CompileOptions::default(),
    )
    .unwrap_or_else(|errors| panic!("{case_name}: native compilation failed: {errors:?}"))
    .artifact
    else {
        panic!("{case_name}: expected Artifact::Native");
    };

    let scratch = TemporaryDirectory::create(&format!("chi-e2e-{case_name}"), false)
        .expect("create scratch dir");
    let published = native_report
        .publish(&scratch.path().join("program.psi"), scratch.path())
        .unwrap_or_else(|errors| panic!("{case_name}: native publish failed: {errors:?}"));
    let dylib_path = published
        .checked_native_executable_path()
        .expect("published native shared library path");
    if is_macos {
        let dylib_bytes = std::fs::read(dylib_path).expect("read emitted Mach-O dylib");
        assert_eq!(
            u32::from_le_bytes(dylib_bytes[0..4].try_into().unwrap()),
            0xfeed_facf,
            "{case_name}: emitted artifact must be a 64-bit Mach-O image"
        );
        assert_eq!(
            u32::from_le_bytes(dylib_bytes[12..16].try_into().unwrap()),
            6,
            "{case_name}: emitted Mach-O must be MH_DYLIB"
        );
    }

    let native_output = Command::new(native_dylib_runner_path())
        .arg(dylib_path)
        .arg("chi_entry")
        .output()
        .unwrap_or_else(|error| panic!("{case_name}: spawn native runner failed: {error}"));

    if expect_success {
        assert!(
            matches!(
                psi_status,
                TerminalExecutionStatus::Complete(TerminalExecutionResult::Unit)
            ),
            "{case_name}: Psi interpreter expected Complete(Unit), got {:?}",
            psi_status
        );
        assert!(
            native_output.status.success(),
            "{case_name}: native macos_arm64 execution expected exit 0, got status={:?} stderr={}",
            native_output.status,
            String::from_utf8_lossy(&native_output.stderr)
        );
    } else {
        assert!(
            matches!(psi_status, TerminalExecutionStatus::Crashed(_)),
            "{case_name}: Psi interpreter expected Crashed(Trap), got {:?}",
            psi_status
        );
        assert!(
            !native_output.status.success(),
            "{case_name}: native macos_arm64 execution expected trap termination, got status={:?}",
            native_output.status
        );
    }
}

/// Emit a check statement: `if !cond { crash(Trap) }`.
fn emit_assert_true(
    builder: &mut ChiBuilder<'_>,
    cond_expr: chi::ChiExprId,
    origin: ChiOrigin,
) -> chi::ChiStmtId {
    let trap_stmt = builder.stmt_crash(ChiCrashCause::Trap, origin);
    let arm_true = builder.make_match_arm(ChiPattern::BoolLiteral(true), &[], None, origin);
    let arm_false =
        builder.make_match_arm(ChiPattern::BoolLiteral(false), &[trap_stmt], None, origin);
    builder.stmt_local_match(cond_expr, &[arm_true, arm_false], origin)
}

#[test]
fn golden_373_byte_wire_read_byte_executes_directly_on_psi_interpreter() {
    let golden_bytes = decode_hex_bytes(EXPECTED_READ_BYTE_HEX);
    assert_eq!(golden_bytes.len(), 373);
    let environment = ReceivingEnvironment::new();
    let compiled = compile_chi_bytes(&golden_bytes, &environment).unwrap_or_else(|errors| {
        panic!(
            "golden wire compile failed:\n{}",
            format_diagnostics(&errors)
        )
    });

    let authorized = authorize_chi_program(&compiled).expect("authorize golden read_byte");
    let program = TerminalProgram::admit(&authorized);
    let entry_info = program.entry().expect("describe read_byte entry");
    assert_eq!(entry_info.structural_parameters.len(), 1);
    assert_eq!(entry_info.scalar_parameters.len(), 1);
    let byte_slice_struct_id = entry_info.structural_parameters[0].structural_type;

    let payload_bytes: Arc<[u8]> = Arc::from(&[0xDEu8, 0xAD, 0xBE, 0xEF][..]);
    for (index, &expected_byte) in payload_bytes.iter().enumerate() {
        let slice_arg = TerminalStructuralValue::minted(1, byte_slice_struct_id, Vec::new());
        let slice_contents = TerminalStructuralContents {
            argument_index: 0,
            values: vec![TerminalBoundaryStorageValue {
                path: Vec::new(),
                contents: TerminalStorageContents::Bytes(Arc::clone(&payload_bytes)),
            }],
        };
        let index_scalar = TerminalScalarValue::Integer {
            scalar_type: IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"),
            value: IntegerValue::Unsigned(index as u128),
        };
        let mut instance = program
            .instantiate(TerminalInstantiation {
                scalar_arguments: &[index_scalar],
                structural_inputs: TerminalStructuralInputs {
                    arguments: &[slice_arg],
                    contents: &[slice_contents],
                    ..Default::default()
                },
                ..Default::default()
            })
            .expect("instantiate golden read_byte");
        let mut meter = terminal_work::WorkMeter::with_budget(10_000);
        let status = instance.invoke(&mut meter).expect("run golden read_byte");
        assert_eq!(
            status,
            TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
                TerminalScalarValue::Integer {
                    scalar_type: IntegerType::new(IntegerSign::Unsigned, 8).expect("u8"),
                    value: IntegerValue::Unsigned(u128::from(expected_byte)),
                }
            )),
            "read_byte at index {index} must return 0x{expected_byte:02x}"
        );
    }
}

#[test]
fn read_byte_builder_and_wire_agree_on_psi_and_native_macos_arm64() {
    let environment = ReceivingEnvironment::new();

    for (expect_byte, expect_success, label) in [
        (0xBEu8, true, "read_byte_match"),
        (0xFFu8, false, "read_byte_mismatch_trap"),
    ] {
        let mut storage = ChiModule::new();
        let mut builder = ChiBuilder::new(&mut storage);
        let load_tag = builder.intern("lbz");
        let load_origin = ChiOrigin::GeneratorLocation {
            guest_pc: 0x8000_1000,
            op_index: 3,
            tag: load_tag,
        };
        let u8_type = builder.ty_public_scalar(ChiScalarType::U8);
        let usize_type = builder.ty_public_scalar(ChiScalarType::Usize);
        let byte_slice_type = builder.ty_shared_slice(u8_type);
        let fixed_arr_type = builder.ty_fixed_array(u8_type, 4);
        let unit_type = builder.ty_unit();

        // Machine 0: canonical `read_byte(bytes: @[u8], index: usize) -> u8` with `requires index < bytes.len`.
        let bytes_param = builder.make_param("bytes", byte_slice_type, ChiBorrowMode::SharedBorrow);
        let index_param = builder.make_param("index", usize_type, ChiBorrowMode::Owned);
        let term_bytes = builder.term_param(0, load_origin);
        let term_len = builder.term_slice_length(term_bytes, load_origin);
        let term_idx = builder.term_param(1, load_origin);
        let req_bounds = builder.prop_compare(ChiCompareOp::Lt, term_idx, term_len, load_origin);
        let expr_bytes = builder.expr_param(0, load_origin);
        let expr_idx = builder.expr_param(1, load_origin);
        let expr_load = builder.expr_index_load(expr_bytes, expr_idx, load_origin);
        let stmt_ret = builder.stmt_return(Some(expr_load), load_origin);
        let read_byte_id = builder.add_machine(MachineSpec {
            name: "read_byte",
            is_public: true,
            parent_machine: None,
            parameters: &[bytes_param, index_param],
            return_type: u8_type,
            requires: &[req_bounds],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[stmt_ret],
            origin: load_origin,
        });

        // Machine 1 (entry): builds `[0xDE, 0xAD, 0xBE, 0xEF]`, takes subslice `[0..4]`, calls `read_byte(slice, 2)`, asserts `== expect_byte`.
        let elem0 = builder.expr_const_int(
            0xDE,
            ChiScalarType::U8,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let elem1 = builder.expr_const_int(
            0xAD,
            ChiScalarType::U8,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let elem2 = builder.expr_const_int(
            0xBE,
            ChiScalarType::U8,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let elem3 = builder.expr_const_int(
            0xEF,
            ChiScalarType::U8,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let arr_init =
            builder.expr_array_literal(u8_type, &[elem0, elem1, elem2, elem3], ChiOrigin::None);
        let stmt_arr = builder.stmt_let(0, "buf", fixed_arr_type, false, arr_init, ChiOrigin::None);
        let buf_local = builder.expr_local(0, ChiOrigin::None);
        let zero_usize = builder.expr_const_int(
            0,
            ChiScalarType::Usize,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let four_usize = builder.expr_const_int(
            4,
            ChiScalarType::Usize,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let slice_expr =
            builder.expr_subslice(buf_local, zero_usize, four_usize, false, ChiOrigin::None);
        let idx_two = builder.expr_const_int(
            2,
            ChiScalarType::Usize,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let call_read = builder.expr_call(
            ChiCallTarget::LocalMachine(read_byte_id),
            &[slice_expr, idx_two],
            ChiOrigin::None,
        );
        let expected_expr = builder.expr_const_int(
            i128::from(expect_byte),
            ChiScalarType::U8,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let eq_expr =
            builder.expr_binary(ChiBinaryOp::Eq, call_read, expected_expr, ChiOrigin::None);
        let stmt_check = emit_assert_true(&mut builder, eq_expr, ChiOrigin::None);
        let stmt_done = builder.stmt_return(None, ChiOrigin::None);
        let entry_id = builder.add_machine(MachineSpec {
            name: "main",
            is_public: true,
            parent_machine: None,
            parameters: &[],
            return_type: unit_type,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[ChiCrashCause::Trap],
            ranking: ChiRanking::None,
            body_stmts: &[stmt_arr, stmt_check, stmt_done],
            origin: ChiOrigin::None,
        });
        builder.set_entry_machine(entry_id);

        // Compile via ChiBuilder AND via CHI\0 wire bytes; run BOTH on Psi AND native!
        let admitted =
            admit_external_chi(storage.view(), &environment).expect("admit read_byte harness");
        let from_builder = compile_admitted_chi(&admitted, &environment).unwrap_or_else(|errors| {
            panic!(
                "{label} builder compile failed:\n{}",
                format_diagnostics(&errors)
            )
        });
        assert_psi_and_native_agree(&format!("{label}-builder"), &from_builder, expect_success);

        let wire_bytes = encode_chi(storage.view()).expect("encode read_byte harness");
        let from_wire = compile_chi_bytes(&wire_bytes, &environment).unwrap_or_else(|errors| {
            panic!(
                "{label} wire compile failed:\n{}",
                format_diagnostics(&errors)
            )
        });
        assert_psi_and_native_agree(&format!("{label}-wire"), &from_wire, expect_success);
    }
}

#[test]
fn stateful_mutable_guest_state_alu_and_ram_superblock_agrees_on_psi_and_native() {
    let mut environment = ReceivingEnvironment::new();
    let host_u32_wrap = environment.ty_scalar(
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
    );
    let _guest_id = environment.register_record(HostRecordSpec {
        package_name: "dolphin",
        module_path: "cpu/state",
        declaration_name: "GuestState",
        type_args: &[],
        multiplicity: ChiMultiplicity::Copy,
        is_visible: true,
        is_stale: false,
        fields: &[
            ("gpr0", host_u32_wrap, true),
            ("gpr1", host_u32_wrap, true),
            ("pc", host_u32_wrap, true),
        ],
    });

    let mut storage = ChiModule::new();
    let mut builder = ChiBuilder::new(&mut storage);
    let u8_type = builder.ty_public_scalar(ChiScalarType::U8);
    let u32_wrap = builder.ty_scalar(
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
    );
    let usize_type = builder.ty_public_scalar(ChiScalarType::Usize);
    let mut_byte_slice = builder.ty_mutable_slice(u8_type);
    let fixed_ram_type = builder.ty_fixed_array(u8_type, 8);
    let guest_import =
        builder.add_imported_nominal("dolphin", "cpu/state", "GuestState", &[], ChiOrigin::None);
    let guest_type = builder.ty_imported_nominal(guest_import);
    let guest_mut_ref = builder.ty_mutable_ref(guest_type);
    let unit_type = builder.ty_unit();

    // Machine 0: `superblock(state: @mutable GuestState, ram: @mutable [u8], addr: usize)`
    //   requires addr < ram.len
    //   state.gpr0 = state.gpr0 +% state.gpr1
    //   ram[addr] = (state.gpr0 as u8)
    //   let reloaded: u8 = ram[addr]
    //   state.gpr1 = state.gpr1 +% (reloaded as u32_wrap)
    //   state.pc = state.pc +% 4
    let state_param = builder.make_param("state", guest_mut_ref, ChiBorrowMode::MutableBorrow);
    let ram_param = builder.make_param("ram", mut_byte_slice, ChiBorrowMode::MutableBorrow);
    let addr_param = builder.make_param("addr", usize_type, ChiBorrowMode::Owned);

    let term_ram = builder.term_param(1, ChiOrigin::None);
    let term_ram_len = builder.term_slice_length(term_ram, ChiOrigin::None);
    let term_addr = builder.term_param(2, ChiOrigin::None);
    let req_ram_bounds =
        builder.prop_compare(ChiCompareOp::Lt, term_addr, term_ram_len, ChiOrigin::None);

    let p_state_0 = builder.expr_param(0, ChiOrigin::None);
    let gpr0 = builder.expr_field_read(p_state_0, "gpr0", ChiOrigin::None);
    let p_state_1 = builder.expr_param(0, ChiOrigin::None);
    let gpr1 = builder.expr_field_read(p_state_1, "gpr1", ChiOrigin::None);
    let new_gpr0 = builder.expr_binary(ChiBinaryOp::Add, gpr0, gpr1, ChiOrigin::None);
    let p_state_2 = builder.expr_param(0, ChiOrigin::None);
    let stmt_set_gpr0 = builder.stmt_assign_field(p_state_2, "gpr0", new_gpr0, ChiOrigin::None);

    // Mask gpr0 to 0..255 via bitwise AND 0xFF so exact u8 narrowing is proved by Stage 06!
    let p_state_3 = builder.expr_param(0, ChiOrigin::None);
    let gpr0_after = builder.expr_field_read(p_state_3, "gpr0", ChiOrigin::None);
    let mask_ff = builder.expr_const_int(
        0xFF,
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
        ChiOrigin::None,
    );
    let masked_u32 = builder.expr_binary(ChiBinaryOp::BitAnd, gpr0_after, mask_ff, ChiOrigin::None);
    let byte_to_store = builder.expr_cast(masked_u32, u8_type, ChiOrigin::None);
    let p_ram_store = builder.expr_param(1, ChiOrigin::None);
    let p_addr_store = builder.expr_param(2, ChiOrigin::None);
    let stmt_store_ram =
        builder.stmt_index_store(p_ram_store, p_addr_store, byte_to_store, ChiOrigin::None);

    let p_ram_load = builder.expr_param(1, ChiOrigin::None);
    let p_addr_load = builder.expr_param(2, ChiOrigin::None);
    let reloaded_byte = builder.expr_index_load(p_ram_load, p_addr_load, ChiOrigin::None);
    let reloaded_u32 = builder.expr_cast(reloaded_byte, u32_wrap, ChiOrigin::None);
    let p_state_4 = builder.expr_param(0, ChiOrigin::None);
    let gpr1_cur = builder.expr_field_read(p_state_4, "gpr1", ChiOrigin::None);
    let new_gpr1 = builder.expr_binary(ChiBinaryOp::Add, gpr1_cur, reloaded_u32, ChiOrigin::None);
    let p_state_5 = builder.expr_param(0, ChiOrigin::None);
    let stmt_set_gpr1 = builder.stmt_assign_field(p_state_5, "gpr1", new_gpr1, ChiOrigin::None);

    let p_state_6 = builder.expr_param(0, ChiOrigin::None);
    let pc_cur = builder.expr_field_read(p_state_6, "pc", ChiOrigin::None);
    let four_u32 = builder.expr_const_int(
        4,
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
        ChiOrigin::None,
    );
    let next_pc = builder.expr_binary(ChiBinaryOp::Add, pc_cur, four_u32, ChiOrigin::None);
    let p_state_7 = builder.expr_param(0, ChiOrigin::None);
    let stmt_set_pc = builder.stmt_assign_field(p_state_7, "pc", next_pc, ChiOrigin::None);
    let stmt_ret_sb = builder.stmt_return(None, ChiOrigin::None);

    let superblock_id = builder.add_machine(MachineSpec {
        name: "superblock",
        is_public: true,
        parent_machine: None,
        parameters: &[state_param, ram_param, addr_param],
        return_type: unit_type,
        requires: &[req_ram_bounds],
        ensures: &[],
        reaches: &[],
        crashes: &[],
        ranking: ChiRanking::None,
        body_stmts: &[
            stmt_set_gpr0,
            stmt_store_ram,
            stmt_set_gpr1,
            stmt_set_pc,
            stmt_ret_sb,
        ],
        origin: ChiOrigin::None,
    });

    // Machine 1 (entry): initial state gpr0=100, gpr1=23, pc=0x8000_0000; ram=[0;8]; addr=3.
    // After superblock: gpr0=123, ram[3]=123, gpr1=146, pc=0x8000_0004.
    let init_gpr0 = builder.expr_const_int(
        100,
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
        ChiOrigin::None,
    );
    let init_gpr1 = builder.expr_const_int(
        23,
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
        ChiOrigin::None,
    );
    let init_pc = builder.expr_const_int(
        0x8000_0000,
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
        ChiOrigin::None,
    );
    let guest_init = builder.expr_record_literal(
        guest_type,
        &[("gpr0", init_gpr0), ("gpr1", init_gpr1), ("pc", init_pc)],
        ChiOrigin::None,
    );
    let stmt_state = builder.stmt_let(0, "guest", guest_type, true, guest_init, ChiOrigin::None);

    let z_u8 = builder.expr_const_int(
        0,
        ChiScalarType::U8,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
        ChiOrigin::None,
    );
    let ram_init = builder.expr_array_literal(
        u8_type,
        &[z_u8, z_u8, z_u8, z_u8, z_u8, z_u8, z_u8, z_u8],
        ChiOrigin::None,
    );
    let stmt_ram = builder.stmt_let(1, "ram", fixed_ram_type, true, ram_init, ChiOrigin::None);

    let guest_local_call = builder.expr_local(0, ChiOrigin::None);
    let guest_borrow = builder.expr_borrow_place(guest_local_call, true, ChiOrigin::None);
    let ram_local_call = builder.expr_local(1, ChiOrigin::None);
    let zero_us = builder.expr_const_int(
        0,
        ChiScalarType::Usize,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
        ChiOrigin::None,
    );
    let eight_us = builder.expr_const_int(
        8,
        ChiScalarType::Usize,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
        ChiOrigin::None,
    );
    let ram_subslice =
        builder.expr_subslice(ram_local_call, zero_us, eight_us, true, ChiOrigin::None);
    let addr_three = builder.expr_const_int(
        3,
        ChiScalarType::Usize,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
        ChiOrigin::None,
    );
    let call_sb = builder.expr_call(
        ChiCallTarget::LocalMachine(superblock_id),
        &[guest_borrow, ram_subslice, addr_three],
        ChiOrigin::None,
    );
    let stmt_call_sb = builder.stmt_expr(call_sb, ChiOrigin::None);

    let g_chk0 = builder.expr_local(0, ChiOrigin::None);
    let f_gpr0 = builder.expr_field_read(g_chk0, "gpr0", ChiOrigin::None);
    let exp_gpr0 = builder.expr_const_int(
        123,
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
        ChiOrigin::None,
    );
    let c0 = builder.expr_binary(ChiBinaryOp::Eq, f_gpr0, exp_gpr0, ChiOrigin::None);
    let s_chk0 = emit_assert_true(&mut builder, c0, ChiOrigin::None);

    let g_chk1 = builder.expr_local(0, ChiOrigin::None);
    let f_gpr1 = builder.expr_field_read(g_chk1, "gpr1", ChiOrigin::None);
    let exp_gpr1 = builder.expr_const_int(
        146,
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
        ChiOrigin::None,
    );
    let c1 = builder.expr_binary(ChiBinaryOp::Eq, f_gpr1, exp_gpr1, ChiOrigin::None);
    let s_chk1 = emit_assert_true(&mut builder, c1, ChiOrigin::None);

    let g_chk2 = builder.expr_local(0, ChiOrigin::None);
    let f_pc = builder.expr_field_read(g_chk2, "pc", ChiOrigin::None);
    let exp_pc = builder.expr_const_int(
        0x8000_0004,
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
        ChiOrigin::None,
    );
    let c2 = builder.expr_binary(ChiBinaryOp::Eq, f_pc, exp_pc, ChiOrigin::None);
    let s_chk2 = emit_assert_true(&mut builder, c2, ChiOrigin::None);

    let r_chk = builder.expr_local(1, ChiOrigin::None);
    let idx_3 = builder.expr_const_int(
        3,
        ChiScalarType::Usize,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
        ChiOrigin::None,
    );
    let ram_val = builder.expr_index_load(r_chk, idx_3, ChiOrigin::None);
    let exp_ram = builder.expr_const_int(
        123,
        ChiScalarType::U8,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
        ChiOrigin::None,
    );
    let c3 = builder.expr_binary(ChiBinaryOp::Eq, ram_val, exp_ram, ChiOrigin::None);
    let s_chk3 = emit_assert_true(&mut builder, c3, ChiOrigin::None);

    let stmt_done = builder.stmt_return(None, ChiOrigin::None);
    let entry_id = builder.add_machine(MachineSpec {
        name: "main",
        is_public: true,
        parent_machine: None,
        parameters: &[],
        return_type: unit_type,
        requires: &[],
        ensures: &[],
        reaches: &[],
        crashes: &[ChiCrashCause::Trap],
        ranking: ChiRanking::None,
        body_stmts: &[
            stmt_state,
            stmt_ram,
            stmt_call_sb,
            s_chk0,
            s_chk1,
            s_chk2,
            s_chk3,
            stmt_done,
        ],
        origin: ChiOrigin::None,
    });
    builder.set_entry_machine(entry_id);

    let admitted = admit_external_chi(storage.view(), &environment).expect("admit superblock");
    let compiled = compile_admitted_chi(&admitted, &environment).unwrap_or_else(|errors| {
        panic!(
            "superblock compile failed:\n{}",
            format_diagnostics(&errors)
        )
    });
    assert_psi_and_native_agree("guest_state_superblock", &compiled, true);
}

#[test]
fn ranked_countdown_loop_agrees_on_psi_and_native() {
    let environment = ReceivingEnvironment::new();
    let mut storage = ChiModule::new();
    let mut builder = ChiBuilder::new(&mut storage);
    let u32_exact = builder.ty_public_scalar(ChiScalarType::U32);
    let u32_wrap = builder.ty_scalar(
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
    );
    let unit_type = builder.ty_unit();

    // Machine 0: `sum_down(remaining: u32, acc: u32_wrap) -> u32_wrap` with `ranking = remaining`.
    let rem_param = builder.make_param("remaining", u32_exact, ChiBorrowMode::Owned);
    let acc_param = builder.make_param("acc", u32_wrap, ChiBorrowMode::Owned);
    let rank_term = builder.term_param(0, ChiOrigin::None);

    let zero_exact = builder.expr_const_int(
        0,
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
        ChiOrigin::None,
    );
    let one_exact = builder.expr_const_int(
        1,
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
        ChiOrigin::None,
    );
    let rem_cmp = builder.expr_param(0, ChiOrigin::None);
    let is_zero = builder.expr_binary(ChiBinaryOp::Eq, rem_cmp, zero_exact, ChiOrigin::None);
    let acc_ret = builder.expr_param(1, ChiOrigin::None);
    let stmt_ret_acc = builder.stmt_return(Some(acc_ret), ChiOrigin::None);

    let rem_sub = builder.expr_param(0, ChiOrigin::None);
    let next_rem = builder.expr_binary(ChiBinaryOp::Sub, rem_sub, one_exact, ChiOrigin::None);
    let rem_for_add = builder.expr_param(0, ChiOrigin::None);
    let rem_as_wrap = builder.expr_cast(rem_for_add, u32_wrap, ChiOrigin::None);
    let acc_cur = builder.expr_param(1, ChiOrigin::None);
    let next_acc = builder.expr_binary(ChiBinaryOp::Add, acc_cur, rem_as_wrap, ChiOrigin::None);
    let stmt_trans = builder.stmt_transition(
        ChiCallTarget::LocalMachine(0),
        &[next_rem, next_acc],
        ChiOrigin::None,
    );

    let arm_done = builder.make_match_arm(
        ChiPattern::BoolLiteral(true),
        &[stmt_ret_acc],
        None,
        ChiOrigin::None,
    );
    let arm_step = builder.make_match_arm(
        ChiPattern::BoolLiteral(false),
        &[stmt_trans],
        None,
        ChiOrigin::None,
    );
    let stmt_match = builder.stmt_local_match(is_zero, &[arm_done, arm_step], ChiOrigin::None);

    let sum_down_id = builder.add_machine(MachineSpec {
        name: "sum_down",
        is_public: true,
        parent_machine: None,
        parameters: &[rem_param, acc_param],
        return_type: u32_wrap,
        requires: &[],
        ensures: &[],
        reaches: &[],
        crashes: &[],
        ranking: ChiRanking::Term(rank_term),
        body_stmts: &[stmt_match],
        origin: ChiOrigin::None,
    });

    // Entry: `sum_down(10, 0) == 55`.
    let ten_exact = builder.expr_const_int(
        10,
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
        ChiOrigin::None,
    );
    let zero_wrap = builder.expr_const_int(
        0,
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
        ChiOrigin::None,
    );
    let total = builder.expr_call(
        ChiCallTarget::LocalMachine(sum_down_id),
        &[ten_exact, zero_wrap],
        ChiOrigin::None,
    );
    let fifty_five = builder.expr_const_int(
        55,
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
        ChiOrigin::None,
    );
    let eq_55 = builder.expr_binary(ChiBinaryOp::Eq, total, fifty_five, ChiOrigin::None);
    let stmt_check = emit_assert_true(&mut builder, eq_55, ChiOrigin::None);
    let stmt_done = builder.stmt_return(None, ChiOrigin::None);
    let entry_id = builder.add_machine(MachineSpec {
        name: "main",
        is_public: true,
        parent_machine: None,
        parameters: &[],
        return_type: unit_type,
        requires: &[],
        ensures: &[],
        reaches: &[],
        crashes: &[ChiCrashCause::Trap],
        ranking: ChiRanking::None,
        body_stmts: &[stmt_check, stmt_done],
        origin: ChiOrigin::None,
    });
    builder.set_entry_machine(entry_id);

    let admitted = admit_external_chi(storage.view(), &environment).expect("admit countdown");
    let compiled = compile_admitted_chi(&admitted, &environment).unwrap_or_else(|errors| {
        panic!("countdown compile failed:\n{}", format_diagnostics(&errors))
    });
    assert_psi_and_native_agree("ranked_countdown", &compiled, true);
}

#[test]
fn select_executes_on_psi_and_native_and_secret_select_passes_stage_06() {
    let environment = ReceivingEnvironment::new();

    // 1. Public `Select` runs end-to-end on BOTH Psi interpreter AND native `macos_arm64`.
    {
        let mut storage = ChiModule::new();
        let mut builder = ChiBuilder::new(&mut storage);
        let u32_wrap = builder.ty_scalar(
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Wrapping,
        );
        let unit_type = builder.ty_unit();

        let flag_param = builder.make_param("flag", u32_wrap, ChiBorrowMode::Owned);
        let a_param = builder.make_param("first", u32_wrap, ChiBorrowMode::Owned);
        let b_param = builder.make_param("second", u32_wrap, ChiBorrowMode::Owned);
        let flag_expr = builder.expr_param(0, ChiOrigin::None);
        let zero_expr = builder.expr_const_int(
            0,
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Wrapping,
            ChiOrigin::None,
        );
        let cond = builder.expr_binary(ChiBinaryOp::Ne, flag_expr, zero_expr, ChiOrigin::None);
        let a_expr = builder.expr_param(1, ChiOrigin::None);
        let b_expr = builder.expr_param(2, ChiOrigin::None);
        let sel = builder.expr_select(cond, a_expr, b_expr, ChiOrigin::None);
        let ret_sel = builder.stmt_return(Some(sel), ChiOrigin::None);
        let sel_id = builder.add_machine(MachineSpec {
            name: "choose",
            is_public: true,
            parent_machine: None,
            parameters: &[flag_param, a_param, b_param],
            return_type: u32_wrap,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[ret_sel],
            origin: ChiOrigin::None,
        });

        let c_one = builder.expr_const_int(
            1,
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Wrapping,
            ChiOrigin::None,
        );
        let c_zero = builder.expr_const_int(
            0,
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Wrapping,
            ChiOrigin::None,
        );
        let c_42 = builder.expr_const_int(
            42,
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Wrapping,
            ChiOrigin::None,
        );
        let c_99 = builder.expr_const_int(
            99,
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Wrapping,
            ChiOrigin::None,
        );
        let r_true = builder.expr_call(
            ChiCallTarget::LocalMachine(sel_id),
            &[c_one, c_42, c_99],
            ChiOrigin::None,
        );
        let r_false = builder.expr_call(
            ChiCallTarget::LocalMachine(sel_id),
            &[c_zero, c_42, c_99],
            ChiOrigin::None,
        );
        let chk_true = builder.expr_binary(ChiBinaryOp::Eq, r_true, c_42, ChiOrigin::None);
        let chk_false = builder.expr_binary(ChiBinaryOp::Eq, r_false, c_99, ChiOrigin::None);
        let s1 = emit_assert_true(&mut builder, chk_true, ChiOrigin::None);
        let s2 = emit_assert_true(&mut builder, chk_false, ChiOrigin::None);
        let s_done = builder.stmt_return(None, ChiOrigin::None);
        let entry_id = builder.add_machine(MachineSpec {
            name: "main",
            is_public: true,
            parent_machine: None,
            parameters: &[],
            return_type: unit_type,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[ChiCrashCause::Trap],
            ranking: ChiRanking::None,
            body_stmts: &[s1, s2, s_done],
            origin: ChiOrigin::None,
        });
        builder.set_entry_machine(entry_id);

        let admitted = admit_external_chi(storage.view(), &environment).expect("admit choose");
        let compiled = compile_admitted_chi(&admitted, &environment).unwrap_or_else(|errors| {
            panic!("choose compile failed:\n{}", format_diagnostics(&errors))
        });
        assert_psi_and_native_agree("public_select", &compiled, true);
    }

    // 2. Secret branchless `Classify` + `Select` passes Stage 06 (`secret_flow.rs`) and fails closed
    //    at portable `PSITERM\0` wire serialization until upstream #30773 lands.
    {
        let mut storage = ChiModule::new();
        let mut builder = ChiBuilder::new(&mut storage);
        let pub_u32 = builder.ty_scalar(
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Wrapping,
        );
        let sec_u32 = builder.ty_scalar(
            ChiScalarType::U32,
            ChiSecrecy::Secret,
            ChiOverflowPolicy::Wrapping,
        );
        let flag_param = builder.make_param("flag", pub_u32, ChiBorrowMode::Owned);
        let a_param = builder.make_param("first", sec_u32, ChiBorrowMode::Owned);
        let b_param = builder.make_param("second", sec_u32, ChiBorrowMode::Owned);
        let flag_expr = builder.expr_param(0, ChiOrigin::None);
        let sec_flag = builder.expr_classify(flag_expr, ChiOrigin::None);
        let sec_zero = builder.expr_const_int(
            0,
            ChiScalarType::U32,
            ChiSecrecy::Secret,
            ChiOverflowPolicy::Wrapping,
            ChiOrigin::None,
        );
        let sec_cond = builder.expr_binary(ChiBinaryOp::Ne, sec_flag, sec_zero, ChiOrigin::None);
        let a_expr = builder.expr_param(1, ChiOrigin::None);
        let b_expr = builder.expr_param(2, ChiOrigin::None);
        let sel = builder.expr_select(sec_cond, a_expr, b_expr, ChiOrigin::None);
        let ret_stmt = builder.stmt_return(Some(sel), ChiOrigin::None);
        let machine_id = builder.add_machine(MachineSpec {
            name: "secret_select",
            is_public: true,
            parent_machine: None,
            parameters: &[flag_param, a_param, b_param],
            return_type: sec_u32,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[ret_stmt],
            origin: ChiOrigin::None,
        });
        builder.set_entry_machine(machine_id);
        let admitted =
            admit_external_chi(storage.view(), &environment).expect("admit secret_select");
        let checked = check_admitted_chi(&admitted, &environment).unwrap_or_else(|errors| {
            panic!(
                "secret_select failed Stage 06:\n{}",
                format_diagnostics(&errors)
            )
        });
        let published = checked.publish().unwrap_or_else(|errors| {
            panic!(
                "secret_select should publish cleanly into PublishedPsi:\n{}",
                format_diagnostics(&errors)
            )
        });
        assert_eq!(
            published.machine_id("secret_select"),
            Some(published.entry())
        );
    }
}

#[test]
fn checked_simd_and_paired_single_mul_add_agree_on_psi_and_native() {
    let environment = ReceivingEnvironment::new();
    let mut storage = ChiModule::new();
    let mut builder = ChiBuilder::new(&mut storage);
    let f32_type = builder.ty_public_scalar(ChiScalarType::F32);
    let ps_type = builder.ty_packed_vector(ChiScalarType::F32, 2, ChiSecrecy::Public);

    // Machine 0: `ps_madd_sum(a: f32x2, b: f32x2, c: f32x2) -> f32`
    // Computes `res = PairedSingleMulAdd(a, b, c)` then returns `res[0] + res[1]`.
    let a_param = builder.make_param("a", ps_type, ChiBorrowMode::Owned);
    let b_param = builder.make_param("b", ps_type, ChiBorrowMode::Owned);
    let c_param = builder.make_param("c", ps_type, ChiBorrowMode::Owned);
    let ea = builder.expr_param(0, ChiOrigin::None);
    let eb = builder.expr_param(1, ChiOrigin::None);
    let ec = builder.expr_param(2, ChiOrigin::None);
    let ps_res = builder.expr_simd_op(
        ChiSimdOp::PairedSingleMulAdd,
        &[ea, eb, ec],
        0,
        ChiOrigin::None,
    );
    let lane0 = builder.expr_simd_op(ChiSimdOp::ExtractLane, &[ps_res], 0, ChiOrigin::None);
    let lane1 = builder.expr_simd_op(ChiSimdOp::ExtractLane, &[ps_res], 1, ChiOrigin::None);
    let sum_lanes = builder.expr_binary(ChiBinaryOp::Add, lane0, lane1, ChiOrigin::None);
    let ret_sum = builder.stmt_return(Some(sum_lanes), ChiOrigin::None);
    let ps_id = builder.add_machine(MachineSpec {
        name: "ps_madd_sum",
        is_public: true,
        parent_machine: None,
        parameters: &[a_param, b_param, c_param],
        return_type: f32_type,
        requires: &[],
        ensures: &[],
        reaches: &[],
        crashes: &[],
        ranking: ChiRanking::None,
        body_stmts: &[ret_sum],
        origin: ChiOrigin::None,
    });

    // Entry: build a=[2.0, 3.0], b=[4.0, 5.0], c=[1.0, 2.0] via Splat + InsertLane.
    // Expected: a*b + c = [2*4+1, 3*5+2] = [9.0, 17.0] -> sum = 26.0f32 (0x41d00000).
    let f1 = builder.expr_const_float(
        u64::from(1.0f32.to_bits()),
        ChiScalarType::F32,
        ChiOrigin::None,
    );
    let f2 = builder.expr_const_float(
        u64::from(2.0f32.to_bits()),
        ChiScalarType::F32,
        ChiOrigin::None,
    );
    let f3 = builder.expr_const_float(
        u64::from(3.0f32.to_bits()),
        ChiScalarType::F32,
        ChiOrigin::None,
    );
    let f4 = builder.expr_const_float(
        u64::from(4.0f32.to_bits()),
        ChiScalarType::F32,
        ChiOrigin::None,
    );
    let f5 = builder.expr_const_float(
        u64::from(5.0f32.to_bits()),
        ChiScalarType::F32,
        ChiOrigin::None,
    );

    let a_splat = builder.expr_simd_op(ChiSimdOp::Splat, &[f2], 2, ChiOrigin::None);
    let vec_a = builder.expr_simd_op(ChiSimdOp::InsertLane, &[a_splat, f3], 1, ChiOrigin::None);
    let b_splat = builder.expr_simd_op(ChiSimdOp::Splat, &[f4], 2, ChiOrigin::None);
    let vec_b = builder.expr_simd_op(ChiSimdOp::InsertLane, &[b_splat, f5], 1, ChiOrigin::None);
    let c_splat = builder.expr_simd_op(ChiSimdOp::Splat, &[f1], 2, ChiOrigin::None);
    let vec_c = builder.expr_simd_op(ChiSimdOp::InsertLane, &[c_splat, f2], 1, ChiOrigin::None);

    let total = builder.expr_call(
        ChiCallTarget::LocalMachine(ps_id),
        &[vec_a, vec_b, vec_c],
        ChiOrigin::None,
    );
    let stmt_ret = builder.stmt_return(Some(total), ChiOrigin::None);
    let entry_id = builder.add_machine(MachineSpec {
        name: "main",
        is_public: true,
        parent_machine: None,
        parameters: &[],
        return_type: f32_type,
        requires: &[],
        ensures: &[],
        reaches: &[],
        crashes: &[],
        ranking: ChiRanking::None,
        body_stmts: &[stmt_ret],
        origin: ChiOrigin::None,
    });
    builder.set_entry_machine(entry_id);

    let admitted = admit_external_chi(storage.view(), &environment).expect("admit simd e2e");
    let compiled = compile_admitted_chi(&admitted, &environment).unwrap_or_else(|errors| {
        panic!("simd e2e compile failed:\n{}", format_diagnostics(&errors))
    });

    let expected_bits = 26.0f32.to_bits();

    // 1. Execute on Psi interpreter and assert exact IEEE-754 f32 bits.
    let authorized_psi = authorize_chi_program(&compiled).expect("authorize simd psi");
    let psi_program = TerminalProgram::admit(&authorized_psi);
    let mut psi_instance = psi_program
        .instantiate(TerminalInstantiation::default())
        .expect("instantiate simd psi");
    let mut work_meter = terminal_work::WorkMeter::with_budget(200_000);
    let psi_status = psi_instance
        .invoke(&mut work_meter)
        .expect("invoke simd psi");
    assert_eq!(
        psi_status,
        TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
            TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(expected_bits))
        )),
        "Psi PairedSingleMulAdd must return exact 26.0f32"
    );

    // 2. Compile to native host Mach-O .dylib (ARM64 NEON fmla on macOS) and assert exact bit-for-bit equality!
    let profile = TargetProfile::host_if_supported().expect("host target");
    let authorized_native = authorize_chi_program(&compiled).expect("authorize simd native");
    let installation = TargetProviderInstallation::new(
        compiled.psi().manifest().identity(),
        profile,
        Default::default(),
    );
    let is_macos = matches!(profile, TargetProfile::MacosArm64 | TargetProfile::MacosX64);
    let application = NativeApplicationMetadata {
        foreign_shared_library: Some(ForeignSharedLibraryRequest {
            library_name: b"chi_simd_ps".to_vec(),
            file_name: if is_macos {
                "libchi_simd_ps.dylib".to_owned()
            } else {
                "libchi_simd_ps.so".to_owned()
            },
            exports: vec![ForeignSharedLibraryExportRequest {
                declaration_path: "main".to_owned(),
                target: ForeignSharedLibraryExportTarget::Function {
                    machine_id: compiled.entry().get(),
                },
                export_name: if is_macos {
                    b"_chi_simd_entry".to_vec()
                } else {
                    b"chi_simd_entry".to_vec()
                },
                ordinal: None,
                section: Vec::new(),
            }],
        }),
        ..Default::default()
    };
    let Artifact::Native(native_report) = compiler::compile(
        CompileRequest::Native {
            program: Program::Psi {
                program: authorized_native,
                target: NativeTarget {
                    profile,
                    installation,
                    requested_boundaries: Vec::new(),
                    application,
                    optimizations: &Default::default(),
                    behavior_exclusions: &[],
                    x86_features: target::X86FeatureSet::EMPTY,
                    x86_scalar_fma_provider: None,
                },
            },
            entry_memory: &[],
        },
        compiler::CompileOptions::default(),
    )
    .unwrap_or_else(|errors| panic!("simd native compile failed: {errors:?}"))
    .artifact
    else {
        panic!("expected Artifact::Native");
    };
    let scratch = TemporaryDirectory::create("chi-e2e-simd-ps", false).expect("scratch");
    let published = native_report
        .publish(&scratch.path().join("program.psi"), scratch.path())
        .expect("publish simd dylib");
    let dylib_path = published
        .checked_native_executable_path()
        .expect("simd dylib path");
    let native_output = Command::new(native_dylib_runner_path())
        .arg(dylib_path)
        .arg("chi_simd_entry")
        .arg(format!("{expected_bits:08x}"))
        .output()
        .expect("run simd native runner");
    assert!(
        native_output.status.success(),
        "native PairedSingleMulAdd failed: status={:?} stderr={}",
        native_output.status,
        String::from_utf8_lossy(&native_output.stderr)
    );
}

#[test]
fn invalid_twins_are_refused_by_stage_06_before_psi_or_native_publication() {
    let environment = ReceivingEnvironment::new();
    let mut storage = ChiModule::new();
    let mut builder = ChiBuilder::new(&mut storage);
    let load_tag = builder.intern("lbz");
    let load_origin = ChiOrigin::GeneratorLocation {
        guest_pc: 0x8000_1000,
        op_index: 3,
        tag: load_tag,
    };
    let u8_type = builder.ty_public_scalar(ChiScalarType::U8);
    let usize_type = builder.ty_public_scalar(ChiScalarType::Usize);
    let byte_slice_type = builder.ty_shared_slice(u8_type);
    let bytes_param = builder.make_param("bytes", byte_slice_type, ChiBorrowMode::SharedBorrow);
    let index_param = builder.make_param("index", usize_type, ChiBorrowMode::Owned);
    let expr_bytes = builder.expr_param(0, load_origin);
    let expr_index = builder.expr_param(1, load_origin);
    let expr_load = builder.expr_index_load(expr_bytes, expr_index, load_origin);
    let stmt_ret = builder.stmt_return(Some(expr_load), load_origin);
    let machine_id = builder.add_machine(MachineSpec {
        name: "bad_read_byte",
        is_public: true,
        parent_machine: None,
        parameters: &[bytes_param, index_param],
        return_type: u8_type,
        requires: &[],
        ensures: &[],
        reaches: &[],
        crashes: &[],
        ranking: ChiRanking::None,
        body_stmts: &[stmt_ret],
        origin: load_origin,
    });
    builder.set_entry_machine(machine_id);

    let wire_bytes = encode_chi(storage.view()).expect("encode bad_read_byte");
    let refusal = compile_chi_bytes(&wire_bytes, &environment).expect_err(
        "Stage 06 MUST refuse invalid read_byte before PublishedPsi or native emission",
    );
    assert!(
        refusal
            .iter()
            .any(|entry| entry.formatted.contains("guest_pc=0x80001000 op#3 (lbz)")),
        "expected guest_pc=0x80001000 op#3 (lbz) in refusal:\n{}",
        format_diagnostics(&refusal)
    );
}
