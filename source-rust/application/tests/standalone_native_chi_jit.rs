// End-to-end acceptance tests for standalone native in-process Chi JIT
// compilation (`omega-as-library`) and zero-`Unsafe`, zero-`dlopen` W^X
// execution:
//
// 1. Removed ad-hoc `omega chi` CLI is rejected; the in-process
//    `ToolchainCompilerInvocationHost` library compiles multi-export Chi
//    byte-slice modules (`find_byte(@[u8], u8, u64)` + `xor_bytes(@mutable [u8],
//    u8)`) into self-contained native images and verified schema-4 `OMGCMPD\0`
//    component descriptions, refusing invalid Chi fail-closed.
// 2. A real standalone native Omega executable built with `omega build` (zero
//    `Unsafe` reach, zero `dlopen`, zero subprocesses, zero `--run-allow`) calls
//    `{omega}/compiler/compiler.omg::CompilerInvocation` directly in-process via
//    `libomega_compiler` (`open_session`, `admit_chi_bytes`, `compile_chi_to_psi`,
//    `compile_chi_to_native`, `compile_chi_to_provider`), verifies `OMGCMPD\0`
//    BLAKE3 realization identity, rejects a tampered description digest, decodes
//    the ELF64 container, installs v1 into W^X OS pages via linear
//    `CodePlacement`, resolves `find_byte` and `xor_bytes` via
//    `resolve_installed_entry`, refuses private helper `find_byte_loop`, invokes
//    both natively on `@[u8]` and `@mutable [u8]` slices (verifying exact return
//    values and in-place mutation), retires & releases v1 cleanly, compiles and
//    installs v2 in-process, invokes v2, and retires & releases v2 cleanly.
// 3. Compile-time negative twins: forging an `InstalledEntry` without
//    `resolve_installed_entry` or forging a user custody domain is rejected at
//    compile time.

#![deny(clippy::wildcard_enum_match_arm)]

use chi::{
    ChiBinaryOp, ChiBorrowMode, ChiBuilder, ChiCallTarget, ChiCompareOp, ChiModule, ChiOrigin,
    ChiOverflowPolicy, ChiPattern, ChiRanking, ChiScalarType, ChiSecrecy, ChiTermBinaryOp,
    MachineSpec,
};
use chi_wire::encode_chi;
use component_description::decode_component_description_with_artifact;
use omega::compiler_invocation::ToolchainCompilerInvocationHost;
use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use target::TargetProfile;
use terminal_runtime::embedding::decode_self_contained_native_image;
use terminal_runtime::{
    CompilerChiInput, CompilerInvocationHost, CompilerStatusCode, CompilerTargetArchitecture,
    CompilerTargetEnvironment, CompilerTargetOperatingSystem,
};

fn omega_binary() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_omega"))
}

fn repo_library_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("repo root")
        .join("source/library")
}

fn run_omega(cwd: &Path, args: &[&str]) -> Output {
    Command::new(omega_binary())
        .current_dir(cwd)
        .env("OMEGA_LIBRARY_ROOT", repo_library_root())
        .args(args)
        .output()
        .expect("run omega")
}

fn format_output(output: &Output) -> String {
    format!(
        "status={:?}\nstdout:\n{}\nstderr:\n{}",
        output.status.code(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

/// Builds a multi-export Chi module with two public byte-slice machines and
/// two private terminating loop helpers:
/// - `public find_byte(haystack: @[u8], target: u8, start: u64) -> u64`
/// - `public xor_bytes(buffer: @mutable [u8], key: u8) -> u64`
fn build_chi_byte_ops_wire_module(match_bias: u64, xor_key_mask: u8) -> Vec<u8> {
    let mut storage = ChiModule::new();
    let mut builder = ChiBuilder::new(&mut storage);
    let u8_type = builder.ty_public_scalar(ChiScalarType::U8);
    let u64_type = builder.ty_public_scalar(ChiScalarType::U64);
    let u64_wrap = builder.ty_scalar(
        ChiScalarType::U64,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
    );
    let shared_bytes_type = builder.ty_shared_slice(u8_type);
    let mutable_bytes_type = builder.ty_mutable_slice(u8_type);
    let origin = ChiOrigin::None;

    // Machine 0 (private): find_byte_loop(haystack: @[u8], target: u8, index: u64) -> u64
    let p_find_haystack =
        builder.make_param("haystack", shared_bytes_type, ChiBorrowMode::SharedBorrow);
    let p_find_target = builder.make_param("target", u8_type, ChiBorrowMode::Owned);
    let p_find_index = builder.make_param("index", u64_type, ChiBorrowMode::Owned);

    let t_find_haystack = builder.term_param(0, origin);
    let t_find_len = builder.term_slice_length(t_find_haystack, origin);
    let t_find_index = builder.term_param(2, origin);
    let req_find_bounds = builder.prop_compare(ChiCompareOp::Le, t_find_index, t_find_len, origin);
    let rank_find = builder.term_binary(ChiTermBinaryOp::Sub, t_find_len, t_find_index, origin);

    let e_find_haystack_len = builder.expr_param(0, origin);
    let e_find_len_usize = builder.expr_slice_length(e_find_haystack_len, origin);
    let e_find_len = builder.expr_cast(e_find_len_usize, u64_type, origin);
    let e_find_idx_cmp = builder.expr_param(2, origin);
    let e_find_in_bounds = builder.expr_binary(ChiBinaryOp::Lt, e_find_idx_cmp, e_find_len, origin);

    let e_not_found_haystack = builder.expr_param(0, origin);
    let e_not_found_len_usize = builder.expr_slice_length(e_not_found_haystack, origin);
    let e_not_found_len = builder.expr_cast(e_not_found_len_usize, u64_type, origin);
    let s_ret_not_found = builder.stmt_return(Some(e_not_found_len), origin);

    let e_load_haystack = builder.expr_param(0, origin);
    let e_load_idx = builder.expr_param(2, origin);
    let e_loaded_byte = builder.expr_index_load(e_load_haystack, e_load_idx, origin);
    let e_target_cmp = builder.expr_param(1, origin);
    let e_byte_matches = builder.expr_binary(ChiBinaryOp::Eq, e_loaded_byte, e_target_cmp, origin);

    let e_found_idx = builder.expr_param(2, origin);
    let e_found_idx_wrap = builder.expr_cast(e_found_idx, u64_wrap, origin);
    let e_match_bias = builder.expr_const_int(
        i128::from(match_bias),
        ChiScalarType::U64,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
        origin,
    );
    let e_found_biased =
        builder.expr_binary(ChiBinaryOp::Add, e_found_idx_wrap, e_match_bias, origin);
    let e_found_exact = builder.expr_cast(e_found_biased, u64_type, origin);
    let s_ret_found = builder.stmt_return(Some(e_found_exact), origin);

    let e_next_haystack = builder.expr_param(0, origin);
    let e_next_target = builder.expr_param(1, origin);
    let e_cur_idx = builder.expr_param(2, origin);
    let e_one_u64 = builder.expr_const_int(
        1,
        ChiScalarType::U64,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
        origin,
    );
    let e_next_idx = builder.expr_binary(ChiBinaryOp::Add, e_cur_idx, e_one_u64, origin);
    let s_find_step = builder.stmt_transition(
        ChiCallTarget::LocalMachine(0),
        &[e_next_haystack, e_next_target, e_next_idx],
        origin,
    );

    let arm_byte_hit =
        builder.make_match_arm(ChiPattern::BoolLiteral(true), &[s_ret_found], None, origin);
    let arm_byte_miss =
        builder.make_match_arm(ChiPattern::BoolLiteral(false), &[s_find_step], None, origin);
    let s_check_byte =
        builder.stmt_local_match(e_byte_matches, &[arm_byte_hit, arm_byte_miss], origin);

    let arm_in_bounds =
        builder.make_match_arm(ChiPattern::BoolLiteral(true), &[s_check_byte], None, origin);
    let arm_exhausted = builder.make_match_arm(
        ChiPattern::BoolLiteral(false),
        &[s_ret_not_found],
        None,
        origin,
    );
    let s_find_loop =
        builder.stmt_local_match(e_find_in_bounds, &[arm_in_bounds, arm_exhausted], origin);

    let _find_loop_id = builder.add_machine(MachineSpec {
        name: "find_byte_loop",
        is_public: false,
        parent_machine: None,
        parameters: &[p_find_haystack, p_find_target, p_find_index],
        return_type: u64_type,
        requires: &[req_find_bounds],
        ensures: &[],
        reaches: &[],
        crashes: &[],
        ranking: ChiRanking::Term(rank_find),
        body_stmts: &[s_find_loop],
        origin,
    });

    // Machine 1 (public): find_byte(haystack: @[u8], target: u8, start: u64) -> u64
    let p_entry_haystack =
        builder.make_param("haystack", shared_bytes_type, ChiBorrowMode::SharedBorrow);
    let p_entry_target = builder.make_param("target", u8_type, ChiBorrowMode::Owned);
    let p_entry_start = builder.make_param("start", u64_type, ChiBorrowMode::Owned);

    let e_entry_haystack_len = builder.expr_param(0, origin);
    let e_entry_len_usize = builder.expr_slice_length(e_entry_haystack_len, origin);
    let e_entry_len = builder.expr_cast(e_entry_len_usize, u64_type, origin);
    let e_entry_start_cmp = builder.expr_param(2, origin);
    let e_start_valid =
        builder.expr_binary(ChiBinaryOp::Le, e_entry_start_cmp, e_entry_len, origin);

    let e_start_h = builder.expr_param(0, origin);
    let e_start_t = builder.expr_param(1, origin);
    let e_start_s = builder.expr_param(2, origin);
    let s_enter_find_loop = builder.stmt_transition(
        ChiCallTarget::LocalMachine(0),
        &[e_start_h, e_start_t, e_start_s],
        origin,
    );

    let e_oob_haystack = builder.expr_param(0, origin);
    let e_oob_len_usize = builder.expr_slice_length(e_oob_haystack, origin);
    let e_oob_len = builder.expr_cast(e_oob_len_usize, u64_type, origin);
    let s_ret_oob_len = builder.stmt_return(Some(e_oob_len), origin);

    let arm_start_ok = builder.make_match_arm(
        ChiPattern::BoolLiteral(true),
        &[s_enter_find_loop],
        None,
        origin,
    );
    let arm_start_oob = builder.make_match_arm(
        ChiPattern::BoolLiteral(false),
        &[s_ret_oob_len],
        None,
        origin,
    );
    let s_find_entry =
        builder.stmt_local_match(e_start_valid, &[arm_start_ok, arm_start_oob], origin);

    let find_byte_id = builder.add_machine(MachineSpec {
        name: "find_byte",
        is_public: true,
        parent_machine: None,
        parameters: &[p_entry_haystack, p_entry_target, p_entry_start],
        return_type: u64_type,
        requires: &[],
        ensures: &[],
        reaches: &[],
        crashes: &[],
        ranking: ChiRanking::None,
        body_stmts: &[s_find_entry],
        origin,
    });

    // Machine 2 (private): xor_bytes_loop(buffer: @mutable [u8], key: u8, index: u64, acc: u64_wrap) -> u64
    let p_xor_buf = builder.make_param("buffer", mutable_bytes_type, ChiBorrowMode::MutableBorrow);
    let p_xor_key = builder.make_param("key", u8_type, ChiBorrowMode::Owned);
    let p_xor_idx = builder.make_param("index", u64_type, ChiBorrowMode::Owned);
    let p_xor_acc = builder.make_param("acc", u64_wrap, ChiBorrowMode::Owned);

    let t_xor_buf = builder.term_param(0, origin);
    let t_xor_len = builder.term_slice_length(t_xor_buf, origin);
    let t_xor_idx = builder.term_param(2, origin);
    let req_xor_bounds = builder.prop_compare(ChiCompareOp::Le, t_xor_idx, t_xor_len, origin);
    let rank_xor = builder.term_binary(ChiTermBinaryOp::Sub, t_xor_len, t_xor_idx, origin);

    let e_xor_buf_len = builder.expr_param(0, origin);
    let e_xor_len_usize = builder.expr_slice_length(e_xor_buf_len, origin);
    let e_xor_len = builder.expr_cast(e_xor_len_usize, u64_type, origin);
    let e_xor_idx_cmp = builder.expr_param(2, origin);
    let e_xor_in_bounds = builder.expr_binary(ChiBinaryOp::Lt, e_xor_idx_cmp, e_xor_len, origin);

    let e_acc_done = builder.expr_param(3, origin);
    let e_acc_exact = builder.expr_cast(e_acc_done, u64_type, origin);
    let s_ret_xor_done = builder.stmt_return(Some(e_acc_exact), origin);

    let e_xor_load_buf = builder.expr_param(0, origin);
    let e_xor_load_idx = builder.expr_param(2, origin);
    let e_old_byte = builder.expr_index_load(e_xor_load_buf, e_xor_load_idx, origin);
    let e_xor_key_val = builder.expr_param(1, origin);
    let e_new_byte = builder.expr_binary(ChiBinaryOp::BitXor, e_old_byte, e_xor_key_val, origin);
    let s_let_new_byte = builder.stmt_let(0, "mutated_byte", u8_type, false, e_new_byte, origin);

    let e_xor_store_buf = builder.expr_param(0, origin);
    let e_xor_store_idx = builder.expr_param(2, origin);
    let e_mutated_for_store = builder.expr_local(0, origin);
    let s_store_byte = builder.stmt_index_store(
        e_xor_store_buf,
        e_xor_store_idx,
        e_mutated_for_store,
        origin,
    );

    let e_mutated_for_acc = builder.expr_local(0, origin);
    let e_mutated_u64 = builder.expr_cast(e_mutated_for_acc, u64_wrap, origin);
    let e_acc_cur = builder.expr_param(3, origin);
    let e_next_acc = builder.expr_binary(ChiBinaryOp::Add, e_acc_cur, e_mutated_u64, origin);

    let e_xor_next_buf = builder.expr_param(0, origin);
    let e_xor_next_key = builder.expr_param(1, origin);
    let e_xor_cur_idx = builder.expr_param(2, origin);
    let e_xor_one = builder.expr_const_int(
        1,
        ChiScalarType::U64,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
        origin,
    );
    let e_xor_next_idx = builder.expr_binary(ChiBinaryOp::Add, e_xor_cur_idx, e_xor_one, origin);
    let s_xor_step = builder.stmt_transition(
        ChiCallTarget::LocalMachine(2),
        &[e_xor_next_buf, e_xor_next_key, e_xor_next_idx, e_next_acc],
        origin,
    );

    let arm_xor_step = builder.make_match_arm(
        ChiPattern::BoolLiteral(true),
        &[s_let_new_byte, s_store_byte, s_xor_step],
        None,
        origin,
    );
    let arm_xor_done = builder.make_match_arm(
        ChiPattern::BoolLiteral(false),
        &[s_ret_xor_done],
        None,
        origin,
    );
    let s_xor_loop =
        builder.stmt_local_match(e_xor_in_bounds, &[arm_xor_step, arm_xor_done], origin);

    let _xor_loop_id = builder.add_machine(MachineSpec {
        name: "xor_bytes_loop",
        is_public: false,
        parent_machine: None,
        parameters: &[p_xor_buf, p_xor_key, p_xor_idx, p_xor_acc],
        return_type: u64_type,
        requires: &[req_xor_bounds],
        ensures: &[],
        reaches: &[],
        crashes: &[],
        ranking: ChiRanking::Term(rank_xor),
        body_stmts: &[s_xor_loop],
        origin,
    });

    // Machine 3 (public): xor_bytes(buffer: @mutable [u8], key: u8) -> u64
    let p_pub_xor_buf =
        builder.make_param("buffer", mutable_bytes_type, ChiBorrowMode::MutableBorrow);
    let p_pub_xor_key = builder.make_param("key", u8_type, ChiBorrowMode::Owned);

    let e_pub_buf = builder.expr_param(0, origin);
    let e_pub_key = builder.expr_param(1, origin);
    let e_mask = builder.expr_const_int(
        i128::from(xor_key_mask),
        ChiScalarType::U8,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
        origin,
    );
    let e_effective_key = builder.expr_binary(ChiBinaryOp::BitXor, e_pub_key, e_mask, origin);
    let e_zero_idx = builder.expr_const_int(
        0,
        ChiScalarType::U64,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
        origin,
    );
    let e_zero_acc = builder.expr_const_int(
        0,
        ChiScalarType::U64,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
        origin,
    );
    let s_enter_xor_loop = builder.stmt_transition(
        ChiCallTarget::LocalMachine(2),
        &[e_pub_buf, e_effective_key, e_zero_idx, e_zero_acc],
        origin,
    );

    let _xor_bytes_id = builder.add_machine(MachineSpec {
        name: "xor_bytes",
        is_public: true,
        parent_machine: None,
        parameters: &[p_pub_xor_buf, p_pub_xor_key],
        return_type: u64_type,
        requires: &[],
        ensures: &[],
        reaches: &[],
        crashes: &[],
        ranking: ChiRanking::None,
        body_stmts: &[s_enter_xor_loop],
        origin,
    });

    builder.set_entry_machine(find_byte_id);
    encode_chi(storage.view()).expect("encode byte_ops Chi wire bytes")
}

fn host_compiler_target() -> CompilerTargetEnvironment {
    match TargetProfile::host() {
        TargetProfile::LinuxX64 => CompilerTargetEnvironment {
            architecture: CompilerTargetArchitecture::X86_64,
            operating_system: CompilerTargetOperatingSystem::Linux,
        },
        TargetProfile::LinuxArm64 => CompilerTargetEnvironment {
            architecture: CompilerTargetArchitecture::Arm64,
            operating_system: CompilerTargetOperatingSystem::Linux,
        },
        TargetProfile::MacosArm64 => CompilerTargetEnvironment {
            architecture: CompilerTargetArchitecture::Arm64,
            operating_system: CompilerTargetOperatingSystem::MacOs,
        },
        TargetProfile::MacosX64 => CompilerTargetEnvironment {
            architecture: CompilerTargetArchitecture::X86_64,
            operating_system: CompilerTargetOperatingSystem::MacOs,
        },
        TargetProfile::WindowsX64 => CompilerTargetEnvironment {
            architecture: CompilerTargetArchitecture::X86_64,
            operating_system: CompilerTargetOperatingSystem::Windows,
        },
        TargetProfile::WindowsArm64 => CompilerTargetEnvironment {
            architecture: CompilerTargetArchitecture::Arm64,
            operating_system: CompilerTargetOperatingSystem::Windows,
        },
        TargetProfile::UefiX64
        | TargetProfile::CrossPlatformCli
        | TargetProfile::LocalUnchecked
        | TargetProfile::AlphaBootstrap
        | TargetProfile::Wasm32Wasi
        | TargetProfile::Wasm32Freestanding
        | TargetProfile::Wasm32WasiP2
        | TargetProfile::Wasm64Wasi
        | TargetProfile::Wasm64Freestanding
        | TargetProfile::LinuxRiscv64
        | TargetProfile::IosArm64
        | TargetProfile::IosArm64Simulator => {
            panic!(
                "unsupported host target profile: {:?}",
                TargetProfile::host()
            )
        }
    }
}

#[test]
fn omega_chi_cli_is_removed_and_in_process_compiler_library_compiles_provider() {
    let scratch =
        TemporaryDirectory::create("omega-chi-in-process-library", false).expect("scratch");
    let chi_path = scratch.path().join("byte_ops.chi");
    let chi_wire = build_chi_byte_ops_wire_module(0, 0);
    fs::write(&chi_path, &chi_wire).unwrap();

    // 1. Removed ad-hoc `omega chi` CLI command MUST be rejected.
    let cli_reject = run_omega(
        scratch.path(),
        &["chi", "admit", chi_path.to_str().unwrap()],
    );
    assert!(
        !cli_reject.status.success(),
        "removed `omega chi` CLI command MUST be rejected:\n{}",
        format_output(&cli_reject)
    );

    // 2. Direct in-process `ToolchainCompilerInvocationHost` library compilation.
    let host = ToolchainCompilerInvocationHost::new();
    let target_env = host_compiler_target();
    let session = host.open_session(target_env);
    assert!(session > 0, "open_session must return nonzero token");

    let admit = host.admit_chi_bytes(session, target_env, &chi_wire);
    assert_eq!(admit.status, CompilerStatusCode::Succeeded);

    let psi = host.compile_chi_to_psi(
        session,
        target_env,
        CompilerChiInput::WireBytes(&chi_wire),
        true,
    );
    assert_eq!(psi.status, CompilerStatusCode::Succeeded);
    assert!(psi.output_bytes.starts_with(b"PSITERM\0"));

    let native = host.compile_chi_to_native(
        session,
        target_env,
        CompilerChiInput::WireBytes(&chi_wire),
        true,
    );
    assert_eq!(native.status, CompilerStatusCode::Succeeded);
    assert!(!native.output_bytes.is_empty());

    let provider = host.compile_chi_to_provider(
        session,
        target_env,
        CompilerChiInput::WireBytes(&chi_wire),
        true,
    );
    assert_eq!(provider.status, CompilerStatusCode::Succeeded);
    assert!(provider.description_bytes.starts_with(b"OMGCMPD\0"));

    let (verified_desc, _artifact) =
        decode_component_description_with_artifact(&provider.description_bytes)
            .expect("OMGCMPD description must verify");
    assert!(verified_desc.realization_identity.is_some());

    let host_profile = TargetProfile::host();
    let decoded = decode_self_contained_native_image(host_profile, &provider.native_bytes)
        .expect("self-contained native provider image must decode");
    let expected_find = if matches!(
        host_profile,
        TargetProfile::MacosArm64 | TargetProfile::MacosX64
    ) {
        "_find_byte"
    } else {
        "find_byte"
    };
    let expected_xor = if matches!(
        host_profile,
        TargetProfile::MacosArm64 | TargetProfile::MacosX64
    ) {
        "_xor_bytes"
    } else {
        "xor_bytes"
    };
    assert!(
        decoded.find_export(expected_find).is_some(),
        "expected public export `{expected_find}`"
    );
    assert!(
        decoded.find_export(expected_xor).is_some(),
        "expected public export `{expected_xor}`"
    );
    assert!(
        decoded.find_export("find_byte_loop").is_none()
            && decoded.find_export("_find_byte_loop").is_none(),
        "private helper `find_byte_loop` must never be exported"
    );

    // 3. Fail-closed negative twin: corrupted CHI0 bytes fail admission.
    let bad = host.compile_chi_to_provider(
        session,
        target_env,
        CompilerChiInput::WireBytes(b"NOT_CHI_WIRE_BYTES"),
        true,
    );
    assert_eq!(bad.status, CompilerStatusCode::AdmissionRefused);
}

#[cfg(target_os = "linux")]
#[test]
fn standalone_native_binary_jits_chi_byte_slice_scanner_with_zero_unsafe() {
    let host_profile = TargetProfile::host();
    let (target_name, elf_machine, compiler_arch) = match host_profile {
        TargetProfile::LinuxX64 => ("linux_x86_64", "ELF_MACHINE_X86_64", "X86_64"),
        TargetProfile::LinuxArm64 => ("linux_arm64", "ELF_MACHINE_AARCH64", "Arm64"),
        TargetProfile::MacosArm64
        | TargetProfile::MacosX64
        | TargetProfile::WindowsX64
        | TargetProfile::WindowsArm64
        | TargetProfile::UefiX64
        | TargetProfile::CrossPlatformCli
        | TargetProfile::LocalUnchecked
        | TargetProfile::AlphaBootstrap
        | TargetProfile::Wasm32Wasi
        | TargetProfile::Wasm32Freestanding
        | TargetProfile::Wasm32WasiP2
        | TargetProfile::Wasm64Wasi
        | TargetProfile::Wasm64Freestanding
        | TargetProfile::LinuxRiscv64
        | TargetProfile::IosArm64
        | TargetProfile::IosArm64Simulator => {
            panic!("unexpected Linux host target profile: {host_profile:?}")
        }
    };

    let scratch = TemporaryDirectory::create("standalone-native-chi-jit", false).expect("scratch");
    let v1_chi_path = scratch.path().join("v1.chi");
    let v2_chi_path = scratch.path().join("v2.chi");

    // Write ONLY raw CHI0 wire modules — ZERO pre-compiled .so/.desc, ZERO subprocesses!
    fs::write(&v1_chi_path, build_chi_byte_ops_wire_module(0, 0)).unwrap();
    fs::write(&v2_chi_path, build_chi_byte_ops_wire_module(1000, 0x55)).unwrap();

    // Build a standalone native Omega application with ZERO `Unsafe`, ZERO `dlopen`,
    // and ZERO subprocesses: it calls `{omega}/compiler/compiler.omg::CompilerInvocation`
    // directly in-process via `libomega_compiler.so`.
    let app_dir = scratch.path().join("native_jit_app");
    fs::create_dir_all(&app_dir).unwrap();

    let build_source = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/compiler/compiler.omg as compiler;
use {omega}/language/core/authority/filesystem_authority.omg as fs_auth;
use {omega}/language/core/process/process_exit.omg as proc_exit;
use {system}/provider/compiler_invocation.omg as compiler_host;
use {system}/virtual_memory/virtual_memory.omg as vm;

machine build(
    builder: @mutable BuildPlan
) {
    builder.product = BuildProduct::Application { name: "native_chi_jit_runner" };
    let allowed: [BoundaryServiceReference; 7] = [
        Build::service::<|proc_exit|::ProcessExit>(builder),
        Build::service::<|vm|::OsPageMemory>(builder),
        Build::service::<|compiler|::CompilerInvocation>(builder),
        Build::service::<|fs_auth|::FilesystemContentRead>(builder),
        Build::service::<|fs_auth|::FilesystemContentWrite>(builder),
        Build::service::<|fs_auth|::FilesystemMetadataMutation>(builder),
        Build::service::<|fs_auth|::FilesystemNamespaceMutation>(builder)
    ];
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::select_provider::<|compiler|::CompilerInvocation, |compiler_host|::NativeCompilerInvocation>(builder, linux_x86_64);
    Build::select_provider::<|compiler|::CompilerInvocation, |compiler_host|::NativeCompilerInvocation>(builder, linux_arm64);
    Build::select_provider::<|compiler|::CompilerInvocation, |compiler_host|::NativeCompilerInvocation>(builder, macos_arm64);
    Build::select_provider::<|compiler|::CompilerInvocation, |compiler_host|::NativeCompilerInvocation>(builder, macos_x86_64);
    Build::select_provider::<|compiler|::CompilerInvocation, |compiler_host|::NativeCompilerInvocation>(builder, windows_x86_64);
    Build::select_provider::<|compiler|::CompilerInvocation, |compiler_host|::NativeCompilerInvocation>(builder, windows_arm64);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
"#;

    let v1_chi_lit = v1_chi_path.to_str().unwrap();
    let v2_chi_lit = v2_chi_path.to_str().unwrap();

    let main_source = format!(
        r#"use {{omega}}/compiler/chi.omg as chi;
use {{omega}}/compiler/compiler.omg as compiler;
use {{omega}}/language/core/authority/filesystem_authority.omg as fs_auth;
use {{omega}}/language/core/process/process_exit.omg as proc_exit;
use {{omega}}/language/core/types/never.omg;
use {{system}}/executable_installation/executable_installation.omg as exec;
use {{system}}/executable_installation/native_call.omg as native_call;
use {{system}}/filesystem/filesystem.omg as fs;
use {{system}}/filesystem/filesystem_host.omg as paths;
use {{system}}/provider/native_image.omg as native_img;
use {{system}}/virtual_memory/virtual_memory.omg as vm;

machine fail_with(code: i32) -> |never|::Never
    reaches |proc_exit|::ProcessExit
{{
    |proc_exit|::ProcessExit::exit_process(code)
}}

machine status_succeeded(status: |compiler|::CompileStatus) -> bool8
    reaches none
{{
    transition status {{
        |compiler|::CompileStatus::Succeeded -> true,
        |compiler|::CompileStatus::AdmissionRefused -> false,
        |compiler|::CompileStatus::CheckRefused -> false,
        |compiler|::CompileStatus::EmissionRefused -> false,
        |compiler|::CompileStatus::OutputBufferTooSmall -> false,
        |compiler|::CompileStatus::UnsupportedTarget -> false
    }}
}}

machine status_admission_refused(status: |compiler|::CompileStatus) -> bool8
    reaches none
{{
    transition status {{
        |compiler|::CompileStatus::AdmissionRefused -> true,
        |compiler|::CompileStatus::Succeeded -> false,
        |compiler|::CompileStatus::CheckRefused -> false,
        |compiler|::CompileStatus::EmissionRefused -> false,
        |compiler|::CompileStatus::OutputBufferTooSmall -> false,
        |compiler|::CompileStatus::UnsupportedTarget -> false
    }}
}}

machine retire_and_release(placement: |exec|::CodePlacement) -> bool8
    reaches |vm|::OsPageMemory
{{
    let facts: |exec|::RetirementFacts = |exec|::RetirementFacts {{
        quiescent: true,
        execute_removed: true,
        write_restored: true,
        provider_completed: true
    }};
    let outcome: bool8 = match |exec|::retire(move placement, facts) {{
        |exec|::PlacementRetirementResult::Retired {{ placement as writable }} -> |exec|::release(move writable),
        |exec|::PlacementRetirementResult::Quarantined {{ placement as quarantined, error as _ }} -> {{
            let _released: bool8 = |exec|::release(move quarantined);
            false
        }},
        |exec|::PlacementRetirementResult::Rejected {{ placement as returned, error as _ }} -> {{
            let _released: bool8 = |exec|::release(move returned);
            false
        }}
    }};
    outcome
}}

public machine main()
    blocks?
    terminates?
    reaches |proc_exit|::ProcessExit
        + |vm|::OsPageMemory
        + |compiler|::CompilerInvocation
        + |fs_auth|::FilesystemContentRead
        + |fs_auth|::FilesystemContentWrite
        + |fs_auth|::FilesystemMetadataMutation
        + |fs_auth|::FilesystemNamespaceMutation
{{
    mutable chi_buf: [u8; 65536];
    mutable psi_buf: [u8; 65536];
    mutable image_buf: [u8; 262144];
    mutable desc_buf: [u8; 65536];
    mutable flat_buf: [u8; 262144];
    mutable diag_records: [|compiler|::CompileDiagnostic; 4];
    mutable diag_text: [u8; 1024];

    // 1. Open in-process compiler session via `libomega_compiler.so` (zero subprocess!).
    let host_target: |compiler|::TargetEnvironment = |compiler|::TargetEnvironment {{
        architecture: |compiler|::TargetArchitecture::{compiler_arch},
        operating_system: |compiler|::TargetOperatingSystem::Linux
    }};
    let session: |compiler|::CompilerSession = |compiler|::open_session(host_target);
    match session.session_token > 0u64 {{
        true -> {{}},
        false -> {{ fail_with(1i32); }}
    }};

    // 2. Fail-closed in-process admission check on corrupted Chi wire bytes.
    let bad_chi: [u8; 8] = [0x4eu8, 0x4fu8, 0x54u8, 0x5fu8, 0x43u8, 0x48u8, 0x49u8, 0x30u8];
    let bad_admit: |compiler|::CompileResult = |compiler|::admit_chi_bytes(
        session,
        @bad_chi[..],
        @mutable diag_records[..],
        @mutable diag_text[..]
    );
    match status_admission_refused(bad_admit.status) && bad_admit.diagnostic_count > 0u64 {{
        true -> {{}},
        false -> {{ fail_with(2i32); }}
    }};

    // 3. Read raw v1 CHI0 wire bytes and compile in-process (admit + Psi + provider)!
    let v1_chi_len: u64 = match blocks? |fs|::Filesystem::read_all("{v1_chi_lit}" as + |paths|::Path, @mutable chi_buf[..], 65536u64) {{
        |fs|::IoResult::Ok {{ count }} -> count,
        |fs|::IoResult::Error {{ kind as _ }} -> {{ fail_with(10i32); 0u64 }}
    }};
    match v1_chi_len > 0u64 && v1_chi_len <= 65536u64 {{
        false -> {{ fail_with(11i32); }},
        true -> {{
            let admit_v1: |compiler|::CompileResult = |compiler|::admit_chi_bytes(
                session,
                @chi_buf[0u64..v1_chi_len],
                @mutable diag_records[..],
                @mutable diag_text[..]
            );
            match status_succeeded(admit_v1.status) {{
                true -> {{}},
                false -> {{ fail_with(3i32); }}
            }};

            let psi_v1: |compiler|::CompileResult = |compiler|::compile_chi_to_psi(
                |compiler|::compile_chi_request(session, |chi|::ChiArtifact::WireBytes {{ bytes: @chi_buf[0u64..v1_chi_len] }}),
                @mutable psi_buf[..],
                @mutable diag_records[..],
                @mutable diag_text[..]
            );
            match status_succeeded(psi_v1.status) && psi_v1.output_bytes_written >= 8u64 && psi_buf[0u64] == 0x50u8 && psi_buf[1u64] == 0x53u8 {{
                true -> {{}},
                false -> {{ fail_with(4i32); }}
            }};

            let v1_compiled: |compiler|::CompileProviderResult = |compiler|::compile_chi_to_provider(
                |compiler|::compile_chi_request(session, |chi|::ChiArtifact::WireBytes {{ bytes: @chi_buf[0u64..v1_chi_len] }}),
                @mutable image_buf[..],
                @mutable desc_buf[..],
                @mutable diag_records[..],
                @mutable diag_text[..]
            );
            let v1_img_len: u64 = v1_compiled.native_bytes_written;
            let v1_desc_len: u64 = v1_compiled.description_bytes_written;
            match status_succeeded(v1_compiled.status) && v1_img_len > 0u64 && v1_img_len <= 262144u64 && v1_desc_len >= 46u64 && v1_desc_len <= 65536u64 {{
                false -> {{ fail_with(12i32); }},
                true -> {{
                    // 4. Fail-closed check: tampering 1 bit in OMGCMPD realization digest must reject.
                    let saved_byte: u8 = desc_buf[v1_desc_len - 1u64];
                    desc_buf[v1_desc_len - 1u64] = saved_byte ^ 0x01u8;
                    match |native_img|::install_verified_elf64_provider(
                        1u64,
                        "{target_name}",
                        |native_img|::{elf_machine},
                        @image_buf[0u64..v1_img_len],
                        @desc_buf[0u64..v1_desc_len],
                        @mutable flat_buf[..]
                    ) {{
                        |native_img|::VerifiedNativeInstallResult::Rejected {{ error as _ }} -> {{}},
                        |native_img|::VerifiedNativeInstallResult::Ok {{ placement, layout as _ }} -> {{
                            let _cleaned: bool8 = retire_and_release(move placement);
                            fail_with(13i32);
                        }}
                    }};
                    desc_buf[v1_desc_len - 1u64] = saved_byte;

                    // 5. Install verified v1 ELF64 image into W^X CodePlacement.
                    match |native_img|::install_verified_elf64_provider(
                        1u64,
                        "{target_name}",
                        |native_img|::{elf_machine},
                        @image_buf[0u64..v1_img_len],
                        @desc_buf[0u64..v1_desc_len],
                        @mutable flat_buf[..]
                    ) {{
                        |native_img|::VerifiedNativeInstallResult::Rejected {{ error as _ }} -> {{ fail_with(14i32); }},
                        |native_img|::VerifiedNativeInstallResult::Ok {{ placement as v1_placement, layout as v1_layout }} -> {{
                            // Private helper must NOT be exported.
                            match |native_img|::find_elf64_export(@image_buf[0u64..v1_img_len], v1_layout, "find_byte_loop") {{
                                |native_img|::NativeExportLookupResult::Rejected {{ error as _ }} -> {{}},
                                |native_img|::NativeExportLookupResult::Ok {{ offset as _ }} -> {{ fail_with(15i32); }}
                            }};

                            let find_off_v1: u64 = match |native_img|::find_elf64_export(@image_buf[0u64..v1_img_len], v1_layout, "find_byte") {{
                                |native_img|::NativeExportLookupResult::Ok {{ offset }} -> offset,
                                |native_img|::NativeExportLookupResult::Rejected {{ error as _ }} -> {{ fail_with(16i32); 0u64 }}
                            }};
                            let xor_off_v1: u64 = match |native_img|::find_elf64_export(@image_buf[0u64..v1_img_len], v1_layout, "xor_bytes") {{
                                |native_img|::NativeExportLookupResult::Ok {{ offset }} -> offset,
                                |native_img|::NativeExportLookupResult::Rejected {{ error as _ }} -> {{ fail_with(17i32); 0u64 }}
                            }};

                            let find_entry_v1: |exec|::InstalledEntry in |exec|::InstalledEntry::Verified = match |exec|::resolve_installed_entry(@v1_placement, find_off_v1) {{
                                |exec|::InstalledEntryResult::Ok {{ entry }} -> entry,
                                |exec|::InstalledEntryResult::Rejected {{ error as _ }} -> {{
                                    let _cleaned: bool8 = retire_and_release(move v1_placement);
                                    fail_with(18i32)
                                }}
                            }};
                            let xor_entry_v1: |exec|::InstalledEntry in |exec|::InstalledEntry::Verified = match |exec|::resolve_installed_entry(@v1_placement, xor_off_v1) {{
                                |exec|::InstalledEntryResult::Ok {{ entry }} -> entry,
                                |exec|::InstalledEntryResult::Rejected {{ error as _ }} -> {{
                                    let _cleaned: bool8 = retire_and_release(move v1_placement);
                                    fail_with(19i32)
                                }}
                            }};

                            let haystack: [u8; 8] = [0x61u8, 0x62u8, 0x7au8, 0x64u8, 0x65u8, 0x7au8, 0x67u8, 0x68u8];
                            let first_hit: u64 = |native_call|::invoke_bytes_u8_u64(@find_entry_v1, @haystack[..], 0x7au8, 0u64);
                            let second_hit: u64 = |native_call|::invoke_bytes_u8_u64(@find_entry_v1, @haystack[..], 0x7au8, 3u64);
                            let missing_hit: u64 = |native_call|::invoke_bytes_u8_u64(@find_entry_v1, @haystack[..], 0xffu8, 0u64);
                            match first_hit == 2u64 && second_hit == 5u64 && missing_hit == 8u64 {{
                                true -> {{}},
                                false -> {{
                                    let _cleaned: bool8 = retire_and_release(move v1_placement);
                                    fail_with(20i32);
                                }}
                            }};

                            mutable payload: [u8; 4] = [0x10u8, 0x20u8, 0x30u8, 0x40u8];
                            let xor_sum_v1: u64 = |native_call|::invoke_mut_bytes_u8(@xor_entry_v1, @mutable payload[..], 0x5au8);
                            match xor_sum_v1 == 328u64 && payload[0u64] == 0x4au8 && payload[1u64] == 0x7au8 && payload[2u64] == 0x6au8 && payload[3u64] == 0x1au8 {{
                                true -> {{}},
                                false -> {{
                                    let _cleaned: bool8 = retire_and_release(move v1_placement);
                                    fail_with(21i32);
                                }}
                            }};

                            // 6. Retire and unmap v1 W^X pages cleanly.
                            match retire_and_release(move v1_placement) {{
                                true -> {{}},
                                false -> {{ fail_with(22i32); }}
                            }};

                            // 7. Era 2: read raw v2 CHI0 wire bytes, compile IN-PROCESS, verify, install, invoke, and release v2!
                            let v2_chi_len: u64 = match blocks? |fs|::Filesystem::read_all("{v2_chi_lit}" as + |paths|::Path, @mutable chi_buf[..], 65536u64) {{
                                |fs|::IoResult::Ok {{ count }} -> count,
                                |fs|::IoResult::Error {{ kind as _ }} -> {{ fail_with(23i32); 0u64 }}
                            }};
                            match v2_chi_len > 0u64 && v2_chi_len <= 65536u64 {{
                                false -> {{ fail_with(24i32); }},
                                true -> {{
                                    let v2_compiled: |compiler|::CompileProviderResult = |compiler|::compile_chi_to_provider(
                                        |compiler|::compile_chi_request(session, |chi|::ChiArtifact::WireBytes {{ bytes: @chi_buf[0u64..v2_chi_len] }}),
                                        @mutable image_buf[..],
                                        @mutable desc_buf[..],
                                        @mutable diag_records[..],
                                        @mutable diag_text[..]
                                    );
                                    let v2_img_len: u64 = v2_compiled.native_bytes_written;
                                    let v2_desc_len: u64 = v2_compiled.description_bytes_written;
                                    match status_succeeded(v2_compiled.status) && v2_img_len > 0u64 && v2_img_len <= 262144u64 && v2_desc_len >= 46u64 && v2_desc_len <= 65536u64 {{
                                        false -> {{ fail_with(25i32); }},
                                        true ->
                                            match |native_img|::install_verified_elf64_provider(
                                                2u64,
                                                "{target_name}",
                                                |native_img|::{elf_machine},
                                                @image_buf[0u64..v2_img_len],
                                                @desc_buf[0u64..v2_desc_len],
                                                @mutable flat_buf[..]
                                            ) {{
                                                |native_img|::VerifiedNativeInstallResult::Rejected {{ error as _ }} -> {{ fail_with(26i32); }},
                                                |native_img|::VerifiedNativeInstallResult::Ok {{ placement as v2_placement, layout as v2_layout }} -> {{
                                                    let find_off_v2: u64 = match |native_img|::find_elf64_export(@image_buf[0u64..v2_img_len], v2_layout, "find_byte") {{
                                                        |native_img|::NativeExportLookupResult::Ok {{ offset }} -> offset,
                                                        |native_img|::NativeExportLookupResult::Rejected {{ error as _ }} -> {{ fail_with(27i32); 0u64 }}
                                                    }};
                                                    let xor_off_v2: u64 = match |native_img|::find_elf64_export(@image_buf[0u64..v2_img_len], v2_layout, "xor_bytes") {{
                                                        |native_img|::NativeExportLookupResult::Ok {{ offset }} -> offset,
                                                        |native_img|::NativeExportLookupResult::Rejected {{ error as _ }} -> {{ fail_with(28i32); 0u64 }}
                                                    }};
                                                    let find_entry_v2: |exec|::InstalledEntry in |exec|::InstalledEntry::Verified = match |exec|::resolve_installed_entry(@v2_placement, find_off_v2) {{
                                                        |exec|::InstalledEntryResult::Ok {{ entry }} -> entry,
                                                        |exec|::InstalledEntryResult::Rejected {{ error as _ }} -> {{
                                                            let _cleaned: bool8 = retire_and_release(move v2_placement);
                                                            fail_with(29i32)
                                                        }}
                                                    }};
                                                    let xor_entry_v2: |exec|::InstalledEntry in |exec|::InstalledEntry::Verified = match |exec|::resolve_installed_entry(@v2_placement, xor_off_v2) {{
                                                        |exec|::InstalledEntryResult::Ok {{ entry }} -> entry,
                                                        |exec|::InstalledEntryResult::Rejected {{ error as _ }} -> {{
                                                            let _cleaned: bool8 = retire_and_release(move v2_placement);
                                                            fail_with(30i32)
                                                        }}
                                                    }};
                                                    let biased_hit: u64 = |native_call|::invoke_bytes_u8_u64(@find_entry_v2, @haystack[..], 0x7au8, 0u64);
                                                    let xor_sum_v2: u64 = |native_call|::invoke_mut_bytes_u8(@xor_entry_v2, @mutable payload[..], 0x0fu8);
                                                    match biased_hit == 1002u64 && xor_sum_v2 == 160u64 && payload[0u64] == 0x10u8 && payload[1u64] == 0x20u8
                                                        && payload[2u64] == 0x30u8 && payload[3u64] == 0x40u8 {{
                                                        true -> {{}},
                                                        false -> {{
                                                            let _cleaned: bool8 = retire_and_release(move v2_placement);
                                                            fail_with(31i32);
                                                        }}
                                                    }};
                                                    match retire_and_release(move v2_placement) {{
                                                        true -> {{}},
                                                        false -> {{ fail_with(32i32); }}
                                                    }};
                                                }}
                                            }}
                                    }};
                                }}
                            }};
                        }}
                    }};
                }}
            }};
        }}
    }};
    |proc_exit|::ProcessExit::exit_process(0i32);
}}
"#
    );

    fs::write(app_dir.join("build.omg"), build_source).unwrap();
    fs::write(app_dir.join("main.omg"), main_source).unwrap();

    let build_dir = scratch.path().join("out_bin");
    let build_out = run_omega(
        &app_dir,
        &[
            "build",
            "--build-dir",
            build_dir.to_str().unwrap(),
            "build.omg",
        ],
    );
    assert!(
        build_out.status.success(),
        "standalone native `omega build` failed:\n{}",
        format_output(&build_out)
    );
    let build_stderr = String::from_utf8_lossy(&build_out.stderr);
    assert!(
        !build_stderr.contains("native_image.omg")
            && !build_stderr.contains("native_call.omg")
            && !build_stderr.contains("compiler_invocation.omg"),
        "expected warning-free compilation of provider/compiler runtime modules, got:\n{}",
        build_stderr
    );

    let exe_path = build_dir.join("native_chi_jit_runner");
    assert!(
        exe_path.is_file(),
        "expected standalone native executable at {}",
        exe_path.display()
    );

    let lib_dir = omega_binary()
        .parent()
        .expect("omega binary parent directory")
        .to_path_buf();
    let lib_path = lib_dir.join("libomega_compiler.so");
    assert!(
        lib_path.is_file(),
        "expected built in-process compiler library at {} (build with `cargo build --release -p omega-compiler-cabi`)",
        lib_path.display()
    );

    let run_out = Command::new(&exe_path)
        .env("LD_LIBRARY_PATH", &lib_dir)
        .output()
        .expect("execute standalone native Chi JIT binary");
    assert!(
        run_out.status.success(),
        "standalone native in-process Chi JIT binary failed:\n{}",
        format_output(&run_out)
    );
}

#[test]
fn forged_installed_entry_cannot_bypass_function_field_provenance() {
    let scratch =
        TemporaryDirectory::create("forged-installed-entry-rejected", false).expect("scratch");
    let app_dir = scratch.path().join("forged_app");
    fs::create_dir_all(&app_dir).unwrap();

    let build_source = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/process/process_exit.omg as proc_exit;
use {system}/virtual_memory/virtual_memory.omg as vm;

machine build(
    builder: @mutable BuildPlan
) {
    builder.product = BuildProduct::Application { name: "forged_installed_entry" };
    let allowed: [BoundaryServiceReference; 2] = [
        Build::service::<|proc_exit|::ProcessExit>(builder),
        Build::service::<|vm|::OsPageMemory>(builder)
    ];
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
"#;

    let main_source = r#"use {omega}/language/core/process/process_exit.omg as proc_exit;
use {system}/executable_installation/executable_installation.omg as exec;
use {system}/executable_installation/native_call.omg as native_call;
use {system}/virtual_memory/virtual_memory.omg as vm;

public machine main()
    terminates?
    reaches |proc_exit|::ProcessExit + |vm|::OsPageMemory
{
    let forged: |exec|::InstalledEntry = |exec|::InstalledEntry { target: 0x1000u64 as address };
    let _result: u64 = |native_call|::invoke_u64_0(@forged);
    |proc_exit|::ProcessExit::exit_process(0i32);
}
"#;

    fs::write(app_dir.join("build.omg"), build_source).unwrap();
    fs::write(app_dir.join("main.omg"), main_source).unwrap();

    let build_dir = scratch.path().join("forged_out");
    let build_out = run_omega(
        &app_dir,
        &[
            "build",
            "--build-dir",
            build_dir.to_str().unwrap(),
            "build.omg",
        ],
    );
    let stderr = String::from_utf8_lossy(&build_out.stderr);
    assert!(
        !build_out.status.success(),
        "forged InstalledEntry without resolve_installed_entry must fail at compile time:\n{}",
        format_output(&build_out)
    );
    assert!(
        stderr.contains("InstalledEntry::Verified")
            || stderr.contains("domain")
            || stderr.contains("qualification"),
        "expected InstalledEntry::Verified qualification refusal, got:\n{}",
        format_output(&build_out)
    );
}

#[cfg(target_os = "linux")]
#[test]
fn fake_user_custody_domain_without_native_binding_is_rejected_by_function_field_admission() {
    let scratch =
        TemporaryDirectory::create("fake-custody-domain-rejected", false).expect("scratch");
    let app_dir = scratch.path().join("fake_custody_app");
    fs::create_dir_all(&app_dir).unwrap();

    let build_source = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/process/external_binding.omg as native;
use {omega}/language/core/process/process_exit.omg as proc_exit;
use {omega}/language/core/types/reflect.omg;

machine build(
    builder: @mutable BuildPlan
) {
    builder.product = BuildProduct::Application { name: "fake_custody_app" };
    let allowed: [BoundaryServiceReference; 1] = [
        Build::service::<|proc_exit|::ProcessExit>(builder)
    ];
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind_native::<|app|::FakeInstalledCalls::call_zero>(
        builder,
        linux_x86_64,
        |native|::FunctionFieldBinding {
            table: |reflect|::parameter(|app|::FakeInstalledCalls::call_zero::entry),
            field: |reflect|::field(|app|::FakeEntry::target)
        }
    );
    Build::bind_native::<|app|::FakeInstalledCalls::call_zero>(
        builder,
        linux_arm64,
        |native|::FunctionFieldBinding {
            table: |reflect|::parameter(|app|::FakeInstalledCalls::call_zero::entry),
            field: |reflect|::field(|app|::FakeEntry::target)
        }
    );
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
}
"#;

    let host_profile = TargetProfile::host();
    let (abi_use, abi_calling) = match host_profile {
        TargetProfile::LinuxX64 => (
            "use {system}/calling/platforms/linux/x86_64/calling.omg as target_abi;",
            "|target_abi|::LinuxX86_64CCalling",
        ),
        TargetProfile::LinuxArm64 => (
            "use {system}/calling/platforms/linux/arm64/calling.omg as target_abi;",
            "|target_abi|::LinuxArm64CCalling",
        ),
        TargetProfile::MacosArm64
        | TargetProfile::MacosX64
        | TargetProfile::WindowsX64
        | TargetProfile::WindowsArm64
        | TargetProfile::UefiX64
        | TargetProfile::CrossPlatformCli
        | TargetProfile::LocalUnchecked
        | TargetProfile::AlphaBootstrap
        | TargetProfile::Wasm32Wasi
        | TargetProfile::Wasm32Freestanding
        | TargetProfile::Wasm32WasiP2
        | TargetProfile::Wasm64Wasi
        | TargetProfile::Wasm64Freestanding
        | TargetProfile::LinuxRiscv64
        | TargetProfile::IosArm64
        | TargetProfile::IosArm64Simulator => {
            panic!("unexpected Linux host target profile: {host_profile:?}")
        }
    };

    let main_source = format!(
        r#"use {{omega}}/language/core/memory/access.omg;
use {{omega}}/language/core/memory/layout.omg;
use {{omega}}/language/core/process/process_exit.omg as proc_exit;
use {{omega}}/language/core/types/reflect.omg;
use {{system}}/calling/calling.omg as abi;
{abi_use}

public data FakeCustody [copy] {{
    base: u64;
}}

public domain FakeCustody::Live access FakeCustodyAccess;

FakeCustodyAccess satisfies |layout|::AccessPolicy {{
    machine plan(
        schema: |reflect|::TypeSchema
    ) -> |layout|::AccessPlan
        reaches none
    {{
        mutable plan: |layout|::AccessPlan = |access|::new_plan(
            @schema,
            |layout|::Issuance::Only {{ routes: [|reflect|::callable(make_fake_placement)] }}
        );
        |access|::allow_writers(@mutable plan, schema, []);
        plan
    }}
}}

public data FakePlacement [copy] {{
    custody: FakeCustody in FakeCustody::Live;
}}

public data FakeEntry [copy] {{
    target: address;
}}

public domain FakeEntry::Verified access FakeEntryAccess;

FakeEntryAccess satisfies |layout|::AccessPolicy {{
    machine plan(
        schema: |reflect|::TypeSchema
    ) -> |layout|::AccessPlan
        reaches none
    {{
        mutable plan: |layout|::AccessPlan = |access|::new_plan(
            @schema,
            |layout|::Issuance::Only {{ routes: [|reflect|::callable(resolve_fake_entry)] }}
        );
        |access|::allow_writers(@mutable plan, schema, []);
        plan
    }}
}}

machine make_fake_placement(
    addr: u64
) -> FakePlacement
    reaches none
{{
    FakePlacement {{
        custody: FakeCustody {{ base: addr }} as + FakeCustody::Live
    }}
}}

machine resolve_fake_entry(
    placement: @FakePlacement
) -> FakeEntry in FakeEntry::Verified
    reaches none
{{
    FakeEntry {{ target: placement.custody.base as address }} as + FakeEntry::Verified
}}

public boundary trait FakeInstalledCalls: |abi|::Calling<{abi_calling}> {{
    machine call_zero(
        entry: @FakeEntry in FakeEntry::Verified
    ) -> u64
        reaches none;
}}

public machine main()
    terminates?
    reaches |proc_exit|::ProcessExit
{{
    let placement: FakePlacement = make_fake_placement(0x1000u64);
    let entry: FakeEntry in FakeEntry::Verified = resolve_fake_entry(@placement);
    let _value: u64 = FakeInstalledCalls::call_zero(@entry);
    |proc_exit|::ProcessExit::exit_process(0i32);
}}
"#
    );

    fs::write(app_dir.join("build.omg"), build_source).unwrap();
    fs::write(app_dir.join("main.omg"), main_source).unwrap();

    let build_dir = scratch.path().join("fake_custody_out");
    let build_out = run_omega(
        &app_dir,
        &[
            "build",
            "--build-dir",
            build_dir.to_str().unwrap(),
            "build.omg",
        ],
    );
    let stderr = String::from_utf8_lossy(&build_out.stderr);
    assert!(
        !build_out.status.success(),
        "fake user custody domain without Build-admitted native binding must be rejected:\n{}",
        format_output(&build_out)
    );
    assert!(
        stderr.contains("native function table needs provenance from an admitted foreign issuer"),
        "expected function-field provenance refusal, got:\n{}",
        format_output(&build_out)
    );
}
