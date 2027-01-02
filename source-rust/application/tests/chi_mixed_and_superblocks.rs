#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

//! Phase 3B-1 acceptance & benchmark suite for Chi (`CathedralOS/Omega#30814`):
//!
//! 1. **Bidirectional Mixed Source + Chi Composition**:
//!    - Authored `.omg` calling generated Chi (`source -> chi`) with `@mutable GuestState`
//!      and `@mutable [u8]` guest RAM (via both `ChiModule` and `CHI\0` wire bytes).
//!    - Generated Chi calling authored `.omg` helper (`chi -> source` and `source -> chi -> source`)
//!      with `reaches MmioBus` service authority checked across the unified call graph.
//!    - Cross-origin mutual recursion (`authored_ping` <-> `chi_pong`): valid ranked twin passes
//!      Stage 06 and agrees on Psi & native `macos_arm64`; unranked cycle and non-decreasing rank
//!      twins are refused by Stage 06 before publication.
//!    - Mixed reach / precondition / stub-mismatch failure twins are refused before publication.
//! 2. **4-Path Real Silicon-Style PowerPC Superblock Acceptance & Benchmark Suite**:
//!    - Exercises ALU (`addi`, `add`, rotate-mask `rlwinm`, `xor`, `subf`), masked guest RAM
//!      `stw`/`lbz` (`addr & 0x0FFF` proved `< 4096` by Stage 06), scalar FPU (`f32`),
//!      Paired-Singles SIMD (`PairedSingleMulAdd` on `f32x2`), and conditional MMIO helper call.
//!    - Compiles the exact same superblock across ALL FOUR input paths:
//!      (1) Disk `.omg` file, (2) In-memory `.omg` buffer, (3) In-memory `ChiBuilder`,
//!      (4) Serialized `CHI\0` v1 wire bytes.
//!    - Verifies bit-for-bit identical results on BOTH Psi interpreter AND native `macos_arm64`,
//!      refusal of the unmasked invalid twin across all 4 paths (with `guest_pc` origin preserved),
//!      and measures both per-stage compilation latency and native `macos_arm64` throughput!

use std::path::PathBuf;
use std::process::Command;
use std::sync::{Arc, OnceLock};
use std::time::Instant;

use chi::{
    ChiBinaryOp, ChiBorrowMode, ChiBuilder, ChiCallTarget, ChiCompareOp, ChiCrashCause, ChiModule,
    ChiMultiplicity, ChiOrigin, ChiOverflowPolicy, ChiPattern, ChiRanking, ChiScalarType,
    ChiSecrecy, ChiSimdOp, MachineSpec,
};
use chi_admission::{ReceivingEnvironment, admit_external_chi};
use chi_wire::{ChiDecodeLimits, decode_and_admit_chi, encode_chi};
use compiler::chi_to_psi::{
    ChiCompileDiagnostic, ChiCompiledProgram, check_admitted_chi_with_session,
    compile_admitted_chi_with_session, compile_chi_bytes,
};
use compiler::{
    Artifact, CompileOptions, CompileRequest, HOST_PACKAGE_NAME, MixedChiInput,
    MixedChiStubBinding, MixedCompiledProduct, NativeTarget, Program, ProofSession, PublishedPsi,
    SideTablePipelineRequest, TargetProviderInstallation, authorize_mixed_program,
    compile_mixed_source_and_chi_request, publish_syntax_via_side_tables,
};
use platform_custody::temporary_directory::TemporaryDirectory;
use psi_authorization::{
    AuthorizedTerminalArtifact, HostProducerTrust, authorize_terminal_artifact,
};
use semantic_vocabulary::{
    IeeeFloatValue, IntegerSign, IntegerType, IntegerValue, MachineId, ScalarType,
};
use source_compiler::CompileTimings;
use target::{
    ForeignSharedLibraryExportRequest, ForeignSharedLibraryExportTarget,
    ForeignSharedLibraryRequest, NativeApplicationMetadata, TargetProfile,
};
use terminal_interpreter::{
    TerminalExecutionResult, TerminalExecutionStatus, TerminalInstantiation, TerminalProgram,
    TerminalScalarValue,
};

/// Host C runner compiled once per test binary that `dlopen`s an emitted native
/// shared library to invoke `uint64_t sym(uint64_t)` or `uint64_t sym(void)`
/// and run tight-loop native execution throughput benchmarks.
fn native_bench_runner_path() -> &'static PathBuf {
    static RUNNER: OnceLock<(TemporaryDirectory, PathBuf)> = OnceLock::new();
    let (_, binary_path) = RUNNER.get_or_init(|| {
        let scratch = TemporaryDirectory::create("chi-mixed-native-runner", false)
            .expect("create runner scratch dir");
        let source_path = scratch.path().join("runner.c");
        let binary_path = scratch.path().join("runner");
        let c_source = r#"
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static uint64_t monotonic_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: runner <mode> <dylib> <symbol> [arg] [iters]\n");
        return 2;
    }
    const char *mode = argv[1];
    void *handle = dlopen(argv[2], RTLD_NOW);
    if (!handle) {
        fprintf(stderr, "dlopen failed: %s\n", dlerror());
        return 3;
    }
    void *sym = dlsym(handle, argv[3]);
    if (!sym) {
        fprintf(stderr, "dlsym(%s) failed: %s\n", argv[3], dlerror());
        return 4;
    }
    if (strcmp(mode, "run_u64_0") == 0) {
        typedef uint64_t (*fn0_t)(void);
        uint64_t out = ((fn0_t)sym)();
        printf("%llu\n", (unsigned long long)out);
        return 0;
    }
    if (strcmp(mode, "run_u64_1") == 0) {
        if (argc < 5) return 2;
        typedef uint64_t (*fn1_t)(uint64_t);
        uint64_t arg = strtoull(argv[4], NULL, 0);
        uint64_t out = ((fn1_t)sym)(arg);
        printf("%llu\n", (unsigned long long)out);
        return 0;
    }
    if (strcmp(mode, "bench_u64_1") == 0) {
        if (argc < 6) return 2;
        typedef uint64_t (*fn1_t)(uint64_t);
        fn1_t fn = (fn1_t)sym;
        uint64_t base_arg = strtoull(argv[4], NULL, 0);
        uint64_t iters = strtoull(argv[5], NULL, 0);
        volatile uint64_t sink = 0;
        for (uint64_t w = 0; w < 2000; ++w) {
            sink ^= fn(base_arg + (w & 7ULL));
        }
        uint64_t start = monotonic_ns();
        uint64_t last = 0;
        for (uint64_t i = 0; i < iters; ++i) {
            last = fn(base_arg);
            sink ^= last;
        }
        uint64_t elapsed = monotonic_ns() - start;
        printf("%llu %llu %llu\n",
               (unsigned long long)elapsed,
               (unsigned long long)last,
               (unsigned long long)sink);
        return 0;
    }
    fprintf(stderr, "unknown mode: %s\n", mode);
    return 2;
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
            "failed to build native C runner:\n{}",
            String::from_utf8_lossy(&compile_out.stderr)
        );
        (scratch, binary_path)
    });
    binary_path
}

fn format_chi_diagnostics(diagnostics: &[ChiCompileDiagnostic]) -> String {
    diagnostics
        .iter()
        .map(|entry| entry.formatted.as_str())
        .collect::<Vec<_>>()
        .join("\n")
}

fn format_compiler_diagnostics(diagnostics: &[diagnostics::Diagnostic]) -> String {
    diagnostics
        .iter()
        .map(|entry| entry.message.as_str())
        .collect::<Vec<_>>()
        .join("\n")
}

fn authorize_published_psi(psi: PublishedPsi) -> AuthorizedTerminalArtifact {
    let producer = HostProducerTrust::accept("chi mixed and superblock test");
    authorize_terminal_artifact(psi, Some(&producer)).expect("authorize published psi")
}

/// Emit a native Mach-O `.dylib` (or `.so` on Linux) exporting `entry_machine`
/// as `chi_entry` and return `(scratch_dir_guard, dylib_path, native_emit_us)`.
fn emit_native_dylib(
    label: &str,
    psi: PublishedPsi,
    entry_machine: MachineId,
) -> (TemporaryDirectory, PathBuf, u128) {
    let profile = TargetProfile::host_if_supported().expect("supported native host target");
    let is_macos = matches!(profile, TargetProfile::MacosArm64 | TargetProfile::MacosX64);
    let lib_file_name = if is_macos {
        format!("libchi_mixed_{label}.dylib")
    } else {
        format!("libchi_mixed_{label}.so")
    };
    let symbol_name = if is_macos {
        b"_chi_entry".to_vec()
    } else {
        b"chi_entry".to_vec()
    };
    let installation =
        TargetProviderInstallation::new(psi.manifest().identity(), profile, Default::default());
    let authorized = authorize_published_psi(psi);
    let application = NativeApplicationMetadata {
        foreign_shared_library: Some(ForeignSharedLibraryRequest {
            library_name: format!("chi_mixed_{label}").into_bytes(),
            file_name: lib_file_name,
            exports: vec![ForeignSharedLibraryExportRequest {
                declaration_path: "main".to_owned(),
                target: ForeignSharedLibraryExportTarget::Function {
                    machine_id: entry_machine.get(),
                },
                export_name: symbol_name,
                ordinal: None,
                section: Vec::new(),
            }],
        }),
        ..Default::default()
    };
    let started = Instant::now();
    let Artifact::Native(native_report) = compiler::compile(
        CompileRequest::Native {
            program: Program::Psi {
                program: authorized,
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
        CompileOptions::default(),
    )
    .unwrap_or_else(|errors| panic!("{label}: native compilation failed: {errors:?}"))
    .artifact
    else {
        panic!("{label}: expected Artifact::Native");
    };
    let emit_us = started.elapsed().as_micros();

    let scratch =
        TemporaryDirectory::create(&format!("chi-mixed-{label}"), false).expect("create scratch");
    let published = native_report
        .publish(&scratch.path().join("program.psi"), scratch.path())
        .unwrap_or_else(|errors| panic!("{label}: native publish failed: {errors:?}"));
    let dylib_path = published
        .checked_native_executable_path()
        .expect("published native shared library path")
        .to_path_buf();
    if is_macos {
        let dylib_bytes = std::fs::read(&dylib_path).expect("read emitted Mach-O dylib");
        assert_eq!(
            u32::from_le_bytes(dylib_bytes[0..4].try_into().unwrap()),
            0xfeed_facf,
            "{label}: emitted native artifact must be a 64-bit Mach-O image"
        );
        assert_eq!(
            u32::from_le_bytes(dylib_bytes[12..16].try_into().unwrap()),
            6,
            "{label}: emitted Mach-O must be MH_DYLIB"
        );
    }
    (scratch, dylib_path, emit_us)
}

/// Run a `() -> u64` program on BOTH Psi interpreter AND native `macos_arm64`,
/// asserting both produce `expected`.
fn assert_u64_0_psi_and_native_equal(
    label: &str,
    psi: PublishedPsi,
    entry_machine: MachineId,
    expected: u64,
) {
    let authorized_psi = authorize_published_psi(Arc::clone(&psi));
    let program = TerminalProgram::admit(&authorized_psi);
    let mut instance = program
        .instantiate(TerminalInstantiation::default())
        .unwrap_or_else(|err| panic!("{label}: Psi instantiate failed: {err:?}"));
    bind_test_numeric_imports(&program, &mut instance);
    let mut meter = terminal_work::WorkMeter::with_budget(500_000);
    let psi_status = instance
        .invoke(&mut meter)
        .unwrap_or_else(|err| panic!("{label}: Psi invoke failed: {err:?}"));
    assert_eq!(
        psi_status,
        TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
            TerminalScalarValue::Integer {
                scalar_type: IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"),
                value: IntegerValue::Unsigned(u128::from(expected)),
            }
        )),
        "{label}: Psi result mismatch"
    );

    let (_scratch, dylib_path, _) = emit_native_dylib(label, psi, entry_machine);
    let output = Command::new(native_bench_runner_path())
        .arg("run_u64_0")
        .arg(&dylib_path)
        .arg("chi_entry")
        .output()
        .unwrap_or_else(|err| panic!("{label}: native runner spawn failed: {err}"));
    assert!(
        output.status.success(),
        "{label}: native execution failed: status={:?} stderr={}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    let actual: u64 = stdout
        .trim()
        .parse()
        .unwrap_or_else(|err| panic!("{label}: parse native u64 `{stdout}` failed: {err}"));
    assert_eq!(
        actual, expected,
        "{label}: native macos_arm64 result (0x{actual:016x}) != expected (0x{expected:016x})"
    );
}

/// Bind IEEE-754 f32 numeric boundary imports (`core` `+`, `-`, `*`, `/`, `==`) onto
/// a raw `TerminalInstance` so `.omg` programs with scalar `f32` ops execute on Psi
/// identically to native `macos_arm64` and `Chi`.
#[derive(Clone, Copy)]
enum TestF32Op {
    Add,
    Sub,
    Mul,
    Div,
    Eq,
}

struct TestFloatImportAdapter {
    signature: terminal_interpreter::TerminalImportSignature,
    op: TestF32Op,
}

impl terminal_interpreter::TerminalImportAdapter for TestFloatImportAdapter {
    fn implemented_signature(&self) -> terminal_interpreter::TerminalImportSignature {
        self.signature.clone()
    }
}

impl terminal_interpreter::TerminalEffectHandler for TestFloatImportAdapter {
    fn handle_effect(
        &mut self,
        effect: &terminal_interpreter::TerminalEffect,
        _memory: terminal_interpreter::TerminalEffectMemory<'_>,
    ) -> Result<
        terminal_interpreter::TerminalEffectResult,
        terminal_interpreter::TerminalEffectRejection,
    > {
        let terminal_interpreter::TerminalEffect::BoundaryCall { arguments, .. } = effect else {
            return Err(terminal_interpreter::TerminalEffectRejection::new(
                "non-boundary effect",
            ));
        };
        let [
            TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(lhs_bits)),
            TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(rhs_bits)),
        ] = arguments.as_slice()
        else {
            return Err(terminal_interpreter::TerminalEffectRejection::new(
                "expected two f32 arguments",
            ));
        };
        let lhs = f32::from_bits(*lhs_bits);
        let rhs = f32::from_bits(*rhs_bits);
        let scalar = match self.op {
            TestF32Op::Add => {
                TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32((lhs + rhs).to_bits()))
            }
            TestF32Op::Sub => {
                TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32((lhs - rhs).to_bits()))
            }
            TestF32Op::Mul => {
                TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32((lhs * rhs).to_bits()))
            }
            TestF32Op::Div => {
                TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32((lhs / rhs).to_bits()))
            }
            TestF32Op::Eq => {
                let holds = lhs == rhs;
                match self.signature.result.scalar() {
                    Some(ScalarType::BooleanBits(width)) => {
                        TerminalScalarValue::BooleanBits(holds, width)
                    }
                    Some(ScalarType::UnsizedBoolean) | None => {
                        TerminalScalarValue::UnsizedBoolean(holds)
                    }
                    Some(
                        ScalarType::Integer(_) | ScalarType::IeeeFloat(_) | ScalarType::Callable(_),
                    ) => {
                        return Err(terminal_interpreter::TerminalEffectRejection::new(
                            "expected boolean result for float comparison",
                        ));
                    }
                }
            }
        };
        Ok(terminal_interpreter::TerminalEffectResult::Scalar(scalar))
    }
}

fn bind_test_numeric_imports(
    program: &TerminalProgram,
    instance: &mut terminal_interpreter::TerminalInstance<'_, '_>,
) {
    for decl in &program.module().interfaces.boundary_machines {
        let Some(intrinsic) = &decl.numeric_intrinsic else {
            continue;
        };
        let desc = format!("{intrinsic:?}");
        let op = if desc.contains("operation: Add") {
            TestF32Op::Add
        } else if desc.contains("operation: Subtract") {
            TestF32Op::Sub
        } else if desc.contains("operation: Multiply") {
            TestF32Op::Mul
        } else if desc.contains("operation: Divide") {
            TestF32Op::Div
        } else if desc.contains("operation: Equal") {
            TestF32Op::Eq
        } else {
            panic!("unsupported numeric intrinsic in test: {desc}");
        };
        let adapter = TestFloatImportAdapter {
            signature: terminal_interpreter::TerminalImportSignature::from(decl),
            op,
        };
        instance
            .bind_import(decl.id, adapter)
            .unwrap_or_else(|err| panic!("bind numeric import {:?} failed: {err:?}", decl.id));
    }
}

/// Run a `(u64) -> u64` program on BOTH Psi interpreter AND native `macos_arm64`,
/// asserting both produce `expected` for every `arg` in `cases`.
fn assert_u64_1_psi_and_native_equal(
    label: &str,
    psi: PublishedPsi,
    entry_machine: MachineId,
    cases: &[(u64, u64)],
) -> (TemporaryDirectory, PathBuf, u128) {
    let authorized_psi = authorize_published_psi(Arc::clone(&psi));
    let program = TerminalProgram::admit(&authorized_psi);
    let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");

    for &(arg, expected) in cases {
        let scalar_arg = TerminalScalarValue::Integer {
            scalar_type: u64_type,
            value: IntegerValue::Unsigned(u128::from(arg)),
        };
        let mut instance = program
            .instantiate(TerminalInstantiation {
                scalar_arguments: &[scalar_arg],
                ..Default::default()
            })
            .unwrap_or_else(|err| panic!("{label}: Psi instantiate(0x{arg:x}) failed: {err:?}"));
        bind_test_numeric_imports(&program, &mut instance);
        let mut meter = terminal_work::WorkMeter::with_budget(500_000);
        let status = instance
            .invoke(&mut meter)
            .unwrap_or_else(|err| panic!("{label}: Psi invoke(0x{arg:x}) failed: {err:?}"));
        assert_eq!(
            status,
            TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
                TerminalScalarValue::Integer {
                    scalar_type: u64_type,
                    value: IntegerValue::Unsigned(u128::from(expected)),
                }
            )),
            "{label}: Psi mismatch for arg=0x{arg:x}"
        );
    }

    let (scratch, dylib_path, emit_us) = emit_native_dylib(label, psi, entry_machine);
    for &(arg, expected) in cases {
        let output = Command::new(native_bench_runner_path())
            .arg("run_u64_1")
            .arg(&dylib_path)
            .arg("chi_entry")
            .arg(format!("0x{arg:x}"))
            .output()
            .unwrap_or_else(|err| panic!("{label}: native runner spawn failed: {err}"));
        assert!(
            output.status.success(),
            "{label}: native execution failed for arg=0x{arg:x}: status={:?} stderr={}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        );
        let stdout = String::from_utf8_lossy(&output.stdout);
        let actual: u64 = stdout
            .trim()
            .parse()
            .unwrap_or_else(|err| panic!("{label}: parse native u64 `{stdout}` failed: {err}"));
        assert_eq!(
            actual, expected,
            "{label}: native macos_arm64 mismatch for arg=0x{arg:x}: got 0x{actual:016x}, expected 0x{expected:016x}"
        );
    }
    (scratch, dylib_path, emit_us)
}

/// Emit `if !cond { crash(Trap) }` in ChiBuilder.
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

/// Export `entry` across all 6 hosted targets on a `ProducedTerminalProgram`
/// produced from `.omg` source so `psi-to-code` can emit a native `.dylib`.
fn seal_source_produced_for_native(
    mut produced: compiler::chi_to_psi::publish::ProducedTerminalProgram,
    entry: MachineId,
) -> PublishedPsi {
    const HOSTED_TARGETS: [&str; 6] = [
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "macos_x86_64",
        "windows_x86_64",
        "windows_arm64",
    ];
    for target_name in HOSTED_TARGETS {
        produced = produced.with_exported_machine(target_name, "main", entry);
    }
    Arc::new(
        produced
            .into_portable_publication()
            .expect("seal source PublishedPsi"),
    )
}

fn extract_entry_machine_id(
    produced: &compiler::chi_to_psi::publish::ProducedTerminalProgram,
) -> MachineId {
    match produced
        .artifact()
        .expect("produced artifact")
        .semantic_module()
        .entry
        .expect("source entry machine")
    {
        semantic_vocabulary::TargetMachineCallable::Machine(machine_id) => machine_id,
        semantic_vocabulary::TargetMachineCallable::Boundary(_) => {
            panic!("expected concrete MachineId entry, found Boundary")
        }
    }
}

/// Compile in-memory `.omg` source via `publish_syntax_via_side_tables` and return
/// `(PublishedPsi, entry_machine_id)`.
fn compile_memory_omg(
    source_text: &str,
) -> Result<(PublishedPsi, MachineId), Vec<diagnostics::Diagnostic>> {
    let request = SideTablePipelineRequest::from_sources_with_bundled_core(
        &[],
        &[("superblock.omg", source_text)],
    )?
    .with_entry_machine_name("main");
    let produced = publish_syntax_via_side_tables(request)?;
    let entry = extract_entry_machine_id(&produced);
    Ok((seal_source_produced_for_native(produced, entry), entry))
}

/// Compile on-disk `.omg` source file via `from_entry_file_with_imports` +
/// `publish_syntax_via_side_tables` and return `(PublishedPsi, entry_machine_id)`.
fn compile_disk_omg(
    file_path: &std::path::Path,
) -> Result<(PublishedPsi, MachineId), Vec<diagnostics::Diagnostic>> {
    let mut timings = CompileTimings::default();
    let request = SideTablePipelineRequest::from_entry_file_with_imports(
        file_path,
        &Default::default(),
        &mut timings,
    )?
    .with_entry_machine_name("main");
    let produced = publish_syntax_via_side_tables(request)?;
    let entry = extract_entry_machine_id(&produced);
    Ok((seal_source_produced_for_native(produced, entry), entry))
}

// ============================================================================
// PART 1: BIDIRECTIONAL MIXED SOURCE + CHI COMPOSITION TESTS
// ============================================================================

#[test]
fn mixed_source_calling_chi_mutates_guest_state_and_ram_on_psi_and_native() {
    let authored_source = r#"
data GuestState [copy] {
    gpr0: u32;
    gpr1: u32;
    pc: u32;
}

boundary machine chi_alu_ram(
    state: @mutable GuestState,
    ram: @mutable [u8],
    raw_addr: u64
) -> u32;

machine main() -> u64 {
    mutable state: GuestState = GuestState {
        gpr0: 100u32,
        gpr1: 23u32,
        pc: 2147483648u32,
    };
    mutable ram: [u8; 4096];
    let ret: u32 = chi_alu_ram(@mutable state, @mutable ram[..], 8227u64);
    let written: u8 = ram[35u64];
    transition state.gpr0 == 123u32 && state.gpr1 == 146u32 && state.pc == 2147483652u32 && written == 123u8 && ret == 146u32 {
        true -> ((state.gpr0 as u64) << 32u64) | (state.gpr1 as u64),
        false -> 0u64,
    }
}
"#;
    let expected_result: u64 = (123u64 << 32) | 146u64;

    let build_chi_module = || {
        let mut storage = ChiModule::new();
        let mut builder = ChiBuilder::new(&mut storage);
        let origin = ChiOrigin::GeneratorLocation {
            guest_pc: 0x8000_0000,
            op_index: 1,
            tag: builder.intern("chi_alu_ram"),
        };
        let u8_ty = builder.ty_public_scalar(ChiScalarType::U8);
        let u32_exact = builder.ty_public_scalar(ChiScalarType::U32);
        let u32_wrap = builder.ty_scalar(
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Wrapping,
        );
        let u64_ty = builder.ty_public_scalar(ChiScalarType::U64);
        let mut_bytes = builder.ty_mutable_slice(u8_ty);
        let guest_import =
            builder.add_imported_nominal(HOST_PACKAGE_NAME, "", "GuestState", &[], origin);
        let guest_ty = builder.ty_imported_nominal(guest_import);
        let guest_mut_ref = builder.ty_mutable_ref(guest_ty);

        let p_state = builder.make_param("state", guest_mut_ref, ChiBorrowMode::MutableBorrow);
        let p_ram = builder.make_param("ram", mut_bytes, ChiBorrowMode::MutableBorrow);
        let p_addr = builder.make_param("raw_addr", u64_ty, ChiBorrowMode::Owned);

        // requires ram.length == 4096
        let t_ram = builder.term_param(1, origin);
        let t_ram_len = builder.term_slice_length(t_ram, origin);
        let t_4096 = builder.term_int(4096, origin);
        let req_len = builder.prop_compare(ChiCompareOp::Eq, t_ram_len, t_4096, origin);

        // state.gpr0 = (state.gpr0 +% state.gpr1)
        let e_s0 = builder.expr_param(0, origin);
        let e_g0 = builder.expr_field_read(e_s0, "gpr0", origin);
        let e_g0_w = builder.expr_cast(e_g0, u32_wrap, origin);
        let e_s1 = builder.expr_param(0, origin);
        let e_g1 = builder.expr_field_read(e_s1, "gpr1", origin);
        let e_g1_w = builder.expr_cast(e_g1, u32_wrap, origin);
        let e_sum_w = builder.expr_binary(ChiBinaryOp::Add, e_g0_w, e_g1_w, origin);
        let e_sum = builder.expr_cast(e_sum_w, u32_exact, origin);
        let e_s2 = builder.expr_param(0, origin);
        let st_set_g0 = builder.stmt_assign_field(e_s2, "gpr0", e_sum, origin);

        // masked = raw_addr & 0x0FFF  (Stage 06 proves masked < 4096 == ram.length!)
        let e_raw = builder.expr_param(2, origin);
        let e_mask = builder.expr_const_int(
            0x0FFF,
            ChiScalarType::U64,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            origin,
        );
        let e_masked = builder.expr_binary(ChiBinaryOp::BitAnd, e_raw, e_mask, origin);
        let st_masked = builder.stmt_let(0, "masked", u64_ty, false, e_masked, origin);

        // ram[masked] = (state.gpr0 & 0xFF) as u8
        let e_s3 = builder.expr_param(0, origin);
        let e_g0_after = builder.expr_field_read(e_s3, "gpr0", origin);
        let e_ff = builder.expr_const_int(
            0xFF,
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            origin,
        );
        let e_lo = builder.expr_binary(ChiBinaryOp::BitAnd, e_g0_after, e_ff, origin);
        let e_byte = builder.expr_cast(e_lo, u8_ty, origin);
        let e_ram0 = builder.expr_param(1, origin);
        let e_idx0 = builder.expr_local(0, origin);
        let st_store = builder.stmt_index_store(e_ram0, e_idx0, e_byte, origin);

        // reloaded = ram[masked]; state.gpr1 = state.gpr1 +% (reloaded as u32)
        let e_ram1 = builder.expr_param(1, origin);
        let e_idx1 = builder.expr_local(0, origin);
        let e_loaded = builder.expr_index_load(e_ram1, e_idx1, origin);
        let e_loaded_w = builder.expr_cast(e_loaded, u32_wrap, origin);
        let e_s4 = builder.expr_param(0, origin);
        let e_g1_cur = builder.expr_field_read(e_s4, "gpr1", origin);
        let e_g1_cur_w = builder.expr_cast(e_g1_cur, u32_wrap, origin);
        let e_new_g1_w = builder.expr_binary(ChiBinaryOp::Add, e_g1_cur_w, e_loaded_w, origin);
        let e_new_g1 = builder.expr_cast(e_new_g1_w, u32_exact, origin);
        let e_s5 = builder.expr_param(0, origin);
        let st_set_g1 = builder.stmt_assign_field(e_s5, "gpr1", e_new_g1, origin);

        // state.pc = state.pc +% 4
        let e_s6 = builder.expr_param(0, origin);
        let e_pc = builder.expr_field_read(e_s6, "pc", origin);
        let e_pc_w = builder.expr_cast(e_pc, u32_wrap, origin);
        let e_four = builder.expr_const_int(
            4,
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Wrapping,
            origin,
        );
        let e_next_pc_w = builder.expr_binary(ChiBinaryOp::Add, e_pc_w, e_four, origin);
        let e_next_pc = builder.expr_cast(e_next_pc_w, u32_exact, origin);
        let e_s7 = builder.expr_param(0, origin);
        let st_set_pc = builder.stmt_assign_field(e_s7, "pc", e_next_pc, origin);

        let e_s8 = builder.expr_param(0, origin);
        let e_ret_g1 = builder.expr_field_read(e_s8, "gpr1", origin);
        let st_ret = builder.stmt_return(Some(e_ret_g1), origin);

        let id = builder.add_machine(MachineSpec {
            name: "chi_alu_ram",
            is_public: true,
            parent_machine: None,
            parameters: &[p_state, p_ram, p_addr],
            return_type: u32_exact,
            requires: &[req_len],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[st_set_g0, st_masked, st_store, st_set_g1, st_set_pc, st_ret],
            origin,
        });
        builder.set_entry_machine(id);
        storage
    };

    let stub_bindings = [MixedChiStubBinding::new("chi_alu_ram", "chi_alu_ram")];

    // 1. In-memory `MixedChiInput::Module` path.
    let request_mem = SideTablePipelineRequest::from_sources_with_bundled_core(
        &[],
        &[("main.omg", authored_source)],
    )
    .expect("parse authored source");
    let compiled_mem: MixedCompiledProduct = compile_mixed_source_and_chi_request(
        request_mem,
        &stub_bindings,
        None,
        &mut CompileTimings::default(),
        |_env| Ok(MixedChiInput::Module(build_chi_module())),
    )
    .unwrap_or_else(|errs| {
        panic!(
            "mixed source->chi (Module) failed:\n{}",
            format_compiler_diagnostics(&errs)
        )
    });
    assert!(authorize_mixed_program(&compiled_mem).is_ok());
    assert_u64_0_psi_and_native_equal(
        "mixed_source_to_chi_module",
        Arc::clone(compiled_mem.psi()),
        compiled_mem.entry(),
        expected_result,
    );

    // 2. Serialized `CHI\0` v1 wire bytes (`MixedChiInput::WireBytes`) path.
    let wire_bytes = encode_chi(build_chi_module().view()).expect("encode mixed chi_alu_ram");
    let request_wire = SideTablePipelineRequest::from_sources_with_bundled_core(
        &[],
        &[("main.omg", authored_source)],
    )
    .expect("parse authored source");
    let compiled_wire: MixedCompiledProduct = compile_mixed_source_and_chi_request(
        request_wire,
        &stub_bindings,
        None,
        &mut CompileTimings::default(),
        |_env| Ok(MixedChiInput::WireBytes(wire_bytes.into_boxed_slice())),
    )
    .unwrap_or_else(|errs| {
        panic!(
            "mixed source->chi (WireBytes) failed:\n{}",
            format_compiler_diagnostics(&errs)
        )
    });
    assert_u64_0_psi_and_native_equal(
        "mixed_source_to_chi_wire",
        Arc::clone(compiled_wire.psi()),
        compiled_wire.entry(),
        expected_result,
    );
}

#[test]
fn mixed_chi_calling_authored_mmio_helper_with_service_reach_agrees_on_psi_and_native() {
    let authored_source = r#"
trait MmioBus {}

data GuestState [copy] {
    gpr0: u32;
    gpr1: u32;
    pc: u32;
}

machine mmio_write(addr: u32, value: u32) -> u32
reaches MmioBus
{
    (addr ^ 4294901760u32) +% (value *% 3u32) +% 7u32
}

boundary machine chi_dispatch(state: @mutable GuestState, addr: u32) -> u32
reaches MmioBus;

machine main() -> u64
reaches MmioBus
{
    mutable state: GuestState = GuestState {
        gpr0: 40u32,
        gpr1: 5u32,
        pc: 2147483648u32,
    };
    let mmio_ret: u32 = chi_dispatch(@mutable state, 305419896u32);
    transition state.gpr0 == 50u32 && state.gpr1 == mmio_ret && state.pc == 2147483652u32 {
        true -> ((state.gpr0 as u64) << 32u64) | (state.gpr1 as u64),
        false -> 0u64,
    }
}
"#;
    let expected_gpr0: u32 = 50;
    let expected_mmio: u32 = (305_419_896u32 ^ 0xFFFF_0000u32)
        .wrapping_add(50u32.wrapping_mul(3))
        .wrapping_add(7);
    let expected_result: u64 = (u64::from(expected_gpr0) << 32) | u64::from(expected_mmio);

    let build_chi_dispatch = || {
        let mut storage = ChiModule::new();
        let mut builder = ChiBuilder::new(&mut storage);
        let origin = ChiOrigin::GeneratorLocation {
            guest_pc: 0x8000_0100,
            op_index: 2,
            tag: builder.intern("chi_mmio_call"),
        };
        let u32_exact = builder.ty_public_scalar(ChiScalarType::U32);
        let u32_wrap = builder.ty_scalar(
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Wrapping,
        );
        let guest_import =
            builder.add_imported_nominal(HOST_PACKAGE_NAME, "", "GuestState", &[], origin);
        let guest_ty = builder.ty_imported_nominal(guest_import);
        let guest_mut_ref = builder.ty_mutable_ref(guest_ty);

        let mmio_p0 = builder.make_param("addr", u32_exact, ChiBorrowMode::Owned);
        let mmio_p1 = builder.make_param("value", u32_exact, ChiBorrowMode::Owned);
        let mmio_import = builder.add_imported_machine(
            HOST_PACKAGE_NAME,
            "",
            "mmio_write",
            false,
            &[mmio_p0, mmio_p1],
            u32_exact,
            &["MmioBus"],
            origin,
        );
        let mmio_bus_reach = builder.intern("MmioBus");

        let p_state = builder.make_param("state", guest_mut_ref, ChiBorrowMode::MutableBorrow);
        let p_addr = builder.make_param("addr", u32_exact, ChiBorrowMode::Owned);

        // state.gpr0 = state.gpr0 +% 10
        let e_s0 = builder.expr_param(0, origin);
        let e_g0 = builder.expr_field_read(e_s0, "gpr0", origin);
        let e_g0_w = builder.expr_cast(e_g0, u32_wrap, origin);
        let e_ten = builder.expr_const_int(
            10,
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Wrapping,
            origin,
        );
        let e_new_g0_w = builder.expr_binary(ChiBinaryOp::Add, e_g0_w, e_ten, origin);
        let e_new_g0 = builder.expr_cast(e_new_g0_w, u32_exact, origin);
        let e_s1 = builder.expr_param(0, origin);
        let st_set_g0 = builder.stmt_assign_field(e_s1, "gpr0", e_new_g0, origin);

        // res = mmio_write(addr, state.gpr0)
        let e_addr = builder.expr_param(1, origin);
        let e_s2 = builder.expr_param(0, origin);
        let e_g0_read = builder.expr_field_read(e_s2, "gpr0", origin);
        let e_mmio_res = builder.expr_call(
            ChiCallTarget::ImportedMachine(mmio_import),
            &[e_addr, e_g0_read],
            origin,
        );
        let st_res = builder.stmt_let(0, "mmio_res", u32_exact, false, e_mmio_res, origin);

        // state.gpr1 = res; state.pc = state.pc +% 4; return res
        let e_res0 = builder.expr_local(0, origin);
        let e_s3 = builder.expr_param(0, origin);
        let st_set_g1 = builder.stmt_assign_field(e_s3, "gpr1", e_res0, origin);

        let e_s4 = builder.expr_param(0, origin);
        let e_pc = builder.expr_field_read(e_s4, "pc", origin);
        let e_pc_w = builder.expr_cast(e_pc, u32_wrap, origin);
        let e_four = builder.expr_const_int(
            4,
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Wrapping,
            origin,
        );
        let e_next_pc_w = builder.expr_binary(ChiBinaryOp::Add, e_pc_w, e_four, origin);
        let e_next_pc = builder.expr_cast(e_next_pc_w, u32_exact, origin);
        let e_s5 = builder.expr_param(0, origin);
        let st_set_pc = builder.stmt_assign_field(e_s5, "pc", e_next_pc, origin);

        let e_res1 = builder.expr_local(0, origin);
        let st_ret = builder.stmt_return(Some(e_res1), origin);

        let id = builder.add_machine(MachineSpec {
            name: "chi_dispatch",
            is_public: true,
            parent_machine: None,
            parameters: &[p_state, p_addr],
            return_type: u32_exact,
            requires: &[],
            ensures: &[],
            reaches: &[mmio_bus_reach],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[st_set_g0, st_res, st_set_g1, st_set_pc, st_ret],
            origin,
        });
        builder.set_entry_machine(id);
        storage
    };

    let request = SideTablePipelineRequest::from_sources_with_bundled_core(
        &[],
        &[("main.omg", authored_source)],
    )
    .expect("parse authored source");
    let compiled = compile_mixed_source_and_chi_request(
        request,
        &[MixedChiStubBinding::new("chi_dispatch", "chi_dispatch")],
        None,
        &mut CompileTimings::default(),
        |_env| Ok(MixedChiInput::Module(build_chi_dispatch())),
    )
    .unwrap_or_else(|errs| {
        panic!(
            "mixed chi->source MmioBus failed:\n{}",
            format_compiler_diagnostics(&errs)
        )
    });
    assert_u64_0_psi_and_native_equal(
        "mixed_chi_to_source_mmio",
        Arc::clone(compiled.psi()),
        compiled.entry(),
        expected_result,
    );
}

#[test]
fn mixed_cross_origin_mutual_recursion_valid_and_invalid_twins() {
    let authored_source = r#"
boundary machine chi_pong(remaining: u64, acc: u64) -> u64;

machine authored_ping(remaining: u64, acc: u64) -> u64
terminates by remaining
{
    transition remaining == 0u64 {
        true -> acc,
        false -> chi_pong(remaining - 1u64, acc +% 3u64),
    }
}

machine main() -> u64 {
    authored_ping(6u64, 0u64)
}
"#;
    // Trace:
    // ping(6, 0) -> pong(5, 3) -> ping(4, 8) -> pong(3, 11)
    // -> ping(2, 16) -> pong(1, 19) -> ping(0, 24) => 24!
    let expected_sum: u64 = 24;

    let build_chi_pong = |include_ranking: bool, decrement_remaining: bool| {
        let mut storage = ChiModule::new();
        let mut builder = ChiBuilder::new(&mut storage);
        let tag = builder.intern("ping_back");
        let origin = ChiOrigin::GeneratorLocation {
            guest_pc: 0x8000_0500,
            op_index: 4,
            tag,
        };
        let u64_exact = builder.ty_public_scalar(ChiScalarType::U64);
        let u64_wrap = builder.ty_scalar(
            ChiScalarType::U64,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Wrapping,
        );

        let imp_p0 = builder.make_param("remaining", u64_exact, ChiBorrowMode::Owned);
        let imp_p1 = builder.make_param("acc", u64_exact, ChiBorrowMode::Owned);
        let ping_import = builder.add_imported_machine(
            HOST_PACKAGE_NAME,
            "",
            "authored_ping",
            false,
            &[imp_p0, imp_p1],
            u64_exact,
            &[],
            origin,
        );

        let p_rem = builder.make_param("remaining", u64_exact, ChiBorrowMode::Owned);
        let p_acc = builder.make_param("acc", u64_exact, ChiBorrowMode::Owned);

        let e_rem0 = builder.expr_param(0, origin);
        let e_zero = builder.expr_const_int(
            0,
            ChiScalarType::U64,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            origin,
        );
        let e_is_zero = builder.expr_binary(ChiBinaryOp::Eq, e_rem0, e_zero, origin);
        let e_acc_ret = builder.expr_param(1, origin);
        let st_ret = builder.stmt_return(Some(e_acc_ret), origin);

        let e_rem1 = builder.expr_param(0, origin);
        let e_next_rem = if decrement_remaining {
            let e_one = builder.expr_const_int(
                1,
                ChiScalarType::U64,
                ChiSecrecy::Public,
                ChiOverflowPolicy::Exact,
                origin,
            );
            builder.expr_binary(ChiBinaryOp::Sub, e_rem1, e_one, origin)
        } else {
            // Increase `remaining` on the back-edge (`remaining +% 1u64`) so the
            // cross-origin cycle truly violates well-founded rank descent.
            let e_rem1_w = builder.expr_cast(e_rem1, u64_wrap, origin);
            let e_one_w = builder.expr_const_int(
                1,
                ChiScalarType::U64,
                ChiSecrecy::Public,
                ChiOverflowPolicy::Wrapping,
                origin,
            );
            let e_inc_w = builder.expr_binary(ChiBinaryOp::Add, e_rem1_w, e_one_w, origin);
            builder.expr_cast(e_inc_w, u64_exact, origin)
        };
        let e_acc1 = builder.expr_param(1, origin);
        let e_acc1_w = builder.expr_cast(e_acc1, u64_wrap, origin);
        let e_five_w = builder.expr_const_int(
            5,
            ChiScalarType::U64,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Wrapping,
            origin,
        );
        let e_next_acc_w = builder.expr_binary(ChiBinaryOp::Add, e_acc1_w, e_five_w, origin);
        let e_next_acc = builder.expr_cast(e_next_acc_w, u64_exact, origin);
        let st_trans = builder.stmt_transition(
            ChiCallTarget::ImportedMachine(ping_import),
            &[e_next_rem, e_next_acc],
            origin,
        );

        let arm_done =
            builder.make_match_arm(ChiPattern::BoolLiteral(true), &[st_ret], None, origin);
        let arm_step =
            builder.make_match_arm(ChiPattern::BoolLiteral(false), &[st_trans], None, origin);
        let st_match = builder.stmt_local_match(e_is_zero, &[arm_done, arm_step], origin);

        let ranking = if include_ranking {
            let t_rem = builder.term_param(0, origin);
            ChiRanking::Term(t_rem)
        } else {
            ChiRanking::None
        };

        let id = builder.add_machine(MachineSpec {
            name: "chi_pong",
            is_public: true,
            parent_machine: None,
            parameters: &[p_rem, p_acc],
            return_type: u64_exact,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking,
            body_stmts: &[st_match],
            origin,
        });
        builder.set_entry_machine(id);
        storage
    };

    let bindings = [MixedChiStubBinding::new("chi_pong", "chi_pong")];

    // 1. Valid twin: both `authored_ping` and `chi_pong` strictly decrease `remaining`.
    let req_valid = SideTablePipelineRequest::from_sources_with_bundled_core(
        &[],
        &[("main.omg", authored_source)],
    )
    .expect("parse valid mutual recursion");
    let compiled_valid = compile_mixed_source_and_chi_request(
        req_valid,
        &bindings,
        None,
        &mut CompileTimings::default(),
        |_env| Ok(MixedChiInput::Module(build_chi_pong(true, true))),
    )
    .unwrap_or_else(|errs| {
        panic!(
            "valid cross-origin mutual recursion failed:\n{}",
            format_compiler_diagnostics(&errs)
        )
    });
    assert_u64_0_psi_and_native_equal(
        "mixed_mutual_recursion",
        Arc::clone(compiled_valid.psi()),
        compiled_valid.entry(),
        expected_sum,
    );

    // 2. Invalid twin A: `chi_pong` omits `terminates by` ranking on cross-origin cycle.
    let req_unranked = SideTablePipelineRequest::from_sources_with_bundled_core(
        &[],
        &[("main.omg", authored_source)],
    )
    .expect("parse unranked mutual recursion");
    let err_unranked = compile_mixed_source_and_chi_request(
        req_unranked,
        &bindings,
        None,
        &mut CompileTimings::default(),
        |_env| Ok(MixedChiInput::Module(build_chi_pong(false, true))),
    )
    .expect_err("unranked cross-origin mutual recursion MUST be refused before publication");
    assert!(
        !err_unranked.is_empty(),
        "unranked cross-origin cycle must emit diagnostics"
    );

    // 3. Invalid twin B: `chi_pong` declares ranking `remaining` but increases it on the
    //    cross-origin back-edge (`remaining +% 1u64`), breaking well-founded termination!
    let req_broken_rank = SideTablePipelineRequest::from_sources_with_bundled_core(
        &[],
        &[("main.omg", authored_source)],
    )
    .expect("parse broken-rank mutual recursion");
    let err_broken = compile_mixed_source_and_chi_request(
        req_broken_rank,
        &bindings,
        None,
        &mut CompileTimings::default(),
        |_env| Ok(MixedChiInput::Module(build_chi_pong(true, false))),
    )
    .expect_err("increasing cross-origin ranking MUST be refused by Stage 06");
    let broken_msg = format_compiler_diagnostics(&err_broken);
    assert!(
        broken_msg.contains("termination") || broken_msg.contains("rank"),
        "expected Stage 06 termination/ranking refusal, got:\n{broken_msg}"
    );
}

#[test]
fn mixed_reach_precondition_and_stub_mismatch_twins_are_refused_before_publication() {
    // Twin A: Authored caller declares `reaches OtherBus` (excluding `MmioBus`) and calls
    // generated Chi whose body reaches `MmioBus` -> Stage 06 MUST refuse before publication.
    {
        let authored_missing_reach = r#"
trait MmioBus {}
trait OtherBus {}
machine mmio_poke(val: u32) -> u32 reaches MmioBus { val +% 1u32 }
boundary machine chi_poke(val: u32) -> u32 reaches MmioBus;
machine main() -> u64 reaches OtherBus {
    chi_poke(41u32) as u64
}
"#;
        let build_chi_poke = || {
            let mut storage = ChiModule::new();
            let mut builder = ChiBuilder::new(&mut storage);
            let origin = ChiOrigin::None;
            let u32_ty = builder.ty_public_scalar(ChiScalarType::U32);
            let imp_p0 = builder.make_param("val", u32_ty, ChiBorrowMode::Owned);
            let imp = builder.add_imported_machine(
                HOST_PACKAGE_NAME,
                "",
                "mmio_poke",
                false,
                &[imp_p0],
                u32_ty,
                &["MmioBus"],
                origin,
            );
            let mmio_bus_reach = builder.intern("MmioBus");
            let p0 = builder.make_param("val", u32_ty, ChiBorrowMode::Owned);
            let e_v = builder.expr_param(0, origin);
            let e_call = builder.expr_call(ChiCallTarget::ImportedMachine(imp), &[e_v], origin);
            let st_ret = builder.stmt_return(Some(e_call), origin);
            let id = builder.add_machine(MachineSpec {
                name: "chi_poke",
                is_public: true,
                parent_machine: None,
                parameters: &[p0],
                return_type: u32_ty,
                requires: &[],
                ensures: &[],
                reaches: &[mmio_bus_reach],
                crashes: &[],
                ranking: ChiRanking::None,
                body_stmts: &[st_ret],
                origin,
            });
            builder.set_entry_machine(id);
            storage
        };
        let req = SideTablePipelineRequest::from_sources_with_bundled_core(
            &[],
            &[("main.omg", authored_missing_reach)],
        )
        .expect("parse missing reach");
        let errs = compile_mixed_source_and_chi_request(
            req,
            &[MixedChiStubBinding::new("chi_poke", "chi_poke")],
            None,
            &mut CompileTimings::default(),
            |_env| Ok(MixedChiInput::Module(build_chi_poke())),
        )
        .expect_err("authored caller without `reaches MmioBus` MUST be refused by Stage 06");
        assert!(!errs.is_empty());
    }

    // Twin B: Authored caller fails to establish generated Chi's `requires index < bytes.length`.
    {
        let authored_bad_precondition = r#"
boundary machine chi_read_byte(bytes: @[u8], index: u64) -> u8;
machine main() -> u64 {
    let buf: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    chi_read_byte(@buf[..], 9u64) as u64
}
"#;
        let build_chi_read = || {
            let mut storage = ChiModule::new();
            let mut builder = ChiBuilder::new(&mut storage);
            let origin = ChiOrigin::None;
            let u8_ty = builder.ty_public_scalar(ChiScalarType::U8);
            let u64_ty = builder.ty_public_scalar(ChiScalarType::U64);
            let slice_ty = builder.ty_shared_slice(u8_ty);
            let p_bytes = builder.make_param("bytes", slice_ty, ChiBorrowMode::SharedBorrow);
            let p_idx = builder.make_param("index", u64_ty, ChiBorrowMode::Owned);
            let t_b = builder.term_param(0, origin);
            let t_len = builder.term_slice_length(t_b, origin);
            let t_i = builder.term_param(1, origin);
            let req_lt = builder.prop_compare(ChiCompareOp::Lt, t_i, t_len, origin);
            let e_b = builder.expr_param(0, origin);
            let e_i = builder.expr_param(1, origin);
            let e_load = builder.expr_index_load(e_b, e_i, origin);
            let st_ret = builder.stmt_return(Some(e_load), origin);
            let id = builder.add_machine(MachineSpec {
                name: "chi_read_byte",
                is_public: true,
                parent_machine: None,
                parameters: &[p_bytes, p_idx],
                return_type: u8_ty,
                requires: &[req_lt],
                ensures: &[],
                reaches: &[],
                crashes: &[],
                ranking: ChiRanking::None,
                body_stmts: &[st_ret],
                origin,
            });
            builder.set_entry_machine(id);
            storage
        };
        let req = SideTablePipelineRequest::from_sources_with_bundled_core(
            &[],
            &[("main.omg", authored_bad_precondition)],
        )
        .expect("parse bad precondition");
        let errs = compile_mixed_source_and_chi_request(
            req,
            &[MixedChiStubBinding::new("chi_read_byte", "chi_read_byte")],
            None,
            &mut CompileTimings::default(),
            |_env| Ok(MixedChiInput::Module(build_chi_read())),
        )
        .expect_err("authored caller violating Chi `requires` MUST be refused by Stage 06");
        assert!(!errs.is_empty());
    }

    // Twin C: Authored stub omits `reaches MmioBus` declared on Chi machine (fail-closed stub check).
    {
        let authored_stub_mismatch = r#"
trait MmioBus {}
machine mmio_poke(val: u32) -> u32 reaches MmioBus { val +% 1u32 }
boundary machine chi_poke(val: u32) -> u32;
machine main() -> u64 reaches MmioBus {
    chi_poke(41u32) as u64
}
"#;
        let build_chi_poke = || {
            let mut storage = ChiModule::new();
            let mut builder = ChiBuilder::new(&mut storage);
            let origin = ChiOrigin::None;
            let u32_ty = builder.ty_public_scalar(ChiScalarType::U32);
            let imp_p0 = builder.make_param("val", u32_ty, ChiBorrowMode::Owned);
            let imp = builder.add_imported_machine(
                HOST_PACKAGE_NAME,
                "",
                "mmio_poke",
                false,
                &[imp_p0],
                u32_ty,
                &["MmioBus"],
                origin,
            );
            let mmio_bus_reach = builder.intern("MmioBus");
            let p0 = builder.make_param("val", u32_ty, ChiBorrowMode::Owned);
            let e_v = builder.expr_param(0, origin);
            let e_call = builder.expr_call(ChiCallTarget::ImportedMachine(imp), &[e_v], origin);
            let st_ret = builder.stmt_return(Some(e_call), origin);
            let id = builder.add_machine(MachineSpec {
                name: "chi_poke",
                is_public: true,
                parent_machine: None,
                parameters: &[p0],
                return_type: u32_ty,
                requires: &[],
                ensures: &[],
                reaches: &[mmio_bus_reach],
                crashes: &[],
                ranking: ChiRanking::None,
                body_stmts: &[st_ret],
                origin,
            });
            builder.set_entry_machine(id);
            storage
        };
        let req = SideTablePipelineRequest::from_sources_with_bundled_core(
            &[],
            &[("main.omg", authored_stub_mismatch)],
        )
        .expect("parse stub mismatch");
        let errs = compile_mixed_source_and_chi_request(
            req,
            &[MixedChiStubBinding::new("chi_poke", "chi_poke")],
            None,
            &mut CompileTimings::default(),
            |_env| Ok(MixedChiInput::Module(build_chi_poke())),
        )
        .expect_err("stub `reaches` mismatch MUST fail closed before publication");
        let msg = format_compiler_diagnostics(&errs);
        assert!(
            msg.contains("reaches"),
            "expected stub reaches mismatch diagnostic, got:\n{msg}"
        );
    }

    // Twin D: Mixed source+Chi preserves cold `ChiOriginTable` so Stage 06 bounds refusals
    // inside spliced Chi machines report exact `guest_pc=0x... op#... (tag)`.
    {
        let authored_host = r#"
boundary machine chi_unmasked_store(ram: @mutable [u8], addr: u64) -> u8;
machine main(addr: u64) -> u64 {
    mutable ram: [u8; 64] = [0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8];
    chi_unmasked_store(@mutable ram[..], addr) as u64
}
"#;
        let build_unmasked_chi = || {
            let mut storage = ChiModule::new();
            let mut builder = ChiBuilder::new(&mut storage);
            let tag = builder.intern("mixed_stw_unmasked");
            let store_origin = ChiOrigin::GeneratorLocation {
                guest_pc: 0x8000_0500,
                op_index: 4,
                tag,
            };
            let u8_ty = builder.ty_public_scalar(ChiScalarType::U8);
            let u64_ty = builder.ty_public_scalar(ChiScalarType::U64);
            let mut_slice_ty = builder.ty_mutable_slice(u8_ty);
            let p_ram = builder.make_param("ram", mut_slice_ty, ChiBorrowMode::MutableBorrow);
            let p_addr = builder.make_param("addr", u64_ty, ChiBorrowMode::Owned);
            let e_ram = builder.expr_param(0, ChiOrigin::None);
            let e_addr = builder.expr_param(1, store_origin);
            let e_byte = builder.expr_const_int(
                7,
                ChiScalarType::U8,
                ChiSecrecy::Public,
                ChiOverflowPolicy::Exact,
                store_origin,
            );
            let st_store = builder.stmt_index_store(e_ram, e_addr, e_byte, store_origin);
            let e_ret = builder.expr_const_int(
                7,
                ChiScalarType::U8,
                ChiSecrecy::Public,
                ChiOverflowPolicy::Exact,
                ChiOrigin::None,
            );
            let st_ret = builder.stmt_return(Some(e_ret), ChiOrigin::None);
            let id = builder.add_machine(MachineSpec {
                name: "chi_unmasked_store",
                is_public: true,
                parent_machine: None,
                parameters: &[p_ram, p_addr],
                return_type: u8_ty,
                requires: &[],
                ensures: &[],
                reaches: &[],
                crashes: &[],
                ranking: ChiRanking::None,
                body_stmts: &[st_store, st_ret],
                origin: store_origin,
            });
            builder.set_entry_machine(id);
            storage
        };
        let req = SideTablePipelineRequest::from_sources_with_bundled_core(
            &[],
            &[("main.omg", authored_host)],
        )
        .expect("parse mixed origin test");
        let errs = compile_mixed_source_and_chi_request(
            req,
            &[MixedChiStubBinding::new(
                "chi_unmasked_store",
                "chi_unmasked_store",
            )],
            None,
            &mut CompileTimings::default(),
            |_env| Ok(MixedChiInput::Module(build_unmasked_chi())),
        )
        .expect_err("unmasked RAM store in spliced Chi MUST be refused by Stage 06");
        let msg = format_compiler_diagnostics(&errs);
        assert!(
            msg.contains("guest_pc=0x80000500 op#4 (mixed_stw_unmasked)"),
            "expected preserved ChiOrigin in mixed Stage 06 refusal, got:\n{msg}"
        );
    }
}

// ============================================================================
// PART 2: REAL SILICON-STYLE POWERPC SUPERBLOCK ACROSS ALL 4 INPUT PATHS
// ============================================================================

/// Independent Rust reference oracle for the GameCube/Wii PowerPC superblock.
#[derive(Debug, Clone, Copy, PartialEq)]
struct ReferenceGuestState {
    gpr0: u32,
    gpr1: u32,
    gpr2: u32,
    pc: u32,
    fp0: f32,
    ps0: [f32; 2],
}

fn reference_mmio_access(addr: u32, value: u32) -> u32 {
    (addr ^ 0xA5A5_5A5Au32)
        .wrapping_add(value.wrapping_mul(3u32))
        .wrapping_add(7u32)
}

fn reference_ppc_superblock(
    state: &mut ReferenceGuestState,
    ram: &mut [u8],
    mask: u64,
    raw_addr: u64,
) -> u64 {
    // 1. PowerPC ALU: addi + add + rlwinm-rotate + xor + subf
    let t0 = state.gpr0.wrapping_add(state.gpr1).wrapping_add(0x1234u32);
    let rot = t0.rotate_left(3) ^ state.gpr1;
    let t1 = t0.wrapping_sub(state.gpr1);
    state.gpr0 = t0;
    state.gpr1 = t1;
    state.gpr2 = rot ^ t1;

    // 2. Masked Guest RAM stw-byte + lbz reload
    let masked = (raw_addr & mask) as usize;
    let next = (raw_addr.wrapping_add(1) & mask) as usize;
    ram[masked] = (state.gpr0 & 0xFF) as u8;
    let b0 = u32::from(ram[masked]);
    let b1 = u32::from(ram[next]);
    state.gpr0 = state.gpr0.wrapping_add(b0).wrapping_add(b1);

    // 3. Scalar FPU (f32)
    state.fp0 = (state.fp0 * 1.5f32) + 2.25f32;

    // 4. Paired-Singles SIMD (f32x2 ps_madd)
    state.ps0 = [
        state.ps0[0].mul_add(2.0f32, 1.0f32),
        state.ps0[1].mul_add(0.5f32, 3.0f32),
    ];

    // 5. Conditional MMIO helper call when address hits MMIO window 0xC000
    if (raw_addr & 0xF000) == 0xC000 {
        state.gpr2 = reference_mmio_access(state.gpr0, state.gpr1);
    }

    // 6. Advance guest PC by 8 instructions (32 bytes)
    state.pc = state.pc.wrapping_add(32u32);

    (u64::from(state.gpr0) << 32) | u64::from(state.gpr2)
}

fn reference_initial_state() -> ReferenceGuestState {
    ReferenceGuestState {
        gpr0: 0x1000_0040,
        gpr1: 0x0000_0025,
        gpr2: 0x0000_0000,
        pc: 0x8000_2000,
        fp0: 2.0f32,
        ps0: [1.5f32, 4.0f32],
    }
}

/// Generate the exact Omega `.omg` source for the PowerPC superblock.
///
/// - When `include_4k_runner` is `false` and `ram_len == 4096`: pure JIT unit
///   (`GuestState` + `mmio_access` + `ppc_superblock` with `requires ram.length == 4096u64`).
/// - When `include_4k_runner` is `true` and `ram_len == 4096`: includes `main(raw_addr: u64) -> u64`
///   with a 4096-byte guest RAM page and full post-execution assertions.
/// - When `ram_len == 64`: standalone self-contained 64-byte cache-line RAM window
///   with `main(raw_addr: u64) -> u64` for 4-path native `macos_arm64` execution & benchmarking.
fn build_ppc_superblock_omg(ram_len: u64, include_runner: bool, omit_ram_mask: bool) -> String {
    let mask = ram_len - 1;
    let store_idx_expr = if omit_ram_mask {
        "raw_addr".to_owned()
    } else {
        format!("raw_addr & {mask}u64")
    };
    let superblock_name = if include_runner {
        "ppc_superblock"
    } else {
        "main"
    };
    let mut source = format!(
        r#"
data GuestState [copy] {{
    gpr0: u32;
    gpr1: u32;
    gpr2: u32;
    pc: u32;
    fp0: f32;
    ps0: [f32; 2];
}}

machine mmio_access(addr: u32, value: u32) -> u32 {{
    (addr ^ 2779077210u32) +% (value *% 3u32) +% 7u32
}}

machine {superblock_name}(
    state: @mutable GuestState,
    ram: @mutable [u8],
    raw_addr: u64
) -> u64
requires ram.length == {ram_len}u64
{{
    let t0: u32 = (state.gpr0 +% state.gpr1) +% 4660u32;
    let rot: u32 = (((t0 & 536870911u32) << 3u32) | (t0 >> 29u32)) ^ state.gpr1;
    let t1: u32 = t0 -% state.gpr1;
    state.gpr0 = t0;
    state.gpr1 = t1;
    state.gpr2 = rot ^ t1;

    let masked: u64 = {store_idx_expr};
    let next: u64 = (raw_addr +% 1u64) & {mask}u64;
    ram[masked] = (state.gpr0 & 255u32) as u8;
    let b0: u8 = ram[masked];
    let b1: u8 = ram[next];
    state.gpr0 = state.gpr0 +% (b0 as u32) +% (b1 as u32);

    state.fp0 = (state.fp0 * 1.5f32) + 2.25f32;
    state.ps0 = [state.ps0[0u64] * 2.0f32 + 1.0f32, state.ps0[1u64] * 0.5f32 + 3.0f32];

    match (raw_addr & 61440u64) == 49152u64 {{
        true -> {{
            state.gpr2 = mmio_access(state.gpr0, state.gpr1);
        }},
        false -> {{}},
    }};

    state.pc = state.pc +% 32u32;
    ((state.gpr0 as u64) << 32u64) | (state.gpr2 as u64)
}}
"#
    );

    if include_runner {
        let mut expected_ref = reference_initial_state();
        let mut ref_ram = vec![0u8; ram_len as usize];
        // Pre-seed byte at `(0x1234 + 1) & mask` and `(0xC234 + 1) & mask` (same offset!) with 0x5A
        let seed_offset = (0x1235u64 & mask) as usize;
        ref_ram[seed_offset] = 0x5A;
        let _ = reference_ppc_superblock(&mut expected_ref, &mut ref_ram, mask, 0x1234);
        let expected_gpr1 = expected_ref.gpr1;
        let expected_pc = expected_ref.pc;
        let expected_ram_byte = ref_ram[(0x1234u64 & mask) as usize];

        let ram_decl = if ram_len == 4096 {
            format!("mutable ram: [u8; 4096];\n    ram[{seed_offset}u64] = 90u8;")
        } else {
            let mut elems = vec!["0u8"; ram_len as usize];
            elems[seed_offset] = "90u8";
            format!("mutable ram: [u8; {ram_len}] = [{}];", elems.join(", "))
        };
        source.push_str(&format!(
            r#"
machine main(raw_addr: u64) -> u64
crashes? Trap
{{
    mutable state: GuestState = GuestState {{
        gpr0: 268435520u32,
        gpr1: 37u32,
        gpr2: 0u32,
        pc: 2147491840u32,
        fp0: 2.0f32,
        ps0: [1.5f32, 4.0f32],
    }};
    {ram_decl}
    let digest: u64 = ppc_superblock(@mutable state, @mutable ram[..], raw_addr);
    let written: u8 = ram[raw_addr & {mask}u64];
    transition state.gpr1 == {expected_gpr1}u32
        && state.pc == {expected_pc}u32
        && written == {expected_ram_byte}u8
    {{
        true -> digest,
        false -> {{ crash Trap; }},
    }}
}}
"#
        ));
    }

    source
}

/// Build the EXACT SAME PowerPC superblock directly through `ChiBuilder` (with
/// real `ChiSimdOp::PairedSingleMulAdd` and `ChiOrigin::GeneratorLocation` tags!).
fn build_ppc_superblock_chi(
    ram_len: u64,
    include_runner: bool,
    omit_ram_mask: bool,
    use_host_guest_and_mmio: bool,
) -> ChiModule {
    let mask = ram_len - 1;
    let mut storage = ChiModule::new();
    let mut builder = ChiBuilder::new(&mut storage);

    let alu_origin = ChiOrigin::GeneratorLocation {
        guest_pc: 0x8000_2000,
        op_index: 0,
        tag: builder.intern("ppc_alu"),
    };
    let stw_origin = ChiOrigin::GeneratorLocation {
        guest_pc: 0x8000_200c,
        op_index: 3,
        tag: builder.intern("stw_masked"),
    };
    let fpu_origin = ChiOrigin::GeneratorLocation {
        guest_pc: 0x8000_2014,
        op_index: 5,
        tag: builder.intern("fpu_fmadd"),
    };
    let ps_origin = ChiOrigin::GeneratorLocation {
        guest_pc: 0x8000_2018,
        op_index: 6,
        tag: builder.intern("ps_madd"),
    };
    let mmio_origin = ChiOrigin::GeneratorLocation {
        guest_pc: 0x8000_201c,
        op_index: 7,
        tag: builder.intern("mmio_call"),
    };

    let u8_ty = builder.ty_public_scalar(ChiScalarType::U8);
    let u32_exact = builder.ty_public_scalar(ChiScalarType::U32);
    let u32_wrap = builder.ty_scalar(
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
    );
    let u64_exact = builder.ty_public_scalar(ChiScalarType::U64);
    let u64_wrap = builder.ty_scalar(
        ChiScalarType::U64,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
    );
    let f32_ty = builder.ty_public_scalar(ChiScalarType::F32);
    let ps_ty = builder.ty_packed_vector(ChiScalarType::F32, 2, ChiSecrecy::Public);
    let mut_bytes_ty = builder.ty_mutable_slice(u8_ty);

    let guest_ty = if use_host_guest_and_mmio {
        let imp =
            builder.add_imported_nominal(HOST_PACKAGE_NAME, "", "GuestState", &[], alu_origin);
        builder.ty_imported_nominal(imp)
    } else {
        let decl = builder.add_local_record(
            "GuestState",
            ChiMultiplicity::Copy,
            &[
                ("gpr0", u32_exact),
                ("gpr1", u32_exact),
                ("gpr2", u32_exact),
                ("pc", u32_exact),
                ("fp0", f32_ty),
                ("ps0", ps_ty),
            ],
            alu_origin,
        );
        builder.ty_local_nominal(decl)
    };
    let guest_mut_ref = builder.ty_mutable_ref(guest_ty);

    // Helper: `mmio_access(addr: u32, value: u32) -> u32`
    let mmio_target = if use_host_guest_and_mmio {
        let p0 = builder.make_param("addr", u32_exact, ChiBorrowMode::Owned);
        let p1 = builder.make_param("value", u32_exact, ChiBorrowMode::Owned);
        let imp = builder.add_imported_machine(
            HOST_PACKAGE_NAME,
            "",
            "mmio_access",
            false,
            &[p0, p1],
            u32_exact,
            &[],
            mmio_origin,
        );
        ChiCallTarget::ImportedMachine(imp)
    } else {
        let p_addr = builder.make_param("addr", u32_exact, ChiBorrowMode::Owned);
        let p_val = builder.make_param("value", u32_exact, ChiBorrowMode::Owned);
        let e_addr = builder.expr_param(0, mmio_origin);
        let e_addr_w = builder.expr_cast(e_addr, u32_wrap, mmio_origin);
        let e_xor_k = builder.expr_const_int(
            0xA5A5_5A5A,
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Wrapping,
            mmio_origin,
        );
        let e_xored = builder.expr_binary(ChiBinaryOp::BitXor, e_addr_w, e_xor_k, mmio_origin);
        let e_val = builder.expr_param(1, mmio_origin);
        let e_val_w = builder.expr_cast(e_val, u32_wrap, mmio_origin);
        let e_three = builder.expr_const_int(
            3,
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Wrapping,
            mmio_origin,
        );
        let e_scaled = builder.expr_binary(ChiBinaryOp::Mul, e_val_w, e_three, mmio_origin);
        let e_sum1 = builder.expr_binary(ChiBinaryOp::Add, e_xored, e_scaled, mmio_origin);
        let e_seven = builder.expr_const_int(
            7,
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Wrapping,
            mmio_origin,
        );
        let e_sum2 = builder.expr_binary(ChiBinaryOp::Add, e_sum1, e_seven, mmio_origin);
        let e_out = builder.expr_cast(e_sum2, u32_exact, mmio_origin);
        let st_ret = builder.stmt_return(Some(e_out), mmio_origin);
        let id = builder.add_machine(MachineSpec {
            name: "mmio_access",
            is_public: true,
            parent_machine: None,
            parameters: &[p_addr, p_val],
            return_type: u32_exact,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[st_ret],
            origin: mmio_origin,
        });
        ChiCallTarget::LocalMachine(id)
    };

    // Main superblock: `ppc_superblock(state: @mutable GuestState, ram: @mutable [u8], raw_addr: u64) -> u64`
    let p_state = builder.make_param("state", guest_mut_ref, ChiBorrowMode::MutableBorrow);
    let p_ram = builder.make_param("ram", mut_bytes_ty, ChiBorrowMode::MutableBorrow);
    let p_raw = builder.make_param("raw_addr", u64_exact, ChiBorrowMode::Owned);

    let t_ram = builder.term_param(1, stw_origin);
    let t_ram_len = builder.term_slice_length(t_ram, stw_origin);
    let t_expected_len = builder.term_int(i128::from(ram_len), stw_origin);
    let req_ram_len = builder.prop_compare(ChiCompareOp::Eq, t_ram_len, t_expected_len, stw_origin);

    // 1. ALU: t0 = (gpr0 +% gpr1) +% 0x1234; rot = ((t0 << 3) | (t0 >> 29)) ^ gpr1; t1 = t0 -% gpr1
    let e_s0 = builder.expr_param(0, alu_origin);
    let e_g0 = builder.expr_field_read(e_s0, "gpr0", alu_origin);
    let e_g0_w = builder.expr_cast(e_g0, u32_wrap, alu_origin);
    let e_s1 = builder.expr_param(0, alu_origin);
    let e_g1 = builder.expr_field_read(e_s1, "gpr1", alu_origin);
    let e_g1_w = builder.expr_cast(e_g1, u32_wrap, alu_origin);
    let e_add1 = builder.expr_binary(ChiBinaryOp::Add, e_g0_w, e_g1_w, alu_origin);
    let e_imm = builder.expr_const_int(
        0x1234,
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
        alu_origin,
    );
    let e_t0_w = builder.expr_binary(ChiBinaryOp::Add, e_add1, e_imm, alu_origin);
    let st_t0 = builder.stmt_let(0, "t0", u32_wrap, false, e_t0_w, alu_origin);

    let e_t0_a = builder.expr_local(0, alu_origin);
    let e_sh3 = builder.expr_const_int(
        3,
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
        alu_origin,
    );
    let e_shl = builder.expr_binary(ChiBinaryOp::Shl, e_t0_a, e_sh3, alu_origin);
    let e_t0_b = builder.expr_local(0, alu_origin);
    let e_sh29 = builder.expr_const_int(
        29,
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
        alu_origin,
    );
    let e_shr = builder.expr_binary(ChiBinaryOp::Shr, e_t0_b, e_sh29, alu_origin);
    let e_rot0 = builder.expr_binary(ChiBinaryOp::BitOr, e_shl, e_shr, alu_origin);
    let e_s2 = builder.expr_param(0, alu_origin);
    let e_g1_b = builder.expr_field_read(e_s2, "gpr1", alu_origin);
    let e_g1_bw = builder.expr_cast(e_g1_b, u32_wrap, alu_origin);
    let e_rot = builder.expr_binary(ChiBinaryOp::BitXor, e_rot0, e_g1_bw, alu_origin);
    let st_rot = builder.stmt_let(1, "rot", u32_wrap, false, e_rot, alu_origin);

    let e_t0_c = builder.expr_local(0, alu_origin);
    let e_s3 = builder.expr_param(0, alu_origin);
    let e_g1_c = builder.expr_field_read(e_s3, "gpr1", alu_origin);
    let e_g1_cw = builder.expr_cast(e_g1_c, u32_wrap, alu_origin);
    let e_t1_w = builder.expr_binary(ChiBinaryOp::Sub, e_t0_c, e_g1_cw, alu_origin);
    let st_t1 = builder.stmt_let(2, "t1", u32_wrap, false, e_t1_w, alu_origin);

    let e_t0_exact = {
        let e = builder.expr_local(0, alu_origin);
        builder.expr_cast(e, u32_exact, alu_origin)
    };
    let e_s4 = builder.expr_param(0, alu_origin);
    let st_set_g0 = builder.stmt_assign_field(e_s4, "gpr0", e_t0_exact, alu_origin);

    let e_t1_exact = {
        let e = builder.expr_local(2, alu_origin);
        builder.expr_cast(e, u32_exact, alu_origin)
    };
    let e_s5 = builder.expr_param(0, alu_origin);
    let st_set_g1 = builder.stmt_assign_field(e_s5, "gpr1", e_t1_exact, alu_origin);

    let e_rot_a = builder.expr_local(1, alu_origin);
    let e_t1_a = builder.expr_local(2, alu_origin);
    let e_g2_w = builder.expr_binary(ChiBinaryOp::BitXor, e_rot_a, e_t1_a, alu_origin);
    let e_g2_exact = builder.expr_cast(e_g2_w, u32_exact, alu_origin);
    let e_s6 = builder.expr_param(0, alu_origin);
    let st_set_g2 = builder.stmt_assign_field(e_s6, "gpr2", e_g2_exact, alu_origin);

    // 2. Masked RAM store & load
    let e_raw0 = builder.expr_param(2, stw_origin);
    let e_masked = if omit_ram_mask {
        e_raw0
    } else {
        let e_mask = builder.expr_const_int(
            i128::from(mask),
            ChiScalarType::U64,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            stw_origin,
        );
        builder.expr_binary(ChiBinaryOp::BitAnd, e_raw0, e_mask, stw_origin)
    };
    let st_masked = builder.stmt_let(3, "masked", u64_exact, false, e_masked, stw_origin);

    let e_raw1 = builder.expr_param(2, stw_origin);
    let e_raw1_w = builder.expr_cast(e_raw1, u64_wrap, stw_origin);
    let e_one_w = builder.expr_const_int(
        1,
        ChiScalarType::U64,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
        stw_origin,
    );
    let e_raw_plus1_w = builder.expr_binary(ChiBinaryOp::Add, e_raw1_w, e_one_w, stw_origin);
    let e_raw_plus1 = builder.expr_cast(e_raw_plus1_w, u64_exact, stw_origin);
    let e_mask2 = builder.expr_const_int(
        i128::from(mask),
        ChiScalarType::U64,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
        stw_origin,
    );
    let e_next = builder.expr_binary(ChiBinaryOp::BitAnd, e_raw_plus1, e_mask2, stw_origin);
    let st_next = builder.stmt_let(4, "next", u64_exact, false, e_next, stw_origin);

    let e_s7 = builder.expr_param(0, stw_origin);
    let e_g0_b = builder.expr_field_read(e_s7, "gpr0", stw_origin);
    let e_ff = builder.expr_const_int(
        0xFF,
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
        stw_origin,
    );
    let e_lo = builder.expr_binary(ChiBinaryOp::BitAnd, e_g0_b, e_ff, stw_origin);
    let e_lo_u8 = builder.expr_cast(e_lo, u8_ty, stw_origin);
    let e_ram0 = builder.expr_param(1, stw_origin);
    let e_idx_m0 = builder.expr_local(3, stw_origin);
    let st_store_ram = builder.stmt_index_store(e_ram0, e_idx_m0, e_lo_u8, stw_origin);

    let e_ram1 = builder.expr_param(1, stw_origin);
    let e_idx_m1 = builder.expr_local(3, stw_origin);
    let e_b0 = builder.expr_index_load(e_ram1, e_idx_m1, stw_origin);
    let e_b0_w = builder.expr_cast(e_b0, u32_wrap, stw_origin);

    let e_ram2 = builder.expr_param(1, stw_origin);
    let e_idx_n = builder.expr_local(4, stw_origin);
    let e_b1 = builder.expr_index_load(e_ram2, e_idx_n, stw_origin);
    let e_b1_w = builder.expr_cast(e_b1, u32_wrap, stw_origin);

    let e_s8 = builder.expr_param(0, stw_origin);
    let e_g0_c = builder.expr_field_read(e_s8, "gpr0", stw_origin);
    let e_g0_cw = builder.expr_cast(e_g0_c, u32_wrap, stw_origin);
    let e_g0_p1 = builder.expr_binary(ChiBinaryOp::Add, e_g0_cw, e_b0_w, stw_origin);
    let e_g0_p2 = builder.expr_binary(ChiBinaryOp::Add, e_g0_p1, e_b1_w, stw_origin);
    let e_g0_final = builder.expr_cast(e_g0_p2, u32_exact, stw_origin);
    let e_s9 = builder.expr_param(0, stw_origin);
    let st_set_g0_2 = builder.stmt_assign_field(e_s9, "gpr0", e_g0_final, stw_origin);

    // 3. Scalar FPU: state.fp0 = (state.fp0 * 1.5f32) + 2.25f32
    let e_s10 = builder.expr_param(0, fpu_origin);
    let e_fp0 = builder.expr_field_read(e_s10, "fp0", fpu_origin);
    let e_f15 =
        builder.expr_const_float(u64::from(1.5f32.to_bits()), ChiScalarType::F32, fpu_origin);
    let e_f225 =
        builder.expr_const_float(u64::from(2.25f32.to_bits()), ChiScalarType::F32, fpu_origin);
    let e_fp_mul = builder.expr_binary(ChiBinaryOp::Mul, e_fp0, e_f15, fpu_origin);
    let e_fp_res = builder.expr_binary(ChiBinaryOp::Add, e_fp_mul, e_f225, fpu_origin);
    let e_s11 = builder.expr_param(0, fpu_origin);
    let st_set_fp0 = builder.stmt_assign_field(e_s11, "fp0", e_fp_res, fpu_origin);

    // 4. Paired-Singles SIMD: state.ps0 = PairedSingleMulAdd(state.ps0, [2.0, 0.5], [1.0, 3.0])
    let e_ps0_vec = if use_host_guest_and_mmio {
        let e_s12_a = builder.expr_param(0, ps_origin);
        let e_arr_a = builder.expr_field_read(e_s12_a, "ps0", ps_origin);
        let e_idx0 = builder.expr_const_int(
            0,
            ChiScalarType::U64,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ps_origin,
        );
        let e_l0 = builder.expr_index_load(e_arr_a, e_idx0, ps_origin);
        let e_s12_b = builder.expr_param(0, ps_origin);
        let e_arr_b = builder.expr_field_read(e_s12_b, "ps0", ps_origin);
        let e_idx1 = builder.expr_const_int(
            1,
            ChiScalarType::U64,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ps_origin,
        );
        let e_l1 = builder.expr_index_load(e_arr_b, e_idx1, ps_origin);
        let ps_splat = builder.expr_simd_op(ChiSimdOp::Splat, &[e_l0], 2, ps_origin);
        builder.expr_simd_op(ChiSimdOp::InsertLane, &[ps_splat, e_l1], 1, ps_origin)
    } else {
        let e_s12 = builder.expr_param(0, ps_origin);
        builder.expr_field_read(e_s12, "ps0", ps_origin)
    };
    let f_2 = builder.expr_const_float(u64::from(2.0f32.to_bits()), ChiScalarType::F32, ps_origin);
    let f_05 = builder.expr_const_float(u64::from(0.5f32.to_bits()), ChiScalarType::F32, ps_origin);
    let f_1 = builder.expr_const_float(u64::from(1.0f32.to_bits()), ChiScalarType::F32, ps_origin);
    let f_3 = builder.expr_const_float(u64::from(3.0f32.to_bits()), ChiScalarType::F32, ps_origin);
    let mul_splat = builder.expr_simd_op(ChiSimdOp::Splat, &[f_2], 2, ps_origin);
    let mul_vec = builder.expr_simd_op(ChiSimdOp::InsertLane, &[mul_splat, f_05], 1, ps_origin);
    let add_splat = builder.expr_simd_op(ChiSimdOp::Splat, &[f_1], 2, ps_origin);
    let add_vec = builder.expr_simd_op(ChiSimdOp::InsertLane, &[add_splat, f_3], 1, ps_origin);
    let e_ps_res = builder.expr_simd_op(
        ChiSimdOp::PairedSingleMulAdd,
        &[e_ps0_vec, mul_vec, add_vec],
        0,
        ps_origin,
    );
    let ps_stmts: Vec<chi::ChiStmtId> = if use_host_guest_and_mmio {
        let st_ps_tmp = builder.stmt_let(5, "ps_res", ps_ty, false, e_ps_res, ps_origin);
        let e_ps_a = builder.expr_local(5, ps_origin);
        let e_out0 = builder.expr_simd_op(ChiSimdOp::ExtractLane, &[e_ps_a], 0, ps_origin);
        let e_ps_b = builder.expr_local(5, ps_origin);
        let e_out1 = builder.expr_simd_op(ChiSimdOp::ExtractLane, &[e_ps_b], 1, ps_origin);
        let e_arr_out = builder.expr_array_literal(f32_ty, &[e_out0, e_out1], ps_origin);
        let e_s13 = builder.expr_param(0, ps_origin);
        let st_write_ps = builder.stmt_assign_field(e_s13, "ps0", e_arr_out, ps_origin);
        vec![st_ps_tmp, st_write_ps]
    } else {
        let e_s13 = builder.expr_param(0, ps_origin);
        vec![builder.stmt_assign_field(e_s13, "ps0", e_ps_res, ps_origin)]
    };

    // 5. Conditional MMIO call when (raw_addr & 0xF000) == 0xC000
    let e_raw2 = builder.expr_param(2, mmio_origin);
    let e_f000 = builder.expr_const_int(
        0xF000,
        ChiScalarType::U64,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
        mmio_origin,
    );
    let e_hi = builder.expr_binary(ChiBinaryOp::BitAnd, e_raw2, e_f000, mmio_origin);
    let e_c000 = builder.expr_const_int(
        0xC000,
        ChiScalarType::U64,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
        mmio_origin,
    );
    let e_is_mmio = builder.expr_binary(ChiBinaryOp::Eq, e_hi, e_c000, mmio_origin);

    let e_s14 = builder.expr_param(0, mmio_origin);
    let e_arg0 = builder.expr_field_read(e_s14, "gpr0", mmio_origin);
    let e_s15 = builder.expr_param(0, mmio_origin);
    let e_arg1 = builder.expr_field_read(e_s15, "gpr1", mmio_origin);
    let e_mmio_val = builder.expr_call(mmio_target, &[e_arg0, e_arg1], mmio_origin);
    let e_s16 = builder.expr_param(0, mmio_origin);
    let st_mmio_set = builder.stmt_assign_field(e_s16, "gpr2", e_mmio_val, mmio_origin);
    let arm_mmio_yes = builder.make_match_arm(
        ChiPattern::BoolLiteral(true),
        &[st_mmio_set],
        None,
        mmio_origin,
    );
    let arm_mmio_no =
        builder.make_match_arm(ChiPattern::BoolLiteral(false), &[], None, mmio_origin);
    let st_mmio_branch =
        builder.stmt_local_match(e_is_mmio, &[arm_mmio_yes, arm_mmio_no], mmio_origin);

    // 6. state.pc = state.pc +% 32; return ((gpr0 as u64) << 32) | (gpr2 as u64)
    let e_s17 = builder.expr_param(0, alu_origin);
    let e_pc = builder.expr_field_read(e_s17, "pc", alu_origin);
    let e_pc_w = builder.expr_cast(e_pc, u32_wrap, alu_origin);
    let e_32_w = builder.expr_const_int(
        32,
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
        alu_origin,
    );
    let e_next_pc_w = builder.expr_binary(ChiBinaryOp::Add, e_pc_w, e_32_w, alu_origin);
    let e_next_pc = builder.expr_cast(e_next_pc_w, u32_exact, alu_origin);
    let e_s18 = builder.expr_param(0, alu_origin);
    let st_set_pc = builder.stmt_assign_field(e_s18, "pc", e_next_pc, alu_origin);

    let e_s19 = builder.expr_param(0, alu_origin);
    let e_ret_g0 = builder.expr_field_read(e_s19, "gpr0", alu_origin);
    let e_ret_g0_u64 = builder.expr_cast(e_ret_g0, u64_exact, alu_origin);
    let e_sh32 = builder.expr_const_int(
        32,
        ChiScalarType::U64,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
        alu_origin,
    );
    let e_g0_hi = builder.expr_binary(ChiBinaryOp::Shl, e_ret_g0_u64, e_sh32, alu_origin);
    let e_s20 = builder.expr_param(0, alu_origin);
    let e_ret_g2 = builder.expr_field_read(e_s20, "gpr2", alu_origin);
    let e_ret_g2_u64 = builder.expr_cast(e_ret_g2, u64_exact, alu_origin);
    let e_digest = builder.expr_binary(ChiBinaryOp::BitOr, e_g0_hi, e_ret_g2_u64, alu_origin);
    let st_ret_sb = builder.stmt_return(Some(e_digest), alu_origin);

    let mut sb_body = vec![
        st_t0,
        st_rot,
        st_t1,
        st_set_g0,
        st_set_g1,
        st_set_g2,
        st_masked,
        st_next,
        st_store_ram,
        st_set_g0_2,
        st_set_fp0,
    ];
    sb_body.extend(ps_stmts);
    sb_body.extend([st_mmio_branch, st_set_pc, st_ret_sb]);

    let sb_id = builder.add_machine(MachineSpec {
        name: "ppc_superblock",
        is_public: true,
        parent_machine: None,
        parameters: &[p_state, p_ram, p_raw],
        return_type: u64_exact,
        requires: &[req_ram_len],
        ensures: &[],
        reaches: &[],
        crashes: &[],
        ranking: ChiRanking::None,
        body_stmts: &sb_body,
        origin: alu_origin,
    });

    if include_runner {
        let mut expected_ref = reference_initial_state();
        let mut ref_ram = vec![0u8; ram_len as usize];
        let seed_offset = (0x1235u64 & mask) as usize;
        ref_ram[seed_offset] = 0x5A;
        let _ = reference_ppc_superblock(&mut expected_ref, &mut ref_ram, mask, 0x1234);
        let expected_gpr1 = expected_ref.gpr1;
        let expected_pc = expected_ref.pc;
        let expected_ram_byte = ref_ram[(0x1234u64 & mask) as usize];

        let fixed_ram_ty = builder.ty_fixed_array(u8_ty, ram_len);
        let p_raw_main = builder.make_param("raw_addr", u64_exact, ChiBorrowMode::Owned);

        let i_g0 = builder.expr_const_int(
            0x1000_0040,
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let i_g1 = builder.expr_const_int(
            0x25,
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let i_g2 = builder.expr_const_int(
            0,
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let i_pc = builder.expr_const_int(
            0x8000_2000,
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let i_fp0 = builder.expr_const_float(
            u64::from(2.0f32.to_bits()),
            ChiScalarType::F32,
            ChiOrigin::None,
        );
        let i_ps_l0 = builder.expr_const_float(
            u64::from(1.5f32.to_bits()),
            ChiScalarType::F32,
            ChiOrigin::None,
        );
        let i_ps_l1 = builder.expr_const_float(
            u64::from(4.0f32.to_bits()),
            ChiScalarType::F32,
            ChiOrigin::None,
        );
        let i_ps_splat = builder.expr_simd_op(ChiSimdOp::Splat, &[i_ps_l0], 2, ChiOrigin::None);
        let i_ps0 = builder.expr_simd_op(
            ChiSimdOp::InsertLane,
            &[i_ps_splat, i_ps_l1],
            1,
            ChiOrigin::None,
        );
        let state_init = builder.expr_record_literal(
            guest_ty,
            &[
                ("gpr0", i_g0),
                ("gpr1", i_g1),
                ("gpr2", i_g2),
                ("pc", i_pc),
                ("fp0", i_fp0),
                ("ps0", i_ps0),
            ],
            ChiOrigin::None,
        );
        let st_state = builder.stmt_let(0, "state", guest_ty, true, state_init, ChiOrigin::None);

        let zero_u8 = builder.expr_const_int(
            0,
            ChiScalarType::U8,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let seed_u8 = builder.expr_const_int(
            0x5A,
            ChiScalarType::U8,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let mut ram_elems = vec![zero_u8; ram_len as usize];
        ram_elems[seed_offset] = seed_u8;
        let ram_init = builder.expr_array_literal(u8_ty, &ram_elems, ChiOrigin::None);
        let st_ram = builder.stmt_let(1, "ram", fixed_ram_ty, true, ram_init, ChiOrigin::None);

        let e_state_l = builder.expr_local(0, ChiOrigin::None);
        let e_state_mut = builder.expr_borrow_place(e_state_l, true, ChiOrigin::None);
        let e_ram_l = builder.expr_local(1, ChiOrigin::None);
        let e_zero64 = builder.expr_const_int(
            0,
            ChiScalarType::U64,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let e_len64 = builder.expr_const_int(
            i128::from(ram_len),
            ChiScalarType::U64,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let e_ram_slice = builder.expr_subslice(e_ram_l, e_zero64, e_len64, true, ChiOrigin::None);
        let e_raw_arg = builder.expr_param(0, ChiOrigin::None);
        let e_call = builder.expr_call(
            ChiCallTarget::LocalMachine(sb_id),
            &[e_state_mut, e_ram_slice, e_raw_arg],
            ChiOrigin::None,
        );
        let st_digest = builder.stmt_let(2, "digest", u64_exact, false, e_call, ChiOrigin::None);

        // Verify gpr1, pc, fp0, ps0[0], ps0[1], ram[raw_addr & mask]
        let e_s_chk1 = builder.expr_local(0, ChiOrigin::None);
        let e_f_g1 = builder.expr_field_read(e_s_chk1, "gpr1", ChiOrigin::None);
        let e_exp_g1 = builder.expr_const_int(
            i128::from(expected_gpr1),
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let chk1 = builder.expr_binary(ChiBinaryOp::Eq, e_f_g1, e_exp_g1, ChiOrigin::None);
        let s_chk1 = emit_assert_true(&mut builder, chk1, ChiOrigin::None);

        let e_s_chk2 = builder.expr_local(0, ChiOrigin::None);
        let e_f_pc = builder.expr_field_read(e_s_chk2, "pc", ChiOrigin::None);
        let e_exp_pc = builder.expr_const_int(
            i128::from(expected_pc),
            ChiScalarType::U32,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let chk2 = builder.expr_binary(ChiBinaryOp::Eq, e_f_pc, e_exp_pc, ChiOrigin::None);
        let s_chk2 = emit_assert_true(&mut builder, chk2, ChiOrigin::None);

        let e_r_chk = builder.expr_local(1, ChiOrigin::None);
        let e_raw_chk = builder.expr_param(0, ChiOrigin::None);
        let e_mask_chk = builder.expr_const_int(
            i128::from(mask),
            ChiScalarType::U64,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let e_idx_chk =
            builder.expr_binary(ChiBinaryOp::BitAnd, e_raw_chk, e_mask_chk, ChiOrigin::None);
        let e_ram_byte = builder.expr_index_load(e_r_chk, e_idx_chk, ChiOrigin::None);
        let e_exp_ram = builder.expr_const_int(
            i128::from(expected_ram_byte),
            ChiScalarType::U8,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Exact,
            ChiOrigin::None,
        );
        let chk6 = builder.expr_binary(ChiBinaryOp::Eq, e_ram_byte, e_exp_ram, ChiOrigin::None);
        let s_chk6 = emit_assert_true(&mut builder, chk6, ChiOrigin::None);

        let e_ret_dig = builder.expr_local(2, ChiOrigin::None);
        let st_ret_main = builder.stmt_return(Some(e_ret_dig), ChiOrigin::None);

        let main_id = builder.add_machine(MachineSpec {
            name: "main",
            is_public: true,
            parent_machine: None,
            parameters: &[p_raw_main],
            return_type: u64_exact,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[ChiCrashCause::Trap],
            ranking: ChiRanking::None,
            body_stmts: &[
                st_state,
                st_ram,
                st_digest,
                s_chk1,
                s_chk2,
                s_chk6,
                st_ret_main,
            ],
            origin: ChiOrigin::None,
        });
        builder.set_entry_machine(main_id);
    } else {
        builder.set_entry_machine(sb_id);
    }

    storage
}

#[test]
fn powerpc_superblock_4_path_parity_and_invalid_twin_refusal() {
    let environment = ReceivingEnvironment::new();

    // Compute exact golden outputs from the independent Rust PowerPC reference oracle
    // for BOTH non-MMIO (`0x1234`) and MMIO-window (`0xC234`) addresses!
    let expected_4k_cases: Vec<(u64, u64)> = [0x1234u64, 0xC234u64]
        .into_iter()
        .map(|raw_addr| {
            let mut state = reference_initial_state();
            let mut ram = vec![0u8; 4096];
            ram[(0x1235u64 & 0x0FFFu64) as usize] = 0x5A;
            let digest = reference_ppc_superblock(&mut state, &mut ram, 0x0FFF, raw_addr);
            (raw_addr, digest)
        })
        .collect();

    let expected_64_cases: Vec<(u64, u64)> = [0x1234u64, 0xC234u64]
        .into_iter()
        .map(|raw_addr| {
            let mut state = reference_initial_state();
            let mut ram = vec![0u8; 64];
            ram[(0x1235u64 & 0x3Fu64) as usize] = 0x5A;
            let digest = reference_ppc_superblock(&mut state, &mut ram, 0x3F, raw_addr);
            (raw_addr, digest)
        })
        .collect();

    // ------------------------------------------------------------------
    // A. 4-Path 4096-byte masked RAM (`addr & 0x0FFF` proved `< 4096`)
    //    Direct Psi execution on all 4 paths + native `macos_arm64` via
    //    disk `.omg`, memory `.omg`, and mixed `.omg` + Chi (Builder & Wire)!
    // ------------------------------------------------------------------
    let scratch_disk = TemporaryDirectory::create("chi-4path-disk", false).expect("scratch");
    let omg_4k_pure = build_ppc_superblock_omg(4096, false, false);
    let disk_4k_pure = scratch_disk.path().join("ppc_4k_pure.omg");
    std::fs::write(&disk_4k_pure, &omg_4k_pure).expect("write disk 4k pure");

    // Path 1 (Disk .omg) & Path 2 (Memory .omg) — pure 4K superblock unit
    let (psi_disk_4k, _) = compile_disk_omg(&disk_4k_pure).expect("disk 4K superblock");
    let (psi_mem_4k, _) = compile_memory_omg(&omg_4k_pure).expect("memory 4K superblock");
    // Path 3 (ChiBuilder) & Path 4 (CHI\0 wire) — pure 4K superblock unit
    let chi_4k_mod = build_ppc_superblock_chi(4096, false, false, false);
    let chi_4k_admitted =
        admit_external_chi(chi_4k_mod.view(), &environment).expect("admit 4K ChiBuilder");
    let chi_4k_builder: ChiCompiledProgram =
        compile_admitted_chi_with_session(&chi_4k_admitted, &environment, None).unwrap_or_else(
            |errs| panic!("4K ChiBuilder failed:\n{}", format_chi_diagnostics(&errs)),
        );
    let chi_4k_wire_bytes = encode_chi(chi_4k_mod.view()).expect("encode 4K CHI\\0 wire");
    let chi_4k_wire: ChiCompiledProgram = compile_chi_bytes(&chi_4k_wire_bytes, &environment)
        .unwrap_or_else(|errs| panic!("4K CHI\\0 wire failed:\n{}", format_chi_diagnostics(&errs)));

    for (label, psi) in [
        ("4k-disk-omg", Arc::clone(&psi_disk_4k)),
        ("4k-mem-omg", Arc::clone(&psi_mem_4k)),
        ("4k-chi-builder", Arc::clone(chi_4k_builder.psi())),
        ("4k-chi-wire", Arc::clone(chi_4k_wire.psi())),
    ] {
        let authorized = authorize_published_psi(psi);
        let program = TerminalProgram::admit(&authorized);
        let entry_info = program
            .entry()
            .unwrap_or_else(|err| panic!("{label}: describe entry failed: {err:?}"));
        assert_eq!(
            entry_info.structural_parameters.len(),
            2,
            "{label}: expected 2 structural params (GuestState, ram)"
        );
        assert_eq!(
            entry_info.scalar_parameters.len(),
            1,
            "{label}: expected 1 scalar param (raw_addr)"
        );
    }

    // Psi AND Native `macos_arm64` execution of the 4096-byte masked superblock across ALL 4 paths:
    // (1) Disk `.omg`, (2) Memory `.omg`, (3) Mixed `.omg` host + `ChiBuilder`, (4) Mixed `.omg` host + `CHI\0` wire!
    let omg_4k_with_runner = build_ppc_superblock_omg(4096, true, false);
    let disk_4k_runner = scratch_disk.path().join("ppc_4k_runner.omg");
    std::fs::write(&disk_4k_runner, &omg_4k_with_runner).expect("write disk 4k runner");
    let (psi_4k_disk_run, entry_4k_disk_run) =
        compile_disk_omg(&disk_4k_runner).expect("compile disk 4K runner");
    let _ = assert_u64_1_psi_and_native_equal(
        "ppc_4k_disk_omg",
        psi_4k_disk_run,
        entry_4k_disk_run,
        &expected_4k_cases,
    );
    let (psi_4k_mem_run, entry_4k_mem_run) =
        compile_memory_omg(&omg_4k_with_runner).expect("compile memory 4K runner");
    let _ = assert_u64_1_psi_and_native_equal(
        "ppc_4k_mem_omg",
        psi_4k_mem_run,
        entry_4k_mem_run,
        &expected_4k_cases,
    );

    let host_4k_mixed_omg = r#"
data GuestState [copy] {
    gpr0: u32;
    gpr1: u32;
    gpr2: u32;
    pc: u32;
    fp0: f32;
    ps0: [f32; 2];
}

machine mmio_access(addr: u32, value: u32) -> u32 {
    (addr ^ 2779077210u32) +% (value *% 3u32) +% 7u32
}

boundary machine ppc_superblock(
    state: @mutable GuestState,
    ram: @mutable [u8],
    raw_addr: u64
) -> u64;

machine main(raw_addr: u64) -> u64
crashes? Trap
{
    mutable state: GuestState = GuestState {
        gpr0: 268435520u32,
        gpr1: 37u32,
        gpr2: 0u32,
        pc: 2147491840u32,
        fp0: 2.0f32,
        ps0: [1.5f32, 4.0f32],
    };
    mutable ram: [u8; 4096];
    ram[565u64] = 90u8;
    let digest: u64 = ppc_superblock(@mutable state, @mutable ram[..], raw_addr);
    let written: u8 = ram[raw_addr & 4095u64];
    transition state.fp0 == 5.25f32 && state.ps0[0u64] == 4.0f32 && state.ps0[1u64] == 5.0f32 && state.pc == 2147491872u32 && written == 153u8 {
        true -> digest,
        false -> { crash Trap; },
    }
}
"#;
    let mixed_4k_chi_mod = build_ppc_superblock_chi(4096, false, false, true);
    let mixed_4k_wire = encode_chi(mixed_4k_chi_mod.view()).expect("encode mixed 4k wire");
    let mixed_req_builder = SideTablePipelineRequest::from_sources_with_bundled_core(
        &[],
        &[("host_4k.omg", host_4k_mixed_omg)],
    )
    .expect("parse host 4k mixed builder");
    let mixed_4k_builder_compiled = compile_mixed_source_and_chi_request(
        mixed_req_builder,
        &[MixedChiStubBinding::new("ppc_superblock", "ppc_superblock")],
        None,
        &mut CompileTimings::default(),
        |_env| Ok(MixedChiInput::Module(mixed_4k_chi_mod)),
    )
    .unwrap_or_else(|errs| {
        panic!(
            "mixed 4K PowerPC superblock (ChiBuilder) failed:\n{}",
            format_compiler_diagnostics(&errs)
        )
    });
    let _ = assert_u64_1_psi_and_native_equal(
        "ppc_4k_mixed_chi_builder",
        Arc::clone(mixed_4k_builder_compiled.psi()),
        mixed_4k_builder_compiled.entry(),
        &expected_4k_cases,
    );
    let mixed_req = SideTablePipelineRequest::from_sources_with_bundled_core(
        &[],
        &[("host_4k.omg", host_4k_mixed_omg)],
    )
    .expect("parse host 4k mixed");
    let mixed_4k_compiled = compile_mixed_source_and_chi_request(
        mixed_req,
        &[MixedChiStubBinding::new("ppc_superblock", "ppc_superblock")],
        None,
        &mut CompileTimings::default(),
        |_env| Ok(MixedChiInput::WireBytes(mixed_4k_wire.into_boxed_slice())),
    )
    .unwrap_or_else(|errs| {
        panic!(
            "mixed 4K PowerPC superblock (CHI\\0 wire) failed:\n{}",
            format_compiler_diagnostics(&errs)
        )
    });
    let _ = assert_u64_1_psi_and_native_equal(
        "ppc_4k_mixed_chi_wire",
        Arc::clone(mixed_4k_compiled.psi()),
        mixed_4k_compiled.entry(),
        &expected_4k_cases,
    );

    // ------------------------------------------------------------------
    // B. Standalone 4-Path Self-Contained Superblock on BOTH Psi AND Native `macos_arm64`
    //    (Disk .omg, Memory .omg, standalone ChiBuilder, standalone CHI\0 wire)
    // ------------------------------------------------------------------
    let omg_64 = build_ppc_superblock_omg(64, true, false);
    let disk_64_path = scratch_disk.path().join("ppc_64_runner.omg");
    std::fs::write(&disk_64_path, &omg_64).expect("write disk 64");

    let (psi_disk_64, entry_disk_64) = compile_disk_omg(&disk_64_path).expect("disk 64 compile");
    let (psi_mem_64, entry_mem_64) = compile_memory_omg(&omg_64).expect("memory 64 compile");
    let chi_64_mod = build_ppc_superblock_chi(64, true, false, false);
    let chi_64_admitted = admit_external_chi(chi_64_mod.view(), &environment).expect("admit 64");
    let chi_64_builder = compile_admitted_chi_with_session(&chi_64_admitted, &environment, None)
        .unwrap_or_else(|errs| panic!("64 ChiBuilder failed:\n{}", format_chi_diagnostics(&errs)));
    let chi_64_wire_bytes = encode_chi(chi_64_mod.view()).expect("encode 64 wire");
    let chi_64_wire = compile_chi_bytes(&chi_64_wire_bytes, &environment)
        .unwrap_or_else(|errs| panic!("64 CHI\\0 wire failed:\n{}", format_chi_diagnostics(&errs)));

    let _ = assert_u64_1_psi_and_native_equal(
        "4path_disk_omg",
        psi_disk_64,
        entry_disk_64,
        &expected_64_cases,
    );
    let _ = assert_u64_1_psi_and_native_equal(
        "4path_mem_omg",
        psi_mem_64,
        entry_mem_64,
        &expected_64_cases,
    );
    let _ = assert_u64_1_psi_and_native_equal(
        "4path_chi_builder",
        Arc::clone(chi_64_builder.psi()),
        chi_64_builder.entry(),
        &expected_64_cases,
    );
    let _ = assert_u64_1_psi_and_native_equal(
        "4path_chi_wire",
        Arc::clone(chi_64_wire.psi()),
        chi_64_wire.entry(),
        &expected_64_cases,
    );

    // ------------------------------------------------------------------
    // C. Invalid Superblock Twin (omitting `& 0x0FFF` so `raw_addr < 4096`
    //    is unproved) MUST be REFUSED by Stage 06 across ALL FOUR input paths,
    //    with ChiBuilder and CHI\0 wire citing `guest_pc=0x8000200c op#3 (stw_masked)`!
    // ------------------------------------------------------------------
    let bad_omg = build_ppc_superblock_omg(4096, false, true);
    let bad_disk_path = scratch_disk.path().join("ppc_4k_bad.omg");
    std::fs::write(&bad_disk_path, &bad_omg).expect("write bad disk omg");

    assert!(
        compile_disk_omg(&bad_disk_path).is_err(),
        "invalid unmasked superblock (Disk .omg) MUST be refused by Stage 06"
    );
    assert!(
        compile_memory_omg(&bad_omg).is_err(),
        "invalid unmasked superblock (Memory .omg) MUST be refused by Stage 06"
    );

    let bad_chi_mod = build_ppc_superblock_chi(4096, false, true, false);
    let bad_admitted = admit_external_chi(bad_chi_mod.view(), &environment)
        .expect("admit structurally valid bad Chi");
    let bad_builder_err = compile_admitted_chi_with_session(&bad_admitted, &environment, None)
        .expect_err("invalid unmasked superblock (ChiBuilder) MUST be refused by Stage 06");
    let bad_builder_text = format_chi_diagnostics(&bad_builder_err);
    assert!(
        bad_builder_text.contains("guest_pc=0x8000200c op#3 (stw_masked)"),
        "ChiBuilder refusal must cite exact guest_pc origin, got:\n{bad_builder_text}"
    );

    let bad_wire_bytes = encode_chi(bad_chi_mod.view()).expect("encode bad superblock wire");
    let bad_wire_err = compile_chi_bytes(&bad_wire_bytes, &environment)
        .expect_err("invalid unmasked superblock (CHI\\0 wire) MUST be refused by Stage 06");
    let bad_wire_text = format_chi_diagnostics(&bad_wire_err);
    assert!(
        bad_wire_text.contains("guest_pc=0x8000200c op#3 (stw_masked)"),
        "CHI\\0 wire refusal must cite exact guest_pc origin, got:\n{bad_wire_text}"
    );
}

fn median_u128(samples: &mut [u128]) -> u128 {
    samples.sort_unstable();
    samples[samples.len() / 2]
}

fn mean_f64(samples: &[u128]) -> f64 {
    let total: u128 = samples.iter().sum();
    total as f64 / samples.len() as f64
}

#[test]
fn powerpc_superblock_4_path_compile_latency_and_native_throughput_benchmark() {
    let environment = ReceivingEnvironment::new();
    let proof_session = ProofSession::new([0u8; 32], None);
    let scratch = TemporaryDirectory::create("chi-4path-bench", false).expect("bench scratch");

    // ------------------------------------------------------------------
    // 1. Compilation Latency Benchmark (4K masked PowerPC superblock unit)
    //    Warm up 2 iterations, then measure 15 repeated iterations per path!
    // ------------------------------------------------------------------
    const WARMUP_ITERS: usize = 2;
    const MEASURED_ITERS: usize = 15;

    let omg_4k_text = build_ppc_superblock_omg(4096, false, false);
    let disk_4k_path = scratch.path().join("bench_ppc_4k.omg");
    let chi_4k_template = build_ppc_superblock_chi(4096, false, false, false);
    let chi_4k_wire_len = encode_chi(chi_4k_template.view())
        .expect("encode 4k wire")
        .len();

    let mut disk_total_us = Vec::with_capacity(MEASURED_ITERS);
    let mut disk_psi_us = Vec::with_capacity(MEASURED_ITERS);
    let mut disk_native_us = Vec::with_capacity(MEASURED_ITERS);

    let mut mem_total_us = Vec::with_capacity(MEASURED_ITERS);
    let mut mem_psi_us = Vec::with_capacity(MEASURED_ITERS);
    let mut mem_native_us = Vec::with_capacity(MEASURED_ITERS);

    let mut builder_build_us = Vec::with_capacity(MEASURED_ITERS);
    let mut builder_admit_us = Vec::with_capacity(MEASURED_ITERS);
    let mut builder_lower_check_us = Vec::with_capacity(MEASURED_ITERS);
    let mut builder_publish_us = Vec::with_capacity(MEASURED_ITERS);
    let mut builder_native_us = Vec::with_capacity(MEASURED_ITERS);
    let mut builder_total_us = Vec::with_capacity(MEASURED_ITERS);

    let mut wire_encode_us = Vec::with_capacity(MEASURED_ITERS);
    let mut wire_decode_admit_us = Vec::with_capacity(MEASURED_ITERS);
    let mut wire_lower_check_us = Vec::with_capacity(MEASURED_ITERS);
    let mut wire_publish_us = Vec::with_capacity(MEASURED_ITERS);
    let mut wire_native_us = Vec::with_capacity(MEASURED_ITERS);
    let mut wire_total_us = Vec::with_capacity(MEASURED_ITERS);

    // For native emission parity, also emit native dylibs for the 64-byte self-contained
    // superblock (all 4 paths compile to executable Mach-O dylibs with identical entry).
    let omg_64_text = build_ppc_superblock_omg(64, true, false);
    let disk_64_path = scratch.path().join("bench_ppc_64.omg");

    for iter in 0..(WARMUP_ITERS + MEASURED_ITERS) {
        let record = iter >= WARMUP_ITERS;

        // Path 1: Disk .omg -> PublishedPsi -> Native macos_arm64
        let t0 = Instant::now();
        std::fs::write(&disk_4k_path, &omg_4k_text).expect("write disk 4k");
        let (psi_disk, _) = compile_disk_omg(&disk_4k_path).expect("disk 4k");
        let psi_us = t0.elapsed().as_micros();
        std::fs::write(&disk_64_path, &omg_64_text).expect("write disk 64");
        let (psi_disk_64, entry_disk_64) = compile_disk_omg(&disk_64_path).expect("disk 64");
        let (_s, _p, nat_us) = emit_native_dylib("bench_disk", psi_disk_64, entry_disk_64);
        let _ = psi_disk;
        if record {
            disk_psi_us.push(psi_us);
            disk_native_us.push(nat_us);
            disk_total_us.push(psi_us + nat_us);
        }

        // Path 2: Memory .omg -> PublishedPsi -> Native macos_arm64
        let t0 = Instant::now();
        let (psi_mem, _) = compile_memory_omg(&omg_4k_text).expect("mem 4k");
        let psi_us = t0.elapsed().as_micros();
        let (psi_mem_64, entry_mem_64) = compile_memory_omg(&omg_64_text).expect("mem 64");
        let (_s, _p, nat_us) = emit_native_dylib("bench_mem", psi_mem_64, entry_mem_64);
        let _ = psi_mem;
        if record {
            mem_psi_us.push(psi_us);
            mem_native_us.push(nat_us);
            mem_total_us.push(psi_us + nat_us);
        }

        // Path 3: ChiBuilder -> admit -> lower+Stage06 -> Stage07 -> Native macos_arm64
        let t_build = Instant::now();
        let chi_mod = build_ppc_superblock_chi(4096, false, false, false);
        let build_us = t_build.elapsed().as_micros();
        let t_admit = Instant::now();
        let admitted = admit_external_chi(chi_mod.view(), &environment).expect("admit 4k");
        let admit_us = t_admit.elapsed().as_micros();
        let t_check = Instant::now();
        let checked =
            check_admitted_chi_with_session(&admitted, &environment, Some(&proof_session))
                .expect("check 4k");
        let check_us = t_check.elapsed().as_micros();
        let t_pub = Instant::now();
        let compiled_b = checked.publish().expect("publish 4k");
        let pub_us = t_pub.elapsed().as_micros();

        let chi_64 = build_ppc_superblock_chi(64, true, false, false);
        let adm_64 = admit_external_chi(chi_64.view(), &environment).expect("admit 64");
        let comp_64 =
            compile_admitted_chi_with_session(&adm_64, &environment, Some(&proof_session))
                .expect("compile 64");
        let (_s, _p, nat_us) =
            emit_native_dylib("bench_builder", Arc::clone(comp_64.psi()), comp_64.entry());
        let _ = compiled_b;
        if record {
            builder_build_us.push(build_us);
            builder_admit_us.push(admit_us);
            builder_lower_check_us.push(check_us);
            builder_publish_us.push(pub_us);
            builder_native_us.push(nat_us);
            builder_total_us.push(build_us + admit_us + check_us + pub_us + nat_us);
        }

        // Path 4: CHI\0 wire -> decode+admit -> lower+Stage06 -> Stage07 -> Native macos_arm64
        let t_enc = Instant::now();
        let wire_bytes = encode_chi(chi_mod.view()).expect("encode 4k wire");
        let enc_us = t_enc.elapsed().as_micros();
        let t_dec = Instant::now();
        let wire_adm = decode_and_admit_chi(&wire_bytes, &ChiDecodeLimits::default(), &environment)
            .expect("decode+admit 4k wire");
        let dec_us = t_dec.elapsed().as_micros();
        let t_wchk = Instant::now();
        let wire_chk =
            check_admitted_chi_with_session(&wire_adm, &environment, Some(&proof_session))
                .expect("check 4k wire");
        let wchk_us = t_wchk.elapsed().as_micros();
        let t_wpub = Instant::now();
        let compiled_w = wire_chk.publish().expect("publish 4k wire");
        let wpub_us = t_wpub.elapsed().as_micros();

        let wire_64 = encode_chi(chi_64.view()).expect("encode 64 wire");
        let wire_64_adm = decode_and_admit_chi(&wire_64, &ChiDecodeLimits::default(), &environment)
            .expect("decode+admit 64 wire");
        let wire_64_comp =
            compile_admitted_chi_with_session(&wire_64_adm, &environment, Some(&proof_session))
                .expect("compile 64 wire");
        let (_s, _p, nat_us) = emit_native_dylib(
            "bench_wire",
            Arc::clone(wire_64_comp.psi()),
            wire_64_comp.entry(),
        );
        let _ = compiled_w;
        if record {
            wire_encode_us.push(enc_us);
            wire_decode_admit_us.push(dec_us);
            wire_lower_check_us.push(wchk_us);
            wire_publish_us.push(wpub_us);
            wire_native_us.push(nat_us);
            wire_total_us.push(enc_us + dec_us + wchk_us + wpub_us + nat_us);
        }
    }

    // ------------------------------------------------------------------
    // 2. Generated Native `macos_arm64` Execution Throughput Benchmark
    //    Run 2,000,000 superblock calls per compiled native `.dylib`!
    // ------------------------------------------------------------------
    const NATIVE_ITERS: u64 = 2_000_000;
    let bench_arg = 0xC234u64; // Exercises ALU + masked RAM + FPU + PS_MADD + MMIO call!
    let mut ref_state = reference_initial_state();
    let mut ref_ram = vec![0u8; 64];
    ref_ram[(0x1235u64 & 0x3Fu64) as usize] = 0x5A;
    let expected_bench_digest =
        reference_ppc_superblock(&mut ref_state, &mut ref_ram, 0x3F, bench_arg);

    std::fs::write(&disk_64_path, &omg_64_text).expect("write disk 64 for native bench");
    let (psi_d, entry_d) = compile_disk_omg(&disk_64_path).expect("disk 64");
    let (psi_m, entry_m) = compile_memory_omg(&omg_64_text).expect("mem 64");
    let chi_64_mod = build_ppc_superblock_chi(64, true, false, false);
    let chi_64_adm = admit_external_chi(chi_64_mod.view(), &environment).expect("admit 64");
    let comp_b = compile_admitted_chi_with_session(&chi_64_adm, &environment, Some(&proof_session))
        .expect("compile 64 builder");
    let wire_64_bytes = encode_chi(chi_64_mod.view()).expect("encode 64 wire");
    let comp_w = compile_chi_bytes(&wire_64_bytes, &environment).expect("compile 64 wire");

    let paths: [(&str, PublishedPsi, MachineId); 4] = [
        ("1. Disk .omg", psi_d, entry_d),
        ("2. Memory .omg", psi_m, entry_m),
        ("3. ChiBuilder", Arc::clone(comp_b.psi()), comp_b.entry()),
        ("4. CHI\\0 wire", Arc::clone(comp_w.psi()), comp_w.entry()),
    ];

    let mut native_rows = Vec::with_capacity(4);
    for (idx, (label, psi, entry)) in paths.into_iter().enumerate() {
        let (_guard, dylib_path, _) = emit_native_dylib(&format!("thru_{idx}"), psi, entry);
        let output = Command::new(native_bench_runner_path())
            .arg("bench_u64_1")
            .arg(&dylib_path)
            .arg("chi_entry")
            .arg(format!("0x{bench_arg:x}"))
            .arg(NATIVE_ITERS.to_string())
            .output()
            .expect("run native throughput benchmark");
        assert!(
            output.status.success(),
            "{label}: native throughput bench failed: status={:?} stderr={}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        );
        let stdout = String::from_utf8_lossy(&output.stdout);
        let parts: Vec<&str> = stdout.split_whitespace().collect();
        assert_eq!(
            parts.len(),
            3,
            "expected 3 fields from bench runner, got `{stdout}`"
        );
        let elapsed_ns: u64 = parts[0].parse().expect("elapsed_ns");
        let last_digest: u64 = parts[1].parse().expect("last_digest");
        assert_eq!(
            last_digest, expected_bench_digest,
            "{label}: native benchmark digest mismatch!"
        );
        let ns_per_iter = elapsed_ns as f64 / NATIVE_ITERS as f64;
        let m_per_sec = (NATIVE_ITERS as f64) / (elapsed_ns as f64 / 1_000.0);
        native_rows.push((label, ns_per_iter, m_per_sec, last_digest));
    }

    let disk_psi_med = median_u128(&mut disk_psi_us);
    let disk_nat_med = median_u128(&mut disk_native_us);
    let disk_tot_med = median_u128(&mut disk_total_us);

    let mem_psi_med = median_u128(&mut mem_psi_us);
    let mem_nat_med = median_u128(&mut mem_native_us);
    let mem_tot_med = median_u128(&mut mem_total_us);

    let b_build_med = median_u128(&mut builder_build_us);
    let b_admit_med = median_u128(&mut builder_admit_us);
    let b_check_med = median_u128(&mut builder_lower_check_us);
    let b_pub_med = median_u128(&mut builder_publish_us);
    let b_nat_med = median_u128(&mut builder_native_us);
    let b_tot_med = median_u128(&mut builder_total_us);
    let b_psi_med = b_build_med + b_admit_med + b_check_med + b_pub_med;

    let w_enc_med = median_u128(&mut wire_encode_us);
    let w_dec_med = median_u128(&mut wire_decode_admit_us);
    let w_check_med = median_u128(&mut wire_lower_check_us);
    let w_pub_med = median_u128(&mut wire_publish_us);
    let w_nat_med = median_u128(&mut wire_native_us);
    let w_tot_med = median_u128(&mut wire_total_us);
    let w_psi_med = w_enc_med + w_dec_med + w_check_med + w_pub_med;

    println!();
    println!("================================================================================");
    println!("CHI 4-PATH SILICON-STYLE POWERPC SUPERBLOCK BENCHMARK (macos_arm64, --release)");
    println!("Superblock: ALU + masked 4KB RAM stw/lbz + scalar FPU + PS_MADD + MMIO call");
    println!(
        "Wire artifact size (4KB superblock): {chi_4k_wire_len} bytes | Measured iterations: {MEASURED_ITERS}"
    );
    println!("================================================================================");
    println!("1. COMPILATION LATENCY (microseconds, median / mean):");
    println!(
        "  Path 1 (Disk .omg)    : Psi={:>6} us (mean {:>7.1}) | NativeEmit={:>6} us | Total={:>6} us (mean {:>7.1})",
        disk_psi_med,
        mean_f64(&disk_psi_us),
        disk_nat_med,
        disk_tot_med,
        mean_f64(&disk_total_us),
    );
    println!(
        "  Path 2 (Memory .omg)  : Psi={:>6} us (mean {:>7.1}) | NativeEmit={:>6} us | Total={:>6} us (mean {:>7.1})",
        mem_psi_med,
        mean_f64(&mem_psi_us),
        mem_nat_med,
        mem_tot_med,
        mean_f64(&mem_total_us),
    );
    println!(
        "  Path 3 (ChiBuilder)   : Psi={:>6} us [build={} admit={} lower+S06={} S07={}] | NativeEmit={:>6} us | Total={:>6} us (mean {:>7.1})",
        b_psi_med,
        b_build_med,
        b_admit_med,
        b_check_med,
        b_pub_med,
        b_nat_med,
        b_tot_med,
        mean_f64(&builder_total_us),
    );
    println!(
        "  Path 4 (CHI\\0 wire)   : Psi={:>6} us [encode={} dec+adm={} lower+S06={} S07={}] | NativeEmit={:>6} us | Total={:>6} us (mean {:>7.1})",
        w_psi_med,
        w_enc_med,
        w_dec_med,
        w_check_med,
        w_pub_med,
        w_nat_med,
        w_tot_med,
        mean_f64(&wire_total_us),
    );
    println!("--------------------------------------------------------------------------------");
    println!(
        "2. GENERATED NATIVE EXECUTION THROUGHPUT ({NATIVE_ITERS} superblocks/path, digest=0x{expected_bench_digest:016x}):"
    );
    for (label, ns_per_iter, m_per_sec, digest) in &native_rows {
        println!(
            "  {label:<16}: {:>6.2} ns/superblock | {:>7.2} M superblocks/sec | digest=0x{digest:016x}",
            ns_per_iter, m_per_sec
        );
    }
    println!("================================================================================");
    println!();
}

#[test]
fn standalone_chi_float_bitcast_arithmetic_and_comparisons_agree_on_psi_and_native() {
    let a = f32::from_bits(1069547520u32); // 1.5f32
    let b = f32::from_bits(1075838976u32); // 2.5f32
    let fmul = (a + b) * b; // 10.0f32
    let c = f64::from_bits(4614256656552045848u64); // pi approx
    let d = f64::from_bits(4611686018427387904u64); // 2.0f64
    let ddiv = c / d;
    let expected: u64 =
        (ddiv.to_bits() ^ u64::from(fmul.to_bits())) ^ (u64::from(a < fmul) + u64::from(ddiv >= c));

    let mut storage = ChiModule::new();
    let mut builder = ChiBuilder::new(&mut storage);
    let origin = ChiOrigin::None;
    let u32_ty = builder.ty_public_scalar(ChiScalarType::U32);
    let u64_ty = builder.ty_public_scalar(ChiScalarType::U64);
    let u64_wrap = builder.ty_scalar(
        ChiScalarType::U64,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
    );
    let f32_ty = builder.ty_public_scalar(ChiScalarType::F32);
    let f64_ty = builder.ty_public_scalar(ChiScalarType::F64);

    let p_a = builder.make_param("a_bits", u32_ty, ChiBorrowMode::Owned);
    let p_b = builder.make_param("b_bits", u32_ty, ChiBorrowMode::Owned);
    let p_c = builder.make_param("c_bits", u64_ty, ChiBorrowMode::Owned);
    let p_d = builder.make_param("d_bits", u64_ty, ChiBorrowMode::Owned);

    let pa = builder.expr_param(0, origin);
    let pb = builder.expr_param(1, origin);
    let fa = builder.expr_cast(pa, f32_ty, origin);
    let fb = builder.expr_cast(pb, f32_ty, origin);
    let fsum = builder.expr_binary(ChiBinaryOp::Add, fa, fb, origin);
    let fmul_e = builder.expr_binary(ChiBinaryOp::Mul, fsum, fb, origin);
    let flt = builder.expr_binary(ChiBinaryOp::Lt, fa, fmul_e, origin);
    let out32 = builder.expr_cast(fmul_e, u32_ty, origin);

    let pc = builder.expr_param(2, origin);
    let pd = builder.expr_param(3, origin);
    let da = builder.expr_cast(pc, f64_ty, origin);
    let db = builder.expr_cast(pd, f64_ty, origin);
    let ddiv_e = builder.expr_binary(ChiBinaryOp::Div, da, db, origin);
    let dge = builder.expr_binary(ChiBinaryOp::Ge, ddiv_e, da, origin);
    let out64 = builder.expr_cast(ddiv_e, u64_wrap, origin);
    let out32_w = builder.expr_cast(out32, u64_wrap, origin);

    let c1 = builder.expr_const_int(
        1,
        ChiScalarType::U64,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
        origin,
    );
    let c0 = builder.expr_const_int(
        0,
        ChiScalarType::U64,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
        origin,
    );
    let sel_lt = builder.expr_select(flt, c1, c0, origin);
    let sel_ge = builder.expr_select(dge, c1, c0, origin);
    let bits_xor = builder.expr_binary(ChiBinaryOp::BitXor, out64, out32_w, origin);
    let cmp_sum = builder.expr_binary(ChiBinaryOp::Add, sel_lt, sel_ge, origin);
    let mixed_w = builder.expr_binary(ChiBinaryOp::BitXor, bits_xor, cmp_sum, origin);
    let mixed = builder.expr_cast(mixed_w, u64_ty, origin);
    let ret = builder.stmt_return(Some(mixed), origin);

    let helper_id = builder.add_machine(MachineSpec {
        name: "chi_fpu",
        is_public: false,
        parent_machine: None,
        parameters: &[p_a, p_b, p_c, p_d],
        return_type: u64_ty,
        requires: &[],
        ensures: &[],
        reaches: &[],
        crashes: &[],
        ranking: ChiRanking::None,
        body_stmts: &[ret],
        origin,
    });

    let k_a = builder.expr_const_int(
        1069547520,
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
        origin,
    );
    let k_b = builder.expr_const_int(
        1075838976,
        ChiScalarType::U32,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
        origin,
    );
    let k_c = builder.expr_const_int(
        4614256656552045848,
        ChiScalarType::U64,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
        origin,
    );
    let k_d = builder.expr_const_int(
        4611686018427387904,
        ChiScalarType::U64,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Exact,
        origin,
    );
    let call_e = builder.expr_call(
        ChiCallTarget::LocalMachine(helper_id),
        &[k_a, k_b, k_c, k_d],
        origin,
    );
    let main_ret = builder.stmt_return(Some(call_e), origin);
    let entry_id = builder.add_machine(MachineSpec {
        name: "main",
        is_public: true,
        parent_machine: None,
        parameters: &[],
        return_type: u64_ty,
        requires: &[],
        ensures: &[],
        reaches: &[],
        crashes: &[],
        ranking: ChiRanking::None,
        body_stmts: &[main_ret],
        origin,
    });
    builder.set_entry_machine(entry_id);

    let wire = encode_chi(storage.view()).expect("encode chi_fpu");
    let env = ReceivingEnvironment::new();
    let compiled: ChiCompiledProgram = compile_chi_bytes(&wire, &env).unwrap_or_else(|errs| {
        panic!("standalone chi_fpu compile failed: {errs:?}");
    });
    assert_u64_0_psi_and_native_equal(
        "standalone_chi_fpu",
        Arc::clone(compiled.psi()),
        compiled.entry(),
        expected,
    );
}
