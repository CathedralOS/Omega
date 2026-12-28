// Deterministic 3-way differential optimizer equivalence torture suite.
//
// The case-switch matrix also checks complete traces against a Rust oracle
// under all three optimization profiles.
//
// Generates 120 distinct, gnarly Omega programs across 10 orthogonal stress
// families (12 deterministic seeds per family) exercising:
// - Complex CFGs (nested diamonds, early returns, dense jump tables, match chains)
// - Nested state-machine loops, LICM, invariant block parameters, loop fusion
// - CSE / GVN / AEGraph / copy-propagation / high-pressure spill recovery
// - Bit-packing, shift/masking, sign- vs zero-extension chains, power-of-two rem
// - Mutable slices, subslice windows, dead stores, load-after-store forwarding
// - Nested struct field aliasing and disjoint field views
// - Multi-callee acyclic inlining chains, tail calls, cold-call splitting, IPRA
// - Mixed exact-dyadic floating-point and integer control flow / slice reductions
// - Kitchen-sink combinations exercising the full optimization pipeline together
//
// For EVERY generated program, this suite asserts:
// 1. `--every-validator` passes cleanly under both `disable_all` and `full-opt`
//    (all 73 composable optimization rules enabled on x86-64; 68 on ARM64).
// 2. Three-way bit-exact stdout & exit-code agreement:
//      Psi (unoptimized reference) == Native(disable_all) == Native(full-opt)

use compiler::stage_validators::StageValidatorRequest;
use omega::build::{ProjectBuildRequest, build_project};
use optimization_selections::Optimization;
use package_compilation::optimization_requests::OptimizationRollback;
use platform_custody::temporary_directory::TemporaryDirectory;
use std::fmt::Write as _;
use std::path::Path;
use std::process::{Command, Stdio};
use target::TargetProfile;

mod integer_strength_reduction;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod million_tail_transfers;
#[path = "../../support/project.rs"]
mod project;
mod seeded;

const SEEDS_PER_FAMILY: usize = 12;

/// Deterministic SplitMix64 generator so every generated program is 100%
/// reproducible across runs, hosts, and CI.
struct SeededGenerator {
    state: u64,
}

impl SeededGenerator {
    fn new(family_tag: u64, seed_index: usize) -> Self {
        let initial = family_tag.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(
            (seed_index as u64)
                .wrapping_add(1)
                .wrapping_mul(0xBF58_476D_1CE4_E5B9),
        );
        Self { state: initial }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut mixed = self.state;
        mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        mixed ^ (mixed >> 31)
    }

    fn range_u64(&mut self, low: u64, high_inclusive: u64) -> u64 {
        debug_assert!(low <= high_inclusive);
        let span = high_inclusive - low + 1;
        low + (self.next_u64() % span)
    }

    fn range_i32(&mut self, low: i32, high_inclusive: i32) -> i32 {
        debug_assert!(low <= high_inclusive);
        let span = (high_inclusive as i64 - low as i64 + 1) as u64;
        (low as i64 + (self.next_u64() % span) as i64) as i32
    }

    fn odd_u64(&mut self, low: u64, high_inclusive: u64) -> u64 {
        self.range_u64(low, high_inclusive) | 1
    }
}

const PRELUDE_HELPERS: &[(&str, &str)] = &[
    (
        "mix_digest",
        r#"machine mix_digest(acc: u64, sample: u64) -> u64 {
    let wrapped_acc: u64 in |numeric_policy|::Wrapping = acc as + |numeric_policy|::Wrapping;
    let wrapped_sample: u64 in |numeric_policy|::Wrapping = sample as + |numeric_policy|::Wrapping;
    let step_one: u64 in |numeric_policy|::Wrapping = (wrapped_acc ^ wrapped_sample) * 0x9e3779b97f4a7c15u64;
    let step_two: u64 in |numeric_policy|::Wrapping = (step_one ^ (step_one >> 29u64)) * 0xbf58476d1ce4e5b9u64;
    let finished: u64 in |numeric_policy|::Wrapping = step_two ^ (step_two >> 31u64);
    finished as - |numeric_policy|::Wrapping
}
"#,
    ),
    (
        "bits_i64_to_u64",
        r#"machine bits_i64_to_u64(value: i64) -> u64 {
    let bits: @u64 = @value as @u64;
    $bits
}
"#,
    ),
    (
        "bits_f64_to_u64",
        r#"machine bits_f64_to_u64(value: f64) -> u64 {
    let bits: @u64 = @value as @u64;
    $bits
}
"#,
    ),
    (
        "bits_u8_to_i8",
        r#"machine bits_u8_to_i8(bits: u8) -> i8 {
    let value: @i8 = @bits as @i8;
    $value
}
"#,
    ),
    (
        "bits_u16_to_i16",
        r#"machine bits_u16_to_i16(bits: u16) -> i16 {
    let value: @i16 = @bits as @i16;
    $value
}
"#,
    ),
    (
        "bits_u32_to_i32",
        r#"machine bits_u32_to_i32(bits: u32) -> i32 {
    let value: @i32 = @bits as @i32;
    $value
}
"#,
    ),
    (
        "wrap_add_u64",
        r#"machine wrap_add_u64(left: u64, right: u64) -> u64 {
    let wl: u64 in |numeric_policy|::Wrapping = left as + |numeric_policy|::Wrapping;
    let wr: u64 in |numeric_policy|::Wrapping = right as + |numeric_policy|::Wrapping;
    (wl + wr) as - |numeric_policy|::Wrapping
}
"#,
    ),
    (
        "wrap_shl_u64",
        r#"machine wrap_shl_u64(value: u64, shift: u64) -> u64
    requires shift < 64u64
{
    let wv: u64 in |numeric_policy|::Wrapping = value as + |numeric_policy|::Wrapping;
    let ws: u64 in |numeric_policy|::Wrapping = shift as + |numeric_policy|::Wrapping;
    (wv << ws) as - |numeric_policy|::Wrapping
}
"#,
    ),
];

fn render_program_prelude(body: &str) -> String {
    let mut helper_definitions = String::new();
    for (name, definition) in PRELUDE_HELPERS {
        let call_pattern = format!("{name}(");
        if body.contains(&call_pattern) {
            helper_definitions.push_str(definition);
            helper_definitions.push('\n');
        }
    }
    let mut prelude = String::from("use {omega}/language/core/authority/process_authority.omg;\n");
    if body.contains("|numeric_policy|") || helper_definitions.contains("|numeric_policy|") {
        prelude.push_str("use {omega}/language/core/numeric/numeric_policy.omg;\n");
    }
    prelude.push('\n');
    prelude.push_str(&helper_definitions);
    prelude.push_str(HEX_OUTPUT);
    prelude
}

const HEX_OUTPUT: &str = r#"machine emit_hex_u64(value: u64) reaches |process_authority|::StandardOutput {
    let hex_chars: [u8; 16] = [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97, 98, 99, 100, 101, 102];
    emit_loop(value, 16u64, @hex_chars[..]);

    machine emit_loop(current: u64, remaining: u64, table: @[u8])
        requires remaining <= 16u64 && table.length == 16u64
        reaches |process_authority|::StandardOutput
        terminates by remaining
    {
        transition remaining == 0u64 {
            true -> {},
            false -> emit_step(current, remaining - 1u64, table)
        }
    }
    machine emit_step(current: u64, nibble_index: u64, table: @[u8])
        requires nibble_index < 16u64 && table.length == 16u64
        reaches |process_authority|::StandardOutput
        terminates by nibble_index + 1u64
    {
        let shift_bits: u64 = nibble_index * 4u64;
        let table_index: u64 = (current >> shift_bits) & 15u64;
        let digit_byte: u8 = table[table_index];
        _ = OutStream::write(1i32, @digit_byte, 1);
        emit_loop(current, nibble_index, table)
    }
}
"#;

/// Optimization profile selected for a seed so that across each family's 12
/// seeds, EVERY composable optimization rule across all 7 compiler phases is
/// thoroughly exercised:
/// - `FullPipeline` (`seed % 3 == 0`): Psi + TargetOperations + structural
///   SelectedLowering (AEGraph, inlining, SIMD, reduction reassociation,
///   pressure-aware scheduling, scalar cleanup) + AllocationRecovery +
///   PostAllocationMachine + FunctionRelativeLayout.
/// - `SelectedIncomingSlice` (`seed % 3 == 1`): Psi + TargetOperations +
///   complete SelectedLowering (including all 25 `SelectedIncoming*` fixed-point
///   rewrites + AEGraph + inlining + SIMD + scalar cleanup).
/// - `PreAllocationSlice` (`seed % 3 == 2`): Psi + TargetOperations +
///   complete PreAllocation (copy/extension/compare removal, address folding,
///   constant boolean/branch folding, copied call operand fold, stored-load
///   forwarding).
#[derive(Clone, Copy)]
enum OptimizationProfile {
    FullPipeline,
    SelectedIncomingSlice,
    PreAllocationSlice,
}

fn is_structural_selected_lowering(optimization: Optimization) -> bool {
    matches!(
        optimization,
        Optimization::SelectedAcyclicCallInlining
            | Optimization::SelectedPackedVectorPromotion
            | Optimization::SelectedReductionReassociation
            | Optimization::SelectedLoopOptimization
            | Optimization::SelectedPressureAwareScheduling
            | Optimization::SelectedBoundedExactExtraction
            | Optimization::SelectedPlacementRevisiting
            | Optimization::SelectedExtendedSearchBudget
            | Optimization::SelectedRegionLookback
            | Optimization::SelectedScalarCleanup
    )
}

fn composable_optimization_rules(
    host: TargetProfile,
    profile: OptimizationProfile,
) -> Vec<Optimization> {
    use optimization_selections::OptimizationExecutionPhase;
    let is_x86_64 = matches!(
        host,
        TargetProfile::LinuxX64 | TargetProfile::MacosX64 | TargetProfile::WindowsX64
    );
    Optimization::ALL
        .into_iter()
        .filter(|optimization| {
            let phase = optimization.execution_phase();
            let phase_allowed = match profile {
                OptimizationProfile::FullPipeline => match phase {
                    OptimizationExecutionPhase::SelectedLowering => {
                        is_structural_selected_lowering(*optimization)
                    }
                    OptimizationExecutionPhase::PreAllocation => false,
                    _ => true,
                },
                OptimizationProfile::SelectedIncomingSlice => matches!(
                    phase,
                    OptimizationExecutionPhase::Psi
                        | OptimizationExecutionPhase::TargetOperations
                        | OptimizationExecutionPhase::SelectedLowering
                ),
                OptimizationProfile::PreAllocationSlice => matches!(
                    phase,
                    OptimizationExecutionPhase::Psi
                        | OptimizationExecutionPhase::TargetOperations
                        | OptimizationExecutionPhase::PreAllocation
                ),
            };
            if !phase_allowed {
                return false;
            }
            match optimization {
                Optimization::SharedEntryFixedViewCopyAfterCompareBeforeBranch
                | Optimization::ActiveResidentImmediateU64MultiUseRematerialization
                | Optimization::WasmPostLoweringOptimizations => false,
                Optimization::X86RelaxConditionalBranchesToRel8
                | Optimization::X86SelectXorZeroI64Materialization
                | Optimization::X86ScaledIndexedLoad
                | Optimization::X86ThreadDirectBranches
                | Optimization::X86ElideFallthroughJumps => is_x86_64,
                _ => true,
            }
        })
        .collect()
}

fn host_out_stream_binding(host: TargetProfile) -> &'static str {
    match host {
        TargetProfile::WindowsX64 | TargetProfile::WindowsArm64 => {
            r#"|native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName { library: "msvcrt.dll", export: "_write" } }"#
        }
        TargetProfile::LinuxX64 => r#"|native|::ForeignBinding::Syscall { number: 1 }"#,
        TargetProfile::LinuxArm64 => r#"|native|::ForeignBinding::Syscall { number: 64 }"#,
        TargetProfile::MacosX64 | TargetProfile::MacosArm64 => {
            r#"|native|::ForeignBinding::DllImport { import: |native|::DllImport::MachODylibSymbol { install_name: "/usr/lib/libSystem.B.dylib", symbol: "_write" } }"#
        }
        other => panic!("unsupported host target for differential optimizer suite: {other:?}"),
    }
}

fn render_build_file(name: &str, host: TargetProfile, optimizations: &[Optimization]) -> String {
    let target_name = host.target_name();
    let system = match host {
        TargetProfile::LinuxX64 | TargetProfile::LinuxArm64 => {
            r#"use {omega}/build/dependency.omg;
"#
        }
        _ => "",
    };
    let system_setup = match host {
        TargetProfile::LinuxX64 | TargetProfile::LinuxArm64 => {
            r#"
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 0] = [];
    _ = |dependency|::add(builder, system, @allowed[..]);"#
        }
        _ => "",
    };
    let binding = host_out_stream_binding(host);
    let mut text = format!(
        "use {{omega}}/language/core/process/external_binding.omg as native;\n\
         {system}\
         use main.omg as app;\n\n\
         machine build(builder: @mutable BuildPlan) {{\n\
             builder.product = BuildProduct::Application {{ name: \"{name}\" }};{system_setup}\n\
             Build::bind(builder, {target_name}::ProgramEntry, |app|::main);\n\
             Build::bind_native::<|app|::OutStream::write>(builder, {target_name}, {binding});\n"
    );
    for optimization in optimizations {
        let _ = writeln!(
            text,
            "    Optimizations::enable(@mutable builder.optimizations, Optimization::{});",
            optimization.build_case_name()
        );
    }
    text.push_str("}\n");
    text
}

fn verify_three_way(family: &str, seed_index: usize, main_source: &str, expected: Option<&str>) {
    let host = TargetProfile::host();
    let case_name = format!("{family}_{seed_index:02}");
    let scratch = TemporaryDirectory::create(&format!("diff-opt-{case_name}"), false)
        .expect("create scratch directory");
    let root = scratch.path();

    let profile = match seed_index % 3 {
        0 => OptimizationProfile::FullPipeline,
        1 => OptimizationProfile::SelectedIncomingSlice,
        _ => OptimizationProfile::PreAllocationSlice,
    };
    let profile_optimizations = composable_optimization_rules(host, profile);
    let build_unoptimized = render_build_file(&case_name, host, &[]);
    let build_optimized = render_build_file(&case_name, host, &profile_optimizations);

    let main_source = format!(
        "{}\n{}\n{main_source}",
        output_declaration(host),
        render_program_prelude(main_source)
    );
    std::fs::write(root.join("main.omg"), &main_source).expect("write main.omg");
    std::fs::write(root.join("build_noopt.omg"), &build_unoptimized)
        .expect("write build_noopt.omg");
    std::fs::write(root.join("build_fullopt.omg"), &build_optimized)
        .expect("write build_fullopt.omg");

    let library_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../source/library");

    // Leg 1: Unoptimized Psi reference execution via `omega run`.
    let psi_output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["run", "build_noopt.omg"])
        .current_dir(root)
        .env("OMEGA_LIBRARY_ROOT", &library_root)
        .stdin(Stdio::null())
        .output()
        .expect("run omega Psi");
    assert!(
        psi_output.status.success(),
        "[{case_name}] Psi execution failed (status={:?}):\nstderr:\n{}\nstdout:\n{}\nsource:\n{main_source}",
        psi_output.status.code(),
        String::from_utf8_lossy(&psi_output.stderr),
        String::from_utf8_lossy(&psi_output.stdout),
    );
    assert!(
        psi_output.stderr.is_empty(),
        "{case_name}: unexpected Psi stderr: {}",
        String::from_utf8_lossy(&psi_output.stderr)
    );
    let psi_stdout = String::from_utf8(psi_output.stdout).unwrap();
    if let Some(trace) = expected {
        assert_case_trace("Psi", trace, &psi_stdout);
    } else {
        assert!(
            psi_stdout.trim().len() == 16,
            "[{case_name}] expected 16-hex-digit Psi digest, got {psi_stdout:?}\nsource:\n{main_source}"
        );
    }

    let every_validator = StageValidatorRequest::from_exact_names(std::iter::empty::<&str>(), true)
        .expect("every-validator request");

    // Leg 2: Native(disable_all) + --every-validator.
    let unoptimized_directory = root.join("out_noopt");
    let mut unoptimized_request = ProjectBuildRequest::new(root.join("build_fullopt.omg"))
        .staged_build(true)
        .target(host)
        .build_dir(&unoptimized_directory);
    unoptimized_request.optimization_rollback = OptimizationRollback::disable_all();
    unoptimized_request.stage_validators = every_validator.clone();
    let unoptimized_built = build_project(&unoptimized_request).unwrap_or_else(|failure| {
        panic!(
            "[{case_name}] Native(disable_all) + --every-validator build failed:\n{failure}\nsource:\n{main_source}"
        )
    });
    let unoptimized_executable = unoptimized_built
        .single_target()
        .and_then(|target| target.executable_path.as_deref())
        .expect("no-opt native executable");
    let unoptimized_run = Command::new(unoptimized_executable)
        .current_dir(root)
        .stdin(Stdio::null())
        .output()
        .expect("execute no-opt native binary");
    assert!(
        unoptimized_run.status.success(),
        "[{case_name}] Native(disable_all) crashed/exited {:?}:\nstderr:\n{}\nsource:\n{main_source}",
        unoptimized_run.status.code(),
        String::from_utf8_lossy(&unoptimized_run.stderr),
    );
    let unoptimized_stdout =
        String::from_utf8(unoptimized_run.stdout.clone()).expect("Native(disable_all) stdout utf8");
    assert!(
        unoptimized_run.stderr.is_empty(),
        "[{case_name}] Native(disable_all) wrote unexpected stderr: {}",
        String::from_utf8_lossy(&unoptimized_run.stderr)
    );

    // Leg 3: Native(full-opt) + --every-validator.
    let optimized_directory = root.join("out_fullopt");
    let mut optimized_request = ProjectBuildRequest::new(root.join("build_fullopt.omg"))
        .staged_build(true)
        .target(host)
        .build_dir(&optimized_directory);
    optimized_request.stage_validators = every_validator;
    let optimized_built = build_project(&optimized_request).unwrap_or_else(|failure| {
        panic!(
            "[{case_name}] Native(full-opt) + --every-validator build failed:\n{failure}\nsource:\n{main_source}"
        )
    });
    let optimized_executable = optimized_built
        .single_target()
        .and_then(|target| target.executable_path.as_deref())
        .expect("full-opt native executable");
    let optimized_run = Command::new(optimized_executable)
        .current_dir(root)
        .stdin(Stdio::null())
        .output()
        .expect("execute full-opt native binary");
    assert!(
        optimized_run.status.success(),
        "[{case_name}] Native(full-opt) crashed/exited {:?}:\nstderr:\n{}\nsource:\n{main_source}",
        optimized_run.status.code(),
        String::from_utf8_lossy(&optimized_run.stderr),
    );
    let optimized_stdout =
        String::from_utf8(optimized_run.stdout.clone()).expect("Native(full-opt) stdout utf8");
    assert!(
        optimized_run.stderr.is_empty(),
        "[{case_name}] Native(full-opt) wrote unexpected stderr: {}",
        String::from_utf8_lossy(&optimized_run.stderr)
    );

    if let Some(trace) = expected {
        assert_case_trace("Native(disable_all)", trace, &unoptimized_stdout);
        assert_case_trace("Native(full-opt)", trace, &optimized_stdout);
    }
    assert_eq!(
        psi_stdout, unoptimized_stdout,
        "[{case_name}] MISMATCH Psi vs Native(disable_all)!\nPsi:                 {psi_stdout:?}\nNative(disable_all): {unoptimized_stdout:?}\nNative(full-opt):    {optimized_stdout:?}\nsource:\n{main_source}"
    );
    assert_eq!(
        psi_stdout, optimized_stdout,
        "[{case_name}] MISOPTIMIZATION Psi vs Native(full-opt)!\nPsi:                 {psi_stdout:?}\nNative(disable_all): {unoptimized_stdout:?}\nNative(full-opt):    {optimized_stdout:?}\nsource:\n{main_source}"
    );
}

// ---------------------------------------------------------------------------
// Family 0: Complex CFG diamonds, early returns, chained predicates
// ---------------------------------------------------------------------------
fn generate_early_return_diamonds(seed_index: usize) -> String {
    let mut generator = SeededGenerator::new(0x1001, seed_index);
    let iterations = generator.range_u64(18, 42);
    let thresh_a = generator.range_u64(3, 15);
    let thresh_b = generator.range_u64(7, 25);
    let salt_a = generator.next_u64() & 0xffff_ffff;
    let salt_b = generator.next_u64() & 0xffff_ffff;
    let salt_c = generator.next_u64() & 0xffff_ffff;
    let modulus_mask = (1u64 << generator.range_u64(3, 5)) - 1;

    format!(
        r#"
machine early_return_diamond(step: u64, carry: u64) -> u64 {{
    let w_step: u64 in |numeric_policy|::Wrapping = step as + |numeric_policy|::Wrapping;
    let w_carry: u64 in |numeric_policy|::Wrapping = carry as + |numeric_policy|::Wrapping;
    let low_bits: u64 = (step ^ carry) & {modulus_mask}u64;
    let outcome: u64 = match low_bits == 0u64 {{
        true -> ((w_carry + {salt_a}u64) ^ (w_step * 17u64)) as - |numeric_policy|::Wrapping,
        false -> {{
            let mid_left: u64 in |numeric_policy|::Wrapping = match (step & 3u64) < 2u64 {{
                true -> (w_carry ^ {salt_b}u64) + w_step * 5u64,
                false -> (w_carry + {salt_c}u64) ^ (w_step * 11u64)
            }};
            match low_bits == 3u64 && step > {thresh_a}u64 {{
                true -> (mid_left ^ (w_step << 3u64)) as - |numeric_policy|::Wrapping,
                false -> {{
                    let nested: u64 in |numeric_policy|::Wrapping = match step < {thresh_b}u64 {{
                        true -> match (mid_left & 1u64) == 0u64 {{
                            true -> mid_left + 19u64,
                            false -> mid_left - 7u64
                        }},
                        false -> match (mid_left & 2u64) == 0u64 {{
                            true -> mid_left ^ 0x55aa55aau64,
                            false -> mid_left + w_step
                        }}
                    }};
                    (nested ^ (w_carry >> 5u64)) as - |numeric_policy|::Wrapping
                }}
            }}
        }}
    }};
    outcome
}}

public machine main() reaches |process_authority|::StandardOutput {{
    let digest: u64 = run_loop(0u64, {salt_a}u64);
    emit_hex_u64(digest);

    machine run_loop(index: u64, acc: u64) -> u64
        requires index <= {iterations}u64
        terminates by {iterations}u64 - index
    {{
        transition index == {iterations}u64 {{
            true -> acc,
            false -> run_loop_advance(index, acc)
        }}

        machine run_loop_advance(index: u64, acc: u64) -> u64
        requires index <= {iterations}u64
        terminates by {iterations}u64 - index
            requires index != {iterations}u64 {{
                let probe: u64 = early_return_diamond(index, acc);
                let next_acc: u64 = mix_digest(acc, probe);
                run_loop(index + 1u64, next_acc)
            }}
    }}
}}
"#
    )
}

// ---------------------------------------------------------------------------
// Family 1: Nested loops, LICM, invariant block parameters, loop fusion
// ---------------------------------------------------------------------------
fn generate_nested_loops_licm_fusion(seed_index: usize) -> String {
    let mut generator = SeededGenerator::new(0x2002, seed_index);
    let outer_limit = generator.range_u64(5, 11);
    let inner_limit = generator.range_u64(6, 13);
    let first_invariant = generator.odd_u64(17, 999);
    let second_invariant = generator.odd_u64(31, 777);
    let array_length = 16usize;
    let initial_values: Vec<String> = (0..array_length)
        .map(|_| format!("{}u64", generator.range_u64(1, 5000)))
        .collect();
    let initial_literal = initial_values.join(", ");

    format!(
        r#"
machine inner_scan(outer_idx: u64, inv_x: u64, inv_y: u64, data: @[u64], acc_in: u64) -> u64
    requires data.length == {array_length}u64
{{
    walk(0u64, acc_in, outer_idx, inv_x, inv_y, data)

    machine walk(inner_idx: u64, acc: u64, fixed_outer: u64, k_x: u64, k_y: u64, slice: @[u64]) -> u64
        requires inner_idx <= {inner_limit}u64 && slice.length == {array_length}u64
        terminates by {inner_limit}u64 - inner_idx
    {{
        transition inner_idx == {inner_limit}u64 {{
            true -> acc,
            false -> walk_advance(inner_idx, acc, fixed_outer, k_x, k_y, slice)
        }}

        machine walk_advance(inner_idx: u64, acc: u64, fixed_outer: u64, k_x: u64, k_y: u64, slice: @[u64]) -> u64
        requires inner_idx <= {inner_limit}u64 && slice.length == {array_length}u64
        terminates by {inner_limit}u64 - inner_idx
            requires inner_idx != {inner_limit}u64 {{
                let w_x: u64 in |numeric_policy|::Wrapping = k_x as + |numeric_policy|::Wrapping;
                let w_y: u64 in |numeric_policy|::Wrapping = k_y as + |numeric_policy|::Wrapping;
                let invariant_term: u64 in |numeric_policy|::Wrapping = (w_x * 13u64 + w_y * 7u64) ^ (fixed_outer as + |numeric_policy|::Wrapping);
                let elem_pos: u64 = wrap_add_u64(inner_idx, fixed_outer) & 15u64;
                let elem: u64 in |numeric_policy|::Wrapping = slice[elem_pos] as + |numeric_policy|::Wrapping;
                let combined: u64 in |numeric_policy|::Wrapping = (acc as + |numeric_policy|::Wrapping) + invariant_term + elem + (inner_idx as + |numeric_policy|::Wrapping);
                walk(inner_idx + 1u64, combined as - |numeric_policy|::Wrapping, fixed_outer, k_x, k_y, slice)
            }}
    }}
}}

machine fused_passes(buf: @mutable [u64], factor: u64) -> u64
    requires buf.length == {array_length}u64
{{
    pass_one(0u64, buf, factor);
    pass_two(0u64, 0u64, buf)

    machine pass_one(idx: u64, arr: @mutable [u64], scale: u64)
        requires idx <= {array_length}u64 && arr.length == {array_length}u64
        terminates by {array_length}u64 - idx
    {{
        transition idx == {array_length}u64 {{
            true -> {{}},
            false -> pass_one_advance(idx, arr, scale)
        }}

        machine pass_one_advance(idx: u64, arr: @mutable [u64], scale: u64)
        requires idx <= {array_length}u64 && arr.length == {array_length}u64
        terminates by {array_length}u64 - idx
            requires idx != {array_length}u64 {{
                let cur: u64 in |numeric_policy|::Wrapping = arr[idx] as + |numeric_policy|::Wrapping;
                let w_scale: u64 in |numeric_policy|::Wrapping = scale as + |numeric_policy|::Wrapping;
                let updated: u64 in |numeric_policy|::Wrapping = cur * w_scale + (idx as + |numeric_policy|::Wrapping) * 3u64;
                arr[idx] = updated as - |numeric_policy|::Wrapping;
                pass_one(idx + 1u64, arr, scale)
            }}
    }}

    machine pass_two(idx: u64, total: u64, arr: @mutable [u64]) -> u64
        requires idx <= {array_length}u64 && arr.length == {array_length}u64
        terminates by {array_length}u64 - idx
    {{
        transition idx == {array_length}u64 {{
            true -> total,
            false -> pass_two_advance(idx, total, arr)
        }}

        machine pass_two_advance(idx: u64, total: u64, arr: @mutable [u64]) -> u64
        requires idx <= {array_length}u64 && arr.length == {array_length}u64
        terminates by {array_length}u64 - idx
            requires idx != {array_length}u64 {{
                let next_total: u64 = mix_digest(total, arr[idx]);
                pass_two(idx + 1u64, next_total, arr)
            }}
    }}
}}

public machine main() reaches |process_authority|::StandardOutput {{
    mutable buffer: [u64; {array_length}] = [{initial_literal}];
    let after_nested: u64 = outer_loop(0u64, {first_invariant}u64, @buffer[..]);
    let after_fused: u64 = fused_passes(@mutable buffer[..], {second_invariant}u64);
    emit_hex_u64(mix_digest(after_nested, after_fused));

    machine outer_loop(outer_idx: u64, acc: u64, data: @[u64]) -> u64
        requires outer_idx <= {outer_limit}u64 && data.length == {array_length}u64
        terminates by {outer_limit}u64 - outer_idx
    {{
        transition outer_idx == {outer_limit}u64 {{
            true -> acc,
            false -> outer_loop_advance(outer_idx, acc, data)
        }}

        machine outer_loop_advance(outer_idx: u64, acc: u64, data: @[u64]) -> u64
        requires outer_idx <= {outer_limit}u64 && data.length == {array_length}u64
        terminates by {outer_limit}u64 - outer_idx
            requires outer_idx != {outer_limit}u64 {{
                let next_acc: u64 = inner_scan(outer_idx, {first_invariant}u64, {second_invariant}u64, data, acc);
                outer_loop(outer_idx + 1u64, mix_digest(acc, next_acc), data)
            }}
    }}
}}
"#
    )
}

// ---------------------------------------------------------------------------
// Family 2: Switch/jump tables + nested sum/match chains
// ---------------------------------------------------------------------------
fn generate_switch_jump_table_match_chains(seed_index: usize) -> String {
    let mut generator = SeededGenerator::new(0x3003, seed_index);
    let rounds = generator.range_u64(24, 48);
    let mut arm_consts = Vec::new();
    for _ in 0..12 {
        arm_consts.push(generator.range_u64(11, 99991));
    }
    let seed_start = generator.next_u64() & 0x0fff_ffff;

    format!(
        r#"
data Packet [copy] {{
    case Empty;
    case Small(tag: u8, payload: u32);
    case Wide(left: u64, right: i32);
    case Dual(first: u16, second: u16, flags: u8);
}}

machine classify(selector: u64, raw: u64) -> Packet {{
    let rem: u64 = selector % 4u64;
    transition rem {{
        0u64 -> Packet::Empty,
        1u64 -> Packet::Small {{ tag: (raw & 255u64) as u8, payload: ((raw >> 8u64) & 0xffff_ffffu64) as u32 }},
        2u64 -> Packet::Wide {{ left: raw, right: ((raw & 0x7fffu64) as i32) - 12000i32 }},
        _ -> Packet::Dual {{ first: (raw & 0xffffu64) as u16, second: ((raw >> 16u64) & 0xffffu64) as u16, flags: ((raw >> 32u64) & 15u64) as u8 }}
    }}
}}

machine dense_jump_table(code: u64, base: u64) -> u64 {{
    let w_base: u64 in |numeric_policy|::Wrapping = base as + |numeric_policy|::Wrapping;
    let res: u64 in |numeric_policy|::Wrapping = match code {{
        0u64 -> w_base + {c0}u64,
        1u64 -> w_base ^ {c1}u64,
        2u64 -> (w_base * 3u64) + {c2}u64,
        3u64 -> (w_base >> 1u64) ^ {c3}u64,
        4u64 -> w_base - {c4}u64,
        5u64 -> (w_base << 2u64) + {c5}u64,
        6u64 -> (w_base ^ (w_base >> 3u64)) + {c6}u64,
        7u64 -> (w_base * 7u64) ^ {c7}u64,
        8u64 -> w_base + {c8}u64 + (w_base & 255u64),
        9u64 -> (w_base ^ {c9}u64) * 5u64,
        10u64 -> (w_base >> 2u64) + {c10}u64,
        11u64 -> (w_base << 1u64) ^ {c11}u64,
        _ -> w_base ^ 0xdead_beefu64
    }};
    res as - |numeric_policy|::Wrapping
}}

machine eval_packet(pkt: Packet, acc: u64) -> u64 {{
    let outcome: u64 = match pkt {{
        Packet::Empty -> mix_digest(acc, 0x1111u64),
        Packet::Small {{ tag, payload }} -> {{
            let combined: u64 = ((tag as u64) << 32u64) | (payload as u64);
            dense_jump_table((tag as u64) % 12u64, mix_digest(acc, combined))
        }},
        Packet::Wide {{ left, right }} -> {{
            let signed_bits: u64 = bits_i64_to_u64(right as i64);
            dense_jump_table(left % 12u64, mix_digest(acc, left ^ signed_bits))
        }},
        Packet::Dual {{ first, second, flags }} -> {{
            let packed: u64 = ((first as u64) << 24u64) | ((second as u64) << 8u64) | (flags as u64);
            dense_jump_table((flags as u64) % 12u64, mix_digest(acc, packed))
        }}
    }};
    outcome
}}

public machine main() reaches |process_authority|::StandardOutput {{
    let final_acc: u64 = drive(0u64, {seed_start}u64);
    emit_hex_u64(final_acc);

    machine drive(step: u64, acc: u64) -> u64
        requires step <= {rounds}u64
        terminates by {rounds}u64 - step
    {{
        transition step == {rounds}u64 {{
            true -> acc,
            false -> drive_advance(step, acc)
        }}

        machine drive_advance(step: u64, acc: u64) -> u64
        requires step <= {rounds}u64
        terminates by {rounds}u64 - step
            requires step != {rounds}u64 {{
                let switched: u64 = dense_jump_table(step % 12u64, acc);
                let pkt: Packet = classify(step + (switched & 7u64), switched);
                let next_acc: u64 = eval_packet(pkt, acc);
                drive(step + 1u64, next_acc)
            }}
    }}
}}
"#,
        c0 = arm_consts[0],
        c1 = arm_consts[1],
        c2 = arm_consts[2],
        c3 = arm_consts[3],
        c4 = arm_consts[4],
        c5 = arm_consts[5],
        c6 = arm_consts[6],
        c7 = arm_consts[7],
        c8 = arm_consts[8],
        c9 = arm_consts[9],
        c10 = arm_consts[10],
        c11 = arm_consts[11],
    )
}

// ---------------------------------------------------------------------------
// Family 3: CSE / GVN / AEGraph / Copy-Prop / High Register Pressure
// ---------------------------------------------------------------------------
fn generate_cse_gvn_aegraph_high_pressure(seed_index: usize) -> String {
    let mut generator = SeededGenerator::new(0x4004, seed_index);
    let rounds = generator.range_u64(14, 28);
    let shared_addend_and_mask = generator.odd_u64(3, 5000);
    let multiplier_and_addend = generator.odd_u64(5, 5000);
    let exclusive_or_mask = generator.odd_u64(7, 5000);
    let live_value_increment = generator.odd_u64(9, 5000);
    let initial_left = generator.next_u64() & 0xffff_ffff;
    let initial_right = generator.next_u64() & 0xffff_ffff;

    format!(
        r#"
machine dag_pressure_kernel(in_a: u64, in_b: u64, in_c: u64) -> u64 {{
    let a: u64 in |numeric_policy|::Wrapping = in_a as + |numeric_policy|::Wrapping;
    let b: u64 in |numeric_policy|::Wrapping = in_b as + |numeric_policy|::Wrapping;
    let c: u64 in |numeric_policy|::Wrapping = in_c as + |numeric_policy|::Wrapping;

    // Deliberately duplicate subexpressions for CSE / GVN / AEGraph + keep 14 live values.
    let expr_one: u64 in |numeric_policy|::Wrapping = (a + b) ^ (c + {k1}u64);
    let expr_one_dup: u64 in |numeric_policy|::Wrapping = (a + b) ^ (c + {k1}u64);
    let expr_two: u64 in |numeric_policy|::Wrapping = (b * {k2}u64) + (a ^ {k3}u64);
    let expr_two_dup: u64 in |numeric_policy|::Wrapping = (b * {k2}u64) + (a ^ {k3}u64);
    let copy_chain_1: u64 in |numeric_policy|::Wrapping = expr_one;
    let copy_chain_2: u64 in |numeric_policy|::Wrapping = copy_chain_1;
    let dead_pure_1: u64 in |numeric_policy|::Wrapping = (a * 997u64) ^ (b * 991u64);
    let _discard: u64 = dead_pure_1 as - |numeric_policy|::Wrapping;

    let live_0: u64 in |numeric_policy|::Wrapping = expr_one + expr_two;
    let live_1: u64 in |numeric_policy|::Wrapping = expr_one_dup - expr_two_dup;
    let live_2: u64 in |numeric_policy|::Wrapping = (live_0 ^ c) + {k4}u64;
    let live_3: u64 in |numeric_policy|::Wrapping = (live_1 + a) ^ {k1}u64;
    let live_4: u64 in |numeric_policy|::Wrapping = (live_2 * 3u64) + live_0;
    let live_5: u64 in |numeric_policy|::Wrapping = (live_3 ^ live_1) + b;
    let live_6: u64 in |numeric_policy|::Wrapping = (live_4 >> 2u64) ^ live_2;
    let live_7: u64 in |numeric_policy|::Wrapping = (live_5 << 1u64) + live_3;
    let live_8: u64 in |numeric_policy|::Wrapping = (live_6 + live_7) ^ copy_chain_2;
    let live_9: u64 in |numeric_policy|::Wrapping = (live_8 - live_4) + (a + b);
    let live_10: u64 in |numeric_policy|::Wrapping = (live_9 ^ live_5) + {k2}u64;
    let live_11: u64 in |numeric_policy|::Wrapping = (live_10 + live_6) ^ {k3}u64;

    let branch_pick: u64 in |numeric_policy|::Wrapping = match (live_8 & 1u64) == 0u64 {{
        true -> (live_0 + live_2 + live_4 + live_6 + live_8 + live_10) ^ (a + b),
        false -> (live_1 + live_3 + live_5 + live_7 + live_9 + live_11) ^ (b * {k2}u64)
    }};
    let reduced: u64 in |numeric_policy|::Wrapping =
        branch_pick + live_0 + live_1 + live_2 + live_3 + live_4 + live_5 + live_6 + live_7 + live_8 + live_9 + live_10 + live_11;
    reduced as - |numeric_policy|::Wrapping
}}

public machine main() reaches |process_authority|::StandardOutput {{
    let result: u64 = run_steps(0u64, {initial_left}u64, {initial_right}u64);
    emit_hex_u64(result);

    machine run_steps(step: u64, left: u64, right: u64) -> u64
        requires step <= {rounds}u64
        terminates by {rounds}u64 - step
    {{
        transition step == {rounds}u64 {{
            true -> mix_digest(left, right),
            false -> run_steps_advance(step, left, right)
        }}

        machine run_steps_advance(step: u64, left: u64, right: u64) -> u64
        requires step <= {rounds}u64
        terminates by {rounds}u64 - step
            requires step != {rounds}u64 {{
                let next_left: u64 = dag_pressure_kernel(left, right, step);
                let next_right: u64 = mix_digest(right, next_left);
                run_steps(step + 1u64, next_left, next_right)
            }}
    }}
}}
"#,
        k1 = shared_addend_and_mask,
        k2 = multiplier_and_addend,
        k3 = exclusive_or_mask,
        k4 = live_value_increment,
    )
}

// ---------------------------------------------------------------------------
// Family 4: Bit-packing, shift/masking, sign- vs zero-extension chains
// ---------------------------------------------------------------------------
fn generate_bitpack_shift_mask_extension(seed_index: usize) -> String {
    let mut generator = SeededGenerator::new(0x5005, seed_index);
    let rounds = generator.range_u64(20, 40);
    let shift_a = generator.range_u64(1, 7);
    let shift_b = generator.range_u64(1, 15);
    let shift_c = generator.range_u64(1, 23);
    let power_of_two_modulus = 1u64 << generator.range_u64(3, 8);
    let base_seed = generator.next_u64();

    format!(
        r#"
machine bitpack_and_extend(raw: u64, step: u64) -> u64 {{
    // Zero- and sign-extension chains across u8/i8/u16/i16/u32/i32/u64/i64.
    let byte_u: u8 = (raw & 255u64) as u8;
    let byte_s: i8 = bits_u8_to_i8(byte_u);
    let half_u: u16 = ((raw >> 8u64) & 65535u64) as u16;
    let half_s: i16 = bits_u16_to_i16(half_u);
    let word_u: u32 = ((raw >> 24u64) & 0xffff_ffffu64) as u32;
    let word_s: i32 = bits_u32_to_i32(word_u);

    let zext_u8_u64: u64 = ((byte_u as u16) as u32) as u64;
    let sext_i8_i64: i64 = ((byte_s as i16) as i32) as i64;
    let sext_i16_i64: i64 = (half_s as i32) as i64;
    let sext_i32_i64: i64 = word_s as i64;

    let arith_shift_i32: i32 = word_s >> {shift_a}u32;
    let logic_shift_u32: u32 = word_u >> {shift_a}u32;
    let arith_shift_i64: i64 = sext_i32_i64 >> {shift_b}u64;
    let pow2_rem: u64 = raw % {power_of_two_modulus}u64;

    // Algebraic identities & annihilators for SelectedIncoming* rules.
    let id_xor: u64 = zext_u8_u64 ^ 0u64;
    let id_and_ones: u64 = (logic_shift_u32 as u64) & 0xffff_ffff_ffff_ffffu64;
    let zero_and: u64 = raw & 0u64;
    let id_div_one: u64 = wrap_add_u64(raw / 1u64, zero_and);

    let packed_a: u64 = (wrap_shl_u64(zext_u8_u64, 48u64) | wrap_shl_u64(half_u as u64, 32u64) | (word_u as u64)) ^ id_xor;
    let packed_b: u64 = bits_i64_to_u64(sext_i8_i64) ^ bits_i64_to_u64(sext_i16_i64) ^ bits_i64_to_u64(arith_shift_i64) ^ bits_i64_to_u64(arith_shift_i32 as i64);
    let shifted_mix: u64 = (packed_a >> {shift_c}u64) ^ wrap_shl_u64(packed_b, {shift_a}u64) ^ pow2_rem ^ id_and_ones ^ id_div_one ^ step;
    shifted_mix
}}

public machine main() reaches |process_authority|::StandardOutput {{
    let final_acc: u64 = step_loop(0u64, {base_seed}u64);
    emit_hex_u64(final_acc);

    machine step_loop(idx: u64, acc: u64) -> u64
        requires idx <= {rounds}u64
        terminates by {rounds}u64 - idx
    {{
        transition idx == {rounds}u64 {{
            true -> acc,
            false -> step_loop_advance(idx, acc)
        }}

        machine step_loop_advance(idx: u64, acc: u64) -> u64
        requires idx <= {rounds}u64
        terminates by {rounds}u64 - idx
            requires idx != {rounds}u64 {{
                let transformed: u64 = bitpack_and_extend(acc, idx);
                step_loop(idx + 1u64, mix_digest(acc, transformed))
            }}
    }}
}}
"#
    )
}

// ---------------------------------------------------------------------------
// Family 5: Mutable slices, subslice windows, dead stores, load forwarding
// ---------------------------------------------------------------------------
fn generate_mutable_slices_dse_forwarding(seed_index: usize) -> String {
    let mut generator = SeededGenerator::new(0x6006, seed_index);
    let rounds = generator.range_u64(12, 24);
    let window_start = generator.range_u64(2, 5);
    let window_end = window_start + generator.range_u64(5, 9);
    let initial_u64: Vec<String> = (0..16)
        .map(|_| format!("{}u64", generator.range_u64(1, 10000)))
        .collect();
    let initial_u32: Vec<String> = (0..16)
        .map(|_| format!("{}u32", generator.range_u64(1, 10000)))
        .collect();
    let initial_u8: Vec<String> = (0..16)
        .map(|_| format!("{}u8", generator.range_u64(1, 250)))
        .collect();

    format!(
        r#"
machine mutate_window(window: @mutable [u64], tag: u64)
    requires window.length >= 4u64
{{
    // Dead store immediately overwritten, followed by load-after-store forwarding.
    window[0u64] = 0xdead_beef_cafe_0001u64;
    let w_tag: u64 in |numeric_policy|::Wrapping = tag as + |numeric_policy|::Wrapping;
    let prev: u64 in |numeric_policy|::Wrapping = window[1u64] as + |numeric_policy|::Wrapping;
    window[0u64] = (prev + w_tag * 13u64) as - |numeric_policy|::Wrapping;
    let forwarded: u64 = window[0u64];
    let last_idx: u64 = window.length - 1u64;
    window[last_idx] = mix_digest(forwarded, window[2u64]);
    window[2u64] = forwarded ^ tag;
}}

machine mix_typed_slices(
    wide: @mutable [u64],
    mid: @mutable [u32],
    bytes: @mutable [u8],
    step: u64
) -> u64
    requires wide.length == 16u64 && mid.length == 16u64 && bytes.length == 16u64
{{
    let idx_a: u64 = step & 15u64;
    let idx_b: u64 = wrap_add_u64(step, 3u64) & 15u64;
    let idx_c: u64 = wrap_add_u64(step, 7u64) & 15u64;

    // Overwrite + read back through potentially aliasing/adjacent indices.
    wide[idx_a] = 0x1111_2222u64;
    wide[idx_b] = mix_digest(wide[idx_a], mid[idx_c] as u64);
    let read_a: u64 = wide[idx_a];
    let read_b: u64 = wide[idx_b];

    let cur_mid: u32 in |numeric_policy|::Wrapping = mid[idx_a] as + |numeric_policy|::Wrapping;
    mid[idx_a] = (cur_mid + ((read_b & 0xffffu64) as u32)) as - |numeric_policy|::Wrapping;
    bytes[idx_c] = ((read_a ^ read_b) & 255u64) as u8;

    mutate_window(@mutable wide[{window_start}u64..{window_end}u64], step);

    mix_digest(wide[idx_a] ^ wide[idx_b], ((mid[idx_a] as u64) << 8u64) | (bytes[idx_c] as u64))
}}

public machine main() reaches |process_authority|::StandardOutput {{
    mutable wide_buf: [u64; 16] = [{wide_init}];
    mutable mid_buf: [u32; 16] = [{mid_init}];
    mutable byte_buf: [u8; 16] = [{byte_init}];
    let loop_acc: u64 = run_rounds(0u64, 0u64, @mutable wide_buf[..], @mutable mid_buf[..], @mutable byte_buf[..]);
    let final_acc: u64 = fold_all(0u64, loop_acc, @wide_buf[..], @mid_buf[..], @byte_buf[..]);
    emit_hex_u64(final_acc);

    machine run_rounds(step: u64, acc: u64, w: @mutable [u64], m: @mutable [u32], b: @mutable [u8]) -> u64
        requires step <= {rounds}u64 && w.length == 16u64 && m.length == 16u64 && b.length == 16u64
        terminates by {rounds}u64 - step
    {{
        transition step == {rounds}u64 {{
            true -> acc,
            false -> run_rounds_advance(step, acc, w, m, b)
        }}

        machine run_rounds_advance(step: u64, acc: u64, w: @mutable [u64], m: @mutable [u32], b: @mutable [u8]) -> u64
        requires step <= {rounds}u64 && w.length == 16u64 && m.length == 16u64 && b.length == 16u64
        terminates by {rounds}u64 - step
            requires step != {rounds}u64 {{
                let delta: u64 = mix_typed_slices(w, m, b, step);
                run_rounds(step + 1u64, mix_digest(acc, delta), w, m, b)
            }}
    }}

    machine fold_all(idx: u64, acc: u64, w: @[u64], m: @[u32], b: @[u8]) -> u64
        requires idx <= 16u64 && w.length == 16u64 && m.length == 16u64 && b.length == 16u64
        terminates by 16u64 - idx
    {{
        transition idx == 16u64 {{
            true -> acc,
            false -> fold_all_advance(idx, acc, w, m, b)
        }}

        machine fold_all_advance(idx: u64, acc: u64, w: @[u64], m: @[u32], b: @[u8]) -> u64
        requires idx <= 16u64 && w.length == 16u64 && m.length == 16u64 && b.length == 16u64
        terminates by 16u64 - idx
            requires idx != 16u64 {{
                let combined: u64 = w[idx] ^ ((m[idx] as u64) << 16u64) ^ (b[idx] as u64);
                fold_all(idx + 1u64, mix_digest(acc, combined), w, m, b)
            }}
    }}
}}
"#,
        wide_init = initial_u64.join(", "),
        mid_init = initial_u32.join(", "),
        byte_init = initial_u8.join(", "),
    )
}

// ---------------------------------------------------------------------------
// Family 6: Struct field aliasing and disjoint field views
// ---------------------------------------------------------------------------
fn generate_struct_field_aliasing_views(seed_index: usize) -> String {
    let mut generator = SeededGenerator::new(0x7007, seed_index);
    let rounds = generator.range_u64(16, 32);
    let initial_primary_and_total = generator.range_u64(10, 99999);
    let initial_signed_delta = generator.range_i32(-5000, 5000);
    let initial_tag = generator.range_u64(1, 250);
    let shared_counter_seed = generator.range_u64(1, 60000);

    format!(
        r#"
data InnerCounters [copy] {{
    tag: u8;
    small: u16;
    signed_delta: i32;
    total: u64;
}}

data MachineRecord [copy] {{
    primary: u64;
    secondary: u64;
    inner: InnerCounters;
    flags: u32;
}}

machine update_disjoint_fields(
    dst_primary: @mutable u64,
    src_secondary: @u64,
    dst_inner: @mutable InnerCounters,
    step: u64
) {{
    let old_primary: u64 = $dst_primary;
    let observed_secondary: u64 = $src_secondary;
    // Dead write to dst_primary overwritten after reading sibling field.
    $dst_primary = 0xaaaa_bbbbu64;
    let w_total: u64 in |numeric_policy|::Wrapping = dst_inner.total as + |numeric_policy|::Wrapping;
    let w_step: u64 in |numeric_policy|::Wrapping = step as + |numeric_policy|::Wrapping;
    dst_inner.total = (w_total + (observed_secondary as + |numeric_policy|::Wrapping) + w_step) as - |numeric_policy|::Wrapping;
    dst_inner.tag = ((dst_inner.total ^ step) & 255u64) as u8;
    dst_inner.small = (wrap_add_u64(dst_inner.total >> 4u64, step) & 65535u64) as u16;
    let w_delta: i32 in |numeric_policy|::Wrapping = dst_inner.signed_delta as + |numeric_policy|::Wrapping;
    let step_i32: i32 in |numeric_policy|::Wrapping = ((step & 0x7fffu64) as i32) as + |numeric_policy|::Wrapping;
    dst_inner.signed_delta = (w_delta + step_i32 - 9i32) as - |numeric_policy|::Wrapping;
    $dst_primary = mix_digest(old_primary, dst_inner.total ^ (dst_inner.tag as u64));
}}

machine transform_record_by_value(rec: MachineRecord, step: u64) -> MachineRecord {{
    let next_sec: u64 = mix_digest(rec.secondary, rec.primary ^ (rec.flags as u64) ^ step);
    let next_flags: u32 = ((next_sec & 0xffff_ffffu64) as u32) ^ rec.flags;
    MachineRecord {{
        primary: rec.primary,
        secondary: next_sec,
        inner: rec.inner,
        flags: next_flags,
    }}
}}

public machine main() reaches |process_authority|::StandardOutput {{
    mutable state: MachineRecord = MachineRecord {{
        primary: {initial_primary_and_total}u64,
        secondary: {shared_counter_seed}u64,
        inner: InnerCounters {{
            tag: {initial_tag}u8,
            small: {shared_counter_seed}u16,
            signed_delta: {initial_signed_delta}i32,
            total: {initial_primary_and_total}u64,
        }},
        flags: {shared_counter_seed}u32,
    }};
    drive(0u64, @mutable state);
    let summary_a: u64 = mix_digest(state.primary, state.secondary);
    let summary_b: u64 = mix_digest(
        state.inner.total,
        wrap_shl_u64(state.inner.tag as u64, 48u64)
            | wrap_shl_u64(state.inner.small as u64, 32u64)
            | (state.flags as u64)
            ^ bits_i64_to_u64(state.inner.signed_delta as i64),
    );
    emit_hex_u64(mix_digest(summary_a, summary_b));

    machine drive(step: u64, rec: @mutable MachineRecord)
        requires step <= {rounds}u64
        terminates by {rounds}u64 - step
    {{
        transition step == {rounds}u64 {{
            true -> {{}},
            false -> drive_advance(step, rec)
        }}

        machine drive_advance(step: u64, rec: @mutable MachineRecord)
        requires step <= {rounds}u64
        terminates by {rounds}u64 - step
            requires step != {rounds}u64 {{
                update_disjoint_fields(@mutable rec.primary, @rec.secondary, @mutable rec.inner, step);
                let updated: MachineRecord = transform_record_by_value($rec, step);
                $rec = updated;
                drive(step + 1u64, rec)
            }}
    }}
}}
"#
    )
}

// ---------------------------------------------------------------------------
// Family 7: Multi-callee acyclic inlining chains, tail calls, cold calls, IPRA
// ---------------------------------------------------------------------------
fn generate_multi_callee_inlining_ipra(seed_index: usize) -> String {
    let mut generator = SeededGenerator::new(0x8008, seed_index);
    let rounds = generator.range_u64(20, 40);
    let c_leaf_a = generator.odd_u64(13, 9999);
    let c_leaf_b = generator.odd_u64(29, 9999);
    let c_cold = generator.next_u64() & 0xffff_ffff;
    let cold_period = generator.range_u64(5, 9);

    format!(
        r#"
machine leaf_alpha(v: u64, salt: u64) -> u64 {{
    let w_v: u64 in |numeric_policy|::Wrapping = v as + |numeric_policy|::Wrapping;
    let w_s: u64 in |numeric_policy|::Wrapping = salt as + |numeric_policy|::Wrapping;
    ((w_v * {c_leaf_a}u64 + w_s) ^ (w_v >> 7u64)) as - |numeric_policy|::Wrapping
}}

machine leaf_beta(v: u64, salt: u64) -> u64 {{
    let w_v: u64 in |numeric_policy|::Wrapping = v as + |numeric_policy|::Wrapping;
    let w_s: u64 in |numeric_policy|::Wrapping = salt as + |numeric_policy|::Wrapping;
    ((w_v ^ w_s) * {c_leaf_b}u64 + (w_v << 3u64)) as - |numeric_policy|::Wrapping
}}

machine trampoline_leaf(v: u64, salt: u64) -> u64 {{
    leaf_alpha(v, salt)
}}

machine mid_combine(x: u64, y: u64, step: u64) -> u64 {{
    let p1: u64 = trampoline_leaf(x, step);
    let p2: u64 = leaf_beta(y, p1);
    mix_digest(p1, p2)
}}

machine cold_helper(a: u64, b: u64, c: u64, d: u64) -> u64 {{
    let t1: u64 = leaf_alpha(a ^ {c_cold}u64, b);
    let t2: u64 = leaf_beta(c ^ t1, d);
    mix_digest(t1 ^ c, t2 ^ a)
}}

machine top_chain(x: u64, y: u64, z: u64, step: u64) -> u64 {{
    let first: u64 = mid_combine(x, y, step);
    let second: u64 = mid_combine(y ^ z, first, wrap_add_u64(step, 1u64));
    transition (step % {cold_period}u64) == 0u64 {{
        true -> cold_helper(first, second, x, z),
        false -> mix_digest(first, second ^ z)
    }}
}}

public machine main() reaches |process_authority|::StandardOutput {{
    let result: u64 = hot_loop(0u64, {c_leaf_a}u64, {c_leaf_b}u64, {c_cold}u64);
    emit_hex_u64(result);

    machine hot_loop(step: u64, r0: u64, r1: u64, r2: u64) -> u64
        requires step <= {rounds}u64
        terminates by {rounds}u64 - step
    {{
        transition step == {rounds}u64 {{
            true -> hot_loop_finish(step, r0, r1, r2),
            false -> hot_loop_advance(step, r0, r1, r2)
        }}

        machine hot_loop_finish(step: u64, r0: u64, r1: u64, r2: u64) -> u64
        requires step <= {rounds}u64
        terminates by {rounds}u64 - step
            requires step == {rounds}u64 {{ mix_digest(r0, mix_digest(r1, r2)) }}

        machine hot_loop_advance(step: u64, r0: u64, r1: u64, r2: u64) -> u64
        requires step <= {rounds}u64
        terminates by {rounds}u64 - step
            requires step != {rounds}u64 {{
                let out: u64 = top_chain(r0, r1, r2, step);
                hot_loop(step + 1u64, out, r0 ^ step, wrap_add_u64(r1, out & 255u64))
            }}
    }}
}}
"#
    )
}

// ---------------------------------------------------------------------------
// Family 8: Mixed exact-dyadic float + integer control flow & slice reductions
// ---------------------------------------------------------------------------
fn generate_mixed_float_integer_simd(seed_index: usize) -> String {
    let mut generator = SeededGenerator::new(0x9009, seed_index);
    let length = 8usize;
    // Exact dyadic quarter-integers so every add/sub/mul/compare is bit-exact IEEE-754.
    let f64_values: Vec<String> = (0..length)
        .map(|_| {
            let quarters = generator.range_i32(-32, 32);
            format!("{:.2}f64", (quarters as f64) * 0.25)
        })
        .collect();
    let f32_values: Vec<String> = (0..length)
        .map(|_| {
            let halves = generator.range_i32(-16, 16);
            format!("{:.1}f32", (halves as f32) * 0.5)
        })
        .collect();
    let bias = format!("{:.2}f64", (generator.range_i32(-8, 8) as f64) * 0.25);

    format!(
        r#"
machine float_slice_reduce(xs: @mutable [f64], ys: @[f32], bias: f64) -> u64
    requires xs.length == {length}u64 && ys.length == {length}u64
{{
    scale_loop(0u64, xs, ys, bias);
    sum_loop(0u64, 0.0f64, 0u64, xs)

    machine scale_loop(idx: u64, dst: @mutable [f64], src: @[f32], offset: f64)
        requires idx <= {length}u64 && dst.length == {length}u64 && src.length == {length}u64
        terminates by {length}u64 - idx
    {{
        transition idx == {length}u64 {{
            true -> {{}},
            false -> scale_loop_advance(idx, dst, src, offset)
        }}

        machine scale_loop_advance(idx: u64, dst: @mutable [f64], src: @[f32], offset: f64)
        requires idx <= {length}u64 && dst.length == {length}u64 && src.length == {length}u64
        terminates by {length}u64 - idx
            requires idx != {length}u64 {{
                let widened: f64 = src[idx] as f64;
                let cur: f64 = dst[idx];
                let picked: f64 = match cur >= widened {{
                    true -> (cur - widened) * 0.5f64 + offset,
                    false -> (cur + widened) * 0.5f64 - offset
                }};
                dst[idx] = picked;
                scale_loop(idx + 1u64, dst, src, offset)
            }}
    }}

    machine sum_loop(idx: u64, total: f64, branch_mask: u64, arr: @mutable [f64]) -> u64
        requires idx <= {length}u64 && arr.length == {length}u64
        terminates by {length}u64 - idx
    {{
        transition idx == {length}u64 {{
            true -> sum_loop_finish(idx, total, branch_mask, arr),
            false -> sum_loop_advance(idx, total, branch_mask, arr)
        }}

        machine sum_loop_finish(idx: u64, total: f64, branch_mask: u64, arr: @mutable [f64]) -> u64
        requires idx <= {length}u64 && arr.length == {length}u64
        terminates by {length}u64 - idx
            requires idx == {length}u64 {{
                // Hash the exact IEEE-754 64-bit representation of `total`.
                let ieee_bits: u64 = bits_f64_to_u64(total);
                mix_digest(ieee_bits, branch_mask)
            }}

        machine sum_loop_advance(idx: u64, total: f64, branch_mask: u64, arr: @mutable [f64]) -> u64
        requires idx <= {length}u64 && arr.length == {length}u64
        terminates by {length}u64 - idx
            requires idx != {length}u64 {{
                let elem: f64 = arr[idx];
                let bit: u64 = match elem > 0.0f64 {{
                    true -> wrap_shl_u64(1u64, idx),
                    false -> 0u64
                }};
                sum_loop(idx + 1u64, total + elem, branch_mask | bit, arr)
            }}
    }}
}}

public machine main() reaches |process_authority|::StandardOutput {{
    mutable doubles: [f64; {length}] = [{f64_init}];
    let singles: [f32; {length}] = [{f32_init}];
    let digest: u64 = float_slice_reduce(@mutable doubles[..], @singles[..], {bias});
    emit_hex_u64(digest);
}}
"#,
        f64_init = f64_values.join(", "),
        f32_init = f32_values.join(", "),
    )
}

// ---------------------------------------------------------------------------
// Family 9: Kitchen-sink chaos (all features combined in one gnarly program)
// ---------------------------------------------------------------------------
fn generate_kitchen_sink_chaos(seed_index: usize) -> String {
    let mut generator = SeededGenerator::new(0xA00A, seed_index);
    let outer_rounds = generator.range_u64(8, 16);
    let inner_rounds = generator.range_u64(4, 8);
    let salt_a = generator.odd_u64(31, 99991);
    let salt_b = generator.odd_u64(47, 99991);
    let initial_buffer: Vec<String> = (0..12)
        .map(|_| format!("{}u64", generator.range_u64(1, 50000)))
        .collect();

    format!(
        r#"
data ChaosState [copy] {{
    acc: u64;
    bias: i32;
    mode: u8;
}}

data Action [copy] {{
    case Fold(delta: u64);
    case Shift(amount: u8, signed_val: i16);
    case Swap(idx_a: u64, idx_b: u64);
}}

machine leaf_mix(a: u64, b: u64) -> u64 {{
    let wa: u64 in |numeric_policy|::Wrapping = a as + |numeric_policy|::Wrapping;
    let wb: u64 in |numeric_policy|::Wrapping = b as + |numeric_policy|::Wrapping;
    let cse_1: u64 in |numeric_policy|::Wrapping = (wa ^ {salt_a}u64) + (wb * 3u64);
    let cse_2: u64 in |numeric_policy|::Wrapping = (wa ^ {salt_a}u64) + (wb * 3u64);
    ((cse_1 + (cse_2 >> 5u64)) ^ {salt_b}u64) as - |numeric_policy|::Wrapping
}}

machine make_action(step: u64, val: u64) -> Action {{
    let outcome: Action = match wrap_add_u64(step, val & 7u64) % 3u64 {{
        0u64 -> Action::Fold {{ delta: leaf_mix(val, step) }},
        1u64 -> Action::Shift {{ amount: ((val & 7u64) + 1u64) as u8, signed_val: bits_u16_to_i16((val & 65535u64) as u16) }},
        _ -> Action::Swap {{ idx_a: val % 12u64, idx_b: (val >> 4u64) % 12u64 }}
    }};
    outcome
}}

machine apply_action(
    act: Action,
    chaos: @mutable ChaosState,
    buf: @mutable [u64],
    step: u64
) -> u64
    requires buf.length == 12u64
{{
    let outcome: u64 = match act {{
        Action::Fold {{ delta }} -> {{
            let pos: u64 = step % 12u64;
            // Dead store overwritten immediately before read-back.
            buf[pos] = 0xfeed_faceu64;
            buf[pos] = mix_digest(buf[pos], delta);
            let loaded: u64 = buf[pos];
            chaos.acc = mix_digest(chaos.acc, loaded);
            chaos.mode = (loaded & 15u64) as u8;
            loaded
        }},
        Action::Shift {{ amount, signed_val }} -> {{
            let sext: i64 = (signed_val as i32) as i64;
            let shift_amt: u64 = (amount as u64) & 7u64;
            let shifted: i64 = sext >> shift_amt;
            let w_bias: i32 in |numeric_policy|::Wrapping = chaos.bias as + |numeric_policy|::Wrapping;
            chaos.bias = (w_bias + ((signed_val as i32) as + |numeric_policy|::Wrapping)) as - |numeric_policy|::Wrapping;
            let combined: u64 = bits_i64_to_u64(shifted) ^ bits_i64_to_u64(chaos.bias as i64);
            chaos.acc = mix_digest(chaos.acc, combined);
            combined
        }},
        Action::Swap {{ idx_a, idx_b }} -> {{
            match idx_a < 12u64 && idx_b < 12u64 {{
                true -> {{
                    let tmp_a: u64 = buf[idx_a];
                    let tmp_b: u64 = buf[idx_b];
                    buf[idx_a] = tmp_b ^ step;
                    buf[idx_b] = wrap_add_u64(tmp_a, step & 15u64);
                    let out: u64 = leaf_mix(buf[idx_a], buf[idx_b]);
                    chaos.acc = mix_digest(chaos.acc, out);
                    out
                }},
                false -> chaos.acc
            }}
        }}
    }};
    outcome
}}

public machine main() reaches |process_authority|::StandardOutput {{
    mutable buf: [u64; 12] = [{buf_init}];
    mutable chaos: ChaosState = ChaosState {{ acc: {salt_a}u64, bias: 17i32, mode: 3u8 }};
    outer(0u64, @mutable chaos, @mutable buf[..]);
    let final_digest: u64 = fold_buf(0u64, mix_digest(chaos.acc, bits_i64_to_u64(chaos.bias as i64) ^ (chaos.mode as u64)), @buf[..]);
    emit_hex_u64(final_digest);

    machine outer(outer_idx: u64, st: @mutable ChaosState, arr: @mutable [u64])
        requires outer_idx <= {outer_rounds}u64 && arr.length == 12u64
        terminates by {outer_rounds}u64 - outer_idx
    {{
        transition outer_idx == {outer_rounds}u64 {{
            true -> {{}},
            false -> outer_advance(outer_idx, st, arr)
        }}

        machine outer_advance(outer_idx: u64, st: @mutable ChaosState, arr: @mutable [u64])
        requires outer_idx <= {outer_rounds}u64 && arr.length == 12u64
        terminates by {outer_rounds}u64 - outer_idx
            requires outer_idx != {outer_rounds}u64 {{
                inner(0u64, outer_idx, st, arr);
                outer(outer_idx + 1u64, st, arr)
            }}
    }}

    machine inner(inner_idx: u64, outer_idx: u64, st: @mutable ChaosState, arr: @mutable [u64])
        requires inner_idx <= {inner_rounds}u64 && outer_idx < {outer_rounds}u64 && arr.length == 12u64
        terminates by {inner_rounds}u64 - inner_idx
    {{
        transition inner_idx == {inner_rounds}u64 {{
            true -> {{}},
            false -> inner_advance(inner_idx, outer_idx, st, arr)
        }}

        machine inner_advance(inner_idx: u64, outer_idx: u64, st: @mutable ChaosState, arr: @mutable [u64])
        requires inner_idx <= {inner_rounds}u64 && outer_idx < {outer_rounds}u64 && arr.length == 12u64
        terminates by {inner_rounds}u64 - inner_idx
            requires inner_idx != {inner_rounds}u64 {{
                let step: u64 = outer_idx * {inner_rounds}u64 + inner_idx;
                let act: Action = make_action(step, st.acc);
                let _delta: u64 = apply_action(act, st, arr, step);
                inner(inner_idx + 1u64, outer_idx, st, arr)
            }}
    }}

    machine fold_buf(idx: u64, acc: u64, arr: @[u64]) -> u64
        requires idx <= 12u64 && arr.length == 12u64
        terminates by 12u64 - idx
    {{
        transition idx == 12u64 {{
            true -> acc,
            false -> fold_buf_advance(idx, acc, arr)
        }}

        machine fold_buf_advance(idx: u64, acc: u64, arr: @[u64]) -> u64
        requires idx <= 12u64 && arr.length == 12u64
        terminates by 12u64 - idx
            requires idx != 12u64 {{ fold_buf(idx + 1u64, mix_digest(acc, arr[idx]), arr) }}
    }}
}}
"#,
        buf_init = initial_buffer.join(", "),
    )
}

fn run_family(family_name: &str, generator: fn(usize) -> String) {
    for seed_index in 0..SEEDS_PER_FAMILY {
        let source = generator(seed_index);
        verify_three_way(family_name, seed_index, &source, None);
    }
}

#[test]
fn diff_opt_family_0_cfg_diamonds_early_return() {
    run_family("cfg_diamonds_early_return", generate_early_return_diamonds);
}

#[test]
fn diff_opt_family_1_nested_loops_licm_fusion() {
    run_family(
        "nested_loops_licm_fusion",
        generate_nested_loops_licm_fusion,
    );
}

#[test]
fn diff_opt_family_2_switch_jump_table_match_chains() {
    run_family(
        "switch_jump_table_match_chains",
        generate_switch_jump_table_match_chains,
    );
}

#[test]
fn diff_opt_family_3_cse_gvn_aegraph_high_pressure() {
    run_family(
        "cse_gvn_aegraph_high_pressure",
        generate_cse_gvn_aegraph_high_pressure,
    );
}

#[test]
fn diff_opt_family_4_bitpack_shift_mask_extension() {
    run_family(
        "bitpack_shift_mask_extension",
        generate_bitpack_shift_mask_extension,
    );
}

#[test]
fn diff_opt_family_5_mutable_slices_dse_forwarding() {
    run_family(
        "mutable_slices_dse_forwarding",
        generate_mutable_slices_dse_forwarding,
    );
}

#[test]
fn diff_opt_family_6_struct_field_aliasing_views() {
    run_family(
        "struct_field_aliasing_views",
        generate_struct_field_aliasing_views,
    );
}

#[test]
fn diff_opt_family_7_multi_callee_inlining_ipra() {
    run_family(
        "multi_callee_inlining_ipra",
        generate_multi_callee_inlining_ipra,
    );
}

#[test]
fn diff_opt_family_8_mixed_float_int_simd() {
    run_family("mixed_float_int_simd", generate_mixed_float_integer_simd);
}

#[test]
fn diff_opt_family_9_kitchen_sink_chaos() {
    run_family("kitchen_sink_chaos", generate_kitchen_sink_chaos);
}

// Record each active tag and payload word separately. Inactive bytes and
// padding have no specified value and must never affect a later observation.
fn packet_trace(selector: u64, stamp: u64) -> String {
    let words = match selector {
        0 => vec![0],
        1 => vec![1, stamp],
        2 => vec![2, (-0.0_f64).to_bits()],
        3 => vec![3, 255, 1, 128, 0, 85, 170, stamp],
        4 => vec![
            4,
            stamp,
            0x0123_4567_89ab_cdef,
            2,
            3,
            4,
            5,
            6,
            7,
            8,
            9,
            10,
            11,
            12,
            13,
            0xfedc_ba98_7654_3210,
            !stamp,
        ],
        5 => vec![5, 0],
        6 => vec![5, 1, stamp | (1 << 63)],
        7 => vec![2, 0x7ff8_0000_0000_0042],
        8 => vec![6],
        _ => unreachable!(),
    };
    let mut trace = String::new();
    for word in words {
        write!(trace, "{word:016x}").unwrap();
    }
    trace
}

#[test]
fn case_switch_preserves_saved_values_and_adjacent_elements() {
    let source = include_str!("../../fixtures/optimizations/run/case_switch/main.omg");
    let guards = packet_trace(1, 254) + &packet_trace(6, 253);
    let mut local = packet_trace(0, 0);
    let mut element = packet_trace(8, 0);
    let mut expected = String::new();
    // Cover every ordered pair, including equal tags with distinct payloads.
    for first in 0..9 {
        for second in 0..9 {
            let stamp = first * 9 + second;
            for incoming in [
                packet_trace(first, stamp),
                packet_trace(second, stamp + 128),
            ] {
                write!(expected, "{local}{element}{incoming}{incoming}{guards}").unwrap();
                local.clone_from(&incoming);
                element = incoming;
            }
        }
    }
    for profile_index in 0..3 {
        verify_three_way("case_switch", profile_index, source, Some(&expected));
    }
}

// Keep failures readable even when a single wrong tag shifts the entire trace.
fn assert_case_trace(engine: &str, expected: &str, actual: &str) {
    for (index, (wanted, observed)) in expected
        .as_bytes()
        .chunks(16)
        .zip(actual.as_bytes().chunks(16))
        .enumerate()
    {
        assert_eq!(wanted, observed, "{engine} case trace word {index}");
    }
    assert_eq!(actual.len(), expected.len(), "{engine} case trace length");
}

// Linux write is a syscall with an explicit calling policy. POSIX size_t and
// ssize_t are 64-bit on these hosts, while the Windows CRT uses 32-bit types.
fn output_declaration(host: TargetProfile) -> String {
    let linux_policy = match host {
        TargetProfile::LinuxX64 => Some("LinuxX86ByteViewCalling"),
        TargetProfile::LinuxArm64 => Some("LinuxArm64ByteViewCalling"),
        _ => None,
    };
    let declaration = match linux_policy {
        Some(policy) => format!(
            "use {{system}}/calling/calling.omg as abi;\n\
             use {{system}}/calling/platforms/posix/byte_view_calling.omg as byte_views;\n\
             boundary trait OutStream: |abi|::Calling<|byte_views|::{policy}>"
        ),
        None => "boundary trait OutStream".to_owned(),
    };
    let (count, result) = match host {
        TargetProfile::WindowsX64 | TargetProfile::WindowsArm64 => ("u32", "i32"),
        _ => ("u64", "i64"),
    };
    format!(
        "{declaration} {{\n    machine write(fd: i32, byte: @u8, count: {count}) -> {result} reaches |process_authority|::StandardOutput;\n}}"
    )
}
