// Shared optimization profile selection, `--every-validator` `build_project`
// invocation, and deterministic SplitMix64 seeding for optimizer integration tests.
#![allow(dead_code)]

use compiler::stage_validators::StageValidatorRequest;
use omega::build::{ProjectBuildRequest, build_project};
use optimization_selections::{Optimization, OptimizationExecutionPhase};
use package_compilation::optimization_requests::OptimizationRollback;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use target::TargetProfile;

/// Composable optimization profile used to exercise every compiler optimization
/// phase without conflicting phase toggles.
#[derive(Clone, Copy)]
pub enum OptimizationProfile {
    FullPipeline,
    SelectedIncomingSlice,
    PreAllocationSlice,
}

impl OptimizationProfile {
    pub fn from_index(profile_index: usize) -> Self {
        match profile_index % 3 {
            0 => Self::FullPipeline,
            1 => Self::SelectedIncomingSlice,
            _ => Self::PreAllocationSlice,
        }
    }
}

pub fn is_structural_selected_lowering(optimization: Optimization) -> bool {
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

pub fn composable_optimization_rules(
    target_profile: TargetProfile,
    profile: OptimizationProfile,
) -> Vec<Optimization> {
    let is_x86_64 = matches!(
        target_profile,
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

pub fn enable_optimization_statements(optimizations: &[Optimization]) -> String {
    let mut statements = String::new();
    for optimization in optimizations {
        let _ = writeln!(
            statements,
            "    Optimizations::enable(@mutable builder.optimizations, Optimization::{});",
            optimization.build_case_name()
        );
    }
    statements
}

pub fn every_validator_request() -> StageValidatorRequest {
    StageValidatorRequest::from_exact_names(std::iter::empty::<&str>(), true)
        .expect("construct every-validator request")
}

pub fn build_with_every_validator(
    build_file: &Path,
    target_profile: TargetProfile,
    output_directory: &Path,
    rollback: Option<OptimizationRollback>,
    failure_context: &str,
) -> PathBuf {
    let mut request = ProjectBuildRequest::new(build_file.to_path_buf())
        .staged_build(true)
        .target(target_profile)
        .build_dir(output_directory);
    if let Some(optimization_rollback) = rollback {
        request.optimization_rollback = optimization_rollback;
    }
    request.stage_validators = every_validator_request();
    let built = build_project(&request).unwrap_or_else(|failure| {
        panic!(
            "{failure_context} ({}) build failed:\n{failure}",
            target_profile.target_name()
        )
    });
    built
        .single_target()
        .and_then(|target_result| target_result.executable_path.as_deref())
        .expect("published native executable")
        .to_path_buf()
}

pub fn run_executable_capture_stdout(
    executable_path: &Path,
    working_directory: &Path,
    case_label: &str,
    require_empty_stderr: bool,
) -> String {
    let output = Command::new(executable_path)
        .current_dir(working_directory)
        .stdin(Stdio::null())
        .output()
        .unwrap_or_else(|error| {
            panic!(
                "{case_label}: failed to execute {}: {error}",
                executable_path.display()
            )
        });
    assert!(
        output.status.success(),
        "{case_label}: native binary exited {:?}:\nstderr:\n{}",
        output.status.code(),
        String::from_utf8_lossy(&output.stderr),
    );
    if require_empty_stderr {
        assert!(
            output.stderr.is_empty(),
            "{case_label}: unexpected stderr: {}",
            String::from_utf8_lossy(&output.stderr),
        );
    }
    String::from_utf8(output.stdout).expect("native stdout utf8")
}

/// Deterministic SplitMix64 generator for reproducible stress-fuzzer seeds.
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    pub fn from_seed(seed: u64) -> Self {
        Self {
            state: seed.wrapping_add(0x9E37_79B9_7F4A_7C15),
        }
    }

    pub fn new(family_tag: u64, seed_index: usize) -> Self {
        let initial = family_tag.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(
            (seed_index as u64)
                .wrapping_add(1)
                .wrapping_mul(0xBF58_476D_1CE4_E5B9),
        );
        Self { state: initial }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut mixed = self.state;
        mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        mixed ^ (mixed >> 31)
    }

    pub fn range_usize(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }

    pub fn range_u64(&mut self, low: u64, high_inclusive: u64) -> u64 {
        debug_assert!(low <= high_inclusive);
        low + (self.next_u64() % (high_inclusive - low + 1))
    }

    pub fn range_i32(&mut self, low: i32, high_inclusive: i32) -> i32 {
        debug_assert!(low <= high_inclusive);
        let span = (high_inclusive as i64 - low as i64 + 1) as u64;
        (low as i64 + (self.next_u64() % span) as i64) as i32
    }

    pub fn odd_u64(&mut self, low: u64, high_inclusive: u64) -> u64 {
        self.range_u64(low, high_inclusive) | 1
    }
}
