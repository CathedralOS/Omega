// PreparedAllocationSession allocates and frames each optimized function.
// After workers join, the session publishes the physical program and any
// retained allocation and machine evidence needed for independent audits.

//! Internal frame planning and physical projection modules are private:
//! ```compile_fail,E0603
//! use selected_instructions_to_bound_framed_machine::frame_protocol::PlannedTargetFrameProtocols;
//! ```
//! ```compile_fail,E0603
//! use selected_instructions_to_bound_framed_machine::boundary_settlements;
//! ```
//! ```compile_fail,E0603
//! use selected_instructions_to_bound_framed_machine::call_origins;
//! ```
//! ```compile_fail,E0603
//! use selected_instructions_to_bound_framed_machine::foreign_call_plans;
//! ```
//! ```compile_fail,E0603
//! use selected_instructions_to_bound_framed_machine::image_origins;
//! ```
//! ```compile_fail,E0603
//! use selected_instructions_to_bound_framed_machine::instruction_roster;
//! ```
//! ```compile_fail,E0603
//! use selected_instructions_to_bound_framed_machine::internal_call_plans;
//! ```
//! ```compile_fail,E0603
//! use selected_instructions_to_bound_framed_machine::physical_facts;
//! ```
//! ```compile_fail,E0603
//! use selected_instructions_to_bound_framed_machine::stack_demand;
//! ```

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

#[path = "src/register_mask.rs"]
mod register_mask;

#[macro_use]
extern crate selected_instruction_analyses;

#[path = "src/spill_cost.rs"]
mod spill_cost;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FrameRecipeOrigin(());

#[path = "src/allocation/mod.rs"]
mod allocation;
#[path = "src/frame_planning/assembly_returns.rs"]
mod assembly_returns;
#[path = "src/frame_planning/body_cpu.rs"]
pub mod body_cpu;
#[path = "src/frame_planning/origins/boundary_settlements/boundary_settlements.rs"]
mod boundary_settlements;
#[path = "src/frame_planning/origins/call_origins/call_origins.rs"]
mod call_origins;
#[path = "src/frame_planning/foreign_call_plans/foreign_call_plans.rs"]
mod foreign_call_plans;
#[path = "src/frame_planning/frame_layout/frame_layout.rs"]
mod frame_layout;
#[path = "src/frame_planning/frame_protocol/frame_protocol.rs"]
mod frame_protocol;
#[path = "src/frame_planning/origins/image_origins.rs"]
mod image_origins;
#[path = "src/frame_planning/instruction_roster/mod.rs"]
mod instruction_roster;
#[path = "src/frame_planning/internal_call_plans/internal_call_plans.rs"]
mod internal_call_plans;
#[path = "src/frame_planning/physical_facts.rs"]
mod physical_facts;
#[path = "src/post_allocation/mod.rs"]
mod post_allocation;
#[path = "src/frame_planning/stack_demand/mod.rs"]
mod stack_demand;
#[path = "src/streaming.rs"]
pub mod streaming;

pub use allocation::{
    PostAllocationInvariantError, RetainedAllocation, verify_frame_layout_disjointness,
    verify_post_allocation_invariants, verify_spill_reload_not_clobbered,
};
pub use allocation::{ScalarHome, assign_scalar_homes, assign_scalar_homes_for_class};
pub use frame_layout::{Riscv64Frame, ScalarFrame, plan_riscv64_frame_extended, plan_scalar_frame};
pub use instruction_roster::SelectedInstructionRoster;
pub use post_allocation::{
    OptimizedPostAllocationMachinePipelineError, RetainedPostAllocationMachine,
};
pub use selected_instruction_analyses::live_ranges::compute::scalar::{
    ScalarBlock, ScalarInstruction,
};

use crate::allocation::{
    OptimizedFixedPrecoloredSegmentHomeCustodyError, OptimizedFixedViewCopyCustodyError,
    OptimizedRegisterHomeCustodyError, OptimizedSelectedReanalysisError,
};
use allocation::AllocationAdmissionError;

use frame_admission::frame_layout::{
    NonAuthoritativeCalleeSaveStorageError, TargetFrameLayoutError,
};
use frame_admission::frame_protocol::TargetFrameProtocolEncodingError;

use post_allocation_machine::PostAllocationMachineProgram;
use selected_instruction_analyses::{
    AllocationRecoveryRuleCatalogError, OptimizedAllocationLegalityCustodyError,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PhysicalFrameError {
    CalleeSaveStorage(NonAuthoritativeCalleeSaveStorageError),
    FrameLayout(TargetFrameLayoutError),
    FrameProtocol(TargetFrameProtocolEncodingError),
}
diagnostics::failed_display!(PhysicalFrameError, "physical frame planning failed");
impl std::error::Error for PhysicalFrameError {}

pub type PhysicalFrameProgram =
    physical_recipes::frame_protocol::PhysicalFrameProgram<FrameRecipeOrigin>;

/// Derive the physical-instruction emission facts committed for a framed body
/// before encoding.
pub struct PhysicalEmissionFactsCapture<'a> {
    pub frame: &'a PhysicalFrameProgram,
    pub installations: &'a installation_admission::PlannedInstallationResources,
    pub semantic: &'a target_vocabulary::publication::EmissionProgramFacts,
}

impl PhysicalEmissionFactsCapture<'_> {
    pub fn capture(self) -> Result<physical_program::PhysicalEmissionFacts, &'static str> {
        physical_facts::for_emission(self.frame, self.installations, self.semantic)
    }
}

/// Reconstruct and compare physical-instruction projections against retained
/// emission facts and published object records during explicit replay audits.
pub struct PhysicalEmissionFactsAudit<'a> {
    pub program: &'a PostAllocationMachineProgram,
    pub layout: &'a machine_code::TargetFrameLayoutPlan,
    pub semantic: &'a target_vocabulary::publication::EmissionProgramFacts,
    pub physical: &'a physical_program::PhysicalEmissionFacts,
    pub artifact_calls: &'a machine_code::call_origins::PhysicalCallOrigins,
    pub artifact_foreign: &'a machine_code::foreign_call_plans::PhysicalForeignCallPlans,
}

impl PhysicalEmissionFactsAudit<'_> {
    pub fn verify(self) -> Result<(), &'static str> {
        physical_facts::verify_emission_facts(
            self.program,
            self.layout,
            self.semantic,
            self.physical,
            self.artifact_calls,
            self.artifact_foreign,
        )
    }
}

/// Project physical call-graph stack demand rooted at an independent entry machine.
pub struct EntryStackProgramPlanning<'a> {
    pub frame: &'a PhysicalFrameProgram,
    pub entry: semantic_vocabulary::MachineId,
}

impl EntryStackProgramPlanning<'_> {
    pub fn plan(self) -> Result<machine_code::physical_stack::PhysicalStackProgram, &'static str> {
        stack_demand::plan_physical_stack_program_for_entry(self.frame, self.entry)
    }
}

/// Physical projection helpers exposed only for downstream emission unit tests.
#[cfg(feature = "test-support")]
pub mod test_support {
    pub use crate::image_origins::capture as capture_image_origins;
    pub use crate::physical_facts::port_writes_for_function;
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RegisterAllocationError {
    RecoveryCatalog(AllocationRecoveryRuleCatalogError),
    FixedSegments(OptimizedFixedPrecoloredSegmentHomeCustodyError),
    FixedViewCopies(OptimizedFixedViewCopyCustodyError),
    FixedViewHomes(crate::allocation::OptimizedPostCopyRegisterHomeCustodyError),
    Reanalysis(OptimizedSelectedReanalysisError),
    Rematerialization(crate::allocation::OptimizedActiveResidentRematerializationError),
    RuntimeSpill(crate::allocation::RuntimeSpillAllocationError),
    Legality(OptimizedAllocationLegalityCustodyError),
    Homes(OptimizedRegisterHomeCustodyError),
    Admission(AllocationAdmissionError),
    PostAllocationMachine(OptimizedPostAllocationMachinePipelineError),
    Frame(PhysicalFrameError),
}

/// Mandatory post-allocation / pre-emission data-oblivious timing verifier.
///
/// Runs unconditionally (even under `disable_all` and without `--validator`)
/// whenever a function carries live secret registers or explicit AArch64 timing
/// instructions, checking every instruction and terminator against the target's
/// admitted DIT/DOIT rules, enforcing independent AArch64 `Feature::Dit` and
/// `Feature::Sb` policies, and failing closed on any target without an admitted
/// timing model.
pub fn verify_selected_function_data_oblivious(
    architecture: target::Architecture,
    function: &selected_instructions::SelectedFunction,
) -> Result<(), RegisterAllocationError> {
    let default_aarch64 = if architecture == target::Architecture::Aarch64 {
        target::Aarch64FeatureSet::from_slice(&[
            target::Aarch64TargetFeature::Dit,
            target::Aarch64TargetFeature::Sb,
        ])
    } else {
        target::Aarch64FeatureSet::EMPTY
    };
    let _ = verify_selected_function_data_oblivious_with_context(
        architecture,
        default_aarch64,
        target::Aarch64FeatureSet::EMPTY,
        false,
        function,
    )?;
    Ok(())
}

/// Mandatory data-oblivious timing verifier returning `Ok(true)` when the
/// compiler must establish and restore an automatic AArch64 `PSTATE.DIT` + `sb`
/// frame interval around `function`.
///
/// Runs unconditionally on every function that EITHER carries live secret
/// registers OR emits explicit checked timing-state operations (`mrs Xt, DIT`,
/// `msr DIT, #1`, `msr DIT, Xt`, `sb`), even with zero secret registers.
pub fn verify_selected_function_data_oblivious_with_features(
    architecture: target::Architecture,
    aarch64_features: target::Aarch64FeatureSet,
    aarch64_disabled_features: target::Aarch64FeatureSet,
    function: &selected_instructions::SelectedFunction,
) -> Result<bool, RegisterAllocationError> {
    verify_selected_function_data_oblivious_with_context(
        architecture,
        aarch64_features,
        aarch64_disabled_features,
        false,
        function,
    )
}

/// Mandatory data-oblivious timing verifier with explicit `TimingFeatureEvidence`
/// (enforcing both AArch64 independent `Dit`/`Sb` availability and x86-64 DOITM
/// or unconditional processor-model evidence without any blanket x86 exception).
pub fn verify_selected_function_data_oblivious_with_timing_evidence(
    architecture: target::Architecture,
    evidence: target::TimingFeatureEvidence,
    is_exact_control_entry: bool,
    function: &selected_instructions::SelectedFunction,
) -> Result<bool, RegisterAllocationError> {
    if architecture == target::Architecture::X86_64 && function.payloads.has_secret_registers() {
        target_x86_64::verify_x86_64_doit_function_with_evidence(function, evidence).map_err(
            |violation| {
                RegisterAllocationError::Admission(
                    AllocationAdmissionError::DataObliviousTimingViolation {
                        machine: function.machine,
                        instruction: Some(violation.instruction),
                        kind: violation.kind,
                        detail: violation.detail,
                    },
                )
            },
        )?;
        return Ok(false);
    }
    let mut aarch64_features = target::Aarch64FeatureSet::EMPTY;
    if evidence.can_access_aarch64_dit() {
        aarch64_features = aarch64_features.with(target::Aarch64TargetFeature::Dit);
    }
    if evidence.can_execute_aarch64_sb() {
        aarch64_features = aarch64_features.with(target::Aarch64TargetFeature::Sb);
    }
    verify_selected_function_data_oblivious_with_context(
        architecture,
        aarch64_features,
        target::Aarch64FeatureSet::EMPTY,
        is_exact_control_entry,
        function,
    )
}

/// Mandatory data-oblivious timing verifier taking full target feature policies
/// and exact-control entry status (`assembly_hardware_entry.is_some()`).
///
/// Enforces:
/// - Independent AArch64 `Feature::Dit` and `Feature::Sb` availability:
///   - `Disabled` on either feature fails closed (`MissingTimingFeature`).
///   - Unguarded `Runtime` (neither `Guaranteed` nor proved at function entry
///     via `requires |arm|::cpu_supports(Dit)` + `requires |arm|::cpu_supports(Sb)`)
///     fails closed (`MissingTimingFeature`) — never silently runs unprotected.
///   - Partial `Dit`-only or `Sb`-only guarantees fail closed (`MissingTimingFeature`).
/// - Self-covered authored checked/verbatim assembly: when authored `mrs`/`msr
///   DIT, #1`/`sb`...`msr DIT, Xt` covers every secret operation cleanly, returns
///   `Ok(false)` so the backend avoids redundant prologue/epilogue transitions
///   and preserves exact `verbatim` instruction sequences.
/// - Exact-control hardware entries (`is_exact_control_entry == true`): reject
///   uncovered secret operations fail-closed (`UnprotectedTimingState`) since
///   surrounding compiler prologues/epilogues are forbidden.
pub fn verify_selected_function_data_oblivious_with_context(
    architecture: target::Architecture,
    aarch64_features: target::Aarch64FeatureSet,
    aarch64_disabled_features: target::Aarch64FeatureSet,
    is_exact_control_entry: bool,
    function: &selected_instructions::SelectedFunction,
) -> Result<bool, RegisterAllocationError> {
    let (has_explicit_dit, has_explicit_sb) = scan_explicit_aarch64_timing_ops(function);
    let has_explicit_timing = has_explicit_dit || has_explicit_sb;
    let has_secret_registers = function.payloads.has_secret_registers();

    if !has_secret_registers && !has_explicit_timing {
        return Ok(false);
    }

    if has_explicit_timing {
        if architecture != target::Architecture::Aarch64 {
            return Err(RegisterAllocationError::Admission(
                AllocationAdmissionError::DataObliviousTimingViolation {
                    machine: function.machine,
                    instruction: None,
                    kind: target::SecretTimingViolationKind::UnsupportedTargetArchitecture(
                        architecture,
                    ),
                    detail: "AArch64 DIT/SB timing-state instructions are only valid on AArch64",
                },
            ));
        }
        if has_explicit_dit && aarch64_disabled_features.contains(target::Aarch64TargetFeature::Dit)
        {
            return Err(RegisterAllocationError::Admission(
                AllocationAdmissionError::DataObliviousTimingViolation {
                    machine: function.machine,
                    instruction: None,
                    kind: target::SecretTimingViolationKind::MissingTimingFeature,
                    detail: "AArch64 `Feature::Dit` is disabled by target policy",
                },
            ));
        }
        if has_explicit_sb && aarch64_disabled_features.contains(target::Aarch64TargetFeature::Sb) {
            return Err(RegisterAllocationError::Admission(
                AllocationAdmissionError::DataObliviousTimingViolation {
                    machine: function.machine,
                    instruction: None,
                    kind: target::SecretTimingViolationKind::MissingTimingFeature,
                    detail: "AArch64 `Feature::Sb` is disabled by target policy",
                },
            ));
        }
    }

    if !has_secret_registers {
        verify_selected_function_explicit_timing_state(function, aarch64_features, false)?;
        return Ok(false);
    }

    match target::DataObliviousTimingModel::for_architecture(architecture) {
        target::DataObliviousTimingModel::X86_64Doit => {
            target_x86_64::verify_x86_64_doit_function(function).map_err(|violation| {
                RegisterAllocationError::Admission(
                    AllocationAdmissionError::DataObliviousTimingViolation {
                        machine: function.machine,
                        instruction: Some(violation.instruction),
                        kind: violation.kind,
                        detail: violation.detail,
                    },
                )
            })?;
            Ok(false)
        }
        target::DataObliviousTimingModel::Aarch64Dit => {
            target_aarch64::verify_aarch64_dit_function(function).map_err(|violation| {
                RegisterAllocationError::Admission(
                    AllocationAdmissionError::DataObliviousTimingViolation {
                        machine: function.machine,
                        instruction: Some(violation.instruction),
                        kind: violation.kind,
                        detail: violation.detail,
                    },
                )
            })?;
            let dit_disabled =
                aarch64_disabled_features.contains(target::Aarch64TargetFeature::Dit);
            let sb_disabled = aarch64_disabled_features.contains(target::Aarch64TargetFeature::Sb);
            if dit_disabled || sb_disabled {
                return Err(RegisterAllocationError::Admission(
                    AllocationAdmissionError::DataObliviousTimingViolation {
                        machine: function.machine,
                        instruction: None,
                        kind: target::SecretTimingViolationKind::MissingTimingFeature,
                        detail: if dit_disabled {
                            "AArch64 `Feature::Dit` is disabled by target policy and cannot supply DIT timing protection"
                        } else {
                            "AArch64 `Feature::Sb` is disabled by target policy and cannot supply DIT synchronization"
                        },
                    },
                ));
            }
            let effective_features =
                aarch64_features.union(function.payloads.entry_aarch64_features);
            let has_dit = effective_features.contains(target::Aarch64TargetFeature::Dit);
            let has_sb = effective_features.contains(target::Aarch64TargetFeature::Sb);
            if has_explicit_timing {
                // First check whether authored `mrs`/`msr DIT, #1`/`sb`...`msr DIT, Xt`
                // completely covers every secret operation on its own (avoiding
                // redundant compiler prologue/epilogue transitions and preserving
                // exact `verbatim` / exact-control entry bodies).
                match verify_selected_function_explicit_timing_state(
                    function,
                    effective_features,
                    false,
                ) {
                    Ok(()) => {
                        if !has_dit || !has_sb {
                            return Err(RegisterAllocationError::Admission(
                                AllocationAdmissionError::DataObliviousTimingViolation {
                                    machine: function.machine,
                                    instruction: None,
                                    kind: target::SecretTimingViolationKind::MissingTimingFeature,
                                    detail: "AArch64 DIT timing protection requires both `Feature::Dit` and `Feature::Sb` to be guaranteed or runtime-guarded at entry",
                                },
                            ));
                        }
                        return Ok(false);
                    }
                    Err(err) => {
                        if is_exact_control_entry || !(has_dit && has_sb) {
                            return Err(err);
                        }
                        // Otherwise verify that authored timing operations remain
                        // sound when nested inside the compiler-owned automatic
                        // prologue/epilogue DIT interval.
                        verify_selected_function_explicit_timing_state(
                            function,
                            effective_features,
                            true,
                        )?;
                    }
                }
            }
            if is_exact_control_entry {
                return Err(RegisterAllocationError::Admission(
                    AllocationAdmissionError::DataObliviousTimingViolation {
                        machine: function.machine,
                        instruction: None,
                        kind: target::SecretTimingViolationKind::UnprotectedTimingState,
                        detail: "exact-control hardware entry with secret operands cannot receive a compiler DIT prologue/epilogue and lacks authored DIT+SB coverage",
                    },
                ));
            }
            if !has_dit || !has_sb {
                return Err(RegisterAllocationError::Admission(
                    AllocationAdmissionError::DataObliviousTimingViolation {
                        machine: function.machine,
                        instruction: None,
                        kind: target::SecretTimingViolationKind::MissingTimingFeature,
                        detail: if has_dit && !has_sb {
                            "AArch64 DIT timing protection requires `Feature::Sb` to be admitted independently alongside `Feature::Dit`"
                        } else if !has_dit && has_sb {
                            "AArch64 DIT timing protection requires `Feature::Dit` to be admitted independently alongside `Feature::Sb`"
                        } else {
                            "AArch64 secret operations require both `Feature::Dit` and `Feature::Sb` to be `Guaranteed` in Build or proved at entry via `requires |arm|::cpu_supports(...)` (unguarded `Runtime` fails closed)"
                        },
                    },
                ));
            }
            // Opaque calls lacking a timing-preservation contract must close and
            // re-establish the automatic AArch64 DIT interval around the call.
            // Standard AAPCS64 import/fixed-activation `bl #0` calls clobber
            // `x9`/`x16`, so `03_emit` automatically wraps them with
            // `ldr x9, [sp, #slot]; msr DIT, x9` before `bl #0` and a fresh
            // `mrs x9, DIT; str x9, [sp, #slot]; msr DIT, #1; sb` afterward
            // (checked by `verify_final_aarch64_timing_state`). Direct `svc #0`
            // syscalls (which do not clobber `x9`/`x16`) and table-dispatch
            // calls remain refused fail-closed here.
            for block in &function.blocks {
                for instruction in &block.instructions {
                    if let selected_instructions::SelectedInstructionKind::NormalizedForeignCall {
                        ordinal,
                        ..
                    } = instruction.kind
                    {
                        let wrapped_by_emit = function
                            .normalized_foreign_calls
                            .get(ordinal as usize)
                            .is_some_and(|record| {
                                if record.instruction != instruction.id
                                    || record.call.binding.system_call().is_some()
                                    || record.call.binding.table_dispatch().is_some()
                                {
                                    return false;
                                }
                                let call_plan = &record.call.binding.boundary_entry_plan.call;
                                let scratch_x9 = calling_conventions::MachineRegister::Aarch64X(9);
                                let scratch_x16 =
                                    calling_conventions::MachineRegister::Aarch64X(16);
                                let clobbers_scratch =
                                    call_plan.ordinary_clobbers.contains(scratch_x9)
                                        && call_plan.ordinary_clobbers.contains(scratch_x16);
                                let touches_scratch =
                                    |placement: &calling_conventions::ValuePlacement| {
                                        placement.locations.iter().any(|location| {
                                            matches!(
                                                location.direct_register(),
                                                Some(reg) if reg == scratch_x9 || reg == scratch_x16
                                            )
                                        })
                                    };
                                clobbers_scratch
                                    && !call_plan.parameters.iter().any(touches_scratch)
                                    && !call_plan.result.as_ref().is_some_and(touches_scratch)
                            });
                        if !wrapped_by_emit {
                            return Err(RegisterAllocationError::Admission(
                                AllocationAdmissionError::DataObliviousTimingViolation {
                                    machine: function.machine,
                                    instruction: Some(instruction.id),
                                    kind: target::SecretTimingViolationKind::UnrestoredTimingState,
                                    detail: "opaque foreign/runtime call cannot execute inside an open AArch64 DIT timing interval without closing and re-establishing protection",
                                },
                            ));
                        }
                    }
                }
            }
            Ok(true)
        }
        target::DataObliviousTimingModel::Unsupported => {
            let kind =
                target::SecretTimingViolationKind::UnsupportedTargetArchitecture(architecture);
            Err(RegisterAllocationError::Admission(
                AllocationAdmissionError::DataObliviousTimingViolation {
                    machine: function.machine,
                    instruction: None,
                    kind,
                    detail: kind.summary(),
                },
            ))
        }
    }
}

fn scan_explicit_aarch64_timing_ops(
    function: &selected_instructions::SelectedFunction,
) -> (bool, bool) {
    let mut has_dit = false;
    let mut has_sb = false;
    for block in &function.blocks {
        for instruction in &block.instructions {
            if let selected_instructions::SelectedInstructionKind::RegisterAccess { operation } =
                instruction.kind
            {
                if matches!(
                    operation,
                    selected_instructions::RegisterOperation::Aarch64ReadDit
                        | selected_instructions::RegisterOperation::Aarch64EnableDit
                        | selected_instructions::RegisterOperation::Aarch64RestoreDit
                ) {
                    has_dit = true;
                } else if matches!(
                    operation,
                    selected_instructions::RegisterOperation::Aarch64SpeculationBarrier
                ) {
                    has_sb = true;
                }
            }
        }
    }
    (has_dit, has_sb)
}

fn verify_selected_function_explicit_timing_state(
    function: &selected_instructions::SelectedFunction,
    aarch64_features: target::Aarch64FeatureSet,
    inherited_protection: bool,
) -> Result<(), RegisterAllocationError> {
    use register_model::RegisterOperandAccess;
    use selected_instructions::{RegisterOperation, SelectedInstructionKind, SelectedTerminator};
    use std::collections::{BTreeMap, VecDeque};
    use target::{SaveCarrier, TimingFeatureEvidence, TimingStateEvent, TimingStateTracker};

    if function.blocks.is_empty() {
        return Ok(());
    }

    let block_index_by_id: BTreeMap<selected_instructions::SelectedBlockId, usize> = function
        .blocks
        .iter()
        .enumerate()
        .map(|(idx, block)| (block.id, idx))
        .collect();

    // Runtime-guarded `cpu_supports` paths are checked by Chi/Psi; in the CFG tracker,
    // admit evidence for explicitly authored `mrs`/`msr`/`sb` instructions so we verify
    // save/enable/synchronize/restore/join/exit discipline uniformly on both Guaranteed
    // and Runtime-guarded builds (Disabled is already rejected above).
    let _ = aarch64_features;
    let evidence = TimingFeatureEvidence::aarch64_full();

    let map_violation = |instruction: Option<selected_instructions::SelectedInstructionId>,
                         err: target::TimingStateError| {
        RegisterAllocationError::Admission(AllocationAdmissionError::DataObliviousTimingViolation {
            machine: function.machine,
            instruction,
            kind: err.kind,
            detail: err.detail,
        })
    };

    // Track both `TimingStateTracker` AND the exact `SaveCarrier` holding each live save
    // so `EnableFromSave` picks the latest unread save carrier deterministically,
    // including across stack spills (`Store64` / `Load64Frame`).
    #[derive(Clone, PartialEq, Eq)]
    struct BlockTimingState {
        tracker: TimingStateTracker,
        live_save_carriers: Vec<SaveCarrier>,
    }

    let vreg_carrier = |vreg: selected_instructions::VirtualRegisterId| -> Option<u16> {
        u16::try_from(vreg.0).ok()
    };
    let mut spill_slots: Vec<(selected_instructions::SelectedFrameSlot, u32)> = Vec::new();
    let mut intern_spill_slot =
        |slot: selected_instructions::SelectedFrameSlot, byte_offset: u32| -> SaveCarrier {
            if let Some(pos) = spill_slots
                .iter()
                .position(|&(s, off)| s == slot && off == byte_offset)
            {
                SaveCarrier::FrameSlot(pos as u32)
            } else {
                let pos = spill_slots.len() as u32;
                spill_slots.push((slot, byte_offset));
                SaveCarrier::FrameSlot(pos)
            }
        };
    let has_secrets = function.payloads.has_secret_registers();
    let inst_touches_secret = |instruction: &selected_instructions::SelectedInstruction| -> bool {
        has_secrets
            && instruction
                .operands
                .iter()
                .any(|op| function.payloads.is_secret_register(op.virtual_register))
    };

    let mut entry_states: Vec<Option<BlockTimingState>> = vec![None; function.blocks.len()];
    entry_states[0] = Some(BlockTimingState {
        tracker: TimingStateTracker::new(
            target::Architecture::Aarch64,
            evidence,
            inherited_protection,
        ),
        live_save_carriers: Vec::new(),
    });
    let mut worklist = VecDeque::new();
    worklist.push_back(0usize);

    while let Some(block_idx) = worklist.pop_front() {
        let mut state = entry_states[block_idx]
            .clone()
            .expect("queued block has entry timing state");
        let block = &function.blocks[block_idx];
        let mut cpu_probe_vregs = [u16::MAX; 16];
        let mut cpu_probe_len = 0usize;

        for instruction in &block.instructions {
            if matches!(
                instruction.kind,
                SelectedInstructionKind::RegisterAccess {
                    operation: RegisterOperation::Aarch64ReadDit,
                }
            ) {
                if let Some(dst_vreg) = instruction
                    .operands
                    .iter()
                    .find(|op| op.access.writes())
                    .and_then(|op| vreg_carrier(op.virtual_register))
                {
                    let carrier = SaveCarrier::Register(dst_vreg);
                    state
                        .tracker
                        .apply(TimingStateEvent::ReadState { dest: carrier })
                        .map_err(|err| map_violation(Some(instruction.id), err))?;
                    state.live_save_carriers.retain(|&c| c != carrier);
                    state.live_save_carriers.push(carrier);
                }
            } else if matches!(
                instruction.kind,
                SelectedInstructionKind::RegisterAccess {
                    operation: RegisterOperation::Aarch64EnableDit,
                }
            ) {
                let save_carrier = state.live_save_carriers.last().copied().ok_or_else(|| {
                    RegisterAllocationError::Admission(
                        AllocationAdmissionError::DataObliviousTimingViolation {
                            machine: function.machine,
                            instruction: Some(instruction.id),
                            kind: target::SecretTimingViolationKind::InvalidTimingRestore,
                            detail: "AArch64 `msr DIT, #1` requires a live saved DIT register from `mrs Xt, DIT`",
                        },
                    )
                })?;
                state
                    .tracker
                    .apply(TimingStateEvent::EnableFromSave {
                        save_source: save_carrier,
                    })
                    .map_err(|err| map_violation(Some(instruction.id), err))?;
            } else if matches!(
                instruction.kind,
                SelectedInstructionKind::RegisterAccess {
                    operation: RegisterOperation::Aarch64SpeculationBarrier,
                }
            ) {
                state
                    .tracker
                    .apply(TimingStateEvent::Synchronize)
                    .map_err(|err| map_violation(Some(instruction.id), err))?;
            } else if matches!(
                instruction.kind,
                SelectedInstructionKind::RegisterAccess {
                    operation: RegisterOperation::Aarch64RestoreDit,
                }
            ) {
                let src_vreg = instruction
                    .operands
                    .iter()
                    .find(|op| op.access.reads())
                    .and_then(|op| vreg_carrier(op.virtual_register))
                    .ok_or_else(|| {
                        RegisterAllocationError::Admission(
                            AllocationAdmissionError::DataObliviousTimingViolation {
                                machine: function.machine,
                                instruction: Some(instruction.id),
                                kind: target::SecretTimingViolationKind::InvalidTimingRestore,
                                detail: "AArch64 `msr DIT, Xt` is missing its source register",
                            },
                        )
                    })?;
                let carrier = SaveCarrier::Register(src_vreg);
                let consumed_id = state.tracker.live_save_at(carrier);
                state
                    .tracker
                    .apply(TimingStateEvent::RestoreFromSave {
                        save_source: carrier,
                    })
                    .map_err(|err| map_violation(Some(instruction.id), err))?;
                if let Some(save_id) = consumed_id {
                    state
                        .live_save_carriers
                        .retain(|&c| state.tracker.live_save_at(c) != Some(save_id));
                }
                state.live_save_carriers.retain(|&c| c != carrier);
            } else if matches!(instruction.kind, SelectedInstructionKind::CopyI64) {
                if inst_touches_secret(instruction) {
                    state
                        .tracker
                        .apply(TimingStateEvent::RequireProtectedUse)
                        .map_err(|err| map_violation(Some(instruction.id), err))?;
                }
                let src = instruction
                    .operands
                    .iter()
                    .find(|op| op.access == RegisterOperandAccess::Use)
                    .and_then(|op| vreg_carrier(op.virtual_register));
                let dst = instruction
                    .operands
                    .iter()
                    .find(|op| op.access == RegisterOperandAccess::Def)
                    .and_then(|op| vreg_carrier(op.virtual_register));
                if let (Some(src), Some(dst)) = (src, dst) {
                    let src_c = SaveCarrier::Register(src);
                    let dst_c = SaveCarrier::Register(dst);
                    if state.tracker.live_save_at(src_c).is_some() {
                        state
                            .tracker
                            .apply(TimingStateEvent::MoveSave {
                                src: src_c,
                                dst: dst_c,
                            })
                            .map_err(|err| map_violation(Some(instruction.id), err))?;
                        state.live_save_carriers.retain(|&c| c != dst_c);
                        state.live_save_carriers.push(dst_c);
                    } else {
                        state
                            .tracker
                            .apply(TimingStateEvent::OverwriteCarrier { dst: dst_c })
                            .map_err(|err| map_violation(Some(instruction.id), err))?;
                        state.live_save_carriers.retain(|&c| c != dst_c);
                    }
                }
            } else if let SelectedInstructionKind::Store64 { slot, byte_offset } = instruction.kind
            {
                if inst_touches_secret(instruction) {
                    state
                        .tracker
                        .apply(TimingStateEvent::RequireProtectedUse)
                        .map_err(|err| map_violation(Some(instruction.id), err))?;
                }
                let slot_carrier = intern_spill_slot(slot, byte_offset);
                let src = instruction
                    .operands
                    .iter()
                    .find(|op| op.access.reads())
                    .and_then(|op| vreg_carrier(op.virtual_register));
                if let Some(src) = src
                    && state
                        .tracker
                        .live_save_at(SaveCarrier::Register(src))
                        .is_some()
                {
                    state
                        .tracker
                        .apply(TimingStateEvent::MoveSave {
                            src: SaveCarrier::Register(src),
                            dst: slot_carrier,
                        })
                        .map_err(|err| map_violation(Some(instruction.id), err))?;
                    state.live_save_carriers.retain(|&c| c != slot_carrier);
                    state.live_save_carriers.push(slot_carrier);
                } else {
                    state
                        .tracker
                        .apply(TimingStateEvent::OverwriteCarrier { dst: slot_carrier })
                        .map_err(|err| map_violation(Some(instruction.id), err))?;
                    state.live_save_carriers.retain(|&c| c != slot_carrier);
                }
            } else if let SelectedInstructionKind::Load64Frame { slot, byte_offset } =
                instruction.kind
            {
                if inst_touches_secret(instruction) {
                    state
                        .tracker
                        .apply(TimingStateEvent::RequireProtectedUse)
                        .map_err(|err| map_violation(Some(instruction.id), err))?;
                }
                let slot_carrier = intern_spill_slot(slot, byte_offset);
                let dst = instruction
                    .operands
                    .iter()
                    .find(|op| op.access.writes())
                    .and_then(|op| vreg_carrier(op.virtual_register));
                if let Some(dst) = dst {
                    let dst_c = SaveCarrier::Register(dst);
                    if state.tracker.live_save_at(slot_carrier).is_some() {
                        state
                            .tracker
                            .apply(TimingStateEvent::MoveSave {
                                src: slot_carrier,
                                dst: dst_c,
                            })
                            .map_err(|err| map_violation(Some(instruction.id), err))?;
                        state.live_save_carriers.retain(|&c| c != dst_c);
                        state.live_save_carriers.push(dst_c);
                    } else {
                        state
                            .tracker
                            .apply(TimingStateEvent::OverwriteCarrier { dst: dst_c })
                            .map_err(|err| map_violation(Some(instruction.id), err))?;
                        state.live_save_carriers.retain(|&c| c != dst_c);
                    }
                }
            } else if matches!(
                instruction.kind,
                SelectedInstructionKind::NormalizedForeignCall { .. }
            ) {
                state
                    .tracker
                    .apply(TimingStateEvent::Call {
                        preserves_timing_state: false,
                    })
                    .map_err(|err| map_violation(Some(instruction.id), err))?;
            } else {
                if inst_touches_secret(instruction) {
                    state
                        .tracker
                        .apply(TimingStateEvent::RequireProtectedUse)
                        .map_err(|err| map_violation(Some(instruction.id), err))?;
                } else {
                    let is_cpu_probe = matches!(
                        instruction.kind,
                        SelectedInstructionKind::RegisterAccess {
                            operation: RegisterOperation::CpuFeatureProbe(_),
                        }
                    );
                    let mut has_reads = false;
                    let mut all_reads_are_probes = true;
                    for op in instruction.operands.iter() {
                        if op.access.reads() {
                            has_reads = true;
                            if !vreg_carrier(op.virtual_register)
                                .is_some_and(|v| cpu_probe_vregs[..cpu_probe_len].contains(&v))
                            {
                                all_reads_are_probes = false;
                            }
                        }
                    }
                    let is_probe_guard_op = is_cpu_probe || (has_reads && all_reads_are_probes);
                    if state
                        .tracker
                        .owned_intervals()
                        .last()
                        .is_some_and(|top| !top.synchronized)
                        && !is_probe_guard_op
                        && !matches!(
                            instruction.kind,
                            SelectedInstructionKind::MaterializeI64 { .. }
                                | SelectedInstructionKind::RegisterAccess {
                                    operation: RegisterOperation::CpuNop
                                        | RegisterOperation::CpuPause,
                                }
                        )
                    {
                        state
                            .tracker
                            .apply(TimingStateEvent::RequireProtectedUse)
                            .map_err(|err| map_violation(Some(instruction.id), err))?;
                    }
                    for op in instruction.operands.iter() {
                        if op.access.writes()
                            && let Some(dst) = vreg_carrier(op.virtual_register)
                        {
                            if is_probe_guard_op {
                                if !cpu_probe_vregs[..cpu_probe_len].contains(&dst)
                                    && cpu_probe_len < cpu_probe_vregs.len()
                                {
                                    cpu_probe_vregs[cpu_probe_len] = dst;
                                    cpu_probe_len += 1;
                                }
                            } else if let Some(pos) = cpu_probe_vregs[..cpu_probe_len]
                                .iter()
                                .position(|&v| v == dst)
                            {
                                cpu_probe_len -= 1;
                                cpu_probe_vregs[pos] = cpu_probe_vregs[cpu_probe_len];
                            }
                        }
                    }
                }
                for op in instruction.operands.iter() {
                    if op.access.writes()
                        && let Some(dst) = vreg_carrier(op.virtual_register)
                    {
                        let dst_c = SaveCarrier::Register(dst);
                        state
                            .tracker
                            .apply(TimingStateEvent::OverwriteCarrier { dst: dst_c })
                            .map_err(|err| map_violation(Some(instruction.id), err))?;
                        state.live_save_carriers.retain(|&c| c != dst_c);
                    }
                }
            }
        }

        let mut successors: Vec<&selected_instructions::SelectedSuccessor> = Vec::new();
        match &block.terminator {
            SelectedTerminator::Return { instruction, .. }
            | SelectedTerminator::TailCall { instruction, .. } => {
                state
                    .tracker
                    .apply(TimingStateEvent::NonTerminalExit)
                    .map_err(|err| map_violation(Some(instruction.id), err))?;
            }
            SelectedTerminator::Crash { instruction, .. }
            | SelectedTerminator::OperationTrap { instruction, .. }
            | SelectedTerminator::EliminateEmpty { instruction, .. }
            | SelectedTerminator::InvokeNoNormal { instruction, .. }
            | SelectedTerminator::OperationInvokeNoNormal { instruction, .. }
            | SelectedTerminator::HostedExitProcess { instruction, .. }
            | SelectedTerminator::PrivilegeExit { instruction, .. } => {
                state
                    .tracker
                    .apply(TimingStateEvent::TerminalExit)
                    .map_err(|err| map_violation(Some(instruction.id), err))?;
            }
            SelectedTerminator::Jump { successor, .. } => {
                successors.push(successor);
            }
            SelectedTerminator::ConditionalBranch {
                when_nonzero,
                when_zero,
                ..
            } => {
                successors.push(when_nonzero);
                successors.push(when_zero);
            }
            SelectedTerminator::ConditionalBranchZero {
                when_zero,
                when_nonzero,
                ..
            } => {
                successors.push(when_zero);
                successors.push(when_nonzero);
            }
            SelectedTerminator::ConditionalBranchU64LessThan {
                when_less,
                when_not_less,
                ..
            }
            | SelectedTerminator::ConditionalBranchI64LessThan {
                when_less,
                when_not_less,
                ..
            } => {
                successors.push(when_less);
                successors.push(when_not_less);
            }
            SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                when_not_less,
                when_less,
                ..
            }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                when_not_less,
                when_less,
                ..
            } => {
                successors.push(when_not_less);
                successors.push(when_less);
            }
            SelectedTerminator::ConditionalBranchU64LessOrEqual {
                when_less_or_equal,
                when_greater,
                ..
            } => {
                successors.push(when_less_or_equal);
                successors.push(when_greater);
            }
            SelectedTerminator::ConditionalBranchU64GreaterThan {
                when_greater,
                when_less_or_equal,
                ..
            } => {
                successors.push(when_greater);
                successors.push(when_less_or_equal);
            }
        }

        for succ in successors {
            let Some(&succ_idx) = block_index_by_id.get(&succ.block) else {
                continue;
            };
            let mut edge_state = state.clone();
            for binding in &succ.bindings {
                if let selected_instructions::SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                    && let (Some(src), Some(dst)) =
                        (vreg_carrier(argument), vreg_carrier(parameter))
                    && src != dst
                {
                    if edge_state
                        .tracker
                        .live_save_at(SaveCarrier::Register(src))
                        .is_some()
                    {
                        let src_c = SaveCarrier::Register(src);
                        let dst_c = SaveCarrier::Register(dst);
                        edge_state
                            .tracker
                            .apply(TimingStateEvent::MoveSave {
                                src: src_c,
                                dst: dst_c,
                            })
                            .map_err(|err| map_violation(None, err))?;
                        edge_state.live_save_carriers.retain(|&c| c != dst_c);
                        edge_state.live_save_carriers.push(dst_c);
                    } else {
                        let dst_c = SaveCarrier::Register(dst);
                        edge_state
                            .tracker
                            .apply(TimingStateEvent::OverwriteCarrier { dst: dst_c })
                            .map_err(|err| map_violation(None, err))?;
                        edge_state.live_save_carriers.retain(|&c| c != dst_c);
                    }
                }
            }
            if let Some(existing) = &mut entry_states[succ_idx] {
                let joined = existing
                    .tracker
                    .join(&edge_state.tracker)
                    .map_err(|err| map_violation(None, err))?;
                let mut joined_carriers = existing.live_save_carriers.clone();
                joined_carriers.retain(|c| edge_state.live_save_carriers.contains(c));
                let next_state = BlockTimingState {
                    tracker: joined,
                    live_save_carriers: joined_carriers,
                };
                if next_state != *existing {
                    *existing = next_state;
                    worklist.push_back(succ_idx);
                }
            } else {
                entry_states[succ_idx] = Some(edge_state);
                worklist.push_back(succ_idx);
            }
        }
    }
    Ok(())
}

impl RegisterAllocationError {
    /// The selected optimization that this target has no implementation of, when that is
    /// why staging failed.
    pub fn unimplemented_optimization(&self) -> Option<optimization_core::Optimization> {
        match self {
            Self::PostAllocationMachine(error) => error.unimplemented_optimization(),
            Self::RecoveryCatalog(_)
            | Self::FixedSegments(_)
            | Self::FixedViewCopies(_)
            | Self::FixedViewHomes(_)
            | Self::Reanalysis(_)
            | Self::Rematerialization(_)
            | Self::RuntimeSpill(_)
            | Self::Legality(_)
            | Self::Homes(_)
            | Self::Admission(_)
            | Self::Frame(_) => None,
        }
    }
}

failed_display!(RegisterAllocationError, "register allocation failed");

/// Release thread-local register-allocation caches retained on this thread.
pub fn purge_thread_local_scratch() {
    allocation::purge_thread_local_scratch();
}

#[cfg(test)]
mod data_oblivious_admission_tests {
    use super::*;
    use register_model::{RegisterClassId, RegisterConstraintKey, RegisterOperandAccess};
    use selected_instructions::{
        SelectI64Condition, SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunction,
        SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
        SelectedInstructionKind, SelectedInstructionProvenance, SelectedOperand, SelectedOperands,
        SelectedPayloads, SelectedTerminator, VirtualRegister, VirtualRegisterId,
        VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType, ValueId,
    };
    use std::sync::Arc;
    use target::{Architecture, SecretTimingViolationKind};

    fn u64_ty() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
    }

    fn make_inst(
        id: u32,
        kind: SelectedInstructionKind,
        operands: &[(u32, RegisterOperandAccess)],
    ) -> SelectedInstruction {
        let mut ops = SelectedOperands::default();
        for (index, &(reg, access)) in operands.iter().enumerate() {
            ops.push(SelectedOperand {
                operand: index as u16,
                virtual_register: VirtualRegisterId(reg),
                class: RegisterClassId(0),
                access,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            });
        }
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: RegisterConstraintKey::instruction(0),
            operands: ops,
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    fn make_secret_fn(instructions: Vec<SelectedInstruction>) -> SelectedFunction {
        let mut payloads = SelectedPayloads::default();
        payloads.mark_secret_register(VirtualRegisterId(0));
        payloads.mark_secret_register(VirtualRegisterId(1));
        let vregs = (0..4u32)
            .map(|raw| VirtualRegister {
                id: VirtualRegisterId(raw),
                scalar_type: u64_ty(),
                class: RegisterClassId(0),
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(u64::from(raw) + 1).unwrap(),
                    parameter_index: raw as usize,
                },
                definition_site: None,
                entry_fixed_view: None,
            })
            .collect();
        let block = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions,
            terminator: SelectedTerminator::Return {
                psi_return_edge: EdgeId::new(1).unwrap(),
                instruction: make_inst(100, SelectedInstructionKind::ReturnUnit, &[]),
            },
        };
        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads,
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vregs,
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![block].into(),
        }
    }

    #[test]
    fn mandatory_verifier_admits_x86_and_aarch64_and_rejects_unsupported_targets_and_secret_branches()
     {
        let safe_fn = make_secret_fn(vec![
            make_inst(
                1,
                SelectedInstructionKind::CompareI64,
                &[
                    (0, RegisterOperandAccess::Use),
                    (1, RegisterOperandAccess::Use),
                ],
            ),
            make_inst(
                2,
                SelectedInstructionKind::SelectI64 {
                    condition: SelectI64Condition::Equal,
                },
                &[
                    (0, RegisterOperandAccess::Use),
                    (1, RegisterOperandAccess::Use),
                    (2, RegisterOperandAccess::Def),
                ],
            ),
        ]);

        assert!(verify_selected_function_data_oblivious(Architecture::X86_64, &safe_fn).is_ok());
        assert!(verify_selected_function_data_oblivious(Architecture::Aarch64, &safe_fn).is_ok());

        for unsupported in [
            Architecture::Wasm32,
            Architecture::Wasm64,
            Architecture::Riscv64,
            Architecture::Alpha,
        ] {
            let err = verify_selected_function_data_oblivious(unsupported, &safe_fn)
                .expect_err("unsupported target must fail closed on live secret registers");
            assert!(
                matches!(
                    err,
                    RegisterAllocationError::Admission(
                        AllocationAdmissionError::DataObliviousTimingViolation {
                            kind: SecretTimingViolationKind::UnsupportedTargetArchitecture(arch),
                            ..
                        }
                    ) if arch == unsupported
                ),
                "unexpected error for {unsupported:?}: {err:?}"
            );
        }

        let bad_branch = make_secret_fn(vec![
            make_inst(
                1,
                SelectedInstructionKind::CompareI64Zero,
                &[(0, RegisterOperandAccess::Use)],
            ),
            make_inst(2, SelectedInstructionKind::ConditionalBranchNonZero, &[]),
        ]);
        for arch in [Architecture::X86_64, Architecture::Aarch64] {
            let err = verify_selected_function_data_oblivious(arch, &bad_branch)
                .expect_err("secret conditional branch must be rejected");
            assert!(
                matches!(
                    err,
                    RegisterAllocationError::Admission(
                        AllocationAdmissionError::DataObliviousTimingViolation {
                            kind: SecretTimingViolationKind::SecretControlFlow,
                            ..
                        }
                    )
                ),
                "unexpected error for {arch:?}: {err:?}"
            );
        }
    }

    #[test]
    fn runtime_policy_exact_control_x86_doitm_and_spilled_dit_save_rules() {
        let safe_fn = make_secret_fn(vec![make_inst(
            1,
            SelectedInstructionKind::BitwiseXorI64,
            &[
                (0, RegisterOperandAccess::Use),
                (1, RegisterOperandAccess::Use),
                (2, RegisterOperandAccess::Def),
            ],
        )]);

        // 1. Unguarded Runtime policy on AArch64 must fail closed (MissingTimingFeature).
        let unguarded_err = verify_selected_function_data_oblivious_with_context(
            Architecture::Aarch64,
            target::Aarch64FeatureSet::EMPTY,
            target::Aarch64FeatureSet::EMPTY,
            false,
            &safe_fn,
        )
        .expect_err("unguarded Runtime AArch64 secret function must fail closed");
        assert!(matches!(
            unguarded_err,
            RegisterAllocationError::Admission(
                AllocationAdmissionError::DataObliviousTimingViolation {
                    kind: SecretTimingViolationKind::MissingTimingFeature,
                    ..
                }
            )
        ));

        // 2. Runtime policy WITH entry-established `requires cpu_supports(Dit) && cpu_supports(Sb)`
        //    admits automatic DIT frame lowering (`Ok(true)`).
        let mut guarded_fn = safe_fn.clone();
        guarded_fn.payloads.entry_aarch64_features = target::Aarch64FeatureSet::from_slice(&[
            target::Aarch64TargetFeature::Dit,
            target::Aarch64TargetFeature::Sb,
        ]);
        assert!(
            verify_selected_function_data_oblivious_with_context(
                Architecture::Aarch64,
                target::Aarch64FeatureSet::EMPTY,
                target::Aarch64FeatureSet::EMPTY,
                false,
                &guarded_fn,
            )
            .expect("entry-guarded AArch64 secret function must admit automatic DIT")
        );

        // 3. Exact-control hardware entry without authored DIT+SB fails closed (`UnprotectedTimingState`).
        let exact_err = verify_selected_function_data_oblivious_with_context(
            Architecture::Aarch64,
            target::Aarch64FeatureSet::from_slice(&[
                target::Aarch64TargetFeature::Dit,
                target::Aarch64TargetFeature::Sb,
            ]),
            target::Aarch64FeatureSet::EMPTY,
            true,
            &safe_fn,
        )
        .expect_err("exact-control entry without authored DIT+SB must fail closed");
        assert!(matches!(
            exact_err,
            RegisterAllocationError::Admission(
                AllocationAdmissionError::DataObliviousTimingViolation {
                    kind: SecretTimingViolationKind::UnprotectedTimingState,
                    ..
                }
            )
        ));

        // 4. x86-64 DOITM evidence: missing evidence fails closed; DOITM or unconditional passes.
        let x86_missing = verify_selected_function_data_oblivious_with_timing_evidence(
            Architecture::X86_64,
            target::TimingFeatureEvidence::default(),
            false,
            &safe_fn,
        )
        .expect_err("x86-64 secret function without DOITM/unconditional evidence must fail closed");
        assert!(matches!(
            x86_missing,
            RegisterAllocationError::Admission(
                AllocationAdmissionError::DataObliviousTimingViolation {
                    kind: SecretTimingViolationKind::MissingTimingFeature,
                    ..
                }
            )
        ));
        assert!(
            verify_selected_function_data_oblivious_with_timing_evidence(
                Architecture::X86_64,
                target::TimingFeatureEvidence::x86_doitm_admitted(),
                false,
                &safe_fn,
            )
            .is_ok()
        );
        assert!(
            verify_selected_function_data_oblivious_with_timing_evidence(
                Architecture::X86_64,
                target::TimingFeatureEvidence::x86_unconditional(),
                false,
                &safe_fn,
            )
            .is_ok()
        );

        // 5. Self-covered authored DIT+SB with spilled save (`Store64` + `Load64Frame`)
        //    succeeds even on an exact-control entry and avoids redundant automatic frame (`Ok(false)`).
        let spill_slot = selected_instructions::SelectedFrameSlot::from(
            selected_instructions::FrameStorageSlotId::Local(
                selected_instructions::LocalStorageSlotId::Spill {
                    register: VirtualRegisterId(3),
                },
            ),
        );
        let self_covered_spilled = make_secret_fn(vec![
            make_inst(
                1,
                SelectedInstructionKind::RegisterAccess {
                    operation: selected_instructions::RegisterOperation::Aarch64ReadDit,
                },
                &[(3, RegisterOperandAccess::Def)],
            ),
            make_inst(
                2,
                SelectedInstructionKind::Store64 {
                    slot: spill_slot,
                    byte_offset: 0,
                },
                &[(3, RegisterOperandAccess::Use)],
            ),
            make_inst(
                3,
                SelectedInstructionKind::RegisterAccess {
                    operation: selected_instructions::RegisterOperation::Aarch64EnableDit,
                },
                &[],
            ),
            make_inst(
                4,
                SelectedInstructionKind::RegisterAccess {
                    operation: selected_instructions::RegisterOperation::Aarch64SpeculationBarrier,
                },
                &[],
            ),
            make_inst(
                5,
                SelectedInstructionKind::BitwiseXorI64,
                &[
                    (0, RegisterOperandAccess::Use),
                    (1, RegisterOperandAccess::Use),
                    (2, RegisterOperandAccess::Def),
                ],
            ),
            make_inst(
                6,
                SelectedInstructionKind::Load64Frame {
                    slot: spill_slot,
                    byte_offset: 0,
                },
                &[(3, RegisterOperandAccess::Def)],
            ),
            make_inst(
                7,
                SelectedInstructionKind::RegisterAccess {
                    operation: selected_instructions::RegisterOperation::Aarch64RestoreDit,
                },
                &[(3, RegisterOperandAccess::Use)],
            ),
        ]);
        assert!(
            !verify_selected_function_data_oblivious_with_context(
                Architecture::Aarch64,
                target::Aarch64FeatureSet::from_slice(&[
                    target::Aarch64TargetFeature::Dit,
                    target::Aarch64TargetFeature::Sb,
                ]),
                target::Aarch64FeatureSet::EMPTY,
                true,
                &self_covered_spilled,
            )
            .expect("self-covered spilled DIT+SB exact-control entry must succeed")
        );

        // 6. Authored DIT without `sb` before secret XOR fails closed (`UnsynchronizedTimingState`).
        let missing_sb = make_secret_fn(vec![
            make_inst(
                1,
                SelectedInstructionKind::RegisterAccess {
                    operation: selected_instructions::RegisterOperation::Aarch64ReadDit,
                },
                &[(3, RegisterOperandAccess::Def)],
            ),
            make_inst(
                2,
                SelectedInstructionKind::RegisterAccess {
                    operation: selected_instructions::RegisterOperation::Aarch64EnableDit,
                },
                &[],
            ),
            make_inst(
                3,
                SelectedInstructionKind::BitwiseXorI64,
                &[
                    (0, RegisterOperandAccess::Use),
                    (1, RegisterOperandAccess::Use),
                    (2, RegisterOperandAccess::Def),
                ],
            ),
            make_inst(
                4,
                SelectedInstructionKind::RegisterAccess {
                    operation: selected_instructions::RegisterOperation::Aarch64RestoreDit,
                },
                &[(3, RegisterOperandAccess::Use)],
            ),
        ]);
        let missing_sb_err = verify_selected_function_data_oblivious_with_context(
            Architecture::Aarch64,
            target::Aarch64FeatureSet::from_slice(&[
                target::Aarch64TargetFeature::Dit,
                target::Aarch64TargetFeature::Sb,
            ]),
            target::Aarch64FeatureSet::EMPTY,
            true,
            &missing_sb,
        )
        .expect_err("secret XOR before `sb` must fail closed");
        assert!(matches!(
            missing_sb_err,
            RegisterAllocationError::Admission(
                AllocationAdmissionError::DataObliviousTimingViolation {
                    kind: SecretTimingViolationKind::UnsynchronizedTimingState,
                    ..
                }
            )
        ));
    }
}
