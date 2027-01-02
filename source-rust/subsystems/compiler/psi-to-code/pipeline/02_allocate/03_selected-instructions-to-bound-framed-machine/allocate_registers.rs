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
/// whenever a function carries live secret registers, checking every
/// instruction and terminator against the target's admitted DIT/DOIT rules,
/// enforcing independent AArch64 `Feature::Dit` and `Feature::Sb` policies,
/// and failing closed on any target without an admitted timing model.
pub fn verify_selected_function_data_oblivious(
    architecture: target::Architecture,
    function: &selected_instructions::SelectedFunction,
) -> Result<(), RegisterAllocationError> {
    let _ = verify_selected_function_data_oblivious_with_features(
        architecture,
        target::Aarch64FeatureSet::EMPTY,
        target::Aarch64FeatureSet::EMPTY,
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
            let has_dit = aarch64_features.contains(target::Aarch64TargetFeature::Dit);
            let has_sb = aarch64_features.contains(target::Aarch64TargetFeature::Sb);
            if has_dit != has_sb {
                return Err(RegisterAllocationError::Admission(
                    AllocationAdmissionError::DataObliviousTimingViolation {
                        machine: function.machine,
                        instruction: None,
                        kind: target::SecretTimingViolationKind::MissingTimingFeature,
                        detail: if has_dit {
                            "AArch64 DIT timing protection requires `Feature::Sb` to be admitted independently alongside `Feature::Dit`"
                        } else {
                            "AArch64 DIT timing protection requires `Feature::Dit` to be admitted independently alongside `Feature::Sb`"
                        },
                    },
                ));
            }
            let automatic_frame = has_dit && has_sb;
            if has_explicit_timing {
                verify_selected_function_explicit_timing_state(
                    function,
                    aarch64_features,
                    automatic_frame,
                )?;
            }
            if automatic_frame {
                // Opaque calls lacking a timing-preservation contract cannot execute
                // inside an open compiler-owned prologue/epilogue DIT interval.
                for block in &function.blocks {
                    for instruction in &block.instructions {
                        let opaque_call = matches!(
                            instruction.kind,
                            selected_instructions::SelectedInstructionKind::NormalizedForeignCall { .. }
                        );
                        if opaque_call {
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
                return Ok(true);
            }
            Ok(false)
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
    // so `EnableFromSave` picks the latest unread save carrier deterministically.
    #[derive(Clone, PartialEq, Eq)]
    struct BlockTimingState {
        tracker: TimingStateTracker,
        live_save_vregs: Vec<u16>,
    }

    let vreg_carrier = |vreg: selected_instructions::VirtualRegisterId| -> Option<u16> {
        u16::try_from(vreg.0).ok()
    };

    let mut entry_states: Vec<Option<BlockTimingState>> = vec![None; function.blocks.len()];
    entry_states[0] = Some(BlockTimingState {
        tracker: TimingStateTracker::new(
            target::Architecture::Aarch64,
            evidence,
            inherited_protection,
        ),
        live_save_vregs: Vec::new(),
    });
    let mut worklist = VecDeque::new();
    worklist.push_back(0usize);

    while let Some(block_idx) = worklist.pop_front() {
        let mut state = entry_states[block_idx]
            .clone()
            .expect("queued block has entry timing state");
        let block = &function.blocks[block_idx];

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
                    state
                        .tracker
                        .apply(TimingStateEvent::ReadState {
                            dest: SaveCarrier::Register(dst_vreg),
                        })
                        .map_err(|err| map_violation(Some(instruction.id), err))?;
                    state.live_save_vregs.retain(|&r| r != dst_vreg);
                    state.live_save_vregs.push(dst_vreg);
                }
            } else if matches!(
                instruction.kind,
                SelectedInstructionKind::RegisterAccess {
                    operation: RegisterOperation::Aarch64EnableDit,
                }
            ) {
                let save_vreg = state.live_save_vregs.last().copied().ok_or_else(|| {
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
                        save_source: SaveCarrier::Register(save_vreg),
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
                state
                    .tracker
                    .apply(TimingStateEvent::RestoreFromSave {
                        save_source: SaveCarrier::Register(src_vreg),
                    })
                    .map_err(|err| map_violation(Some(instruction.id), err))?;
                state.live_save_vregs.retain(|&r| r != src_vreg);
            } else if matches!(instruction.kind, SelectedInstructionKind::CopyI64) {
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
                    if state.live_save_vregs.contains(&src) {
                        state
                            .tracker
                            .apply(TimingStateEvent::MoveSave {
                                src: SaveCarrier::Register(src),
                                dst: SaveCarrier::Register(dst),
                            })
                            .map_err(|err| map_violation(Some(instruction.id), err))?;
                        state.live_save_vregs.retain(|&r| r != dst);
                        state.live_save_vregs.push(dst);
                    } else {
                        state
                            .tracker
                            .apply(TimingStateEvent::OverwriteCarrier {
                                dst: SaveCarrier::Register(dst),
                            })
                            .map_err(|err| map_violation(Some(instruction.id), err))?;
                        state.live_save_vregs.retain(|&r| r != dst);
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
                for op in instruction.operands.iter() {
                    if op.access.writes()
                        && let Some(dst) = vreg_carrier(op.virtual_register)
                    {
                        state
                            .tracker
                            .apply(TimingStateEvent::OverwriteCarrier {
                                dst: SaveCarrier::Register(dst),
                            })
                            .map_err(|err| map_violation(Some(instruction.id), err))?;
                        state.live_save_vregs.retain(|&r| r != dst);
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
                    if edge_state.live_save_vregs.contains(&src) {
                        edge_state
                            .tracker
                            .apply(TimingStateEvent::MoveSave {
                                src: SaveCarrier::Register(src),
                                dst: SaveCarrier::Register(dst),
                            })
                            .map_err(|err| map_violation(None, err))?;
                        edge_state.live_save_vregs.retain(|&r| r != dst);
                        edge_state.live_save_vregs.push(dst);
                    } else {
                        edge_state
                            .tracker
                            .apply(TimingStateEvent::OverwriteCarrier {
                                dst: SaveCarrier::Register(dst),
                            })
                            .map_err(|err| map_violation(None, err))?;
                        edge_state.live_save_vregs.retain(|&r| r != dst);
                    }
                }
            }
            if let Some(existing) = &mut entry_states[succ_idx] {
                let joined = existing
                    .tracker
                    .join(&edge_state.tracker)
                    .map_err(|err| map_violation(None, err))?;
                let mut joined_vregs = existing.live_save_vregs.clone();
                joined_vregs.retain(|r| edge_state.live_save_vregs.contains(r));
                let next_state = BlockTimingState {
                    tracker: joined,
                    live_save_vregs: joined_vregs,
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
}
