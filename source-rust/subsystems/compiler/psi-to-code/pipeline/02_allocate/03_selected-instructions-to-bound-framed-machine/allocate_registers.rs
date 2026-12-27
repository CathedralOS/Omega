// Orchestrates register allocation, post-allocation lowering, and physical
// frame planning for `selected-instructions-to-bound-framed-machine`.
//
// `stage_register_allocation` unpacks a `SelectedBody` (which carries its
// `SelectedOptimizationRecord` as evidence of preceding rewrites), projects the
// `AllocationRecovery` phase to look up the selected recovery catalog entry,
// and prepares allocation legality under the register availability that entry
// requires (reusing the preceding analysis only when its availability matches,
// and otherwise re-deriving legality from unchanged live ranges). It then runs
// the procedure named by the recovery rule — plain runtime-recovery assignment
// when nothing is selected, fixed-view copies, pressure rematerialization, or
// no-candidate-views recovery — each falling back to runtime spilling under
// remaining register pressure. Finally, `RetainedAllocation::admit` and
// `publish` verify the allocation, lower post-allocation machine instructions,
// and call `plan_function_frame` -> `frame_instructions` to plan callee-save
// storage, target frame layout, and entry/exit frame protocols.
//
// Scope boundary: this stage consumes already-selected instructions (including
// identity rewrites) and stops at `FramedNativeBody` / `PhysicalFrameProgram`,
// physical emission facts (`PhysicalEmissionFactsCapture`), and entry stack
// projections (`EntryStackProgramPlanning`). It does not select instructions or
// encode final object bytes; see `wiki/spec/build/optimizations.md#phase-and-product-boundaries`.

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

#[cfg(feature = "allocation-research")]
#[path = "src/measurements.rs"]
mod measurements;
#[cfg(feature = "allocation-research")]
use measurements::record;

/// Research captures distinguish private trials from a fresh final allocation.
pub fn requires_publication_capture() -> bool {
    cfg!(feature = "allocation-research") && std::env::var_os("OMEGA_ALLOCATION_DIR").is_some()
}

#[cfg(feature = "home-probes")]
#[path = "src/home_probe.rs"]
mod home_probe;
#[cfg(feature = "home-probes")]
pub use home_probe::{HomeCapture, HomeProbe};

#[path = "src/spill_cost.rs"]
mod spill_cost;
#[cfg(feature = "allocation-research")]
#[path = "src/traffic.rs"]
mod traffic;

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

pub use allocation::{
    AllocationResult, PostAllocationInvariantError, RetainedAllocation,
    verify_frame_layout_disjointness, verify_post_allocation_invariants,
    verify_spill_reload_not_clobbered,
};
pub use allocation::{ScalarHome, assign_scalar_homes, assign_scalar_homes_for_class};
pub use frame_layout::{
    Riscv64Frame, ScalarFrame, plan_riscv64_frame, plan_riscv64_frame_extended, plan_scalar_frame,
};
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
use allocation::{
    assign_with_runtime_recovery, fixed_view_allocation, pressure_rematerialization_allocation,
    recover_without_candidate_views,
};
use frame_admission::frame_layout::{
    NonAuthoritativeCalleeSaveStorageError, NonAuthoritativeCalleeSaveStoragePolicy,
    TargetFrameLayoutError, TargetFrameLayoutPolicy,
};
use frame_admission::frame_protocol::TargetFrameProtocolEncodingError;
use frame_layout::{stage_non_authoritative_callee_save_storage, stage_target_frame_layout};
use frame_protocol::plan_target_frame_protocols;
use machine_code::TargetFrameProtocolEncodingPolicy;
use optimization_core::OptimizationExecutionPhase;
use post_allocation_machine::PostAllocationMachineProgram;
use selected_instruction_analyses::{
    AllocationRecoveryRule, AllocationRecoveryRuleCatalogError,
    OptimizedAllocationLegalityCustodyError, PreparedAllocationLegality,
    prepare_allocation_legality_for_recovery, selected_allocation_recovery,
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

#[derive(Debug)]
pub struct FramedNativeBody {
    frame: PhysicalFrameProgram, // Admitted post-allocation instructions, callee-save storage, layout, and frame protocols.
    facts: std::sync::Arc<physical_program::NativeBodyFacts>, // Shared semantic/native body facts retained for emission and audit.
}

/// Actual post-allocation spill, copy, and instruction counts measured directly
/// from an allocated `FramedNativeBody`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AllocationTrafficMetrics {
    pub spill_stores: u32,
    pub spill_reloads: u32,
    pub register_copies: u32,
    pub total_instructions: u32,
}

impl AllocationTrafficMetrics {
    pub const fn total_spills(self) -> u32 {
        self.spill_stores.saturating_add(self.spill_reloads)
    }
}

impl FramedNativeBody {
    pub fn instruction_count(&self) -> u64 {
        self.frame.instructions.instruction_count()
    }

    /// Measure actual spill stores, spill reloads, register copies, and total
    /// instructions across all functions in this framed native body.
    pub fn allocation_traffic_metrics(&self) -> AllocationTrafficMetrics {
        use selected_instructions::{
            FrameSlotAccess, FrameSlotAccessKind, FrameStorageSlotId, InstructionSlotRef,
            LocalStorageSlotId, SelectedInstructionKind,
        };

        let mut metrics = AllocationTrafficMetrics::default();
        for function in &self.frame.instructions.functions {
            for instruction in function.instructions_and_terminators() {
                metrics.total_instructions = metrics.total_instructions.saturating_add(1);
                if let Some(InstructionSlotRef::Frame(FrameSlotAccess {
                    slot: FrameStorageSlotId::Local(LocalStorageSlotId::Spill { .. }),
                    access,
                    ..
                })) = instruction.kind.slot_ref()
                {
                    match access {
                        FrameSlotAccessKind::Store { .. } => {
                            metrics.spill_stores = metrics.spill_stores.saturating_add(1);
                        }
                        FrameSlotAccessKind::Load { .. } => {
                            metrics.spill_reloads = metrics.spill_reloads.saturating_add(1);
                        }
                        FrameSlotAccessKind::Address => {}
                    }
                }
                if matches!(
                    instruction.kind,
                    SelectedInstructionKind::CopyI64
                        | SelectedInstructionKind::PackedCopy128Reg
                        | SelectedInstructionKind::PackedCopy256Reg
                ) {
                    metrics.register_copies = metrics.register_copies.saturating_add(1);
                }
            }
        }
        metrics
    }

    pub fn into_frame_parts(
        self,
    ) -> (
        PhysicalFrameProgram,
        std::sync::Arc<physical_program::NativeBodyFacts>,
    ) {
        (self.frame, self.facts)
    }
}

pub(crate) fn plan_function_frame(
    body: std::sync::Arc<physical_program::NativeBodyFacts>,
    current: PostAllocationMachineProgram,
) -> Result<FramedNativeBody, PhysicalFrameError> {
    let audit = body.retains_stage_inputs();
    let frame = frame_instructions(current, audit)?;
    Ok(FramedNativeBody { frame, facts: body })
}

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

/// `audit` is set when the body retains its stage inputs; only then does frame
/// admission replay the storage and layout derivations.
fn frame_instructions(
    program: PostAllocationMachineProgram,
    audit: bool,
) -> Result<PhysicalFrameProgram, PhysicalFrameError> {
    let environment = &program.environment;
    let requirements = &program.preservation;
    let budget = requirements.budget;
    let storage = stage_non_authoritative_callee_save_storage(
        requirements,
        environment,
        NonAuthoritativeCalleeSaveStoragePolicy::CanonicalTargetPreservationGroupsV1,
        budget,
        audit,
    )
    .map_err(PhysicalFrameError::CalleeSaveStorage)?;
    let layout = stage_target_frame_layout(
        &program.machine,
        Some(&program.contracts),
        &program.functions,
        requirements,
        &storage,
        environment,
        TargetFrameLayoutPolicy::CanonicalOrdinaryCallFrameV1,
        audit,
    )
    .map_err(PhysicalFrameError::FrameLayout)?;
    let protocols = plan_target_frame_protocols(
        &layout,
        environment,
        TargetFrameProtocolEncodingPolicy::CanonicalFixedFrameV1,
    )
    .map_err(PhysicalFrameError::FrameProtocol)?;
    let entry_cpu = std::sync::Arc::new(body_cpu::measure(
        &program,
        layout.plan(),
        &protocols,
        program.entry,
    ));
    Ok(PhysicalFrameProgram {
        entry_cpu,
        instructions: program,
        storage: storage.into_plan(),
        frame: layout,
        protocols,
    })
}

/// Physical projection helpers exposed only for downstream emission unit tests.
#[cfg(feature = "test-support")]
pub mod test_support {
    pub use crate::image_origins::capture as capture_image_origins;
    pub use crate::physical_facts::port_writes_for_function;
}

/// Allocation consumes the completed rewrite, including an identity rewrite.
///
/// ```compile_fail,E0308
/// fn bypass(bare: selected_body::SelectedFactsParts) {
///     let _ = selected_instructions_to_bound_framed_machine::stage_register_allocation(bare);
/// }
/// ```
pub fn stage_register_allocation(
    input: selected_body::SelectedBody,
) -> Result<AllocationResult, RegisterAllocationError> {
    stage_register_allocation_in::<optimization_core::function_ranges::SingleRange>(input)
}

pub fn stage_register_allocation_in<Workers: optimization_core::function_ranges::FunctionRanges>(
    input: selected_body::SelectedBody,
) -> Result<AllocationResult, RegisterAllocationError> {
    #[cfg(feature = "allocation-research")]
    let start = std::time::Instant::now();
    let result = allocate::<Workers>(input);
    #[cfg(feature = "allocation-research")]
    record(
        "stage.csv",
        "success,elapsed_ns,capture",
        &format!(
            "{},{},{}",
            result.is_ok(),
            start.elapsed().as_nanos(),
            measurements::enabled()
        ),
    );
    result
}

fn allocate<Workers: optimization_core::function_ranges::FunctionRanges>(
    input: selected_body::SelectedBody,
) -> Result<AllocationResult, RegisterAllocationError> {
    let (body, facts) = input.into_parts();
    #[cfg(feature = "allocation-research")]
    let initial =
        measurements::enabled().then(|| traffic::initial_copies(&facts.parts().selected.plan));
    let phase = facts
        .parts()
        .selections
        .project_phase(OptimizationExecutionPhase::AllocationRecovery);
    let recovery =
        selected_allocation_recovery(&phase).map_err(RegisterAllocationError::RecoveryCatalog)?;
    let rule = recovery.map(|entry| entry.rule());
    let search = match rule {
        Some(
            AllocationRecoveryRule::RuntimeSearch(search)
            | AllocationRecoveryRule::PressureRematerialization { search, .. },
        ) => search,
        None | Some(AllocationRecoveryRule::FixedViewCopies(_)) => Default::default(),
    };
    // Only plain assignment goes straight to runtime recovery on pressure.
    // Interprocedural allocation places a caller by what its callees use, so a
    // function cannot be tested alone.
    let recovers_on_pressure = match rule {
        None | Some(AllocationRecoveryRule::RuntimeSearch(_)) => !search.ipra,
        Some(
            AllocationRecoveryRule::FixedViewCopies(_)
            | AllocationRecoveryRule::PressureRematerialization { .. },
        ) => false,
    };
    let prepared = prepare_allocation_legality_for_recovery::<Workers>(
        facts,
        recovery.map(|entry| entry.availability()),
        |function| recovers_on_pressure && allocation::exceeds_registers(function),
    )
    .map_err(RegisterAllocationError::Legality)?;
    let retain_liveness = body.retains_stage_inputs();
    let staged = match prepared {
        PreparedAllocationLegality::Ready(legality) => match rule {
            None | Some(AllocationRecoveryRule::RuntimeSearch(_)) => {
                assign_with_runtime_recovery(legality, search, retain_liveness)?
            }
            Some(AllocationRecoveryRule::FixedViewCopies(policy)) => {
                fixed_view_allocation(legality, policy, retain_liveness)?
            }
            Some(AllocationRecoveryRule::PressureRematerialization {
                search,
                choice,
                classification,
                rematerialization,
            }) => pressure_rematerialization_allocation(
                legality,
                search,
                choice,
                classification,
                rematerialization,
                retain_liveness,
            )?,
        },
        PreparedAllocationLegality::NoCandidateViews {
            ranges,
            availability,
            cached_legality,
        } => recover_without_candidate_views(
            ranges,
            availability,
            cached_legality,
            search,
            retain_liveness,
        )?,
    };
    let retained = RetainedAllocation::admit(staged, phase.selections().as_slice().into(), body)
        .map_err(RegisterAllocationError::Admission)?;
    #[cfg(feature = "allocation-research")]
    if let Some(initial) = initial {
        traffic::capture(&retained, &initial);
        allocation::research::capture(&retained);
    }
    retained.publish()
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
