// Streaming per-function register allocation, post-allocation lowering, frame
// layout, frame protocol planning, and physical emission-fact capture.
//
// Each function passes through:
//   1. Register-home assignment (with runtime spill/split/rematerialization
//      recovery, or single-function special recovery rules) against optional
//      frozen bottom-up IPRA callee clobbers from earlier waves.
//   2. Post-allocation invariant verification (`verify_streamed_function_invariants`).
//   3. Isolated callee-saved preservation walk (`DirectTraversal::walk_function_isolated`)
//      and abstract callee-save storage slot derivation.
//   4. Per-function post-allocation `MachineRows` lowering + declared-form rules.
//   5. Per-function frame demands, target frame layout, and frame protocol planning.
//   6. Immediate capture of all per-function physical emission facts (assembly
//      returns, privileged termination, CPU footprint summary, stack demand
//      record, call origins, foreign call plans, internal call plans, boundary
//      settlements, image origins, temporary stack, port writes, imports, and
//      optional fixed-activation / fatal-fault / readback facts).
//
// The caller passes `(function, machine_rows, protocol, &facts.layout)` straight
// into Stage 07+08 encoding/emission and drops all working IR before moving to
// the next function, keeping live memory O(workers) instead of O(program).

use selected_instruction_analyses::live_ranges::compute::InterferenceView;
use std::sync::Arc;

use frame_admission::frame_layout::{
    LocalOverlayScratch, NonAuthoritativeCalleeSaveStoragePlan,
    NonAuthoritativeCalleeSaveStoragePolicy, TargetFrameLayoutPlan, TargetFrameLayoutPolicy,
    ValidatedTargetFrameLayout, admit_storage_plan, prepare_function_frame_demands_with_scratch,
    seal_admitted_callee_save_storage, seal_derived_target_frame_layout,
    validate_non_authoritative_callee_save_storage, validate_target_frame_demands,
};
use machine_code::FunctionTargetFrameLayout;
use machine_code::boundary_settlements::{
    PhysicalBoundarySettlementFunction, PhysicalBoundarySettlements,
};
use machine_code::call_origins::{PhysicalCallOrigins, PhysicalFunctionCallOrigins};
use machine_code::cpu_origins::{PhysicalCpuOrigins, PhysicalFunctionCpuOrigins};
use machine_code::fault_origins::{PhysicalFaultOrigins, PhysicalFunctionFaultOrigins};
use machine_code::foreign_call_plans::{ForeignCallPlanError, PhysicalForeignCallPlan};
use machine_code::frame_demands::{FunctionFrameDemands, MachineFrameDemands};
use machine_code::function_metadata::{FunctionTemporaryStack, PhysicalPortWrite};
use machine_code::image_origins::ImageAddressOrigin;
use machine_code::internal_call_plans::{PhysicalFunctionInternalCalls, PhysicalInternalCallPlans};
use optimization_core::{
    Optimization, OptimizationExecutionPhase, OptimizationSelections, OptimizationUnitIdentity,
    OptimizationWorkBudget,
};
use physical_recipes::frame_protocol::PlannedFrameFunction;
use post_allocation_machine::{
    MachineAlternativeChoiceRule, MachineRows, MachineRowsBuilder,
    PostAllocationMachinePhaseReceipt, PostAllocationMachinePlan, PostAllocationMachinePlanHandle,
    PostAllocationMachineProgram,
};
use register_environment::{
    ValidatedTargetRegisterEnvironment, selected_abi_preservation,
    selected_preservation_storage_catalog,
};
use register_homes::post_allocation_manifest::{
    PostAllocationManifestStage, PostAllocationOptimizationManifest,
    PostAllocationSelectedTransformation, PostAllocationSpillStatus, PostAllocationStatistics,
    PostAllocationUnavailableData,
};
use register_homes::{
    AllocatedCalleeSavedRequirementPlan, AllocatedCalleeSavedRequirementPolicy,
    AllocationPublicationFacts, FunctionRegisterHomes, RegisterHomePlan, RegisterHomePlanHandle,
};
use register_model::{
    RegisterClassId, RegisterUnitId, RegisterViewId, UnitBitSet,
    ValidatedPreservationStorageCatalog,
};
use selected_instruction_analyses::register_writes::{
    self as register_writes_work, DirectTraversal, FunctionWriteWalk, StreamedWriteWalk,
};
use selected_instruction_analyses::{
    AllocationRecoveryRule, AllocatorAvailabilityRequirement, PreparedAllocationLegality,
    RecoverySearch, SelectedOptimizationInput, SelectedOptimizationRecord, SelectedProgramRef,
    SelectedProgramView, ValidatedAllocatorAvailability, analyze_allocation_legality,
    analyze_live_ranges, analyze_liveness, derive_machine_effects,
    materialize_availability_for_environment, prepared_machine_effect_catalog,
    selected_allocation_recovery, stage_optimized_allocation_legality_for_recovery,
    stage_optimized_live_ranges, stage_optimized_liveness, validate_machine_effect_catalog,
};
use selected_instructions::{
    FrameSlotAccess, FrameSlotAccessKind, FrameStorageSlotId, LocalStorageSlotId,
    PreparedMachineEffectCatalog, SelectedBlockId, SelectedCallSummary, SelectedFunction,
    SelectedFunctionContracts, SelectedFunctions, SelectedImageAddressReference,
    SelectedInstructionId, SelectedInstructionKind, SelectedInstructionPlan,
    SelectedInstructionPlanHandle, SelectedProgram, SelectedProgramContracts, SelectedValueRanges,
    StagedOptimizedCustodyCore,
};
use semantic_vocabulary::{BoundaryMachineId, MachineId, WorkScheduleIdentity};
use target::{NativeTarget, NormalizedImportLocator};
use target_vocabulary::FixedActivationAction;
use target_vocabulary::publication::EmissionProgramFacts;
use terminal_psi::TerminalPsiIdentity;

use crate::allocation::assignment::runtime_spill::RuntimeSpillAllocationError;
use crate::allocation::assignment::runtime_spill::recovery::{
    SingleFunctionRecoveryInput, SingleFunctionRecoveryScratch,
    recover_single_function_no_candidate_views, recover_with_callees, remap_home_error_function,
};
use crate::allocation::home_assignment::compute::ipra::{
    CallGraphDag, IpraClobberTable, IpraContext, StreamedIpraClobberAcc, refine_caller_legality,
};
use crate::allocation::home_assignment::compute::preservation_preference::PreservationPreference;
use crate::allocation::home_assignment::compute::{PlacementInputs, PlacementScratch};
use crate::allocation::invariants::{
    StreamedInvariantScratch, ViewUnitFootprints, verify_selected_value_ranges_contracts,
    verify_streamed_function_invariants,
};
use crate::allocation::output::{AllocationAdmissionError, AllocationEvidence, StagedAllocation};
use crate::allocation::{
    AssignedRegisterHomes, RegisterHomeReceipt, RetainedAllocation,
    ValidatedAllocatedCalleeSavedRequirements, ValidatedPostAllocationOptimizationManifest,
    assign_with_runtime_recovery, fixed_view_allocation, pressure_rematerialization_allocation,
    recover_without_candidate_views,
};
use crate::body_cpu::{
    StreamedCpuAcc, StreamedFunctionCpuSummary, measure_streamed_function, merge_streamed_entry_cpu,
};
use crate::post_allocation::optimization::{DeclaredFormRules, FormCandidate, FunctionRuleRun};
use crate::post_allocation::plan::{
    LoweringScratch, PostAllocationMachineError, ValidatedPostAllocationMachinePlan, ViewInfo,
    build_view_info, compute_post_allocation_machine_plan, lower_single_function_rows,
};
use crate::post_allocation::{
    OptimizedPostAllocationMachinePipelineError, RetainedPostAllocationMachine,
};
use crate::register_mask::RegisterMask;
use crate::stack_demand::{StreamedStackAcc, capture_streamed_function};
pub use crate::stack_demand::{StreamedStackFunctionRecord, finalize_physical_stack_program};
use crate::{AllocationTrafficMetrics, PhysicalFrameError, RegisterAllocationError};

/// Configuration for preparing a streaming Stage 06 allocation + framing session.
pub struct StreamingAllocationConfig {
    pub psi: TerminalPsiIdentity,
    pub work_schedule: WorkScheduleIdentity,
    pub entry: MachineId,
    pub target: NativeTarget,
    pub optimization_unit: OptimizationUnitIdentity,
    pub contracts: Arc<SelectedProgramContracts>,
    pub ordered_machines: Vec<MachineId>,
    pub environment: ValidatedTargetRegisterEnvironment,
    pub selections: OptimizationSelections,
    pub budget_per_pass: OptimizationWorkBudget,
    pub custody: StagedOptimizedCustodyCore,
    pub installations: Arc<installation_admission::PlannedInstallationResources>,
    pub retain_stage_inputs: bool,
    pub retain_readback: bool,
    pub has_fixed_activations: bool,
    pub collect_traffic_metrics: bool,
}

/// Schedule item for one function within a parallel wave.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WaveFunctionSchedule {
    pub index: usize,
    pub ipra_eligible: bool,
    pub has_direct_internal_nontail_caller: bool,
}

/// Lock-free indexed IPRA clobber table exposed to concurrent DAG streaming workers.
#[derive(Debug, Clone)]
pub struct StreamedIpraClobberTable {
    inner: IpraClobberTable,
}

impl StreamedIpraClobberTable {
    fn for_machines(ordered_machines: Vec<MachineId>) -> Self {
        Self {
            inner: IpraClobberTable::new_indexed(ordered_machines),
        }
    }

    pub fn publish(&self, sorted_index: usize, machine: MachineId, units: Vec<RegisterUnitId>) {
        self.inner.publish_indexed(sorted_index, machine, units);
    }
}

/// Dependency DAG returned by [`PreparedAllocationSession::compute_ipra_dag`]
/// for work-stealing dynamic IPRA streaming.
#[derive(Debug, Clone)]
pub struct StreamedIpraDag {
    entries: Vec<WaveFunctionSchedule>,
    topo_order: Vec<usize>,
    dep_counts: Vec<u32>,
    dependent_offsets: Vec<usize>,
    dependent_targets: Vec<usize>,
}

impl StreamedIpraDag {
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn entry(&self, sorted_index: usize) -> WaveFunctionSchedule {
        self.entries[sorted_index]
    }

    pub fn dep_count(&self, sorted_index: usize) -> u32 {
        self.dep_counts[sorted_index]
    }

    pub fn dependents(&self, callee_index: usize) -> &[usize] {
        let start = self.dependent_offsets[callee_index];
        let end = self.dependent_offsets[callee_index + 1];
        &self.dependent_targets[start..end]
    }

    pub fn topo_order(&self) -> &[usize] {
        &self.topo_order
    }
}

/// Recycled thread-local scratch buffers owned by one worker across functions in a wave.
#[derive(Default)]
pub struct AllocScratch {
    flow: selected_instruction_analyses::liveness::compute::FlowScratch,
    tree: crate::allocation::home_assignment::compute::placement::tree_scan::TreeScan,
}
impl AllocScratch {
    pub fn clear(&mut self) {
        self.flow.clear();
        self.tree.clear();
    }
    pub fn retained_bytes(&self) -> usize {
        self.flow.buffer_bytes() + self.tree.retained_bytes()
    }
}

#[derive(Default)]
pub struct AllocationWorkerScratch {
    fixed_occurrences: crate::allocation::fixed_occurrences::FixedOccurrenceScratch,
    placement: PlacementScratch,
    recovery: SingleFunctionRecoveryScratch,
    invariants: StreamedInvariantScratch,
    lowering: LoweringScratch,
    overlays: LocalOverlayScratch,
    candidates: Vec<FormCandidate>,
    loans: Vec<selected_instructions::LocalStorageSlotId>,
    image_origins_vec: Vec<ImageAddressOrigin>,
    port_writes_vec: Vec<PhysicalPortWrite>,
    foreign_calls_vec: Vec<PhysicalForeignCallPlan>,
    callee_save_slots: Vec<frame_admission::frame_layout::CalleeSaveFrameSlot>,
    call_occurrences: Vec<Option<machine_code::call_origins::PhysicalCallInstructionOrigin>>,
    bare_leaf: Option<(u64, PlannedFrameFunction)>,
    home_of: Vec<Option<(RegisterClassId, RegisterViewId)>>,
    seen_instruction_ids: Vec<SelectedInstructionId>,
}

impl AllocationWorkerScratch {
    // The layout owns the finished rows through publication. Keep only the
    // working capacity here and pass a tightly sized allocation to the layout.
    fn frame_slots<'scratch>(
        slots: &'scratch mut Vec<frame_admission::frame_layout::CalleeSaveFrameSlot>,
        storage: &frame_admission::frame_layout::FunctionNonAuthoritativeCalleeSaveStorage,
    ) -> &'scratch mut [frame_admission::frame_layout::CalleeSaveFrameSlot] {
        slots.clear();
        slots.extend(storage.slots.iter().map(|slot| {
            frame_admission::frame_layout::CalleeSaveFrameSlot {
                abstract_slot: slot.id,
                storage_view: slot.storage_view,
                frame_offset_bytes: slot.abstract_offset_bytes,
                size_bytes: slot.size_bytes,
                alignment_bytes: slot.alignment_bytes,
            }
        }));
        slots.as_mut_slice()
    }

    pub fn clear_function(&mut self, limit: usize) {
        fn reset<Row>(rows: &mut Vec<Row>, limit: usize) {
            rows.clear();
            if rows.capacity() * size_of::<Row>() > limit {
                *rows = Vec::new();
            }
        }
        reset(&mut self.loans, limit);
        reset(&mut self.image_origins_vec, limit);
        reset(&mut self.port_writes_vec, limit);
        reset(&mut self.foreign_calls_vec, limit);
        reset(&mut self.callee_save_slots, limit);
        reset(&mut self.call_occurrences, limit);
        reset(&mut self.candidates, limit);
        reset(&mut self.home_of, limit);
        reset(&mut self.seen_instruction_ids, limit);
        if self.fixed_occurrences.buffer_bytes() > limit {
            self.fixed_occurrences = Default::default();
        }
        if self.recovery.reanalysis_scratch.buffer_bytes() > limit {
            self.recovery.reanalysis_scratch = Default::default();
        }
        if self.placement.buffer_bytes() > limit {
            let coalesce = self.placement.post_coloring_coalescing;
            let reuse = self.placement.reuse_single_function_depths;
            self.placement = Default::default();
            self.placement.post_coloring_coalescing = coalesce;
            self.placement.reuse_single_function_depths = reuse;
        } else {
            self.placement.clear_tree();
        }
    }
}

/// Result of fatal-interrupt software-fault exclusion verified per function during streaming.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StreamedFatalFaultCheck {
    NotApplicable,
    Verified,
    ForeignDependency,
    FaultSurface {
        machine: MachineId,
        instruction: SelectedInstructionId,
        detail: Arc<str>,
    },
    Mismatch(&'static str),
}

/// Import and private-reference facts collected per function while `SelectedFunction` is live.
#[derive(Debug, Clone, Default)]
pub struct StreamedImportFacts {
    pub private_references: Vec<function_identity::MachineFunctionIdentity>,
    pub import_locators: Vec<NormalizedImportLocator>,
    pub has_aarch64_cpu_probe: bool,
}

/// Compact fixed-activation facts collected per function so entry-planning can
/// verify owner-register preservation, stepped-park reachability, and split
/// activation suspension closures without retaining `SelectedFunction` or `MachineRows`.
#[derive(Debug, Clone, Default)]
pub struct StreamedFixedActivationFacts {
    pub bindings: Vec<target_vocabulary::NormalizedForeignCallBinding>,
    pub owner_register_clobbered_machines: Vec<MachineId>,
    pub park_machines: Vec<MachineId>,
    pub park_boundaries_by_machine: Vec<(MachineId, Vec<BoundaryMachineId>)>,
}

/// Per-function replay audit payload retained ONLY when `retain_stage_inputs == true`.
struct RetainedFunctionAllocationAudit {
    function: Arc<SelectedFunction>,
    value_ranges: Option<Arc<SelectedValueRanges>>,
    homes: FunctionRegisterHomes,
}

/// Audit publication emits the retained program a second time. Keep the same
/// per-function facts that the streaming emitter saw, including its preference
/// for a live table over any base contract for the same machine.
fn retained_contracts(
    base: &Arc<SelectedProgramContracts>,
    mut ranges: Vec<(MachineId, Arc<SelectedValueRanges>)>,
) -> Arc<SelectedProgramContracts> {
    if ranges.is_empty() {
        return Arc::clone(base);
    }
    if !base.all_selected_value_ranges().is_empty() {
        ranges.extend_from_slice(base.all_selected_value_ranges());
        // Stable order preserves the streamed row, even when it is empty and
        // deliberately supersedes a base range that no longer applies.
        ranges.sort_by_key(|entry| entry.0);
        ranges.dedup_by_key(|entry| entry.0);
    }
    Arc::new(base.as_ref().clone().with_selected_value_ranges(ranges))
}

/// Compact per-function Stage 06 outputs retained in `MachineId` order until
/// `PreparedAllocationSession::finalize`.
pub struct StreamedFunctionAllocationFacts {
    pub machine: MachineId,
    pub layout: FunctionTargetFrameLayout,
    demands: FunctionFrameDemands,
    write_walk: FunctionWriteWalk,
    callee_save_storage: frame_admission::frame_layout::FunctionNonAuthoritativeCalleeSaveStorage,
    rule_run: FunctionRuleRun,
    instruction_count: u64,
    assignment_count: usize,
    interference_count: usize,
    views_mask: RegisterMask,
    high_views: Vec<RegisterViewId>,
    had_runtime_spill: bool,
    recorded_transformations: Vec<PostAllocationSelectedTransformation>,
    termination_result: Result<(), Arc<str>>,
    assembly_return_result: Result<(), &'static str>,
    cpu_summary: StreamedFunctionCpuSummary,
    stack_record: Result<StreamedStackFunctionRecord, &'static str>,
    call_origins: PhysicalFunctionCallOrigins,
    foreign_calls: Result<Box<[PhysicalForeignCallPlan]>, ForeignCallPlanError>,
    internal_calls: PhysicalFunctionInternalCalls,
    boundary_settlements: PhysicalBoundarySettlementFunction,
    image_origins: Result<Box<[ImageAddressOrigin]>, &'static str>,
    temporary_stack: FunctionTemporaryStack,
    port_writes: Result<Box<[PhysicalPortWrite]>, &'static str>,
    private_references: Vec<function_identity::MachineFunctionIdentity>,
    import_locators: Vec<NormalizedImportLocator>,
    has_aarch64_cpu_probe: bool,
    fixed_activation_bindings: Vec<target_vocabulary::NormalizedForeignCallBinding>,
    modifies_owner_register: bool,
    has_park_fixed_activation: bool,
    park_boundaries: Vec<BoundaryMachineId>,
    fatal_fault_check: StreamedFatalFaultCheck,
    cpu_origin_roster: Vec<(MachineId, SelectedInstructionId)>,
    cpu_origin_function: Option<PhysicalFunctionCpuOrigins>,
    fault_origin_function: Option<Result<PhysicalFunctionFaultOrigins, String>>,
    traffic: AllocationTrafficMetrics,
    audit: Option<Box<RetainedFunctionAllocationAudit>>,
}

impl StreamedFunctionAllocationFacts {
    pub fn internal_calls(&self) -> &PhysicalFunctionInternalCalls {
        &self.internal_calls
    }

    pub fn boundary_settlements(&self) -> &PhysicalBoundarySettlementFunction {
        &self.boundary_settlements
    }

    pub fn port_writes(&self) -> Result<&[PhysicalPortWrite], &'static str> {
        self.port_writes.as_deref().map_err(|reason| *reason)
    }

    pub fn is_private_windows_x64(&self) -> bool {
        self.demands.private_windows_x64
    }
}

/// Per-function Stage 06 → Stage 07+08 handoff. The caller passes `function`,
/// `machine_rows`, `protocol`, and `&facts.layout` into Stage 07+08 and drops
/// `function`, `machine_rows`, and `protocol` immediately afterward.
pub struct AllocatedFunctionHandoff {
    pub function: SelectedFunction,
    pub value_ranges: Option<Arc<SelectedValueRanges>>,
    pub machine_rows: MachineRows,
    pub protocol: PlannedFrameFunction,
    pub ipra_clobbers: Option<(MachineId, Vec<RegisterUnitId>)>,
    pub facts: StreamedFunctionAllocationFacts,
}

/// Finalized compact Stage 06 outputs passed to Stage 09 (`entry-planning`) and
/// Stage 08 publication. Holds NO `SelectedFunction` blocks or `MachineRows`
/// unless `retain_stage_inputs == true`.
pub struct FinalizedStreamedAllocation {
    pub header_frame_program: crate::PhysicalFrameProgram,
    pub demands: Arc<MachineFrameDemands>,
    pub physical_facts: Result<physical_program::PhysicalEmissionFacts, &'static str>,
    pub stack_records: Vec<StreamedStackFunctionRecord>,
    pub cpu_summaries: Vec<StreamedFunctionCpuSummary>,
    pub import_facts: StreamedImportFacts,
    pub fixed_activation_facts: StreamedFixedActivationFacts,
    pub fatal_fault_check: StreamedFatalFaultCheck,
    pub audit_allocation: Option<RetainedAllocation>,
    pub audit_machine: Option<RetainedPostAllocationMachine>,
    pub ordered_machines: Vec<MachineId>,
    pub total_instructions: u64,
    pub traffic_metrics: AllocationTrafficMetrics,
}

/// Session state shared read-only across all worker threads during streaming Stage 06.
pub struct PreparedAllocationSession {
    psi: TerminalPsiIdentity,
    work_schedule: WorkScheduleIdentity,
    entry: MachineId,
    target: NativeTarget,
    optimization_unit: OptimizationUnitIdentity,
    contracts: Arc<SelectedProgramContracts>,
    ordered_machines: Vec<MachineId>,
    environment: ValidatedTargetRegisterEnvironment,
    selections: OptimizationSelections,
    recovery_selections: Arc<[Optimization]>,
    budget_per_pass: OptimizationWorkBudget,
    custody: StagedOptimizedCustodyCore,
    installations: Option<Arc<installation_admission::PlannedInstallationResources>>,
    rule: Option<AllocationRecoveryRule>,
    search: RecoverySearch,
    availability: ValidatedAllocatorAvailability,
    declared_form_rules: DeclaredFormRules,
    effect_catalog: Arc<PreparedMachineEffectCatalog>,
    // Native/private ABI crossed with ordinary/IPRA argument avoidance.
    preferences: [std::sync::OnceLock<PreservationPreference>; 4],
    view_info: Vec<ViewInfo>,
    footprints: ViewUnitFootprints,
    abi: frame_admission::frame_layout::FrameAbiPreservationConvention,
    frame_constants: crate::frame_layout::TargetFrameConstants,
    stack_pointer_units_mask: Option<RegisterMask>,
    link_units_mask: Option<RegisterMask>,
    demands_inline_units_ready: bool,
    callee_saved_units: Vec<RegisterUnitId>,
    native_callee_saved_set: UnitBitSet,
    private_x64_callee_saved_set: Option<UnitBitSet>,
    storage_catalog: ValidatedPreservationStorageCatalog,
    physical_identity: [u8; 32],
    ipra_ctx: Option<IpraContext>,
    owner_register_units: Option<Vec<RegisterUnitId>>,
    owner_register_units_set: Option<UnitBitSet>,
    fatal_fault_check: bool,
    retain_stage_inputs: bool,
    retain_readback: bool,
    has_fixed_activations: bool,
    collect_traffic_metrics: bool,
}

impl PreparedAllocationSession {
    pub fn prepare(config: StreamingAllocationConfig) -> Result<Self, RegisterAllocationError> {
        let phase = config
            .selections
            .project_phase(OptimizationExecutionPhase::AllocationRecovery);
        let recovery_selections: Arc<[Optimization]> = phase.selections().as_slice().into();
        let recovery = selected_allocation_recovery(&phase)
            .map_err(RegisterAllocationError::RecoveryCatalog)?;
        let rule = recovery.map(|entry| entry.rule());
        let search = match rule {
            Some(
                AllocationRecoveryRule::RuntimeSearch(search)
                | AllocationRecoveryRule::PressureRematerialization { search, .. },
            ) => search,
            None | Some(AllocationRecoveryRule::FixedViewCopies(_)) => Default::default(),
        };
        let availability_req = recovery
            .map(|entry| entry.availability())
            .unwrap_or(AllocatorAvailabilityRequirement::AllEnvironmentAllocatableViews);
        let availability = materialize_availability_for_environment(
            &config.environment,
            availability_req,
            config.has_fixed_activations,
        )
        .map_err(RegisterAllocationError::Legality)?;

        verify_selected_value_ranges_contracts(&config.contracts).map_err(|error| {
            RegisterAllocationError::Admission(AllocationAdmissionError::InvariantViolation(error))
        })?;

        let declared_form_rules =
            DeclaredFormRules::resolve(&config.selections, config.target.architecture).map_err(
                |error| {
                    RegisterAllocationError::PostAllocationMachine(
                        OptimizedPostAllocationMachinePipelineError::Optimization(error),
                    )
                },
            )?;
        let effect_catalog =
            prepared_machine_effect_catalog(config.target, config.environment.constraints())
                .map_err(|error| {
                    RegisterAllocationError::PostAllocationMachine(
                        OptimizedPostAllocationMachinePipelineError::PostAllocation(
                            PostAllocationMachineError::MachineEffects(error),
                        ),
                    )
                })?;
        validate_machine_effect_catalog(&config.environment, &effect_catalog).map_err(|error| {
            RegisterAllocationError::PostAllocationMachine(
                OptimizedPostAllocationMachinePipelineError::PostAllocation(
                    PostAllocationMachineError::MachineEffects(error),
                ),
            )
        })?;
        let view_info = build_view_info(config.environment.physical());
        let footprints = ViewUnitFootprints::from_model(config.environment.physical().model());
        let (abi, callee_saved_units) = {
            let abi_preservation = selected_abi_preservation(&config.environment).map_err(|_| {
                RegisterAllocationError::Admission(AllocationAdmissionError::Preservation(
                    crate::allocation::AllocatedCalleeSavedRequirementError::UnsupportedTargetConvention,
                ))
            })?;
            (
                abi_preservation.kind,
                abi_preservation.convention.callee_saved.clone(),
            )
        };
        let storage_catalog = selected_preservation_storage_catalog(&config.environment).map_err(
            |_| {
                RegisterAllocationError::Frame(PhysicalFrameError::CalleeSaveStorage(
                    frame_admission::frame_layout::NonAuthoritativeCalleeSaveStorageError::UnsupportedTargetCatalog,
                ))
            },
        )?;

        let function_count = config.ordered_machines.len();
        let phase_receipt = PostAllocationMachinePhaseReceipt::from_parts(
            declared_form_rules.complete_selection(),
            declared_form_rules.phase_selections(),
        );
        let physical_identity = PostAllocationMachineProgram::compute_identity(
            config.psi,
            config.work_schedule,
            config.entry,
            &config.contracts,
            &config.environment,
            &phase_receipt,
            function_count,
        );

        let ipra_ctx = (search.ipra && function_count >= 2)
            .then(|| IpraContext::with_availability(&config.environment, &availability))
            .flatten();
        let owner_register_units = if config.has_fixed_activations {
            match config.target.architecture {
                target::Architecture::X86_64 => {
                    target_x86_64::validated_x86_64_physical_register_model()
                        .model()
                        .view_named("r12")
                        .map(|view| view.units.clone())
                }
                target::Architecture::Aarch64 => {
                    target_aarch64::validated_aarch64_physical_register_model()
                        .model()
                        .view_named("x19")
                        .map(|view| view.units.clone())
                }
                target::Architecture::Alpha
                | target::Architecture::Riscv64
                | target::Architecture::Wasm32
                | target::Architecture::Wasm64 => None,
            }
        } else {
            None
        };
        let fatal_fault_check = config
            .installations
            .installed_entry_execution()
            .is_some_and(|execution| !execution.scope().fatal_entries().is_empty());
        let frame_constants =
            crate::frame_layout::resolve_target_frame_constants(&config.environment, abi).map_err(
                |error| RegisterAllocationError::Frame(PhysicalFrameError::FrameLayout(error)),
            )?;
        let (stack_pointer_units_mask, link_units_mask, demands_inline_units_ready) = {
            let mut ready = false;
            let mut sp_mask = None;
            let mut lr_mask = None;
            if let Some(policy) =
                frame_admission::frame_layout::frame_unwind_policy(config.environment.target())
                && let Some(sp_view) = config
                    .environment
                    .physical()
                    .model()
                    .view_named(policy.stack_pointer_view)
                && sp_view
                    .units
                    .iter()
                    .all(|u| usize::from(u.0) < RegisterMask::CAPACITY)
            {
                let mut m = RegisterMask::EMPTY;
                for u in &sp_view.units {
                    m.set(usize::from(u.0));
                }
                sp_mask = Some(m);
                match policy.continuation {
                    frame_admission::frame_layout::FrameContinuationCustody::CallerActivationStack { .. } => {
                        ready = true;
                    }
                    frame_admission::frame_layout::FrameContinuationCustody::LinkRegister { view, .. } => {
                        if let Some(lr_view) = config.environment.physical().model().view_named(view)
                            && lr_view.units.iter().all(|u| usize::from(u.0) < RegisterMask::CAPACITY)
                        {
                            let mut lm = RegisterMask::EMPTY;
                            for u in &lr_view.units {
                                lm.set(usize::from(u.0));
                            }
                            lr_mask = Some(lm);
                            ready = true;
                        }
                    }
                }
            }
            (sp_mask, lr_mask, ready)
        };

        let native_callee_saved_set = UnitBitSet::from_units(&callee_saved_units);
        let private_x64_callee_saved_set =
            register_environment::private_x64_saved_units(config.environment.physical())
                .map(UnitBitSet::from_units);
        let owner_register_units_set = owner_register_units.as_deref().map(UnitBitSet::from_units);

        Ok(Self {
            psi: config.psi,
            work_schedule: config.work_schedule,
            entry: config.entry,
            target: config.target,
            optimization_unit: config.optimization_unit,
            contracts: config.contracts,
            ordered_machines: config.ordered_machines,
            environment: config.environment,
            selections: config.selections,
            recovery_selections,
            budget_per_pass: config.budget_per_pass,
            custody: config.custody,
            installations: Some(config.installations),
            rule,
            search,
            availability,
            declared_form_rules,
            effect_catalog,
            preferences: Default::default(),
            view_info,
            footprints,
            abi,
            frame_constants,
            stack_pointer_units_mask,
            link_units_mask,
            demands_inline_units_ready,
            callee_saved_units,
            native_callee_saved_set,
            private_x64_callee_saved_set,
            storage_catalog,
            physical_identity,
            ipra_ctx,
            owner_register_units,
            owner_register_units_set,
            fatal_fault_check,
            retain_stage_inputs: config.retain_stage_inputs,
            retain_readback: config.retain_readback,
            has_fixed_activations: config.has_fixed_activations,
            collect_traffic_metrics: config.collect_traffic_metrics,
        })
    }

    pub const fn ipra_enabled(&self) -> bool {
        self.ipra_ctx.is_some()
    }

    pub const fn physical_identity(&self) -> [u8; 32] {
        self.physical_identity
    }

    pub const fn environment(&self) -> &ValidatedTargetRegisterEnvironment {
        &self.environment
    }

    pub fn new_ipra_table(&self) -> StreamedIpraClobberTable {
        StreamedIpraClobberTable::for_machines(self.ordered_machines.clone())
    }

    pub fn new_worker_scratch(&self) -> AllocationWorkerScratch {
        let mut scratch = AllocationWorkerScratch::default();
        scratch.placement.post_coloring_coalescing = self.search.post_coloring_coalescing;
        scratch
    }

    /// Build the exact bottom-up IPRA dependency DAG (or an edgeless DAG when
    /// IPRA is disabled) for work-stealing dynamic streaming.
    pub fn compute_ipra_dag(&self, summaries: &[SelectedCallSummary]) -> StreamedIpraDag {
        let count = self.ordered_machines.len();
        if count == 0 {
            return StreamedIpraDag {
                entries: Vec::new(),
                topo_order: Vec::new(),
                dep_counts: Vec::new(),
                dependent_offsets: vec![0],
                dependent_targets: Vec::new(),
            };
        }
        if !self.ipra_enabled() {
            return StreamedIpraDag {
                entries: (0..count)
                    .map(|index| WaveFunctionSchedule {
                        index,
                        ipra_eligible: false,
                        has_direct_internal_nontail_caller: false,
                    })
                    .collect(),
                topo_order: (0..count).collect(),
                dep_counts: vec![0; count],
                dependent_offsets: vec![0; count + 1],
                dependent_targets: Vec::new(),
            };
        }
        let dag = CallGraphDag::compute(summaries, &self.contracts);
        StreamedIpraDag {
            entries: dag
                .entries
                .into_iter()
                .map(|entry| WaveFunctionSchedule {
                    index: entry.index,
                    ipra_eligible: entry.ipra_eligible,
                    has_direct_internal_nontail_caller: entry.has_direct_internal_nontail_caller,
                })
                .collect(),
            topo_order: dag.topo_order,
            dep_counts: dag.dep_counts,
            dependent_offsets: dag.dependent_offsets,
            dependent_targets: dag.dependent_targets,
        }
    }

    /// Run Stage 06 (register allocation + invariant verification + callee-save
    /// requirements/storage + post-allocation lowering + frame layout + frame
    /// protocol + physical emission-fact capture) for one function.
    #[allow(clippy::too_many_arguments)]
    pub fn allocate_and_frame_function(
        &self,
        function_index: usize,
        selected_fn: SelectedFunction,
        value_ranges: Option<Arc<SelectedValueRanges>>,
        use_vex_xmm_saves: bool,
        ipra: &StreamedIpraClobberTable,
        ipra_eligible: bool,
        has_direct_internal_nontail_caller: bool,
        semantic: &EmissionProgramFacts,
        semantic_strictly_sorted: bool,
        selected_preverified: bool,
        scratch: &mut AllocationWorkerScratch,
        alloc: &mut AllocScratch,
    ) -> Result<AllocatedFunctionHandoff, RegisterAllocationError> {
        let machine = selected_fn.machine;
        let private_windows_x64 = self.uses_private_windows_x64(machine);
        let physical = self.environment.physical();

        // 1. Register allocation for this single function.
        let use_staged_policy = matches!(
            self.rule,
            Some(
                AllocationRecoveryRule::FixedViewCopies(_)
                    | AllocationRecoveryRule::PressureRematerialization { .. }
            )
        );
        let allocated = if use_staged_policy {
            self.allocate_single_function_via_staged_path(Arc::new(selected_fn))?
        } else {
            self.allocate_streamed_member(
                function_index,
                selected_fn,
                ipra,
                ipra_eligible,
                has_direct_internal_nontail_caller,
                private_windows_x64,
                scratch,
                alloc,
            )?
        };
        let SingleFunctionAllocated {
            function: final_fn,
            ranges,
            homes,
            recorded_transformations,
            had_runtime_spill,
        } = allocated;

        // 2. Post-allocation invariant verification on this function.
        // Skip redundant selected-IR invariant re-check when Stage 05 already
        // verified the exact unmodified function; register-home verification is
        // always enforced unconditionally.
        let selected_mutated =
            use_staged_policy || had_runtime_spill || !recorded_transformations.is_empty();
        let preverified = selected_preverified && !selected_mutated;
        let interference = if use_staged_policy || had_runtime_spill {
            InterferenceView::published(&ranges.interference)
        } else {
            scratch
                .recovery
                .reanalysis_scratch
                .placement_interference(&ranges)
        };
        verify_streamed_function_invariants(
            &self.contracts,
            value_ranges.as_deref(),
            &final_fn,
            &ranges,
            interference,
            &homes,
            &self.environment,
            &self.footprints,
            &mut scratch.invariants,
            preverified,
        )
        .map_err(|error| {
            RegisterAllocationError::Admission(AllocationAdmissionError::InvariantViolation(error))
        })?;

        // 3. Record manifest statistics before dropping ranges.
        let assignment_count = homes.assignments.len();
        let interference_count = interference.pair_count();
        let mut views_mask = RegisterMask::EMPTY;
        let mut high_views = Vec::new();
        let mut max_home_vreg = 0usize;
        for assignment in &homes.assignments {
            let bit = usize::from(assignment.view.0);
            if bit < RegisterMask::CAPACITY {
                views_mask.set(bit);
            } else {
                high_views.push(assignment.view);
            }
            max_home_vreg = max_home_vreg.max(assignment.virtual_register.0 as usize);
        }
        drop(ranges);

        // 4. Post-allocation machine lowering + declared-form optimization for 1 function.
        // Preserve eager call-record validation, including duplicate records.
        // A trusted leaf needs the checked context only for a diagnostic.
        use selected_instruction_analyses::PreparedFunctionEffects;
        let checked = std::cell::OnceCell::new();
        let effects = || {
            checked
                .get_or_init(|| {
                    PreparedFunctionEffects::for_streamed_function(
                        &final_fn,
                        &self.environment,
                        &self.effect_catalog,
                    )
                })
                .as_ref()
                .map_err(Clone::clone)
        };
        if !preverified
            || !final_fn.calls.is_empty()
            || !final_fn.normalized_foreign_calls.is_empty()
        {
            effects().map_err(|error| {
                RegisterAllocationError::PostAllocationMachine(
                    OptimizedPostAllocationMachinePipelineError::PostAllocation(
                        PostAllocationMachineError::MachineEffects(
                            selected_instruction_analyses::MachineEffectStageError::Analysis(error),
                        ),
                    ),
                )
            })?;
        }
        let (machine_rows, rule_run) = lower_single_function_rows(
            function_index,
            &final_fn,
            &homes,
            &effects,
            preverified.then_some(self.effect_catalog.as_ref()),
            physical,
            &self.view_info,
            &self.declared_form_rules,
            &mut scratch.lowering,
            &mut scratch.candidates,
        )
        .map_err(RegisterAllocationError::PostAllocationMachine)?;
        let instruction_count = machine_rows.instruction_count() as u64;
        let audit = self.retain_stage_inputs.then(|| {
            Box::new(RetainedFunctionAllocationAudit {
                function: Arc::new(final_fn.clone()),
                value_ranges: value_ranges.clone(),
                homes: homes.clone(),
            })
        });

        // 5. Fused single-pass post-allocation sweep for IPRA clobbers, callee-saved
        //    write walk, frame demands, allocated facts, frame layout/protocol, and
        //    all physical emission facts.
        let machine_fn = machine_rows.functions().at(0);
        let collected = match self.collect_post_allocation_facts_fused(
            &final_fn,
            &homes,
            max_home_vreg,
            machine_fn,
            use_vex_xmm_saves,
            ipra,
            ipra_eligible,
            private_windows_x64,
            semantic,
            semantic_strictly_sorted,
            scratch,
        )? {
            Some(facts) => facts,
            None => self.collect_post_allocation_facts_individual(
                &final_fn,
                &homes,
                machine_fn,
                use_vex_xmm_saves,
                ipra,
                ipra_eligible,
                private_windows_x64,
                semantic,
                semantic_strictly_sorted,
                scratch,
            )?,
        };
        drop(homes);

        let PostAllocCollectedFacts {
            ipra_clobbers,
            write_walk,
            callee_save_storage,
            demands,
            layout,
            protocol,
            assembly_return_result,
            termination_result,
            cpu_summary,
            stack_record,
            call_origins,
            foreign_calls,
            internal_calls,
            boundary_settlements,
            image_origins,
            temporary_stack,
            port_writes,
            private_references,
            import_locators,
            has_aarch64_cpu_probe,
            fixed_activation_bindings,
            modifies_owner_register,
            has_park_fixed_activation,
            park_boundaries,
            fatal_fault_check,
            traffic,
        } = collected;

        // Capture `cpu_origins` & `fault_origins` only when readback / audit / interrupts need them.
        let (cpu_origin_roster, cpu_origin_function, fault_origin_function) = if self
            .retain_readback
        {
            let instruction_roster = machine_fn
                .instructions()
                .map(|row| (machine, row.instruction))
                .collect();
            let cpu = installation_admission::selected::cpu_origins::capture_function(&final_fn);
            let fault = installation_admission::selected::fault_origins::capture_function(
                &final_fn,
                &machine_fn,
            );
            (instruction_roster, Some(cpu), Some(fault))
        } else {
            (Vec::new(), None, None)
        };

        Ok(AllocatedFunctionHandoff {
            function: final_fn,
            value_ranges,
            machine_rows,
            protocol,
            ipra_clobbers,
            facts: StreamedFunctionAllocationFacts {
                machine,
                layout,
                demands,
                write_walk,
                callee_save_storage,
                rule_run,
                instruction_count,
                assignment_count,
                interference_count,
                views_mask,
                high_views,
                had_runtime_spill,
                recorded_transformations,
                termination_result,
                assembly_return_result,
                cpu_summary,
                stack_record,
                call_origins,
                foreign_calls,
                internal_calls,
                boundary_settlements,
                image_origins,
                temporary_stack,
                port_writes,
                private_references,
                import_locators,
                has_aarch64_cpu_probe,
                fixed_activation_bindings,
                modifies_owner_register,
                has_park_fixed_activation,
                park_boundaries,
                fatal_fault_check,
                cpu_origin_roster,
                cpu_origin_function,
                fault_origin_function,
                traffic,
                audit,
            },
        })
    }

    /// Single lockstep linear sweep collecting all per-function post-allocation
    /// facts while `final_fn` and `machine_fn` are hot in L1/L2 cache. Returns
    /// `Ok(None)` only when blocks/instructions are not 1:1 aligned or the
    /// target lacks inline frame-unit masks.
    #[allow(clippy::too_many_arguments)]
    fn collect_post_allocation_facts_fused(
        &self,
        final_fn: &SelectedFunction,
        homes: &FunctionRegisterHomes,
        max_home_vreg: usize,
        machine_fn: post_allocation_machine::PostAllocationMachineFunction<'_>,
        use_vex_xmm_saves: bool,
        ipra: &StreamedIpraClobberTable,
        ipra_eligible: bool,
        private_windows_x64: bool,
        semantic: &EmissionProgramFacts,
        semantic_strictly_sorted: bool,
        scratch: &mut AllocationWorkerScratch,
    ) -> Result<Option<PostAllocCollectedFacts>, RegisterAllocationError> {
        const MAX_DENSE_HOME_VREGS: usize = 1_048_576;
        let machine = final_fn.machine;
        let physical = self.environment.physical();
        if !self.demands_inline_units_ready
            || max_home_vreg >= MAX_DENSE_HOME_VREGS
            || final_fn.machine != machine_fn.machine
            || final_fn.blocks.len() != machine_fn.blocks.len()
            || !final_fn
                .blocks
                .iter()
                .zip(machine_fn.blocks)
                .all(|(sel_block, mach_block)| {
                    sel_block.id == mach_block.block
                        && sel_block.instructions.len() + 1 == mach_block.instructions.len()
                })
        {
            return Ok(None);
        }

        if final_fn.machine != homes.machine {
            return Err(RegisterAllocationError::Admission(
                AllocationAdmissionError::Preservation(
                    crate::allocation::AllocatedCalleeSavedRequirementError::HomeRosterMismatch,
                ),
            ));
        }

        let hardware_entry = self
            .contracts
            .function_abi(machine)
            .is_some_and(|abi| abi.assembly_hardware_entry.is_some());
        let write_walk_saved = if !hardware_entry && private_windows_x64 {
            self.private_x64_callee_saved_set.as_ref().ok_or(
                RegisterAllocationError::Admission(AllocationAdmissionError::Preservation(
                    crate::allocation::AllocatedCalleeSavedRequirementError::UnsupportedTargetConvention,
                )),
            )?
        } else {
            &self.native_callee_saved_set
        };

        let home_len = if homes.assignments.is_empty() {
            0
        } else {
            max_home_vreg + 1
        };
        scratch.home_of.clear();
        scratch.home_of.resize(home_len, None);
        for assignment in &homes.assignments {
            let slot = assignment.virtual_register.0 as usize;
            if scratch.home_of[slot].is_some() {
                return Err(RegisterAllocationError::Admission(
                    AllocationAdmissionError::Preservation(
                        crate::allocation::AllocatedCalleeSavedRequirementError::DuplicateHome {
                            function: homes.machine,
                            virtual_register: assignment.virtual_register,
                        },
                    ),
                ));
            }
            scratch.home_of[slot] = Some((assignment.class, assignment.view));
        }

        let mut ipra_acc = if ipra_eligible {
            self.ipra_ctx.as_ref().map(|context| {
                StreamedIpraClobberAcc::begin(
                    &ipra.inner,
                    physical,
                    context,
                    private_windows_x64,
                    self.private_x64_callee_saved_set.as_ref(),
                )
            })
        } else {
            None
        };
        let mut write_walk_acc =
            StreamedWriteWalk::begin(physical, write_walk_saved, machine, hardware_entry);
        let mut allocated_facts_acc = crate::frame_layout::StreamedAllocatedFactsAcc::begin(
            final_fn,
            machine_fn,
            &self.environment,
            self.frame_constants.stack_pointer(),
        )
        .map_err(|error| RegisterAllocationError::Frame(PhysicalFrameError::FrameLayout(error)))?;
        let mut cpu_acc =
            StreamedCpuAcc::begin(self.target, physical.model(), final_fn, machine_fn.machine);
        let calls_sorted = final_fn.calls.is_sorted_by_key(|call| call.instruction);
        let sorted_calls = (!calls_sorted).then(|| {
            let mut sorted = final_fn.calls.iter().collect::<Vec<_>>();
            sorted.sort_by_key(|call| call.instruction);
            sorted
        });
        let mut stack_acc = StreamedStackAcc::begin(self.target, final_fn.calls.len());

        let call_occurrences = &mut scratch.call_occurrences;
        call_occurrences.clear();
        if calls_sorted {
            call_occurrences.resize_with(final_fn.calls.len(), || None);
        }
        let mut call_origin_cursor = 0usize;

        let is_windows_x64 = self.target == NativeTarget::windows_x64();
        let mut has_call = false;
        let mut needs_windows_shadow = false;
        let mut writes_link_register = false;
        let mut uncommitted_stack = false;
        let loans = &mut scratch.loans;
        loans.clear();
        let mask_contains = |mask: RegisterMask, unit: RegisterUnitId| {
            let bit = usize::from(unit.0);
            bit < RegisterMask::CAPACITY && mask.contains(bit)
        };

        let installed_execution = self
            .installations
            .as_deref()
            .and_then(|res| res.installed_entry_execution());
        let mut termination_result = check_privileged_termination_header(
            installed_execution,
            self.psi,
            self.target,
            self.entry,
        );
        let expected_trap_kind = if installed_execution.is_some() {
            SelectedInstructionKind::PrivilegedCrash
        } else {
            SelectedInstructionKind::Crash
        };

        let image_origins_vec = &mut scratch.image_origins_vec;
        image_origins_vec.clear();
        let mut image_origins_err: Option<&'static str> = None;
        let port_writes_vec = &mut scratch.port_writes_vec;
        port_writes_vec.clear();
        let mut port_writes_err: Option<&'static str> = None;

        let mut private_references = Vec::new();
        let mut import_locators = Vec::new();
        let mut has_aarch64_cpu_probe = false;
        let has_foreign_calls = !final_fn.normalized_foreign_calls.is_empty();
        scratch.seen_instruction_ids.clear();

        let owner_units_set = if self.has_fixed_activations {
            self.owner_register_units_set.as_ref()
        } else {
            None
        };
        let mut modifies_owner_register = false;

        let mut fatal_fault_check = if !self.fatal_fault_check {
            StreamedFatalFaultCheck::NotApplicable
        } else if has_foreign_calls {
            StreamedFatalFaultCheck::ForeignDependency
        } else {
            StreamedFatalFaultCheck::Verified
        };
        let check_fatal_fault_inline =
            self.fatal_fault_check && fatal_fault_check == StreamedFatalFaultCheck::Verified;

        let mut traffic = AllocationTrafficMetrics::default();

        let mut prev_inst_id: Option<SelectedInstructionId> = None;
        let mut ids_strictly_increasing = true;
        let home_of = scratch.home_of.as_slice();

        for (sel_block, mach_block) in final_fn.blocks.iter().zip(machine_fn.blocks) {
            write_walk_acc.begin_block().map_err(|error| {
                RegisterAllocationError::Admission(AllocationAdmissionError::Preservation(error))
            })?;
            allocated_facts_acc.visit_block_terminator(&sel_block.terminator);

            let block_id = sel_block.id;
            let body_len = sel_block.instructions.len();
            let term_inst = selected_instructions::terminator_instruction(&sel_block.terminator);
            let block_is_trap_terminator = matches!(
                sel_block.terminator,
                selected_instructions::SelectedTerminator::EliminateEmpty { .. }
                    | selected_instructions::SelectedTerminator::Crash { .. }
                    | selected_instructions::SelectedTerminator::OperationTrap { .. }
            );

            for (inst_idx, sel_inst) in sel_block
                .instructions
                .iter()
                .chain(std::iter::once(term_inst))
                .enumerate()
            {
                let is_terminator = inst_idx == body_len;
                let mach_inst = mach_block.instructions.at(inst_idx);
                if sel_inst.id != mach_inst.instruction {
                    return Ok(None);
                }
                if let Some(prev) = prev_inst_id
                    && sel_inst.id <= prev
                {
                    ids_strictly_increasing = false;
                }
                prev_inst_id = Some(sel_inst.id);

                // 1. IPRA clobbers.
                if let Some(acc) = ipra_acc.as_mut() {
                    acc.visit_instruction(sel_inst, home_of);
                }

                // 2. Callee-saved write walk.
                write_walk_acc
                    .visit_instruction(block_id, sel_inst, home_of)
                    .map_err(|error| {
                        RegisterAllocationError::Admission(AllocationAdmissionError::Preservation(
                            error,
                        ))
                    })?;

                // 3. Frame demands (calls, Windows shadow, LR write, uncommitted SP, stable loans).
                if matches!(
                    mach_inst.alternative.key.family,
                    selected_instructions::MachineAlternativeFamily::CallScalar
                        | selected_instructions::MachineAlternativeFamily::InvokeNoNormal
                        | selected_instructions::MachineAlternativeFamily::CallUnit
                        | selected_instructions::MachineAlternativeFamily::CallAggregate
                        | selected_instructions::MachineAlternativeFamily::NormalizedForeignCall
                ) {
                    has_call = true;
                    if is_windows_x64 && !needs_windows_shadow {
                        let is_private_call =
                            final_fn
                                .call(mach_inst.instruction)
                                .is_some_and(|contract| {
                                    contract.call.call_plan.shadow_bytes == 0
                                        && contract.call.target.machine().is_some_and(|callee| {
                                            self.uses_private_windows_x64(callee)
                                        })
                                });
                        if !is_private_call {
                            needs_windows_shadow = true;
                        }
                    }
                }
                if !writes_link_register
                    && let Some(units) = self.link_units_mask
                    && mach_inst
                        .unit_defs
                        .iter()
                        .chain(&mach_inst.unit_clobbers)
                        .any(|unit| mask_contains(units, *unit))
                {
                    writes_link_register = true;
                }
                if !uncommitted_stack && let Some(units) = self.stack_pointer_units_mask {
                    let instruction_uses_uncommitted = match mach_inst.alternative.encoded.stack {
                        selected_instructions::MachineEncodedStackEffect::TemporaryBytesV1 {
                            ..
                        }
                        | selected_instructions::MachineEncodedStackEffect::CallReturnAddressLifecycleV1 { .. } => true,
                        selected_instructions::MachineEncodedStackEffect::PopBytesV1 { .. } => {
                            false
                        }
                        selected_instructions::MachineEncodedStackEffect::UnchangedV1 => mach_inst
                            .unit_defs
                            .iter()
                            .chain(&mach_inst.unit_clobbers)
                            .any(|unit| mask_contains(units, *unit)),
                    };
                    if instruction_uses_uncommitted {
                        uncommitted_stack = true;
                    }
                }
                if let Some(post_allocation_machine::PhysicalAddressOperation::Frame(
                    selected_instructions::FrameSlotAccess {
                        access: selected_instructions::FrameSlotAccessKind::Address,
                        slot: selected_instructions::FrameStorageSlotId::Local(slot),
                        ..
                    },
                )) = mach_inst.address()
                    && !matches!(
                        slot,
                        selected_instructions::LocalStorageSlotId::Spill { .. }
                    )
                {
                    loans.push(slot);
                }

                // 4. Allocated frame facts (slot exposure + x86 bit-scan homes).
                allocated_facts_acc.visit_instruction(block_id, &mach_inst);

                // 5. Privileged termination verification.
                if termination_result.is_ok() {
                    if !is_terminator {
                        if sel_inst.kind == SelectedInstructionKind::PrivilegedCrash {
                            termination_result = Err(Arc::from(
                                "privileged stop is not an exact nonreturning terminator",
                            ));
                        }
                    } else if block_is_trap_terminator && sel_inst.kind != expected_trap_kind
                        || !block_is_trap_terminator
                            && sel_inst.kind == SelectedInstructionKind::PrivilegedCrash
                    {
                        termination_result = Err(Arc::from(
                            "trap realization differs from its admitted execution domain",
                        ));
                    }
                }

                // 6. Per-function CPU footprint summary.
                cpu_acc.visit_instruction(sel_inst, &mach_inst, is_terminator);

                // 7. Physical stack demand + temporary stack bound.
                stack_acc.visit_instruction(
                    sel_inst,
                    &mach_inst,
                    &final_fn.calls,
                    sorted_calls.as_deref(),
                );

                // 8. Internal call origins (O(1) cursor match while IDs are strictly increasing).
                if !call_occurrences.is_empty() && ids_strictly_increasing {
                    while call_origin_cursor < final_fn.calls.len()
                        && final_fn.calls[call_origin_cursor].instruction < sel_inst.id
                    {
                        call_origin_cursor += 1;
                    }
                    while call_origin_cursor < final_fn.calls.len()
                        && final_fn.calls[call_origin_cursor].instruction == sel_inst.id
                    {
                        call_occurrences[call_origin_cursor] = Some(
                            crate::call_origins::instruction_origin_from_row(block_id, sel_inst),
                        );
                        call_origin_cursor += 1;
                    }
                }

                // 9 & 10. Image address origins and port writes (body instructions only).
                if !is_terminator {
                    if image_origins_err.is_none()
                        && let Err(error) = crate::image_origins::record_instruction(
                            final_fn,
                            block_id,
                            sel_inst,
                            image_origins_vec,
                        )
                    {
                        image_origins_err = Some(error);
                    }
                    if port_writes_err.is_none()
                        && let Err(error) = crate::physical_facts::record_port_write_instruction(
                            machine,
                            sel_inst,
                            port_writes_vec,
                        )
                    {
                        port_writes_err = Some(error);
                    }
                }

                // 11. Function imports & private function references.
                if !has_aarch64_cpu_probe
                    && matches!(
                        sel_inst.kind,
                        SelectedInstructionKind::RegisterAccess {
                            operation: selected_instructions::RegisterOperation::CpuFeatureProbe(
                                target::CpuFeature::Aarch64(_)
                            )
                        }
                    )
                {
                    has_aarch64_cpu_probe = true;
                }
                if let SelectedInstructionKind::ImageAddress { reference } = sel_inst.kind
                    && let Some(SelectedImageAddressReference::PrivateFunction { identity }) =
                        final_fn.payloads.image(reference)
                {
                    private_references.push(identity);
                }
                if has_foreign_calls {
                    scratch.seen_instruction_ids.push(sel_inst.id);
                }

                // 12. Fixed-activation owner register clobber detection.
                if !modifies_owner_register
                    && let Some(owner_units) = owner_units_set
                    && mach_inst
                        .unit_defs
                        .iter()
                        .chain(&mach_inst.unit_clobbers)
                        .any(|unit| owner_units.contains(*unit))
                {
                    modifies_owner_register = true;
                }

                // 13. Fatal-interrupt software-fault exclusion check.
                if check_fatal_fault_inline
                    && fatal_fault_check == StreamedFatalFaultCheck::Verified
                    && let Some(failure) = check_fatal_fault_instruction(
                        machine,
                        sel_inst,
                        &mach_inst,
                        &self.ordered_machines,
                    )
                {
                    fatal_fault_check = failure;
                }

                // 14. Optional allocation traffic counters.
                if self.collect_traffic_metrics {
                    record_instruction_traffic(&mut traffic, sel_inst);
                }
            }
        }

        let ipra_clobbers = ipra_acc.and_then(|acc| acc.finish().map(|units| (machine, units)));
        let write_walk = write_walk_acc.finish();
        let callee_save_storage = crate::frame_layout::derive_storage_function(
            write_walk.requirements(),
            &self.storage_catalog,
        )
        .map_err(|error| {
            RegisterAllocationError::Frame(PhysicalFrameError::CalleeSaveStorage(error))
        })?;

        if loans.len() > 1 {
            if !loans.is_sorted() {
                loans.sort_unstable();
            }
            loans.dedup();
        }
        let call_shadow_bytes = if !has_call {
            None
        } else if !is_windows_x64 {
            Some(0)
        } else if needs_windows_shadow {
            Some(32)
        } else {
            Some(0)
        };
        let local_overlays = if machine_fn.local_storage_slots.is_empty() {
            Vec::new()
        } else {
            frame_admission::frame_layout::local_storage_overlays_with_scratch(
                &machine_fn,
                Some(final_fn),
                &mut scratch.overlays,
            )
        };
        let demands = FunctionFrameDemands {
            machine,
            call_shadow_bytes,
            private_windows_x64,
            writes_link_register,
            uses_uncommitted_stack: uncommitted_stack,
            stable_address_loans: loans.to_vec(),
            local_overlays,
            local_storage_slots: machine_fn.local_storage_slots.to_vec(),
            outgoing_arguments: machine_fn.outgoing_arguments.to_vec(),
        };

        let callee_save_slots = AllocationWorkerScratch::frame_slots(
            &mut scratch.callee_save_slots,
            &callee_save_storage,
        );
        let mut layout = crate::frame_layout::function_layout(
            self.frame_constants,
            TargetFrameLayoutPolicy::CanonicalOrdinaryCallFrameV1,
            machine,
            demands.call_shadow_bytes,
            demands.writes_link_register,
            demands.uses_uncommitted_stack,
            &final_fn.outgoing_arguments,
            &final_fn.local_storage_slots,
            &demands.local_overlays,
            demands.stable_address_loans.clone(),
            callee_save_storage.abstract_area_bytes,
            callee_save_slots,
        )
        .map_err(|error| RegisterAllocationError::Frame(PhysicalFrameError::FrameLayout(error)))?;
        layout.use_vex_xmm_saves = use_vex_xmm_saves;
        allocated_facts_acc
            .finish(&mut layout, final_fn, machine_fn)
            .map_err(|error| {
                RegisterAllocationError::Frame(PhysicalFrameError::FrameLayout(error))
            })?;

        let protocol = crate::frame_protocol::plan_function_frame_protocol(
            &layout,
            &self.environment,
            &mut scratch.bare_leaf,
        )
        .map_err(|error| {
            RegisterAllocationError::Frame(PhysicalFrameError::FrameProtocol(error))
        })?;

        let assembly_return_result = crate::assembly_returns::validate_function(
            self.target,
            &self.contracts,
            physical,
            final_fn,
            machine_fn,
            &layout,
            &protocol,
        );
        let cpu_summary = cpu_acc.finish(&layout, &protocol);
        if has_foreign_calls {
            if !ids_strictly_increasing && !scratch.seen_instruction_ids.is_sorted() {
                scratch.seen_instruction_ids.sort_unstable();
            }
            for call in &final_fn.normalized_foreign_calls {
                private_references.extend(
                    call.call
                        .callbacks
                        .iter()
                        .map(|callback| callback.callback_function),
                );
                if scratch
                    .seen_instruction_ids
                    .binary_search(&call.instruction)
                    .is_ok()
                    && let Some(locator) = call.call.binding.import_locator()
                {
                    import_locators.push(locator.to_owned());
                }
            }
        }
        let temporary_stack = FunctionTemporaryStack {
            machine,
            byte_count: stack_acc.temporary_bytes(),
        };
        let stack_record = stack_acc.finish(
            final_fn,
            &layout,
            machine_fn.machine,
            has_foreign_calls.then_some(scratch.seen_instruction_ids.as_slice()),
        );
        let call_origins = if final_fn.calls.is_empty() || (calls_sorted && ids_strictly_increasing)
        {
            crate::call_origins::from_resolved_occurrences(final_fn, call_occurrences.drain(..))
        } else {
            crate::call_origins::capture_function(final_fn)
        };
        let foreign_calls_vec = &mut scratch.foreign_calls_vec;
        foreign_calls_vec.clear();
        let foreign_calls = crate::foreign_call_plans::capture_function(
            self.target,
            &self.environment,
            &self.contracts,
            final_fn,
            Some(&layout),
            foreign_calls_vec,
        )
        .map(|()| foreign_calls_vec.drain(..).collect());
        let internal_calls = crate::internal_call_plans::capture_function(
            &self.contracts,
            &layout,
            semantic,
            semantic_strictly_sorted,
            final_fn,
        );
        let boundary_settlements = PhysicalBoundarySettlementFunction {
            machine,
            rows: crate::boundary_settlements::capture_function(final_fn),
        };
        let image_origins = if let Some(error) = image_origins_err {
            Err(error)
        } else {
            Ok(image_origins_vec.drain(..).collect())
        };
        let port_writes = if let Some(error) = port_writes_err {
            Err(error)
        } else {
            Ok(port_writes_vec.drain(..).collect())
        };
        let (fixed_activation_bindings, has_park_fixed_activation, park_boundaries) =
            if self.has_fixed_activations {
                collect_function_fixed_activation_bindings(final_fn)
            } else {
                (Vec::new(), false, Vec::new())
            };
        if check_fatal_fault_inline
            && !ids_strictly_increasing
            && fatal_fault_check == StreamedFatalFaultCheck::Verified
        {
            fatal_fault_check =
                check_fatal_fault_exclusion_function(final_fn, machine_fn, &self.ordered_machines);
        }

        Ok(Some(PostAllocCollectedFacts {
            ipra_clobbers,
            write_walk,
            callee_save_storage,
            demands,
            layout,
            protocol,
            assembly_return_result,
            termination_result,
            cpu_summary,
            stack_record,
            call_origins,
            foreign_calls,
            internal_calls,
            boundary_settlements,
            image_origins,
            temporary_stack,
            port_writes,
            private_references,
            import_locators,
            has_aarch64_cpu_probe,
            fixed_activation_bindings,
            modifies_owner_register,
            has_park_fixed_activation,
            park_boundaries,
            fatal_fault_check,
            traffic,
        }))
    }

    /// Per-collector reference path used when target inline frame masks are
    /// unavailable or blocks are not 1:1 aligned, and verified against
    /// [`Self::collect_post_allocation_facts_fused`] in unit tests.
    #[allow(clippy::too_many_arguments)]
    fn collect_post_allocation_facts_individual(
        &self,
        final_fn: &SelectedFunction,
        homes: &FunctionRegisterHomes,
        machine_fn: post_allocation_machine::PostAllocationMachineFunction<'_>,
        use_vex_xmm_saves: bool,
        ipra: &StreamedIpraClobberTable,
        ipra_eligible: bool,
        private_windows_x64: bool,
        semantic: &EmissionProgramFacts,
        semantic_strictly_sorted: bool,
        scratch: &mut AllocationWorkerScratch,
    ) -> Result<PostAllocCollectedFacts, RegisterAllocationError> {
        let machine = final_fn.machine;
        let physical = self.environment.physical();
        let ipra_clobbers = if ipra_eligible && let Some(context) = self.ipra_ctx.as_ref() {
            ipra.inner
                .compute_function_clobbers(final_fn, homes, physical, context, private_windows_x64)
                .map(|units| (machine, units))
        } else {
            None
        };
        let hardware_entry = self
            .contracts
            .function_abi(machine)
            .is_some_and(|abi| abi.assembly_hardware_entry.is_some());
        let write_walk = DirectTraversal::walk_function_isolated(
            physical,
            &self.callee_saved_units,
            final_fn,
            homes,
            hardware_entry,
            private_windows_x64,
        )
        .map_err(|error| {
            RegisterAllocationError::Admission(AllocationAdmissionError::Preservation(error))
        })?;
        let callee_save_storage = crate::frame_layout::derive_storage_function(
            write_walk.requirements(),
            &self.storage_catalog,
        )
        .map_err(|error| {
            RegisterAllocationError::Frame(PhysicalFrameError::CalleeSaveStorage(error))
        })?;
        let demands = prepare_function_frame_demands_with_scratch(
            self.target,
            &self.contracts,
            &machine_fn,
            Some(final_fn),
            &self.environment,
            &mut scratch.overlays,
        )
        .map_err(|error| RegisterAllocationError::Frame(PhysicalFrameError::FrameLayout(error)))?;
        let callee_save_slots = AllocationWorkerScratch::frame_slots(
            &mut scratch.callee_save_slots,
            &callee_save_storage,
        );
        let mut layout = crate::frame_layout::function_layout(
            self.frame_constants,
            TargetFrameLayoutPolicy::CanonicalOrdinaryCallFrameV1,
            machine,
            demands.call_shadow_bytes,
            demands.writes_link_register,
            demands.uses_uncommitted_stack,
            &final_fn.outgoing_arguments,
            &final_fn.local_storage_slots,
            &demands.local_overlays,
            demands.stable_address_loans.clone(),
            callee_save_storage.abstract_area_bytes,
            callee_save_slots,
        )
        .map_err(|error| RegisterAllocationError::Frame(PhysicalFrameError::FrameLayout(error)))?;
        layout.use_vex_xmm_saves = use_vex_xmm_saves;
        crate::frame_layout::bind_allocated_facts(
            &mut layout,
            final_fn,
            machine_fn,
            &self.environment,
        )
        .map_err(|error| RegisterAllocationError::Frame(PhysicalFrameError::FrameLayout(error)))?;
        let protocol = crate::frame_protocol::plan_function_frame_protocol(
            &layout,
            &self.environment,
            &mut scratch.bare_leaf,
        )
        .map_err(|error| {
            RegisterAllocationError::Frame(PhysicalFrameError::FrameProtocol(error))
        })?;
        let assembly_return_result = crate::assembly_returns::validate_function(
            self.target,
            &self.contracts,
            physical,
            final_fn,
            machine_fn,
            &layout,
            &protocol,
        );
        let termination_result = verify_privileged_termination_function(
            self.installations
                .as_deref()
                .and_then(|res| res.installed_entry_execution()),
            self.psi,
            self.target,
            self.entry,
            final_fn,
        );
        let cpu_summary = measure_streamed_function(
            self.target,
            physical.model(),
            final_fn,
            machine_fn,
            &layout,
            &protocol,
        );
        let stack_record = capture_streamed_function(self.target, final_fn, &layout, machine_fn);
        let call_origins = crate::call_origins::capture_function(final_fn);
        let foreign_calls_vec = &mut scratch.foreign_calls_vec;
        foreign_calls_vec.clear();
        let foreign_calls = crate::foreign_call_plans::capture_function(
            self.target,
            &self.environment,
            &self.contracts,
            final_fn,
            Some(&layout),
            foreign_calls_vec,
        )
        .map(|()| foreign_calls_vec.drain(..).collect());
        let internal_calls = crate::internal_call_plans::capture_function(
            &self.contracts,
            &layout,
            semantic,
            semantic_strictly_sorted,
            final_fn,
        );
        let boundary_settlements = PhysicalBoundarySettlementFunction {
            machine,
            rows: crate::boundary_settlements::capture_function(final_fn),
        };
        let image_origins_vec = &mut scratch.image_origins_vec;
        image_origins_vec.clear();
        let image_origins = crate::image_origins::capture_function(final_fn, image_origins_vec)
            .map(|()| image_origins_vec.drain(..).collect());
        let temporary_stack = crate::physical_facts::temporary_stack_for_function(machine_fn);
        let port_writes_vec = &mut scratch.port_writes_vec;
        port_writes_vec.clear();
        let port_writes = crate::physical_facts::extend_port_writes_for_function(
            machine,
            final_fn.instructions(),
            port_writes_vec,
        )
        .map(|()| port_writes_vec.drain(..).collect());
        let (private_references, import_locators, has_aarch64_cpu_probe) =
            collect_function_imports(final_fn);
        let (
            fixed_activation_bindings,
            modifies_owner_register,
            has_park_fixed_activation,
            park_boundaries,
        ) = if self.has_fixed_activations {
            collect_function_fixed_activation_facts(
                final_fn,
                machine_fn,
                self.owner_register_units.as_deref(),
            )
        } else {
            (Vec::new(), false, false, Vec::new())
        };
        let fatal_fault_check = if self.fatal_fault_check {
            check_fatal_fault_exclusion_function(final_fn, machine_fn, &self.ordered_machines)
        } else {
            StreamedFatalFaultCheck::NotApplicable
        };
        let traffic = if self.collect_traffic_metrics {
            measure_function_traffic(final_fn)
        } else {
            AllocationTrafficMetrics::default()
        };
        Ok(PostAllocCollectedFacts {
            ipra_clobbers,
            write_walk,
            callee_save_storage,
            demands,
            layout,
            protocol,
            assembly_return_result,
            termination_result,
            cpu_summary,
            stack_record,
            call_origins,
            foreign_calls,
            internal_calls,
            boundary_settlements,
            image_origins,
            temporary_stack,
            port_writes,
            private_references,
            import_locators,
            has_aarch64_cpu_probe,
            fixed_activation_bindings,
            modifies_owner_register,
            has_park_fixed_activation,
            park_boundaries,
            fatal_fault_check,
            traffic,
        })
    }

    /// Stitch compact per-function Stage 06 facts into `FinalizedStreamedAllocation`,
    /// enforcing every budget, root check, storage check, and frame layout check.
    pub fn finalize(
        mut self,
        collected: Vec<StreamedFunctionAllocationFacts>,
        semantic: &EmissionProgramFacts,
        optimization_history: SelectedOptimizationRecord,
        has_structural_changes: bool,
        pair_rule_phase: Option<OptimizationExecutionPhase>,
    ) -> Result<FinalizedStreamedAllocation, RegisterAllocationError> {
        let count = collected.len();
        let mut layouts = Vec::with_capacity(count);
        let mut demands_functions = Vec::with_capacity(count);
        let mut callee_save_storage_functions = Vec::with_capacity(count);
        let mut rule_runs = Vec::with_capacity(count);
        let mut traversal =
            DirectTraversal::new(self.environment.physical(), &self.callee_saved_units);
        traversal.reserve_functions(count);

        let mut total_instructions = 0u64;
        let mut total_assignments = 0usize;
        let mut total_interferences = 0usize;
        let mut views_mask = RegisterMask::EMPTY;
        let mut high_views = Vec::new();
        let mut any_runtime_spill = false;
        let mut all_transformations = optimization_history.transformations.clone();

        let mut termination: Result<(), Arc<str>> = Ok(());
        let mut assembly_return_result: Result<(), &'static str> = Ok(());
        let mut cpu_summaries = Vec::with_capacity(count);
        let mut stack_records = Vec::with_capacity(count);
        let mut stack_error: Option<&'static str> = None;
        let mut call_origin_functions = Vec::with_capacity(count);
        let mut foreign_calls_vec = Vec::new();
        let mut foreign_call_error: Option<ForeignCallPlanError> = None;
        let mut internal_call_functions = Vec::with_capacity(count);
        let mut boundary_settlement_functions = Vec::with_capacity(count);
        let mut image_origin_rows = Vec::new();
        let mut image_origin_error: Option<&'static str> = None;
        let mut temporary_stack = Vec::with_capacity(count);
        let mut port_writes_vec = Vec::new();
        let mut port_writes_error: Option<&'static str> = None;

        let mut import_facts = StreamedImportFacts::default();
        let mut fixed_activation_facts = StreamedFixedActivationFacts::default();
        let mut fatal_fault_check = if self.fatal_fault_check {
            StreamedFatalFaultCheck::Verified
        } else {
            StreamedFatalFaultCheck::NotApplicable
        };

        let mut cpu_origin_roster = Vec::new();
        let mut cpu_origin_functions =
            Vec::with_capacity(if self.retain_readback { count } else { 0 });
        let mut fault_origin_functions =
            Vec::with_capacity(if self.retain_readback { count } else { 0 });
        let mut fault_origin_error: Option<String> = None;
        let mut traffic_metrics = AllocationTrafficMetrics::default();

        let mut audit_functions =
            Vec::with_capacity(if self.retain_stage_inputs { count } else { 0 });
        let mut audit_homes = Vec::with_capacity(if self.retain_stage_inputs { count } else { 0 });
        let mut audit_ranges = Vec::new();

        for item in collected {
            layouts.push(item.layout);
            demands_functions.push(item.demands);
            traversal.merge_walk(item.write_walk).map_err(|error| {
                RegisterAllocationError::Admission(AllocationAdmissionError::Preservation(error))
            })?;
            callee_save_storage_functions.push(item.callee_save_storage);
            rule_runs.push(item.rule_run);
            total_instructions = total_instructions.saturating_add(item.instruction_count);
            total_assignments = total_assignments.saturating_add(item.assignment_count);
            total_interferences = total_interferences.saturating_add(item.interference_count);
            for bit in item.views_mask.iter_ones() {
                views_mask.set(usize::from(bit));
            }
            high_views.extend(item.high_views);
            any_runtime_spill |= item.had_runtime_spill;
            all_transformations.extend(item.recorded_transformations);

            if termination.is_ok()
                && let Err(error) = item.termination_result
            {
                termination = Err(error);
            }
            if assembly_return_result.is_ok()
                && let Err(error) = item.assembly_return_result
            {
                assembly_return_result = Err(error);
            }
            cpu_summaries.push(item.cpu_summary);
            match item.stack_record {
                Ok(record) => stack_records.push(record),
                Err(error) if stack_error.is_none() => stack_error = Some(error),
                Err(_) => {}
            }
            call_origin_functions.push(item.call_origins);
            match item.foreign_calls {
                Ok(calls) if foreign_call_error.is_none() => foreign_calls_vec.extend(calls),
                Ok(_) => {}
                Err(error) if foreign_call_error.is_none() => foreign_call_error = Some(error),
                Err(_) => {}
            }
            internal_call_functions.push(item.internal_calls);
            boundary_settlement_functions.push(item.boundary_settlements);
            match item.image_origins {
                Ok(rows) if image_origin_error.is_none() => image_origin_rows.extend(rows),
                Ok(_) => {}
                Err(error) if image_origin_error.is_none() => image_origin_error = Some(error),
                Err(_) => {}
            }
            temporary_stack.push(item.temporary_stack);
            match item.port_writes {
                Ok(rows) if port_writes_error.is_none() => port_writes_vec.extend(rows),
                Ok(_) => {}
                Err(error) if port_writes_error.is_none() => port_writes_error = Some(error),
                Err(_) => {}
            }
            import_facts
                .private_references
                .extend(item.private_references);
            import_facts.import_locators.extend(item.import_locators);
            import_facts.has_aarch64_cpu_probe |= item.has_aarch64_cpu_probe;

            if self.has_fixed_activations {
                for binding in item.fixed_activation_bindings {
                    if !fixed_activation_facts
                        .bindings
                        .iter()
                        .any(|existing| existing == &binding)
                    {
                        fixed_activation_facts.bindings.push(binding);
                    }
                }
                if item.modifies_owner_register {
                    fixed_activation_facts
                        .owner_register_clobbered_machines
                        .push(item.machine);
                }
                if item.has_park_fixed_activation {
                    fixed_activation_facts.park_machines.push(item.machine);
                }
                if !item.park_boundaries.is_empty() {
                    fixed_activation_facts
                        .park_boundaries_by_machine
                        .push((item.machine, item.park_boundaries));
                }
            }

            if self.fatal_fault_check
                && fatal_fault_check == StreamedFatalFaultCheck::Verified
                && item.fatal_fault_check != StreamedFatalFaultCheck::Verified
            {
                fatal_fault_check = item.fatal_fault_check;
            }

            if self.retain_readback {
                cpu_origin_roster.extend(item.cpu_origin_roster);
                if let Some(function_cpu) = item.cpu_origin_function {
                    cpu_origin_functions.push(function_cpu);
                }
                if let Some(fault_result) = item.fault_origin_function {
                    match fault_result {
                        Ok(function_fault) if fault_origin_error.is_none() => {
                            fault_origin_functions.push(function_fault);
                        }
                        Ok(_) => {}
                        Err(error) if fault_origin_error.is_none() => {
                            fault_origin_error = Some(error);
                        }
                        Err(_) => {}
                    }
                }
            }

            if self.collect_traffic_metrics {
                traffic_metrics.spill_stores = traffic_metrics
                    .spill_stores
                    .saturating_add(item.traffic.spill_stores);
                traffic_metrics.spill_reloads = traffic_metrics
                    .spill_reloads
                    .saturating_add(item.traffic.spill_reloads);
                traffic_metrics.register_copies = traffic_metrics
                    .register_copies
                    .saturating_add(item.traffic.register_copies);
                traffic_metrics.total_instructions = traffic_metrics
                    .total_instructions
                    .saturating_add(item.traffic.total_instructions);
            }

            if let Some(audit) = item.audit {
                if let Some(ranges) = audit.value_ranges {
                    audit_ranges.push((item.machine, ranges));
                }
                audit_functions.push(audit.function);
                audit_homes.push(audit.homes);
            }
        }

        // Enforce post-allocation declared-form optimization budget across the whole program.
        let post_alloc_opt_run = self
            .declared_form_rules
            .finish(total_instructions, rule_runs, self.budget_per_pass)
            .map_err(|error| {
                RegisterAllocationError::PostAllocationMachine(
                    OptimizedPostAllocationMachinePipelineError::Optimization(error),
                )
            })?;

        // Enforce callee-saved preservation budget across the whole program.
        let preservation_usage = register_writes_work::usage(&traversal).map_err(|error| {
            RegisterAllocationError::Admission(AllocationAdmissionError::Preservation(error))
        })?;
        let preservation_extent = register_writes_work::extent(&traversal).map_err(|error| {
            RegisterAllocationError::Admission(AllocationAdmissionError::Preservation(error))
        })?;
        let preservation_ceiling = self.budget_per_pass.for_extent(preservation_extent);
        if !preservation_usage.within(preservation_ceiling) {
            return Err(RegisterAllocationError::Admission(
                AllocationAdmissionError::Preservation(
                    crate::allocation::AllocatedCalleeSavedRequirementError::BudgetExceeded {
                        required: preservation_usage,
                        budget: preservation_ceiling,
                    },
                ),
            ));
        }

        // Build either the compact 42 KiB header-only program or the full audit program.
        let phase_receipt = PostAllocationMachinePhaseReceipt::from_parts(
            post_alloc_opt_run.complete_selection(),
            post_alloc_opt_run.phase_selections(),
        );
        if high_views.len() > 1 {
            if !high_views.is_sorted() {
                high_views.sort_unstable();
            }
            high_views.dedup();
        }
        let distinct_views = views_mask.count_ones() as usize + high_views.len();

        let (header_program, demands, storage, frame, audit_allocation, audit_machine) = if self
            .retain_stage_inputs
        {
            self.contracts = retained_contracts(&self.contracts, audit_ranges);
            self.finalize_with_audit(
                audit_functions,
                audit_homes,
                traversal.into_functions(),
                preservation_usage,
                callee_save_storage_functions,
                demands_functions,
                layouts,
                all_transformations,
                any_runtime_spill,
                total_assignments,
                distinct_views,
                total_interferences,
                optimization_history,
                has_structural_changes,
                pair_rule_phase,
            )?
        } else {
            let empty_fn = Arc::new(SelectedFunction {
                contracts: Arc::new(SelectedFunctionContracts {
                    payloads: Default::default(),
                    structural_block_parameters: Vec::new(),
                    machine: self.entry,
                    attachment: None,
                    provenance: Default::default(),
                    structural: None,
                    local_storage_slots: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    virtual_registers: Vec::new(),
                }),
                entry_block: SelectedBlockId(0),
                blocks: Vec::new().into(),
            });
            let header_selected_functions =
                selected_functions_from_shared((0..count).map(|_| Arc::clone(&empty_fn)).collect());
            let header_selected_plan = Arc::new(SelectedInstructionPlan {
                contracts: Arc::clone(&self.contracts),
                psi: self.psi,
                work_schedule: self.work_schedule,
                target: self.target,
                entry: self.entry,
                functions: header_selected_functions.clone(),
            });
            let header_homes = Arc::new(RegisterHomePlan {
                selected: Arc::clone(&header_selected_plan),
                register_environment: self.environment.identity(),
                allocator_availability: self.availability.receipt().identity(),
                functions: Vec::new(),
            });
            let manifest = Arc::new(PostAllocationOptimizationManifest {
                stage: PostAllocationManifestStage::RegisterHomes,
                optimization_unit: self.custody.optimization_unit,
                selection: self.custody.selection,
                budget_per_pass: self.custody.budget_per_pass,
                target: self.target,
                selected: SelectedInstructionPlanHandle::of(&header_selected_plan),
                selected_lowering_output: optimization_history.selected_lowering_output,
                pre_allocation_output: optimization_history.pre_allocation_output,
                selected_transformations: all_transformations,
                register_environment: self.environment.identity(),
                allocator_availability: self.availability.receipt().identity(),
                homes: RegisterHomePlanHandle::of(&header_homes),
                spills: if any_runtime_spill {
                    PostAllocationSpillStatus::RealizedInSelectedProgram
                } else {
                    PostAllocationSpillStatus::NotRequiredForValidatedHomePlan
                },
                frame: PostAllocationUnavailableData::Unavailable,
                emission: PostAllocationUnavailableData::Unavailable,
                publication: PostAllocationUnavailableData::Unavailable,
                statistics: PostAllocationStatistics {
                    functions: count as u64,
                    assignments: total_assignments as u64,
                    distinct_physical_views: distinct_views as u64,
                    virtual_interferences: total_interferences as u64,
                    fixed_view_transitions: 0,
                },
            });
            let preservation = Arc::new(AllocatedCalleeSavedRequirementPlan {
                selected: SelectedInstructionPlanHandle::of(&header_selected_plan),
                homes: RegisterHomePlanHandle::of(&header_homes),
                post_allocation_manifest: Arc::clone(&manifest),
                register_environment: self.environment.identity(),
                physical_register_model: self.environment.physical().identity(),
                target: self.target,
                abi: self.abi,
                callee_saved_units: self.callee_saved_units.clone(),
                policy: AllocatedCalleeSavedRequirementPolicy::AllocatedSelectedWritesIntersectAbiPreservationV1,
                budget: self.budget_per_pass,
                usage: preservation_usage,
                functions: traversal.into_functions(),
            });
            let storage_plan = admit_storage_plan(
                &preservation,
                &self.environment,
                NonAuthoritativeCalleeSaveStoragePolicy::CanonicalTargetPreservationGroupsV1,
                self.budget_per_pass,
                |_, _| Ok(callee_save_storage_functions),
            )
            .map_err(|error| {
                RegisterAllocationError::Frame(PhysicalFrameError::CalleeSaveStorage(error))
            })?;
            let validated_storage = seal_admitted_callee_save_storage(storage_plan);
            let header_machine_plan = Arc::new(PostAllocationMachinePlan {
                selected: Arc::clone(&header_selected_plan),
                homes: RegisterHomePlanHandle::of(&header_homes),
                post_allocation_manifest: Arc::clone(&manifest),
                target: self.target,
                register_environment: self.environment.identity(),
                physical_register_model: self.environment.physical().identity(),
                register_constraints: self.environment.constraints().identity(),
                machine_effect_catalog: self.effect_catalog.identity(),
                choice_rule: MachineAlternativeChoiceRule::UniqueApplicableInCatalogOrderV1,
                rows: MachineRowsBuilder::with_capacity(0, 0, 0).finish(),
            });
            let demands = Arc::new(MachineFrameDemands {
                plan: PostAllocationMachinePlanHandle::of(&header_machine_plan),
                selected: SelectedInstructionPlanHandle::of(&header_selected_plan),
                homes: header_machine_plan.homes.clone(),
                post_allocation_manifest: Arc::clone(&manifest),
                target: self.target,
                register_environment: self.environment.identity(),
                physical_register_model: self.environment.physical().identity(),
                functions: demands_functions,
            });
            let layout_plan = TargetFrameLayoutPlan {
                post_allocation_machine: PostAllocationMachinePlanHandle::of(&header_machine_plan),
                callee_saved_requirements: Arc::clone(&preservation),
                callee_save_storage: validated_storage.shared_plan(),
                register_environment: self.environment.identity(),
                physical_register_model: self.environment.physical().identity(),
                target: self.target,
                abi: self.abi,
                policy: TargetFrameLayoutPolicy::CanonicalOrdinaryCallFrameV1,
                functions: layouts,
            };
            let frame = seal_derived_target_frame_layout(
                Arc::clone(&demands),
                &preservation,
                &validated_storage,
                &self.environment,
                layout_plan,
            )
            .map_err(|error| {
                RegisterAllocationError::Frame(PhysicalFrameError::FrameLayout(error))
            })?;
            let publication = Arc::new(AllocationPublicationFacts::retain(
                Arc::clone(&manifest),
                self.selections.clone(),
                self.budget_per_pass,
            ));
            let mut header_program = PostAllocationMachineProgram {
                contracts: Arc::clone(&self.contracts),
                psi: self.psi,
                work_schedule: self.work_schedule,
                entry: self.entry,
                machine: header_machine_plan,
                environment: self.environment.clone(),
                preservation,
                publication,
                phase: phase_receipt,
                functions: header_selected_functions,
                identity: [0; 32],
            };
            header_program.identity = header_program.recomputed_identity();
            debug_assert_eq!(header_program.identity, self.physical_identity);
            (
                header_program,
                demands,
                validated_storage.into_plan(),
                frame,
                None,
                None,
            )
        };

        let header_protocols = if self.retain_stage_inputs {
            crate::frame_protocol::plan_target_frame_protocols(
                &frame,
                &self.environment,
                machine_code::TargetFrameProtocolEncodingPolicy::CanonicalFixedFrameV1,
            )
            .map_err(|error| {
                RegisterAllocationError::Frame(PhysicalFrameError::FrameProtocol(error))
            })?
        } else {
            crate::frame_protocol::PlannedTargetFrameProtocols::from_planner(
                crate::FrameRecipeOrigin(()),
                physical_recipes::frame_protocol::FrameProtocolInstructions {
                    frame_layout: frame.shared_plan(),
                    register_environment: self.environment.identity(),
                    physical_register_model: self.environment.physical().identity(),
                    target: self.target,
                    policy: machine_code::TargetFrameProtocolEncodingPolicy::CanonicalFixedFrameV1,
                    functions: Vec::new(),
                },
            )
        };

        // Compute root entry CPU footprint from compact streamed summaries.
        let entry_cpu = Arc::new(merge_streamed_entry_cpu(
            &cpu_summaries,
            &self.contracts,
            self.environment.physical().model(),
            self.entry,
        ));
        let header_frame_program = crate::PhysicalFrameProgram {
            entry_cpu: Arc::clone(&entry_cpu),
            instructions: header_program,
            storage,
            frame,
            protocols: header_protocols,
        };

        // Assemble `PhysicalEmissionFacts`, preserving exact `for_emission` errors
        // (`assembly_returns::validate` and `plan_physical_stack_program`) for entry-planning.
        let physical_facts =
            (|| -> Result<physical_program::PhysicalEmissionFacts, &'static str> {
                assembly_return_result?;
                if let Some(reason) = stack_error {
                    return Err(reason);
                }
                let stack = finalize_physical_stack_program(
                    &stack_records,
                    &self.contracts,
                    self.psi,
                    self.target,
                    self.entry,
                )?;
                let calls = Arc::new(PhysicalCallOrigins {
                    psi: self.psi,
                    target: self.target,
                    physical_identity: header_frame_program.instructions.identity,
                    functions: call_origin_functions,
                });
                let foreign_calls = match foreign_call_error {
                    Some(error) => Err(error),
                    None => crate::foreign_call_plans::finalize_foreign_calls(
                        self.psi,
                        self.target,
                        header_frame_program.instructions.identity,
                        foreign_calls_vec,
                    )
                    .map(Arc::new),
                };
                let image_origins = match image_origin_error {
                    Some(error) => Err(error),
                    None => crate::image_origins::finalize_image_origins(image_origin_rows),
                };
                let port_writes = if let Some(error) = port_writes_error {
                    Err(error)
                } else {
                    Ok(port_writes_vec)
                };
                let faults = if self.retain_readback {
                    if let Some(error) = fault_origin_error {
                        Err(Arc::from(error))
                    } else {
                        Ok(PhysicalFaultOrigins {
                            psi: self.psi,
                            entry: self.entry,
                            target: self.target,
                            physical_identity: header_frame_program.instructions.identity,
                            functions: fault_origin_functions,
                        })
                    }
                } else {
                    Ok(PhysicalFaultOrigins {
                        psi: self.psi,
                        entry: self.entry,
                        target: self.target,
                        physical_identity: header_frame_program.instructions.identity,
                        functions: Vec::new(),
                    })
                };
                let cpu = PhysicalCpuOrigins {
                    instruction_roster: cpu_origin_roster,
                    functions: cpu_origin_functions,
                };
                Ok(physical_program::PhysicalEmissionFacts {
                    termination,
                    faults,
                    cpu,
                    entry_cpu,
                    internal_calls: PhysicalInternalCallPlans {
                        functions: internal_call_functions,
                    },
                    boundary_settlements: PhysicalBoundarySettlements {
                        functions: boundary_settlement_functions,
                    },
                    contracts: Arc::clone(&self.contracts),
                    port_writes,
                    temporary_stack,
                    stack,
                    calls,
                    image_origins,
                    foreign_calls,
                })
            })();

        // Keep `stack_records` ONLY when fixed activations or readback fixtures
        // exist, and keep `cpu_summaries` when fixed activations, readback
        // fixtures, or multi-root entries (such as foreign shared-library
        // exports) may query non-root entry CPU footprints in `entry-planning`.
        let has_extra_entries = self
            .contracts
            .execution()
            .is_some_and(|execution| !execution.entry_callable_invocations().is_empty());
        if !self.has_fixed_activations && !self.retain_readback {
            stack_records.clear();
            stack_records.shrink_to_fit();
            if !has_extra_entries {
                cpu_summaries.clear();
                cpu_summaries.shrink_to_fit();
            }
        }
        let _ = semantic;

        Ok(FinalizedStreamedAllocation {
            header_frame_program,
            demands,
            physical_facts,
            stack_records,
            cpu_summaries,
            import_facts,
            fixed_activation_facts,
            fatal_fault_check,
            audit_allocation,
            audit_machine,
            ordered_machines: self.ordered_machines,
            total_instructions,
            traffic_metrics,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn finalize_with_audit(
        &self,
        audit_functions: Vec<Arc<SelectedFunction>>,
        audit_homes: Vec<FunctionRegisterHomes>,
        preservation_functions: Vec<register_homes::FunctionAllocatedCalleeSavedRequirements>,
        preservation_usage: optimization_core::OptimizationWorkUsage,
        callee_save_storage_functions: Vec<
            frame_admission::frame_layout::FunctionNonAuthoritativeCalleeSaveStorage,
        >,
        demands_functions: Vec<FunctionFrameDemands>,
        mut layouts: Vec<FunctionTargetFrameLayout>,
        all_transformations: Vec<PostAllocationSelectedTransformation>,
        any_runtime_spill: bool,
        total_assignments: usize,
        distinct_views: usize,
        total_interferences: usize,
        mut optimization_history: SelectedOptimizationRecord,
        has_structural_changes: bool,
        pair_rule_phase: Option<OptimizationExecutionPhase>,
    ) -> Result<
        (
            PostAllocationMachineProgram,
            Arc<MachineFrameDemands>,
            Arc<NonAuthoritativeCalleeSaveStoragePlan>,
            ValidatedTargetFrameLayout,
            Option<RetainedAllocation>,
            Option<RetainedPostAllocationMachine>,
        ),
        RegisterAllocationError,
    > {
        let count = audit_functions.len();
        let selected_functions = selected_functions_from_shared(audit_functions);
        let selected_plan = Arc::new(SelectedInstructionPlan {
            contracts: Arc::clone(&self.contracts),
            psi: self.psi,
            work_schedule: self.work_schedule,
            target: self.target,
            entry: self.entry,
            functions: selected_functions.clone(),
        });
        if (has_structural_changes
            || pair_rule_phase == Some(OptimizationExecutionPhase::SelectedLowering))
            && optimization_history.selected_lowering_output.is_none()
        {
            optimization_history.selected_lowering_output =
                Some(SelectedInstructionPlanHandle::of(&selected_plan));
        }
        if pair_rule_phase == Some(OptimizationExecutionPhase::PreAllocation)
            && optimization_history.pre_allocation_output.is_none()
        {
            optimization_history.pre_allocation_output =
                Some(SelectedInstructionPlanHandle::of(&selected_plan));
        }
        let selected_program = SelectedProgram {
            plan: Arc::clone(&selected_plan),
            optimization_unit: self.optimization_unit,
            work_schedule: self.work_schedule,
        };
        let liveness = analyze_liveness(&selected_program).map_err(|error| {
            RegisterAllocationError::RuntimeSpill(RuntimeSpillAllocationError::Liveness(error))
        })?;
        let ranges = analyze_live_ranges(&selected_program, &liveness).map_err(|error| {
            RegisterAllocationError::RuntimeSpill(RuntimeSpillAllocationError::Ranges(error))
        })?;
        let legality = analyze_allocation_legality(
            &ranges,
            &self.availability,
            self.environment.identity(),
            self.environment.physical(),
            self.environment.constraints(),
            self.environment.reservations(),
            &self.environment.allocation_constraint_keys(),
        )
        .map_err(|error| {
            RegisterAllocationError::RuntimeSpill(RuntimeSpillAllocationError::Legality(error))
        })?;
        let homes_plan = Arc::new(RegisterHomePlan {
            selected: Arc::clone(&selected_plan),
            register_environment: self.environment.identity(),
            allocator_availability: self.availability.receipt().identity(),
            functions: audit_homes,
        });
        let homes = AssignedRegisterHomes {
            receipt: RegisterHomeReceipt {
                register_environment: self.environment.identity(),
                allocator_availability: self.availability.receipt().identity(),
                function_count: count,
                assignment_count: total_assignments,
            },
            plan: Arc::clone(&homes_plan),
        };
        let manifest_record = Arc::new(PostAllocationOptimizationManifest {
            stage: PostAllocationManifestStage::RegisterHomes,
            optimization_unit: self.custody.optimization_unit,
            selection: self.custody.selection,
            budget_per_pass: self.custody.budget_per_pass,
            target: self.target,
            selected: SelectedInstructionPlanHandle::of(&selected_plan),
            selected_lowering_output: optimization_history.selected_lowering_output.clone(),
            pre_allocation_output: optimization_history.pre_allocation_output.clone(),
            selected_transformations: all_transformations,
            register_environment: self.environment.identity(),
            allocator_availability: self.availability.receipt().identity(),
            homes: RegisterHomePlanHandle::of(&homes_plan),
            spills: if any_runtime_spill {
                PostAllocationSpillStatus::RealizedInSelectedProgram
            } else {
                PostAllocationSpillStatus::NotRequiredForValidatedHomePlan
            },
            frame: PostAllocationUnavailableData::Unavailable,
            emission: PostAllocationUnavailableData::Unavailable,
            publication: PostAllocationUnavailableData::Unavailable,
            statistics: PostAllocationStatistics {
                functions: count as u64,
                assignments: total_assignments as u64,
                distinct_physical_views: distinct_views as u64,
                virtual_interferences: total_interferences as u64,
                fixed_view_transitions: 0,
            },
        });
        let validated_manifest = ValidatedPostAllocationOptimizationManifest::from_streamed_record(
            Arc::clone(&manifest_record),
        );
        let preservation = Arc::new(AllocatedCalleeSavedRequirementPlan {
            selected: SelectedInstructionPlanHandle::of(&selected_plan),
            homes: RegisterHomePlanHandle::of(&homes_plan),
            post_allocation_manifest: Arc::clone(&manifest_record),
            register_environment: self.environment.identity(),
            physical_register_model: self.environment.physical().identity(),
            target: self.target,
            abi: self.abi,
            callee_saved_units: self.callee_saved_units.clone(),
            policy: AllocatedCalleeSavedRequirementPolicy::AllocatedSelectedWritesIntersectAbiPreservationV1,
            budget: self.budget_per_pass,
            usage: preservation_usage,
            functions: preservation_functions,
        });
        let validated_preservation =
            ValidatedAllocatedCalleeSavedRequirements::from_plan((*preservation).clone());
        let publication = Arc::new(AllocationPublicationFacts::retain(
            Arc::clone(&manifest_record),
            self.selections.clone(),
            self.budget_per_pass,
        ));
        let effects =
            derive_machine_effects(&selected_program, &self.environment, &self.effect_catalog)
                .map_err(|error| {
                    RegisterAllocationError::Admission(AllocationAdmissionError::MachineEffects(
                        error,
                    ))
                })?;
        let effect_roots = effects.into_roots();
        let evidence = AllocationEvidence::RuntimeSpill(Arc::clone(&manifest_record));
        let owned_selected = selected_instruction_analyses::OwnedSelectedProgram::retain(
            &SelectedProgramRef::new(&selected_program),
        );
        let current_alloc =
            crate::allocation::output::current::CurrentAllocation::from_streamed_audit(
                owned_selected,
                liveness,
                ranges,
                legality,
                homes,
                validated_manifest,
                self.environment.clone(),
                effect_roots,
                evidence,
                self.selections.clone(),
                self.budget_per_pass,
                optimization_history,
                Arc::clone(&publication),
            );
        let retained_allocation = RetainedAllocation::from_streamed_audit(
            current_alloc,
            validated_preservation,
            Arc::clone(&self.recovery_selections),
        );
        let facts = retained_allocation.facts();
        let selected_ref = retained_allocation.selected();
        let full_effects =
            derive_machine_effects(&selected_ref, &self.environment, &self.effect_catalog)
                .map_err(|error| {
                    RegisterAllocationError::PostAllocationMachine(
                        OptimizedPostAllocationMachinePipelineError::PostAllocation(
                            PostAllocationMachineError::MachineEffects(error),
                        ),
                    )
                })?;
        let (machine_plan, optimization_run) = compute_post_allocation_machine_plan(
            &crate::post_allocation::plan::PlanSources {
                allocation: facts,
                register_environment: self.environment.identity(),
                physical: self.environment.physical(),
                constraints: self.environment.constraints(),
                effects: &full_effects,
            },
            &self.declared_form_rules,
            self.budget_per_pass,
        )
        .map_err(RegisterAllocationError::PostAllocationMachine)?;
        let validated_machine = ValidatedPostAllocationMachinePlan::new(machine_plan);
        let shared_machine = validated_machine.shared_plan();
        crate::frame_layout::verify_allocated_facts(
            &mut layouts,
            &shared_machine,
            &self.environment,
        )
        .map_err(|error| RegisterAllocationError::Frame(PhysicalFrameError::FrameLayout(error)))?;
        let mut full_program = PostAllocationMachineProgram {
            contracts: Arc::clone(&self.contracts),
            psi: self.psi,
            work_schedule: self.work_schedule,
            entry: self.entry,
            machine: Arc::clone(&shared_machine),
            environment: self.environment.clone(),
            preservation: Arc::clone(retained_allocation.preservation().retained()),
            publication: Arc::clone(retained_allocation.publication()),
            phase: PostAllocationMachinePhaseReceipt::from_parts(
                optimization_run.complete_selection(),
                optimization_run.phase_selections(),
            ),
            functions: selected_functions,
            identity: [0; 32],
        };
        full_program.identity = full_program.recomputed_identity();
        let retained_machine = RetainedPostAllocationMachine::from_streamed_parts(
            full_program.identity,
            validated_machine,
            optimization_run,
        );

        let storage_plan = admit_storage_plan(
            &full_program.preservation,
            &self.environment,
            NonAuthoritativeCalleeSaveStoragePolicy::CanonicalTargetPreservationGroupsV1,
            self.budget_per_pass,
            |_, _| Ok(callee_save_storage_functions),
        )
        .map_err(|error| {
            RegisterAllocationError::Frame(PhysicalFrameError::CalleeSaveStorage(error))
        })?;
        let validated_storage = validate_non_authoritative_callee_save_storage(
            &full_program.preservation,
            &self.environment,
            storage_plan,
        )
        .map_err(|error| {
            RegisterAllocationError::Frame(PhysicalFrameError::CalleeSaveStorage(error))
        })?;
        let demands = Arc::new(MachineFrameDemands {
            plan: PostAllocationMachinePlanHandle::of(&shared_machine),
            selected: SelectedInstructionPlanHandle::of(&shared_machine.selected),
            homes: shared_machine.homes.clone(),
            post_allocation_manifest: Arc::clone(&shared_machine.post_allocation_manifest),
            target: self.target,
            register_environment: self.environment.identity(),
            physical_register_model: self.environment.physical().identity(),
            functions: demands_functions,
        });
        let layout_plan = TargetFrameLayoutPlan {
            post_allocation_machine: PostAllocationMachinePlanHandle::of(&shared_machine),
            callee_saved_requirements: Arc::clone(&full_program.preservation),
            callee_save_storage: validated_storage.shared_plan(),
            register_environment: self.environment.identity(),
            physical_register_model: self.environment.physical().identity(),
            target: self.target,
            abi: self.abi,
            policy: TargetFrameLayoutPolicy::CanonicalOrdinaryCallFrameV1,
            functions: layouts,
        };
        let frame = validate_target_frame_demands(
            Arc::clone(&demands),
            &full_program.preservation,
            &validated_storage,
            &self.environment,
            layout_plan,
        )
        .map_err(|error| RegisterAllocationError::Frame(PhysicalFrameError::FrameLayout(error)))?;

        Ok((
            full_program,
            demands,
            validated_storage.into_plan(),
            frame,
            Some(retained_allocation),
            Some(retained_machine),
        ))
    }

    fn uses_private_windows_x64(&self, machine: MachineId) -> bool {
        self.contracts
            .uses_private_windows_x64(self.target, machine)
    }

    fn single_function_program(&self, function: Arc<SelectedFunction>) -> SelectedProgram {
        SelectedProgram {
            plan: Arc::new(SelectedInstructionPlan {
                contracts: Arc::clone(&self.contracts),
                psi: self.psi,
                work_schedule: self.work_schedule,
                target: self.target,
                entry: self.entry,
                functions: SelectedFunctions::from_single_shared(function),
            }),
            optimization_unit: self.optimization_unit,
            work_schedule: self.work_schedule,
        }
    }

    /// Streamed allocation member (default / O2 / O3 / IPRA) using
    /// borrowed function placement + fixed occurrence materialization +
    /// `recover_with_callees` matching `batch_loop.rs` identically.
    #[allow(clippy::too_many_arguments)]
    fn allocate_streamed_member(
        &self,
        function_index: usize,
        selected_fn: SelectedFunction,
        ipra: &StreamedIpraClobberTable,
        ipra_eligible: bool,
        has_direct_internal_nontail_caller: bool,
        private_windows_x64: bool,
        scratch: &mut AllocationWorkerScratch,
        alloc: &mut AllocScratch,
    ) -> Result<SingleFunctionAllocated, RegisterAllocationError> {
        let physical = self.environment.physical();
        let reservations = self.environment.reservations();
        let mut function = selected_fn;
        let mut recorded_transformations = Vec::new();
        let mut had_runtime_spill = false;
        let updated_fixed =
            crate::allocation::fixed_occurrences::materialize_single_function_fixed_occurrences(
                self.target,
                &function,
                function_index,
                self.ordered_machines.len(),
                &self.environment,
                self.budget_per_pass,
                &mut scratch.fixed_occurrences,
            )
            .map_err(|error| {
                RegisterAllocationError::RuntimeSpill(
                    RuntimeSpillAllocationError::FixedOccurrences(error),
                )
            })?;
        if let Some(updated) = updated_fixed {
            recorded_transformations.push(PostAllocationSelectedTransformation::FixedOccurrences);
            function = Arc::unwrap_or_clone(updated);
        }

        let mut facts = match scratch.recovery.reanalysis_scratch.analyze_for_placement(
            Some(&mut alloc.flow),
            &function,
            &self.contracts,
            &self.availability,
            physical,
            reservations,
        ) {
            Ok(Ok(unsealed)) => unsealed,
            Ok(Err(site)) => {
                let recovered = recover_single_function_no_candidate_views(
                    function_index,
                    self.single_function_program(Arc::new(function)),
                    site,
                    &mut scratch.recovery.reanalysis_scratch,
                    &self.environment,
                    &self.availability,
                    self.budget_per_pass,
                )
                .map_err(RegisterAllocationError::RuntimeSpill)?;
                had_runtime_spill = true;
                recorded_transformations.extend(recovered.recorded);
                function = recovered.program.plan.functions[0].clone();
                recovered.facts
            }
            Err(error) => {
                return Err(RegisterAllocationError::RuntimeSpill(
                    crate::allocation::assignment::runtime_spill::recovery::map_reanalysis_error(
                        error,
                    ),
                ));
            }
        };

        let interference = if had_runtime_spill {
            InterferenceView::published(&facts.ranges.interference)
        } else {
            scratch
                .recovery
                .reanalysis_scratch
                .placement_interference(&facts.ranges)
        };
        let mut probe_once = |placement_scratch: &mut PlacementScratch| {
            let legality = &facts.legality;
            let ranges = &facts.ranges;
            let selected = Some(&function);
            let preserve_arg_regs = ipra_eligible
                && has_direct_internal_nontail_caller
                && selected.is_some_and(|sel| {
                    sel.virtual_registers.len() <= 16 && !selected_function_has_call(sel)
                });
            let (avoid_mask, avoid_views) =
                if preserve_arg_regs && let Some(context) = self.ipra_ctx.as_ref() {
                    context.argument_views_for_private(private_windows_x64)
                } else {
                    (RegisterMask::EMPTY, &[][..])
                };
            let refined = self
                .ipra_ctx
                .as_ref()
                .zip(selected)
                .and_then(|(context, sel)| {
                    match refine_caller_legality(
                        sel,
                        legality,
                        ranges,
                        physical,
                        context,
                        &ipra.inner,
                    ) {
                        std::borrow::Cow::Owned(refined) => Some(refined),
                        std::borrow::Cow::Borrowed(_) => None,
                    }
                });
            let callee_saved =
                crate::allocation::home_assignment::compute::preservation_preference::active_callee_saved_for_private(
                    &self.environment,
                    private_windows_x64,
                );
            let mut pressure = Vec::new();
            let result =
                crate::allocation::home_assignment::compute::placement::assign_with_scratch(
                    PlacementInputs {
                        function: 0,
                        legality: refined.as_ref().unwrap_or(legality),
                        ranges,
                        selected,
                        physical,
                        callee_saved,
                        avoid_mask,
                        avoid_views,
                    },
                    interference,
                    Some(&mut pressure),
                    placement_scratch,
                    &mut alloc.tree,
                    self.preferences
                        [2 * usize::from(private_windows_x64) + usize::from(preserve_arg_regs)]
                    .get_or_init(|| {
                        PreservationPreference::for_convention(
                            physical,
                            callee_saved,
                            avoid_mask,
                            avoid_views,
                        )
                    }),
                );
            (result, pressure)
        };

        let (result, mut pressure) = probe_once(&mut scratch.placement);
        match result {
            Ok(homes) => {
                let ranges = facts.ranges;
                Ok(SingleFunctionAllocated {
                    function,
                    ranges,
                    homes,
                    recorded_transformations,
                    had_runtime_spill,
                })
            }
            Err(error) if error.admits_runtime_recovery() => {
                pressure.reverse();
                pressure.pop();
                let callees = self.ipra_ctx.as_ref().map(|context| (context, &ipra.inner));
                let current_program = self.single_function_program(Arc::new(function));
                if !had_runtime_spill {
                    facts.ranges.interference = interference.materialize();
                }
                let unsealed = facts.into_recovery(&current_program, &self.availability);
                let mut recovered = recover_with_callees(
                    SingleFunctionRecoveryInput {
                        function_index,
                        initial_program: current_program,
                        initial_facts: unsealed,
                        initial_failure: error,
                        pending_pressure: pressure,
                        environment: &self.environment,
                        availability: &self.availability,
                        budget: self.budget_per_pass,
                    },
                    callees,
                    self.search,
                    &mut scratch.recovery,
                )
                .map_err(RegisterAllocationError::RuntimeSpill)?;
                if let Some(context) = self.ipra_ctx.as_ref()
                    && let std::borrow::Cow::Owned(refined) = refine_caller_legality(
                        &recovered.function,
                        &recovered.legality,
                        &recovered.ranges,
                        physical,
                        context,
                        &ipra.inner,
                    )
                    && self.search.post_coloring_coalescing
                    && ipra.inner.get(recovered.legality.machine).is_none()
                {
                    crate::allocation::home_assignment::compute::placement::reuse_caller_scratch(
                        recovered.func_idx,
                        &refined,
                        &recovered.ranges,
                        physical,
                        crate::allocation::home_assignment::compute::preservation_preference::active_callee_saved_for_private(
                            &self.environment,
                            private_windows_x64,
                        ),
                        &mut recovered.homes,
                    )
                    .map_err(|home_err| {
                        RegisterAllocationError::RuntimeSpill(RuntimeSpillAllocationError::Homes(
                            home_err,
                        ))
                    })?;
                }
                had_runtime_spill = true;
                recorded_transformations.extend(recovered.recorded);
                Ok(SingleFunctionAllocated {
                    function: Arc::unwrap_or_clone(recovered.function),
                    ranges: Arc::unwrap_or_clone(recovered.ranges),
                    homes: recovered.homes,
                    recorded_transformations,
                    had_runtime_spill,
                })
            }
            Err(error) => Err(RegisterAllocationError::Homes(
                crate::allocation::OptimizedRegisterHomeCustodyError::Assignment(
                    remap_home_error_function(error, function_index),
                ),
            )),
        }
    }

    /// Staged allocation path used when an explicit recovery rule (`FixedViewCopies`, `PressureRematerialization`)
    /// is selected.
    fn allocate_single_function_via_staged_path(
        &self,
        selected_fn: Arc<SelectedFunction>,
    ) -> Result<SingleFunctionAllocated, RegisterAllocationError> {
        let program = self.single_function_program(selected_fn);
        let input = SelectedOptimizationInput {
            program,
            custody: self.custody,
            register_environment: self.environment.clone(),
            selections: self.selections.clone(),
            budget_per_pass: self.budget_per_pass,
            record: SelectedOptimizationRecord::default(),
        };
        let liveness = stage_optimized_liveness(input).map_err(|error| {
            RegisterAllocationError::RuntimeSpill(RuntimeSpillAllocationError::Liveness(
                match error {
                    selected_instruction_analyses::OptimizedLivenessCustodyError::Analysis(e) => e,
                    selected_instruction_analyses::OptimizedLivenessCustodyError::ProgramMismatch => {
                        selected_instruction_analyses::LivenessError::RootMismatch
                    }
                },
            ))
        })?;
        let ranges = stage_optimized_live_ranges(liveness).map_err(|error| {
            RegisterAllocationError::RuntimeSpill(RuntimeSpillAllocationError::Ranges(
                match error {
                    selected_instruction_analyses::OptimizedLiveRangeCustodyError::Analysis(e) => e,
                    selected_instruction_analyses::OptimizedLiveRangeCustodyError::AnalysisMismatch => {
                        selected_instruction_analyses::LiveRangeError::RootMismatch
                    }
                },
            ))
        })?;
        let availability_req = match self.rule {
            Some(AllocationRecoveryRule::FixedViewCopies(_)) => {
                AllocatorAvailabilityRequirement::AllEnvironmentAllocatableViews
            }
            Some(AllocationRecoveryRule::PressureRematerialization { .. }) => {
                AllocatorAvailabilityRequirement::ActiveResidentImmediateU64MultiUseRematerialization
            }
            None | Some(AllocationRecoveryRule::RuntimeSearch(_)) => {
                AllocatorAvailabilityRequirement::AllEnvironmentAllocatableViews
            }
        };
        let prepared = stage_optimized_allocation_legality_for_recovery::<
            optimization_core::function_ranges::SingleRange,
        >(ranges, availability_req)
        .map_err(RegisterAllocationError::Legality)?;

        let staged = match prepared {
            PreparedAllocationLegality::Ready(legality) => match self.rule {
                None | Some(AllocationRecoveryRule::RuntimeSearch(_)) => {
                    assign_with_runtime_recovery(legality, self.search, false)?
                }
                Some(AllocationRecoveryRule::FixedViewCopies(policy)) => {
                    fixed_view_allocation(legality, policy, false)?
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
                    false,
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
                self.search,
                false,
            )?,
        };

        let (function, ranges, homes, recorded_transformations, had_runtime_spill) = match staged {
            StagedAllocation::Homes(staged) => {
                let output = staged.selected();
                let function = output
                    .shared_selected_plan()
                    .functions
                    .shared_at(0)
                    .unwrap();
                let ranges = Arc::clone(&staged.ranges().plan().functions[0]);
                let homes = staged.homes().plan().functions[0].clone();
                let transforms = staged
                    .post_allocation_manifest()
                    .record()
                    .selected_transformations
                    .clone();
                (function, ranges, homes, transforms, false)
            }
            StagedAllocation::FixedViewHomes(staged) => {
                let function = staged
                    .selected()
                    .shared_selected_plan()
                    .functions
                    .shared_at(0)
                    .unwrap();
                let ranges = Arc::clone(&staged.ranges().plan().functions[0]);
                let homes = staged.homes().plan().functions[0].clone();
                let transforms = staged
                    .post_allocation_manifest()
                    .record()
                    .selected_transformations
                    .clone();
                (function, ranges, homes, transforms, false)
            }
            StagedAllocation::Rematerialized(staged) => {
                let function = staged
                    .rematerialization()
                    .transformed()
                    .functions
                    .shared_at(0)
                    .unwrap();
                let ranges = Arc::clone(&staged.ranges().plan().functions[0]);
                let homes = staged.homes().plan().functions[0].clone();
                let transforms = staged
                    .post_allocation_manifest()
                    .record()
                    .selected_transformations
                    .clone();
                (function, ranges, homes, transforms, false)
            }
            StagedAllocation::RuntimeSpill(staged) => {
                let function = staged
                    .last
                    .rewrite
                    .selected()
                    .shared_selected_plan()
                    .functions
                    .shared_at(0)
                    .unwrap();
                let ranges = Arc::clone(&staged.facts.ranges.plan().functions[0]);
                let homes = staged.homes.plan().functions[0].clone();
                let transforms = staged.manifest.record().selected_transformations.clone();
                (function, ranges, homes, transforms, true)
            }
        };

        Ok(SingleFunctionAllocated {
            function: Arc::unwrap_or_clone(function),
            ranges: Arc::unwrap_or_clone(ranges),
            homes,
            recorded_transformations,
            had_runtime_spill,
        })
    }
}

struct PostAllocCollectedFacts {
    ipra_clobbers: Option<(MachineId, Vec<RegisterUnitId>)>,
    write_walk: FunctionWriteWalk,
    callee_save_storage: frame_admission::frame_layout::FunctionNonAuthoritativeCalleeSaveStorage,
    demands: FunctionFrameDemands,
    layout: FunctionTargetFrameLayout,
    protocol: PlannedFrameFunction,
    assembly_return_result: Result<(), &'static str>,
    termination_result: Result<(), Arc<str>>,
    cpu_summary: StreamedFunctionCpuSummary,
    stack_record: Result<StreamedStackFunctionRecord, &'static str>,
    call_origins: PhysicalFunctionCallOrigins,
    foreign_calls: Result<Box<[PhysicalForeignCallPlan]>, ForeignCallPlanError>,
    internal_calls: PhysicalFunctionInternalCalls,
    boundary_settlements: PhysicalBoundarySettlementFunction,
    image_origins: Result<Box<[ImageAddressOrigin]>, &'static str>,
    temporary_stack: FunctionTemporaryStack,
    port_writes: Result<Box<[PhysicalPortWrite]>, &'static str>,
    private_references: Vec<function_identity::MachineFunctionIdentity>,
    import_locators: Vec<NormalizedImportLocator>,
    has_aarch64_cpu_probe: bool,
    fixed_activation_bindings: Vec<target_vocabulary::NormalizedForeignCallBinding>,
    modifies_owner_register: bool,
    has_park_fixed_activation: bool,
    park_boundaries: Vec<BoundaryMachineId>,
    fatal_fault_check: StreamedFatalFaultCheck,
    traffic: AllocationTrafficMetrics,
}

struct SingleFunctionAllocated {
    function: SelectedFunction,
    ranges: selected_instructions::FunctionLiveRanges,
    homes: FunctionRegisterHomes,
    recorded_transformations: Vec<PostAllocationSelectedTransformation>,
    had_runtime_spill: bool,
}

fn selected_functions_from_shared(arcs: Vec<Arc<SelectedFunction>>) -> SelectedFunctions {
    let mut functions = SelectedFunctions::default();
    if arcs.is_empty() {
        return functions;
    }
    let placeholder = SelectedFunction {
        contracts: Arc::clone(&arcs[0].contracts),
        entry_block: arcs[0].entry_block,
        blocks: Vec::new().into(),
    };
    for (index, function) in arcs.into_iter().enumerate() {
        functions.push(placeholder.clone());
        functions.replace_shared(index, function);
    }
    functions
}

fn check_privileged_termination_header(
    execution: Option<&provider_cohorts::AdmittedInstalledEntryExecution>,
    psi: TerminalPsiIdentity,
    target: NativeTarget,
    entry: MachineId,
) -> Result<(), Arc<str>> {
    if let Some(execution) = execution {
        let entry_info = execution.entry().entry();
        if entry_info.psi() != psi
            || entry_info.target() != target
            || entry_info.machine() != entry
            || execution.scope().bootstrap_assumption().is_none()
        {
            return Err(Arc::from(
                "privileged termination changed its installed object domain",
            ));
        }
    }
    Ok(())
}

fn verify_privileged_termination_function(
    execution: Option<&provider_cohorts::AdmittedInstalledEntryExecution>,
    psi: TerminalPsiIdentity,
    target: NativeTarget,
    entry: MachineId,
    function: &SelectedFunction,
) -> Result<(), Arc<str>> {
    use selected_instructions::SelectedTerminator;
    check_privileged_termination_header(execution, psi, target, entry)?;
    for block in &function.blocks {
        if block
            .instructions
            .iter()
            .any(|instruction| instruction.kind == SelectedInstructionKind::PrivilegedCrash)
        {
            return Err(Arc::from(
                "privileged stop is not an exact nonreturning terminator",
            ));
        }
        let terminal = selected_instructions::terminator_instruction(&block.terminator);
        let trap = matches!(
            block.terminator,
            SelectedTerminator::EliminateEmpty { .. }
                | SelectedTerminator::Crash { .. }
                | SelectedTerminator::OperationTrap { .. }
        );
        let expected = if execution.is_some() {
            SelectedInstructionKind::PrivilegedCrash
        } else {
            SelectedInstructionKind::Crash
        };
        if trap && terminal.kind != expected
            || !trap && terminal.kind == SelectedInstructionKind::PrivilegedCrash
        {
            return Err(Arc::from(
                "trap realization differs from its admitted execution domain",
            ));
        }
    }
    Ok(())
}

fn collect_function_imports(
    function: &SelectedFunction,
) -> (
    Vec<function_identity::MachineFunctionIdentity>,
    Vec<NormalizedImportLocator>,
    bool,
) {
    let mut private_references = Vec::new();
    let mut import_locators = Vec::new();
    let mut has_aarch64_cpu_probe = false;
    let has_foreign_calls = !function.normalized_foreign_calls.is_empty();
    let mut instruction_ids = Vec::new();
    for instruction in function.instructions_and_terminators() {
        if !has_aarch64_cpu_probe
            && matches!(
                instruction.kind,
                SelectedInstructionKind::RegisterAccess {
                    operation: selected_instructions::RegisterOperation::CpuFeatureProbe(
                        target::CpuFeature::Aarch64(_)
                    )
                }
            )
        {
            has_aarch64_cpu_probe = true;
        }
        if let SelectedInstructionKind::ImageAddress { reference } = instruction.kind
            && let Some(SelectedImageAddressReference::PrivateFunction { identity }) =
                function.payloads.image(reference)
        {
            private_references.push(identity);
        }
        if has_foreign_calls {
            instruction_ids.push(instruction.id);
        }
    }
    if has_foreign_calls {
        if !instruction_ids.is_sorted() {
            instruction_ids.sort_unstable();
        }
        for call in &function.normalized_foreign_calls {
            private_references.extend(
                call.call
                    .callbacks
                    .iter()
                    .map(|callback| callback.callback_function),
            );
            if instruction_ids.binary_search(&call.instruction).is_ok()
                && let Some(locator) = call.call.binding.import_locator()
            {
                import_locators.push(locator.to_owned());
            }
        }
    }
    (private_references, import_locators, has_aarch64_cpu_probe)
}

fn collect_function_fixed_activation_bindings(
    function: &SelectedFunction,
) -> (
    Vec<target_vocabulary::NormalizedForeignCallBinding>,
    bool,
    Vec<BoundaryMachineId>,
) {
    let mut bindings = Vec::new();
    let mut has_park = false;
    let mut park_boundaries = Vec::new();
    for call in &function.normalized_foreign_calls {
        let binding = &call.call.binding;
        if let Some(fixed) = binding.fixed_activation() {
            if !bindings.iter().any(|existing| existing == binding) {
                bindings.push(binding.clone());
            }
            if matches!(
                fixed.action,
                FixedActivationAction::Park { .. } | FixedActivationAction::ParkLease { .. }
            ) {
                has_park = true;
                if !park_boundaries.contains(&call.call.boundary) {
                    park_boundaries.push(call.call.boundary);
                }
            }
        }
    }
    (bindings, has_park, park_boundaries)
}

fn collect_function_fixed_activation_facts(
    function: &SelectedFunction,
    machine_function: post_allocation_machine::PostAllocationMachineFunction<'_>,
    owner_register_units: Option<&[RegisterUnitId]>,
) -> (
    Vec<target_vocabulary::NormalizedForeignCallBinding>,
    bool,
    bool,
    Vec<BoundaryMachineId>,
) {
    let (bindings, has_park, park_boundaries) =
        collect_function_fixed_activation_bindings(function);
    let modifies_owner_register = owner_register_units.is_some_and(|units| {
        machine_function.instructions().any(|row| {
            row.unit_defs
                .iter()
                .chain(&row.unit_clobbers)
                .any(|unit| units.contains(unit))
        })
    });
    (bindings, modifies_owner_register, has_park, park_boundaries)
}

#[inline]
fn check_fatal_fault_instruction(
    machine: MachineId,
    source: &selected_instructions::SelectedInstruction,
    instruction: &post_allocation_machine::PostAllocationMachineInstruction<'_>,
    ordered_machines: &[MachineId],
) -> Option<StreamedFatalFaultCheck> {
    use selected_instructions::MachineEncodedTrapBehavior as Trap;
    let fail = |reason: &str| StreamedFatalFaultCheck::FaultSurface {
        machine,
        instruction: instruction.instruction,
        detail: Arc::from(format!(
            "{reason}; selected={:?}, encoded={:?}",
            source.kind, instruction.alternative.encoded
        )),
    };
    if let Some(target) = source.kind.call_target() {
        let Some(callee) = target.machine() else {
            return Some(fail("dynamic call has no closed fault analysis"));
        };
        if ordered_machines.binary_search(&callee).is_err() {
            return Some(fail("callee is outside the exact retained body closure"));
        }
    }
    match instruction.alternative.encoded.trap {
        Trap::NeverV1 => None,
        Trap::MayArchitecturalFaultV1 => {
            let relative = matches!(
                source.kind,
                SelectedInstructionKind::Jump
                    | SelectedInstructionKind::ConditionalBranchNonZero
                    | SelectedInstructionKind::ConditionalBranchZero
                    | SelectedInstructionKind::BranchIfNonZeroI64
                    | SelectedInstructionKind::BranchIfZeroI64
                    | SelectedInstructionKind::ConditionalBranchU64LessThan
                    | SelectedInstructionKind::ConditionalBranchI64LessThan
                    | SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual
                    | SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual
                    | SelectedInstructionKind::ConditionalBranchU64LessOrEqual
                    | SelectedInstructionKind::ConditionalBranchU64GreaterThan
            );
            if !relative
                && installation_admission::selected::fault_origins::classify(&source.kind)
                    == machine_code::fault_origins::FaultOperation::Other
            {
                return Some(fail(
                    "architectural fault source is not discharged by checked RAM/stack or CPL0",
                ));
            }
            None
        }
        Trap::ExplicitCrashV1
        | Trap::TrappingIntegerV1
        | Trap::HostedExitReturnedV1
        | Trap::HostedWriteFailureV1 => Some(fail(
            "instruction retains an architectural trap or hosted failure route",
        )),
    }
}

fn check_fatal_fault_exclusion_function(
    selected: &SelectedFunction,
    machine_function: post_allocation_machine::PostAllocationMachineFunction<'_>,
    ordered_machines: &[MachineId],
) -> StreamedFatalFaultCheck {
    if !selected.normalized_foreign_calls.is_empty() {
        return StreamedFatalFaultCheck::ForeignDependency;
    }
    let roster = crate::instruction_roster::SelectedInstructionRoster::new(selected.blocks.iter());
    let mut selected_count = 0usize;
    for block in &selected.blocks {
        selected_count += block.instructions.len() + 1;
    }
    let mut physical_count = 0usize;
    for instruction in machine_function.instructions() {
        physical_count += 1;
        let Some(source) = roster.instruction_or_terminator(instruction.instruction) else {
            return StreamedFatalFaultCheck::Mismatch(
                "installed physical instruction has no exact selected source",
            );
        };
        if let Some(failure) =
            check_fatal_fault_instruction(selected.machine, source, &instruction, ordered_machines)
        {
            return failure;
        }
    }
    if physical_count != selected_count {
        return StreamedFatalFaultCheck::Mismatch(
            "installed physical closure omits a selected instruction",
        );
    }
    StreamedFatalFaultCheck::Verified
}

#[inline]
fn record_instruction_traffic(
    metrics: &mut AllocationTrafficMetrics,
    instruction: &selected_instructions::SelectedInstruction,
) {
    metrics.total_instructions = metrics.total_instructions.saturating_add(1);
    if let Some(selected_instructions::InstructionSlotRef::Frame(FrameSlotAccess {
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

fn measure_function_traffic(function: &SelectedFunction) -> AllocationTrafficMetrics {
    let mut metrics = AllocationTrafficMetrics::default();
    for instruction in function.instructions_and_terminators() {
        record_instruction_traffic(&mut metrics, instruction);
    }
    metrics
}

fn selected_function_has_call(function: &SelectedFunction) -> bool {
    function
        .instructions_and_terminators()
        .any(|instruction| instruction.kind.call_target().is_some())
}

#[test]
fn audit_reuses_streamed_ranges_and_keeps_untouched_machine_facts() {
    use operation_evidence::value_ranges::ValueRange;
    use selected_instructions::VirtualRegisterId;

    let updated = MachineId::new(1).unwrap();
    let retained = MachineId::new(2).unwrap();
    let register = VirtualRegisterId(0);
    let table = |minimum| {
        Arc::new(SelectedValueRanges {
            register_ranges: [(register, ValueRange::new(minimum, 42).unwrap())].into(),
            block_offsets: [].into(),
            block_entries: [].into(),
        })
    };
    let old = table(0);
    let live = table(1);
    let base = Arc::new(
        SelectedProgramContracts::default().with_selected_value_ranges(vec![
            (updated, Arc::clone(&old)),
            (retained, Arc::clone(&old)),
        ]),
    );
    let replay = retained_contracts(&base, vec![(updated, Arc::clone(&live))]);
    assert!(Arc::ptr_eq(
        &replay.shared_selected_value_ranges(updated).unwrap(),
        &live
    ));
    assert!(Arc::ptr_eq(
        &replay.shared_selected_value_ranges(retained).unwrap(),
        &old
    ));
    assert!(Arc::ptr_eq(&retained_contracts(&base, Vec::new()), &base));
    let mut empty = table(0);
    Arc::make_mut(&mut empty).register_ranges = [].into();
    let removed = retained_contracts(&base, vec![(updated, empty)]);
    assert!(removed.selected_value_ranges(updated).is_none());
    assert_eq!(removed.selected_value_ranges(retained), Some(old.as_ref()));
}

#[test]
fn fused_post_alloc_fact_sweep_matches_individual_collectors() {
    use register_environment::baseline_target_register_environment;
    use register_homes::{FunctionRegisterHomes, VirtualRegisterHome};
    use selected_instructions::{
        SelectedBlock, SelectedBlockOrigin, SelectedInstruction, SelectedInstructionProvenance,
        SelectedLocalStorageSlot, SelectedOperand, SelectedTerminator, StackSlotReason,
        VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, OperationId, ScalarType, ValueId, WorkScheduleIdentity,
    };
    use terminal_psi::{SemanticFingerprint, VocabularyMarker};

    let target = NativeTarget::linux_x64();
    let environment = baseline_target_register_environment(target).unwrap();
    let physical = environment.physical();
    let model = physical.model();
    let rbx = model.view_named("rbx").unwrap();
    let r12 = model.view_named("r12").unwrap();
    let rax = model.view_named("rax").unwrap();
    let rcx = model.view_named("rcx").unwrap();
    let gpr_class = rax.class;
    let u64_type = ScalarType::boolean_storage_type(64).unwrap();

    let machine = MachineId::new(1).unwrap();
    let psi = TerminalPsiIdentity {
        vocabulary_marker: VocabularyMarker::CURRENT,
        program_fingerprint: SemanticFingerprint::from_bytes([7; 32]),
    };
    let contracts = Arc::new(SelectedProgramContracts::default());
    let selections = OptimizationSelections::default();
    let budget = OptimizationWorkBudget::new(100_000, 100_000, 100_000, 100_000, 100_000).unwrap();
    let optimization_unit = OptimizationUnitIdentity::from_bytes([3; 32]);
    let work_schedule = WorkScheduleIdentity::new(1).unwrap();
    let custody = StagedOptimizedCustodyCore {
        psi,
        target,
        entry: machine,
        selection: selections.identity(),
        budget_per_pass: budget,
        optimization_unit,
        work_schedule,
        register_environment: environment.identity(),
    };

    let availability = materialize_availability_for_environment(
        &environment,
        AllocatorAvailabilityRequirement::AllEnvironmentAllocatableViews,
        true,
    )
    .unwrap();
    let declared_form_rules = DeclaredFormRules::resolve(&selections, target.architecture).unwrap();
    let effect_catalog =
        prepared_machine_effect_catalog(target, environment.constraints()).unwrap();
    let view_info = build_view_info(physical);
    let footprints = ViewUnitFootprints::from_model(model);
    let abi_preservation = selected_abi_preservation(&environment).unwrap();
    let abi = abi_preservation.kind;
    let callee_saved_units = abi_preservation.convention.callee_saved.clone();
    let native_callee_saved_set = UnitBitSet::from_units(&callee_saved_units);
    let private_x64_callee_saved_set =
        register_environment::private_x64_saved_units(physical).map(UnitBitSet::from_units);
    let storage_catalog = selected_preservation_storage_catalog(&environment).unwrap();
    let frame_constants =
        crate::frame_layout::resolve_target_frame_constants(&environment, abi).unwrap();
    let sp_units = model.view_named("rsp").unwrap().units.clone();
    let mut sp_mask = RegisterMask::EMPTY;
    for unit in &sp_units {
        sp_mask.set(usize::from(unit.0));
    }
    let owner_register_units = Some(model.view_named("r12").unwrap().units.clone());
    let owner_register_units_set = owner_register_units.as_deref().map(UnitBitSet::from_units);
    let ipra_ctx = IpraContext::with_availability(&environment, &availability);

    let session = PreparedAllocationSession {
        psi,
        work_schedule,
        entry: machine,
        target,
        optimization_unit,
        contracts: Arc::clone(&contracts),
        ordered_machines: vec![machine],
        environment: environment.clone(),
        selections,
        recovery_selections: Arc::from([]),
        budget_per_pass: budget,
        custody,
        installations: None,
        rule: None,
        search: Default::default(),
        availability,
        declared_form_rules,
        effect_catalog,
        preferences: Default::default(),
        view_info,
        footprints,
        abi,
        frame_constants,
        stack_pointer_units_mask: Some(sp_mask),
        link_units_mask: None,
        demands_inline_units_ready: true,
        callee_saved_units,
        native_callee_saved_set,
        private_x64_callee_saved_set,
        storage_catalog,
        physical_identity: [0; 32],
        ipra_ctx,
        owner_register_units,
        owner_register_units_set,
        fatal_fault_check: true,
        retain_stage_inputs: false,
        retain_readback: false,
        has_fixed_activations: true,
        collect_traffic_metrics: true,
    };

    let make_inst = |id: u32,
                     kind: SelectedInstructionKind,
                     semantic: selected_instructions::MachineSemanticKind,
                     vregs: &[u32],
                     provenance: SelectedInstructionProvenance| {
        let (decl, spec, units) = session
            .effect_catalog
            .catalog()
            .declarations
            .iter()
            .filter(|decl| decl.semantic == semantic)
            .find_map(|decl| {
                let (spec, units) = environment
                    .constraints()
                    .constraint_with_units(decl.constraint)?;
                (spec.operands.len() == vregs.len()).then_some((decl, spec, units))
            })
            .unwrap_or_else(|| {
                panic!(
                    "no catalog declaration for {semantic:?} with {} operands",
                    vregs.len()
                )
            });
        let operands = spec
            .operands
            .iter()
            .zip(vregs.iter().copied())
            .map(|(op_spec, vreg)| SelectedOperand {
                operand: op_spec.operand,
                virtual_register: VirtualRegisterId(vreg),
                access: op_spec.access,
                class: op_spec.class,
                fixed_view: op_spec.fixed_view,
                tied_to: op_spec.tied_to,
                early_clobber: op_spec.early_clobber,
            })
            .collect::<Vec<_>>()
            .into();
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: decl.constraint,
            operands,
            implicit_uses: units.implicit_uses,
            implicit_defs: units.implicit_defs,
            clobbers: units.clobbers,
            provenance,
        }
    };
    let spill_slot = LocalStorageSlotId::Spill {
        register: VirtualRegisterId(0),
    };
    let local_slot = LocalStorageSlotId::WideScratch {
        operation: OperationId::new(1).unwrap(),
        slot: 0,
    };

    let mut prov_port = SelectedInstructionProvenance::default();
    prov_port.push_operation(OperationId::new(11).unwrap());
    let mut prov_img = SelectedInstructionProvenance::default();
    prov_img.push_operation(OperationId::new(12).unwrap());

    use selected_instructions::MachineSemanticKind as Sem;
    let mut payloads = selected_instructions::SelectedPayloads::default();
    let insts = vec![
        // 0: MaterializeI64 into callee-saved rbx (tests callee-saved write walk + IPRA).
        make_inst(
            0,
            SelectedInstructionKind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::unsigned(42),
            },
            Sem::MaterializeI64,
            &[0],
            SelectedInstructionProvenance::default(),
        ),
        // 1: CopyI64 into owner register r12 (tests copy traffic + owner register clobber).
        make_inst(
            1,
            SelectedInstructionKind::CopyI64,
            Sem::CopyI64,
            &[0, 1],
            SelectedInstructionProvenance::default(),
        ),
        // 2: FrameAddress of non-spill local slot (tests stable_address_loans + allocated_facts exposure).
        make_inst(
            2,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(local_slot).into(),
                byte_offset: 0,
            },
            Sem::FrameAddress,
            &[2],
            SelectedInstructionProvenance::default(),
        ),
        // 3: Spill store (tests spill_stores traffic).
        make_inst(
            3,
            SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(spill_slot).into(),
                byte_offset: 0,
            },
            Sem::Store64,
            &[0, 2],
            SelectedInstructionProvenance::default(),
        ),
        // 4: Spill reload (tests spill_reloads traffic).
        make_inst(
            4,
            SelectedInstructionKind::Load64Frame {
                slot: FrameStorageSlotId::Local(spill_slot).into(),
                byte_offset: 0,
            },
            Sem::Load64Frame,
            &[3],
            SelectedInstructionProvenance::default(),
        ),
        // 5: x86 bit-scan LeadingZerosU64 (tests allocated_facts scans).
        make_inst(
            5,
            SelectedInstructionKind::LeadingZerosU64,
            Sem::LeadingZerosU64,
            &[3, 2],
            SelectedInstructionProvenance::default(),
        ),
        // 6: ImageAddress PrivateFunction (tests private_references + image_origins).
        make_inst(
            6,
            SelectedInstructionKind::ImageAddress {
                reference: payloads.push_image(SelectedImageAddressReference::PrivateFunction {
                    identity: function_identity::MachineFunctionIdentity::callback_thunk(psi, 0)
                        .unwrap(),
                }),
            },
            Sem::ImageAddress,
            &[2],
            prov_img,
        ),
        // 7: PortWrite (tests port_writes).
        make_inst(
            7,
            SelectedInstructionKind::PortWrite {
                service: semantic_vocabulary::ServiceId::new(1).unwrap(),
                port: 0x3f8,
                value: 0x41,
            },
            Sem::PortWrite,
            &[],
            prov_port,
        ),
    ];
    let term_inst = make_inst(
        8,
        SelectedInstructionKind::ReturnUnit,
        Sem::ReturnUnit,
        &[],
        SelectedInstructionProvenance::default(),
    );
    let final_fn = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            payloads,
            structural_block_parameters: Vec::new(),
            machine,
            attachment: None,
            provenance: Default::default(),
            structural: None,
            local_storage_slots: vec![
                SelectedLocalStorageSlot {
                    id: spill_slot,
                    byte_size: 8,
                    alignment: 8,
                    reason: StackSlotReason::RegisterSpill(VirtualRegisterId(0)),
                },
                SelectedLocalStorageSlot {
                    id: local_slot,
                    byte_size: 8,
                    alignment: 8,
                    reason: StackSlotReason::WideIntegerHome,
                },
            ],
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: (0..4)
                .map(|id| VirtualRegister {
                    id: VirtualRegisterId(id),
                    scalar_type: u64_type,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(id),
                        source_value: ValueId::new(id as u64 + 1).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                })
                .collect(),
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: insts,
            terminator: SelectedTerminator::Return {
                instruction: term_inst,
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        }]
        .into(),
    };
    let homes = FunctionRegisterHomes {
        machine,
        assignments: vec![
            VirtualRegisterHome {
                virtual_register: VirtualRegisterId(0),
                class: gpr_class,
                view: rbx.id,
            },
            VirtualRegisterHome {
                virtual_register: VirtualRegisterId(1),
                class: gpr_class,
                view: r12.id,
            },
            VirtualRegisterHome {
                virtual_register: VirtualRegisterId(2),
                class: gpr_class,
                view: rax.id,
            },
            VirtualRegisterHome {
                virtual_register: VirtualRegisterId(3),
                class: gpr_class,
                view: rcx.id,
            },
        ],
    };

    let effects = selected_instruction_analyses::PreparedFunctionEffects::for_streamed_function(
        &final_fn,
        &environment,
        &session.effect_catalog,
    )
    .unwrap();
    use crate::post_allocation::plan::for_instruction_preverified;
    for instruction in &final_fn.blocks[0].instructions {
        let checked =
            for_instruction_preverified(&|| Ok(&effects), None, instruction, Arc::clone).unwrap();
        let trusted = for_instruction_preverified(
            &|| Ok(&effects),
            Some(&session.effect_catalog),
            instruction,
            Arc::clone,
        )
        .unwrap();
        assert!(Arc::ptr_eq(&checked, &trusted));
    }
    let mut malformed = final_fn.blocks[0].instructions[0].clone();
    malformed.operands = Default::default();
    let refusal = effects.for_instruction(&malformed, |_| ()).unwrap_err();
    assert!(matches!(
        refusal,
        selected_instruction_analyses::MachineEffectError::ConstraintOperandMismatch { .. }
    ));
    assert_eq!(
        for_instruction_preverified(&|| Ok(&effects), None, &malformed, |_| ()),
        Err(refusal)
    );
    let mut scratch = session.new_worker_scratch();
    let (machine_rows, _) = lower_single_function_rows(
        0,
        &final_fn,
        &homes,
        &|| Ok(&effects),
        None,
        physical,
        &session.view_info,
        &session.declared_form_rules,
        &mut scratch.lowering,
        &mut scratch.candidates,
    )
    .unwrap();
    let machine_fn = machine_rows.functions().at(0);
    let ipra = session.new_ipra_table();
    let semantic = EmissionProgramFacts {
        psi,
        entry: machine,
        functions: Arc::from([]),
    };

    // Exercise the actual placement handoff with a live copy source.
    // The copy can share its source's home, while the frame address
    // interferes with the source at the store.
    let mut body = final_fn.clone();
    let mut block = body.blocks[0].clone();
    block.instructions.truncate(4);
    body.blocks = vec![block].into();
    body.virtual_registers.truncate(3);
    let published = selected_instruction_analyses::analyze_function_legality(
        &mut Default::default(),
        None,
        &body,
        &contracts,
        &session.availability,
        physical,
        environment.reservations(),
    )
    .unwrap()
    .unwrap();
    assert!(!published.ranges.interference.is_empty());
    let mut worker = session.new_worker_scratch();
    let mut alloc = AllocScratch::default();
    let placed = session
        .allocate_streamed_member(
            0,
            body.clone(),
            &ipra,
            false,
            false,
            false,
            &mut worker,
            &mut alloc,
        )
        .unwrap();
    assert!(!placed.had_runtime_spill);
    assert!(placed.ranges.interference.is_empty());
    let graph = worker
        .recovery
        .reanalysis_scratch
        .placement_interference(&placed.ranges);
    assert_eq!(graph.materialize(), published.ranges.interference);
    assert!(!graph.contains(selected_instructions::VirtualInterference {
        lower: VirtualRegisterId(0),
        higher: VirtualRegisterId(1),
    }));
    let handoff = session
        .allocate_and_frame_function(
            0,
            body,
            None,
            false,
            &ipra,
            false,
            false,
            &semantic,
            true,
            true,
            &mut worker,
            &mut alloc,
        )
        .unwrap();
    assert_eq!(
        handoff.facts.interference_count,
        published.ranges.interference.len()
    );

    // Alternate a busy frame with a leaf on each worker. The first leaf
    // after reuse must look exactly like one built with fresh scratch.
    let mut leaf = final_fn.clone();
    let mut block = leaf.blocks[0].clone();
    block.instructions.clear();
    leaf.blocks = vec![block].into();
    let frames = |workers| {
        worker_budget::ExecutionBudget::with_workers(workers)
            .unwrap()
            .run(|| {
                worker_budget::run_units(
                    &[(); 64],
                    workers,
                    || session.new_worker_scratch(),
                    |worker, index, ()| {
                        let function = if index % 2 == 0 { &final_fn } else { &leaf };
                        let (rows, _) = lower_single_function_rows(
                            0,
                            function,
                            &homes,
                            &|| panic!("trusted leaf prepared effects"),
                            Some(&session.effect_catalog),
                            physical,
                            &session.view_info,
                            &session.declared_form_rules,
                            &mut worker.lowering,
                            &mut worker.candidates,
                        )
                        .unwrap();
                        let facts = session
                            .collect_post_allocation_facts_fused(
                                function,
                                &homes,
                                3,
                                rows.functions().at(0),
                                false,
                                &ipra,
                                true,
                                false,
                                &semantic,
                                true,
                                worker,
                            )
                            .unwrap()
                            .unwrap();
                        if index % 2 == 1 {
                            assert!(facts.demands.stable_address_loans.is_empty());
                            assert!(facts.port_writes.as_ref().unwrap().is_empty());
                            assert!(facts.image_origins.as_ref().unwrap().is_empty());
                        }
                        worker.clear_function(1 << 20);
                        (
                            rows,
                            facts.layout,
                            facts.protocol,
                            facts.demands,
                            facts.port_writes,
                            facts.image_origins,
                        )
                    },
                )
            })
    };
    assert_eq!(frames(1), frames(16));

    let fused = session
        .collect_post_allocation_facts_fused(
            &final_fn,
            &homes,
            3,
            machine_fn,
            false,
            &ipra,
            true,
            false,
            &semantic,
            true,
            &mut scratch,
        )
        .unwrap()
        .expect("aligned function must take the fused 1-pass sweep");
    let indiv = session
        .collect_post_allocation_facts_individual(
            &final_fn,
            &homes,
            machine_fn,
            false,
            &ipra,
            true,
            false,
            &semantic,
            true,
            &mut scratch,
        )
        .unwrap();

    assert_eq!(fused.ipra_clobbers, indiv.ipra_clobbers);
    assert_eq!(
        fused.write_walk.requirements(),
        indiv.write_walk.requirements()
    );
    let mut fused_trav = DirectTraversal::new(physical, &session.callee_saved_units);
    fused_trav.merge_walk(fused.write_walk).unwrap();
    let mut indiv_trav = DirectTraversal::new(physical, &session.callee_saved_units);
    indiv_trav.merge_walk(indiv.write_walk).unwrap();
    assert_eq!(
        register_writes_work::usage(&fused_trav).unwrap(),
        register_writes_work::usage(&indiv_trav).unwrap()
    );
    assert_eq!(
        register_writes_work::extent(&fused_trav).unwrap(),
        register_writes_work::extent(&indiv_trav).unwrap()
    );
    assert_eq!(fused.callee_save_storage, indiv.callee_save_storage);
    assert_eq!(fused.demands, indiv.demands);
    assert_eq!(fused.layout, indiv.layout);
    assert_eq!(fused.protocol, indiv.protocol);
    assert_eq!(fused.assembly_return_result, indiv.assembly_return_result);
    assert_eq!(fused.termination_result, indiv.termination_result);
    assert_eq!(fused.call_origins, indiv.call_origins);
    assert_eq!(fused.foreign_calls, indiv.foreign_calls);
    assert_eq!(fused.internal_calls, indiv.internal_calls);
    assert_eq!(fused.boundary_settlements, indiv.boundary_settlements);
    assert_eq!(fused.image_origins, indiv.image_origins);
    assert_eq!(fused.temporary_stack, indiv.temporary_stack);
    assert_eq!(fused.port_writes, indiv.port_writes);
    assert_eq!(fused.private_references, indiv.private_references);
    assert_eq!(fused.import_locators, indiv.import_locators);
    assert_eq!(fused.has_aarch64_cpu_probe, indiv.has_aarch64_cpu_probe);
    assert_eq!(
        fused.fixed_activation_bindings,
        indiv.fixed_activation_bindings
    );
    assert_eq!(fused.modifies_owner_register, indiv.modifies_owner_register);
    assert!(fused.modifies_owner_register);
    assert_eq!(
        fused.has_park_fixed_activation,
        indiv.has_park_fixed_activation
    );
    assert_eq!(fused.park_boundaries, indiv.park_boundaries);
    assert_eq!(fused.fatal_fault_check, indiv.fatal_fault_check);
    assert_eq!(fused.traffic.spill_stores, indiv.traffic.spill_stores);
    assert_eq!(fused.traffic.spill_reloads, indiv.traffic.spill_reloads);
    assert_eq!(fused.traffic.register_copies, indiv.traffic.register_copies);
    assert_eq!(
        fused.traffic.total_instructions,
        indiv.traffic.total_instructions
    );
    assert_eq!(fused.traffic.spill_stores, 1);
    assert_eq!(fused.traffic.spill_reloads, 1);
    assert_eq!(fused.traffic.register_copies, 1);
    assert_eq!(fused.traffic.total_instructions, 9);
    assert_eq!(fused.demands.stable_address_loans, vec![local_slot]);
    assert_eq!(fused.port_writes.as_ref().unwrap().len(), 1);
    assert_eq!(fused.private_references.len(), 1);
    scratch.call_occurrences.resize_with(64, || None);
    scratch.clear_function(0);
    assert_eq!(scratch.call_occurrences.capacity(), 0);
    assert_eq!(scratch.loans.capacity(), 0);
    assert_eq!(scratch.port_writes_vec.capacity(), 0);
    assert_eq!(scratch.image_origins_vec.capacity(), 0);
    assert_eq!(scratch.foreign_calls_vec.capacity(), 0);
    assert_eq!(scratch.callee_save_slots.capacity(), 0);
}
