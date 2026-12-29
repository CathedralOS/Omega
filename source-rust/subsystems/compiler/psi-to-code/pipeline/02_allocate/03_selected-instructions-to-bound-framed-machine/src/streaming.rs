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

use std::sync::Arc;

use frame_admission::frame_layout::{
    LocalOverlayScratch, NonAuthoritativeCalleeSaveStoragePlan,
    NonAuthoritativeCalleeSaveStoragePolicy, TargetFrameLayoutPlan, TargetFrameLayoutPolicy,
    ValidatedTargetFrameLayout, admit_storage_plan, prepare_frame_demands_with_scratch,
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
    AllocationPublicationFacts, AllocatorAvailabilityPolicy, FunctionRegisterHomes,
    RegisterHomePlan, RegisterHomePlanHandle,
};
use register_model::{RegisterUnitId, RegisterViewId, ValidatedPreservationStorageCatalog};
use selected_instruction_analyses::register_writes::{
    self as register_writes_work, DirectTraversal, FunctionWriteWalk,
};
use selected_instruction_analyses::{
    AllocationRecoveryRule, AllocatorAvailabilityRequirement, PreparedAllocationLegality,
    RecoverySearch, SelectedOptimizationInput, SelectedOptimizationRecord, SelectedProgramRef,
    SelectedProgramView, ValidatedAllocatorAvailability, analyze_allocation_legality,
    analyze_function_legality, analyze_live_ranges, analyze_liveness, derive_machine_effects,
    materialize_allocator_availability, prepared_machine_effect_catalog,
    selected_allocation_recovery, stage_optimized_allocation_legality_for_recovery,
    stage_optimized_live_ranges, stage_optimized_liveness,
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
    CallGraphDag, IpraClobberTable, IpraContext, refine_caller_legality,
};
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
    StreamedFunctionCpuSummary, measure_streamed_function, merge_streamed_entry_cpu,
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
use crate::stack_demand::capture_streamed_function;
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
    bare_leaf: Option<(u64, PlannedFrameFunction)>,
}

impl AllocationWorkerScratch {
    pub fn buffer_bytes(&self) -> usize {
        self.candidates.capacity() * size_of::<FormCandidate>()
            + self.fixed_occurrences.buffer_bytes()
            + self.placement.buffer_bytes()
            + self.recovery.reanalysis_scratch.buffer_bytes()
    }
    pub fn clear_function(&mut self) {
        self.candidates.clear();
        self.placement.clear_tree();
    }
    pub fn release_buffers(&mut self) {
        let coalesce = self.placement.post_coloring_coalescing;
        *self = Self::default();
        self.placement.post_coloring_coalescing = coalesce;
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
    foreign_calls: Result<Vec<PhysicalForeignCallPlan>, ForeignCallPlanError>,
    internal_calls: PhysicalFunctionInternalCalls,
    boundary_settlements: PhysicalBoundarySettlementFunction,
    image_origins: Result<Vec<ImageAddressOrigin>, &'static str>,
    temporary_stack: FunctionTemporaryStack,
    port_writes: Result<Vec<PhysicalPortWrite>, &'static str>,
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
    installations: Arc<installation_admission::PlannedInstallationResources>,
    rule: Option<AllocationRecoveryRule>,
    search: RecoverySearch,
    availability: ValidatedAllocatorAvailability,
    declared_form_rules: DeclaredFormRules,
    effect_catalog: Arc<PreparedMachineEffectCatalog>,
    view_info: Vec<ViewInfo>,
    footprints: ViewUnitFootprints,
    abi: frame_admission::frame_layout::FrameAbiPreservationConvention,
    frame_constants: crate::frame_layout::TargetFrameConstants,
    stack_pointer_units_mask: Option<RegisterMask>,
    link_units_mask: Option<RegisterMask>,
    demands_inline_units_ready: bool,
    callee_saved_units: Vec<RegisterUnitId>,
    storage_catalog: ValidatedPreservationStorageCatalog,
    physical_identity: [u8; 32],
    ipra_ctx: Option<IpraContext>,
    owner_register_units: Option<Vec<RegisterUnitId>>,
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
        let availability = materialize_streamed_availability(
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
        let physical_identity = compute_program_identity(
            config.psi,
            config.work_schedule,
            config.entry,
            &config.contracts,
            &config.environment,
            phase_receipt,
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
            installations: config.installations,
            rule,
            search,
            availability,
            declared_form_rules,
            effect_catalog,
            view_info,
            footprints,
            abi,
            frame_constants,
            stack_pointer_units_mask,
            link_units_mask,
            demands_inline_units_ready,
            callee_saved_units,
            storage_catalog,
            physical_identity,
            ipra_ctx,
            owner_register_units,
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
        scratch: &mut AllocationWorkerScratch,
        alloc: &mut AllocScratch,
        slab: &mut selected_instructions::SelSlab,
    ) -> Result<AllocatedFunctionHandoff, RegisterAllocationError> {
        let machine = selected_fn.machine;
        let private_windows_x64 = self.uses_private_windows_x64(machine);
        let physical = self.environment.physical();

        // 1. Register allocation for this single function.
        let use_special_single_fn = self.ordered_machines.len() <= 1
            || matches!(
                self.rule,
                Some(
                    AllocationRecoveryRule::FixedViewCopies(_)
                        | AllocationRecoveryRule::PressureRematerialization { .. }
                )
            );
        let allocated = if use_special_single_fn {
            self.allocate_single_function_via_staged_path(Arc::new(selected_fn))?
        } else {
            self.allocate_multi_function_member(
                function_index,
                selected_fn,
                ipra,
                ipra_eligible,
                has_direct_internal_nontail_caller,
                private_windows_x64,
                scratch,
                alloc,
                slab,
            )?
        };
        let SingleFunctionAllocated {
            function: final_fn,
            ranges,
            homes,
            recorded_transformations,
            had_runtime_spill,
        } = allocated;

        // 2. Compute bottom-up IPRA clobbers for this finalized callee if eligible.
        let ipra_clobbers = if ipra_eligible && let Some(context) = self.ipra_ctx.as_ref() {
            ipra.inner
                .compute_function_clobbers(
                    &final_fn,
                    &homes,
                    physical,
                    context,
                    private_windows_x64,
                )
                .map(|units| (machine, units))
        } else {
            None
        };

        // 3. Post-allocation invariant verification on this function.
        verify_streamed_function_invariants(
            &self.contracts,
            value_ranges.as_deref(),
            &final_fn,
            &ranges,
            &homes,
            &self.environment,
            &self.footprints,
            &mut scratch.invariants,
        )
        .map_err(|error| {
            RegisterAllocationError::Admission(AllocationAdmissionError::InvariantViolation(error))
        })?;

        // 4. Record manifest statistics before dropping ranges and homes.
        let assignment_count = homes.assignments.len();
        let interference_count = ranges.interference.len();
        let mut views_mask = RegisterMask::EMPTY;
        let mut high_views = Vec::new();
        for assignment in &homes.assignments {
            let bit = usize::from(assignment.view.0);
            if bit < RegisterMask::CAPACITY {
                views_mask.set(bit);
            } else {
                high_views.push(assignment.view);
            }
        }
        drop(ranges);

        // 5. Isolated callee-saved preservation walk + abstract callee-save storage.
        let hardware_entry = self
            .contracts
            .function_abi(machine)
            .is_some_and(|abi| abi.assembly_hardware_entry.is_some());
        let write_walk = DirectTraversal::walk_function_isolated(
            physical,
            &self.callee_saved_units,
            &final_fn,
            &homes,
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

        // 6. Post-allocation machine lowering + declared-form optimization for 1 function.
        let effects =
            selected_instruction_analyses::PreparedFunctionEffects::derive_machine_effects(
                &final_fn,
                &self.environment,
                &self.effect_catalog,
            )
            .map_err(|error| {
                RegisterAllocationError::PostAllocationMachine(
                    OptimizedPostAllocationMachinePipelineError::PostAllocation(
                        PostAllocationMachineError::MachineEffects(
                            selected_instruction_analyses::MachineEffectStageError::Analysis(error),
                        ),
                    ),
                )
            })?;
        let (machine_rows, rule_run) = lower_single_function_rows(
            function_index,
            &final_fn,
            &homes,
            &effects,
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
        drop(homes);

        // 7. Per-function frame demands, frame layout, and frame protocol.
        let fast_demands = !self.retain_readback && self.demands_inline_units_ready;
        let (one_fn_manifest_opt, one_fn_machine_plan_opt, direct_rows_opt, demands) =
            if fast_demands {
                let machine_fn = machine_rows.functions().at(0);
                let is_windows_x64 = self.target == NativeTarget::windows_x64();
                let mut has_call = false;
                let mut needs_windows_shadow = false;
                let mut writes_link_register = false;
                let mut uncommitted_stack = false;
                let mut loans = Vec::new();
                let mask_contains = |mask: RegisterMask, unit: RegisterUnitId| {
                    let bit = usize::from(unit.0);
                    bit < RegisterMask::CAPACITY && mask.contains(bit)
                };
                for instruction in machine_fn.instructions() {
                    if matches!(
                    instruction.alternative.key.family,
                    selected_instructions::MachineAlternativeFamily::CallScalar
                        | selected_instructions::MachineAlternativeFamily::InvokeNoNormal
                        | selected_instructions::MachineAlternativeFamily::CallUnit
                        | selected_instructions::MachineAlternativeFamily::CallAggregate
                        | selected_instructions::MachineAlternativeFamily::NormalizedForeignCall
                ) {
                        has_call = true;
                        if is_windows_x64 && !needs_windows_shadow {
                            let is_private_call = final_fn
                                .call(instruction.instruction)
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
                        && instruction
                            .unit_defs
                            .iter()
                            .chain(&instruction.unit_clobbers)
                            .any(|unit| mask_contains(units, *unit))
                    {
                        writes_link_register = true;
                    }
                    if !uncommitted_stack && let Some(units) = self.stack_pointer_units_mask {
                        let instruction_uses_uncommitted = match instruction.alternative.encoded.stack {
                        selected_instructions::MachineEncodedStackEffect::TemporaryBytesV1 { .. }
                        | selected_instructions::MachineEncodedStackEffect::CallReturnAddressLifecycleV1 { .. } => true,
                        selected_instructions::MachineEncodedStackEffect::PopBytesV1 { .. } => false,
                        selected_instructions::MachineEncodedStackEffect::UnchangedV1 => instruction
                            .unit_defs
                            .iter()
                            .chain(&instruction.unit_clobbers)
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
                    )) = instruction.address()
                        && !matches!(
                            slot,
                            selected_instructions::LocalStorageSlotId::Spill { .. }
                        )
                    {
                        loans.push(slot);
                    }
                }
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
                let demands = FunctionFrameDemands {
                    machine,
                    call_shadow_bytes,
                    private_windows_x64,
                    writes_link_register,
                    uses_uncommitted_stack: uncommitted_stack,
                    stable_address_loans: loans,
                    local_overlays:
                        frame_admission::frame_layout::local_storage_overlays_with_scratch(
                            &machine_fn,
                            Some(&final_fn),
                            &mut scratch.overlays,
                        ),
                    local_storage_slots: machine_fn.local_storage_slots.to_vec(),
                    outgoing_arguments: machine_fn.outgoing_arguments.to_vec(),
                };
                (None, None, Some(machine_rows), demands)
            } else {
                let frame_source = Arc::new(SelectedInstructionPlan {
                    contracts: Arc::clone(&self.contracts),
                    psi: self.psi,
                    work_schedule: self.work_schedule,
                    target: self.target,
                    entry: self.entry,
                    functions: SelectedFunctions::from_single_shared(Arc::new(final_fn.clone())),
                });
                let one_fn_manifest = Arc::new(empty_manifest_stub(
                    self.custody,
                    self.target,
                    self.environment.identity(),
                    self.availability.receipt().identity(),
                    &frame_source,
                ));
                let one_fn_machine_plan = Arc::new(PostAllocationMachinePlan {
                    selected: Arc::clone(&frame_source),
                    homes: RegisterHomePlanHandle::of(&Arc::new(RegisterHomePlan {
                        selected: Arc::clone(&frame_source),
                        register_environment: self.environment.identity(),
                        allocator_availability: self.availability.receipt().identity(),
                        functions: Vec::new(),
                    })),
                    post_allocation_manifest: Arc::clone(&one_fn_manifest),
                    target: self.target,
                    register_environment: self.environment.identity(),
                    physical_register_model: physical.identity(),
                    register_constraints: self.environment.constraints().identity(),
                    machine_effect_catalog: self.effect_catalog.identity(),
                    choice_rule: MachineAlternativeChoiceRule::UniqueApplicableInCatalogOrderV1,
                    rows: machine_rows,
                });
                let mut one_fn_demands = prepare_frame_demands_with_scratch(
                    &one_fn_machine_plan,
                    &self.environment,
                    &mut scratch.overlays,
                )
                .map_err(|error| {
                    RegisterAllocationError::Frame(PhysicalFrameError::FrameLayout(error))
                })?;
                let demands = one_fn_demands
                    .functions
                    .pop()
                    .expect("single-function demands produces one row");
                (
                    Some(one_fn_manifest),
                    Some(one_fn_machine_plan),
                    None,
                    demands,
                )
            };

        let callee_save_slots = callee_save_storage
            .slots
            .iter()
            .map(|slot| frame_admission::frame_layout::CalleeSaveFrameSlot {
                abstract_slot: slot.id,
                storage_view: slot.storage_view,
                frame_offset_bytes: slot.abstract_offset_bytes,
                size_bytes: slot.size_bytes,
                alignment_bytes: slot.alignment_bytes,
            })
            .collect::<Vec<_>>();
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
        let machine_fn = if let Some(rows) = direct_rows_opt.as_ref() {
            rows.functions().at(0)
        } else {
            one_fn_machine_plan_opt
                .as_ref()
                .expect("slow path built machine plan")
                .functions()
                .get(0)
                .expect("single-function machine plan holds one function")
        };
        crate::frame_layout::bind_allocated_facts(
            &mut layout,
            &final_fn,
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

        // 8. Capture ALL per-function physical emission facts while `final_fn` & `machine_rows` are hot!
        let assembly_return_result = crate::assembly_returns::validate_function(
            self.target,
            &self.contracts,
            physical,
            &final_fn,
            machine_fn,
            &layout,
            &protocol,
        );
        let termination_result = verify_privileged_termination_function(
            self.installations.installed_entry_execution(),
            self.psi,
            self.target,
            self.entry,
            &final_fn,
        );
        let cpu_summary = measure_streamed_function(
            self.target,
            physical.model(),
            &final_fn,
            machine_fn,
            &layout,
            &protocol,
        );
        let stack_record = capture_streamed_function(self.target, &final_fn, &layout, machine_fn);
        let call_origins = crate::call_origins::capture_function(&final_fn);
        let mut foreign_calls_vec = Vec::new();
        let foreign_calls = crate::foreign_call_plans::capture_function(
            self.target,
            &self.environment,
            &self.contracts,
            &final_fn,
            Some(&layout),
            &mut foreign_calls_vec,
        )
        .map(|()| foreign_calls_vec);
        let internal_calls = crate::internal_call_plans::capture_function(
            &self.contracts,
            &layout,
            semantic,
            semantic_strictly_sorted,
            &final_fn,
        );
        let boundary_settlements = PhysicalBoundarySettlementFunction {
            machine,
            rows: crate::boundary_settlements::capture_function(&final_fn),
        };
        let mut image_origins_vec = Vec::new();
        let image_origins =
            crate::image_origins::capture_function(&final_fn, &mut image_origins_vec)
                .map(|()| image_origins_vec);
        let temporary_stack = crate::physical_facts::temporary_stack_for_function(machine_fn);
        let mut port_writes_vec = Vec::new();
        let port_writes = crate::physical_facts::extend_port_writes_for_function(
            machine,
            final_fn.instructions(),
            &mut port_writes_vec,
        )
        .map(|()| port_writes_vec);

        let (private_references, import_locators, has_aarch64_cpu_probe) =
            collect_function_imports(&final_fn);

        let (
            fixed_activation_bindings,
            modifies_owner_register,
            has_park_fixed_activation,
            park_boundaries,
        ) = if self.has_fixed_activations {
            collect_function_fixed_activation_facts(
                &final_fn,
                machine_fn,
                self.owner_register_units.as_deref(),
            )
        } else {
            (Vec::new(), false, false, Vec::new())
        };

        let fatal_fault_check = if self.fatal_fault_check {
            check_fatal_fault_exclusion_function(&final_fn, machine_fn, &self.ordered_machines)
        } else {
            StreamedFatalFaultCheck::NotApplicable
        };

        let traffic = if self.collect_traffic_metrics {
            measure_function_traffic(&final_fn)
        } else {
            AllocationTrafficMetrics::default()
        };

        // Capture `cpu_origins` & `fault_origins` only when readback / audit / interrupts need them.
        let (cpu_origin_roster, cpu_origin_function, fault_origin_function) = if self
            .retain_readback
        {
            let one_fn_program = build_temporary_single_function_program(
                self.psi,
                self.work_schedule,
                self.entry,
                &self.contracts,
                &self.environment,
                Arc::clone(
                    one_fn_machine_plan_opt
                        .as_ref()
                        .expect("retain_readback uses full single-function machine plan"),
                ),
                Arc::clone(
                    one_fn_manifest_opt
                        .as_ref()
                        .expect("retain_readback uses full single-function manifest"),
                ),
                &self.selections,
                self.budget_per_pass,
                self.abi,
                &self.callee_saved_units,
                PostAllocationMachinePhaseReceipt::from_parts(
                    self.declared_form_rules.complete_selection(),
                    self.declared_form_rules.phase_selections(),
                ),
                SelectedFunctions::from_single_shared(Arc::new(final_fn.clone())),
                self.physical_identity,
            );
            let cpu = installation_admission::selected::cpu_origins::capture(&one_fn_program);
            let fault = installation_admission::selected::fault_origins::capture(&one_fn_program)
                .map(|mut origins| {
                    origins
                        .functions
                        .pop()
                        .expect("single-function fault origins has one function")
                });
            (
                cpu.instruction_roster,
                cpu.functions.into_iter().next(),
                Some(fault),
            )
        } else {
            (Vec::new(), None, None)
        };

        let machine_rows = if let Some(rows) = direct_rows_opt {
            rows
        } else {
            Arc::try_unwrap(
                one_fn_machine_plan_opt.expect("slow path built single-function machine plan"),
            )
            .expect("single-function machine plan has exclusive ownership after fact capture")
            .rows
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

    /// Stitch compact per-function Stage 06 facts into `FinalizedStreamedAllocation`,
    /// enforcing every budget, root check, storage check, and frame layout check.
    pub fn finalize(
        mut self,
        collected: Vec<StreamedFunctionAllocationFacts>,
        semantic: &EmissionProgramFacts,
        body_facts_for_audit: Option<Arc<physical_program::NativeBodyFacts>>,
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
                body_facts_for_audit,
                optimization_history,
                has_structural_changes,
                pair_rule_phase,
            )?
        } else {
            let empty_fn = Arc::new(SelectedFunction {
                contracts: Arc::new(SelectedFunctionContracts {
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

        // Keep `stack_records` and `cpu_summaries` ONLY when fixed activations
        // or readback fixtures exist (they may query non-root worker entries in
        // `entry-planning`); drop immediately otherwise!
        if !self.has_fixed_activations && !self.retain_readback {
            stack_records.clear();
            stack_records.shrink_to_fit();
            cpu_summaries.clear();
            cpu_summaries.shrink_to_fit();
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
        body_facts: Option<Arc<physical_program::NativeBodyFacts>>,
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
        let body = body_facts.expect("audit mode must pass NativeBodyFacts");
        let retained_allocation = RetainedAllocation::from_streamed_audit(
            body,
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
        self.target == NativeTarget::windows_x64()
            && self.contracts.function_abi(machine).is_some_and(|abi| {
                abi.call_plan.policy == calling_conventions::CallingPolicy::SystemVAMD64
            })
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

    /// Multi-function allocation member (default / O2 / O3 / IPRA) using
    /// borrowed function placement + fixed occurrence materialization +
    /// `recover_with_callees` matching `batch_loop.rs` identically.
    #[allow(clippy::too_many_arguments)]
    fn allocate_multi_function_member(
        &self,
        function_index: usize,
        selected_fn: SelectedFunction,
        ipra: &StreamedIpraClobberTable,
        ipra_eligible: bool,
        has_direct_internal_nontail_caller: bool,
        private_windows_x64: bool,
        scratch: &mut AllocationWorkerScratch,
        alloc: &mut AllocScratch,
        slab: &mut selected_instructions::SelSlab,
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

        let facts = match analyze_function_legality(
            &mut scratch.recovery.reanalysis_scratch,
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
                    Some(&mut pressure),
                    placement_scratch,
                    &mut alloc.tree,
                    slab,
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

    /// Single-function staged allocation path used when `count == 1` or when an
    /// explicit special recovery rule (`FixedViewCopies`, `PressureRematerialization`)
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

struct SingleFunctionAllocated {
    function: SelectedFunction,
    ranges: selected_instructions::FunctionLiveRanges,
    homes: FunctionRegisterHomes,
    recorded_transformations: Vec<PostAllocationSelectedTransformation>,
    had_runtime_spill: bool,
}

fn compute_program_identity(
    psi: TerminalPsiIdentity,
    work_schedule: WorkScheduleIdentity,
    entry: MachineId,
    contracts: &Arc<SelectedProgramContracts>,
    environment: &ValidatedTargetRegisterEnvironment,
    phase: PostAllocationMachinePhaseReceipt,
    function_count: usize,
) -> [u8; 32] {
    let empty_fn = Arc::new(SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: entry,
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
    let functions = selected_functions_from_shared(
        (0..function_count).map(|_| Arc::clone(&empty_fn)).collect(),
    );
    let stub_budget =
        OptimizationWorkBudget::new(1, 1, 1, 1, 1).expect("nonzero stub optimization work budget");
    let selected_plan = Arc::new(SelectedInstructionPlan {
        contracts: Arc::clone(contracts),
        psi,
        work_schedule,
        target: environment.target(),
        entry,
        functions: functions.clone(),
    });
    let manifest = Arc::new(PostAllocationOptimizationManifest {
        stage: PostAllocationManifestStage::RegisterHomes,
        optimization_unit: OptimizationUnitIdentity::from_bytes([0; 32]),
        selection: phase.complete_selection(),
        budget_per_pass: stub_budget,
        target: environment.target(),
        selected: SelectedInstructionPlanHandle::of(&selected_plan),
        selected_lowering_output: None,
        pre_allocation_output: None,
        selected_transformations: Vec::new(),
        register_environment: environment.identity(),
        allocator_availability: register_homes::AllocatorAvailabilityIdentity::from_bytes([0; 32]),
        homes: RegisterHomePlanHandle::of(&Arc::new(RegisterHomePlan {
            selected: Arc::clone(&selected_plan),
            register_environment: environment.identity(),
            allocator_availability: register_homes::AllocatorAvailabilityIdentity::from_bytes(
                [0; 32],
            ),
            functions: Vec::new(),
        })),
        spills: PostAllocationSpillStatus::NotRequiredForValidatedHomePlan,
        frame: PostAllocationUnavailableData::Unavailable,
        emission: PostAllocationUnavailableData::Unavailable,
        publication: PostAllocationUnavailableData::Unavailable,
        statistics: PostAllocationStatistics {
            functions: 0,
            assignments: 0,
            distinct_physical_views: 0,
            virtual_interferences: 0,
            fixed_view_transitions: 0,
        },
    });
    let machine_plan = Arc::new(PostAllocationMachinePlan {
        selected: Arc::clone(&selected_plan),
        homes: manifest.homes.clone(),
        post_allocation_manifest: Arc::clone(&manifest),
        target: environment.target(),
        register_environment: environment.identity(),
        physical_register_model: environment.physical().identity(),
        register_constraints: environment.constraints().identity(),
        machine_effect_catalog: selected_instructions::MachineEffectCatalogIdentity::from_bytes(
            [0; 32],
        ),
        choice_rule: MachineAlternativeChoiceRule::UniqueApplicableInCatalogOrderV1,
        rows: MachineRowsBuilder::with_capacity(0, 0, 0).finish(),
    });
    let preservation = Arc::new(AllocatedCalleeSavedRequirementPlan {
        selected: SelectedInstructionPlanHandle::of(&selected_plan),
        homes: manifest.homes.clone(),
        post_allocation_manifest: Arc::clone(&manifest),
        register_environment: environment.identity(),
        physical_register_model: environment.physical().identity(),
        target: environment.target(),
        abi: frame_admission::frame_layout::FrameAbiPreservationConvention::SystemVAMD64,
        callee_saved_units: Vec::new(),
        policy:
            AllocatedCalleeSavedRequirementPolicy::AllocatedSelectedWritesIntersectAbiPreservationV1,
        budget: stub_budget,
        usage: optimization_core::OptimizationWorkUsage::default(),
        functions: Vec::new(),
    });
    let publication = Arc::new(AllocationPublicationFacts::retain(
        manifest,
        OptimizationSelections::default(),
        stub_budget,
    ));
    let stub = PostAllocationMachineProgram {
        contracts: Arc::clone(contracts),
        psi,
        work_schedule,
        entry,
        machine: machine_plan,
        environment: environment.clone(),
        preservation,
        publication,
        phase,
        functions,
        identity: [0; 32],
    };
    stub.recomputed_identity()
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

fn materialize_streamed_availability(
    environment: &ValidatedTargetRegisterEnvironment,
    requirement: AllocatorAvailabilityRequirement,
    has_fixed_activations: bool,
) -> Result<
    ValidatedAllocatorAvailability,
    selected_instruction_analyses::OptimizedAllocationLegalityCustodyError,
> {
    use selected_instruction_analyses::OptimizedAllocationLegalityCustodyError;
    let policy = match requirement {
        AllocatorAvailabilityRequirement::AllEnvironmentAllocatableViews => {
            if has_fixed_activations {
                let model = environment.physical().model();
                let owner_name = match environment.target().architecture {
                    target::Architecture::X86_64 => "r12",
                    target::Architecture::Aarch64 => "x19",
                    target::Architecture::Riscv64
                    | target::Architecture::Alpha
                    | target::Architecture::Wasm32
                    | target::Architecture::Wasm64 => {
                        return Err(
                            OptimizedAllocationLegalityCustodyError::MissingFixedActivationOwnerRegister,
                        );
                    }
                };
                let owner = model.view_named(owner_name).ok_or(
                    OptimizedAllocationLegalityCustodyError::MissingFixedActivationOwnerRegister,
                )?;
                let reserved = environment.reservations().reserved_units();
                let views = model
                    .views
                    .iter()
                    .filter(|view| {
                        view.allocatable
                            && view.units.iter().chain(&view.write_units).all(|unit| {
                                reserved.binary_search(unit).is_err() && !owner.units.contains(unit)
                            })
                    })
                    .map(|view| view.id)
                    .collect();
                AllocatorAvailabilityPolicy::ExplicitUnconstrainedViewAllowlistV1 { views }
            } else {
                AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1
            }
        }
        AllocatorAvailabilityRequirement::FramelessLeafCallerSavedViews => {
            let convention = match environment.target().architecture {
                target::Architecture::X86_64 => {
                    target_x86_64::x86_64_preservation_convention_for_target(
                        environment.physical(),
                        environment.target(),
                    )
                }
                target::Architecture::Aarch64 => {
                    target_aarch64::aarch64_preservation_convention_for_target(
                        environment.physical(),
                        environment.target(),
                    )
                }
                target::Architecture::Riscv64
                | target::Architecture::Alpha
                | target::Architecture::Wasm32
                | target::Architecture::Wasm64 => None,
            }
            .ok_or(OptimizedAllocationLegalityCustodyError::UnsupportedFramelessLeafConvention)?;
            let caller_saved = register_model::UnitBitSet::from_units(&convention.caller_saved);
            let views = environment
                .physical()
                .model()
                .views
                .iter()
                .filter(|view| {
                    view.allocatable
                        && view
                            .units
                            .iter()
                            .chain(&view.write_units)
                            .all(|unit| caller_saved.contains(*unit))
                })
                .map(|view| view.id)
                .collect();
            AllocatorAvailabilityPolicy::ExplicitUnconstrainedViewAllowlistV1 { views }
        }
        AllocatorAvailabilityRequirement::ActiveResidentImmediateU64MultiUseRematerialization => {
            let model = environment.physical().model();
            let names = match environment.target().architecture {
                target::Architecture::X86_64 => ["rax", "rcx"],
                target::Architecture::Aarch64 => ["x0", "x1"],
                target::Architecture::Riscv64
                | target::Architecture::Alpha
                | target::Architecture::Wasm32
                | target::Architecture::Wasm64 => {
                    return Err(
                        OptimizedAllocationLegalityCustodyError::UnsupportedFramelessLeafConvention,
                    );
                }
            };
            let views = names
                .into_iter()
                .map(|name| {
                    model.view_named(name).map(|view| view.id).ok_or(
                        OptimizedAllocationLegalityCustodyError::MissingRequiredActiveResidentRematerializationView(name),
                    )
                })
                .collect::<Result<Vec<_>, _>>()?;
            AllocatorAvailabilityPolicy::ExplicitUnconstrainedViewAllowlistV1 { views }
        }
    };
    materialize_allocator_availability(
        environment.identity(),
        environment.target(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &environment.allocation_constraint_keys(),
        policy,
    )
    .map_err(OptimizedAllocationLegalityCustodyError::Availability)
}

fn empty_manifest_stub(
    custody: StagedOptimizedCustodyCore,
    target: NativeTarget,
    register_environment: register_model::TargetRegisterEnvironmentIdentity,
    allocator_availability: register_homes::AllocatorAvailabilityIdentity,
    selected_plan: &Arc<SelectedInstructionPlan>,
) -> PostAllocationOptimizationManifest {
    PostAllocationOptimizationManifest {
        stage: PostAllocationManifestStage::RegisterHomes,
        optimization_unit: custody.optimization_unit,
        selection: custody.selection,
        budget_per_pass: custody.budget_per_pass,
        target,
        selected: SelectedInstructionPlanHandle::of(selected_plan),
        selected_lowering_output: None,
        pre_allocation_output: None,
        selected_transformations: Vec::new(),
        register_environment,
        allocator_availability,
        homes: RegisterHomePlanHandle::of(&Arc::new(RegisterHomePlan {
            selected: Arc::clone(selected_plan),
            register_environment,
            allocator_availability,
            functions: Vec::new(),
        })),
        spills: PostAllocationSpillStatus::NotRequiredForValidatedHomePlan,
        frame: PostAllocationUnavailableData::Unavailable,
        emission: PostAllocationUnavailableData::Unavailable,
        publication: PostAllocationUnavailableData::Unavailable,
        statistics: PostAllocationStatistics {
            functions: 1,
            assignments: 0,
            distinct_physical_views: 0,
            virtual_interferences: 0,
            fixed_view_transitions: 0,
        },
    }
}

#[allow(clippy::too_many_arguments)]
fn build_temporary_single_function_program(
    psi: TerminalPsiIdentity,
    work_schedule: WorkScheduleIdentity,
    entry: MachineId,
    contracts: &Arc<SelectedProgramContracts>,
    environment: &ValidatedTargetRegisterEnvironment,
    machine_plan: Arc<PostAllocationMachinePlan>,
    manifest: Arc<PostAllocationOptimizationManifest>,
    selections: &OptimizationSelections,
    budget: OptimizationWorkBudget,
    abi: frame_admission::frame_layout::FrameAbiPreservationConvention,
    callee_saved_units: &[RegisterUnitId],
    phase: PostAllocationMachinePhaseReceipt,
    functions: SelectedFunctions,
    identity: [u8; 32],
) -> PostAllocationMachineProgram {
    let preservation = Arc::new(AllocatedCalleeSavedRequirementPlan {
        selected: SelectedInstructionPlanHandle::of(&machine_plan.selected),
        homes: machine_plan.homes.clone(),
        post_allocation_manifest: Arc::clone(&manifest),
        register_environment: environment.identity(),
        physical_register_model: environment.physical().identity(),
        target: environment.target(),
        abi,
        callee_saved_units: callee_saved_units.to_vec(),
        policy:
            AllocatedCalleeSavedRequirementPolicy::AllocatedSelectedWritesIntersectAbiPreservationV1,
        budget,
        usage: optimization_core::OptimizationWorkUsage::default(),
        functions: Vec::new(),
    });
    let publication = Arc::new(AllocationPublicationFacts::retain(
        manifest,
        selections.clone(),
        budget,
    ));
    PostAllocationMachineProgram {
        contracts: Arc::clone(contracts),
        psi,
        work_schedule,
        entry,
        machine: machine_plan,
        environment: environment.clone(),
        preservation,
        publication,
        phase,
        functions,
        identity,
    }
}

fn verify_privileged_termination_function(
    execution: Option<&provider_cohorts::AdmittedInstalledEntryExecution>,
    psi: TerminalPsiIdentity,
    target: NativeTarget,
    entry: MachineId,
    function: &SelectedFunction,
) -> Result<(), Arc<str>> {
    use selected_instructions::SelectedTerminator;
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
        if let SelectedInstructionKind::ImageAddress {
            reference: SelectedImageAddressReference::PrivateFunction { identity },
        } = instruction.kind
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

fn check_fatal_fault_exclusion_function(
    selected: &SelectedFunction,
    machine_function: post_allocation_machine::PostAllocationMachineFunction<'_>,
    ordered_machines: &[MachineId],
) -> StreamedFatalFaultCheck {
    use selected_instructions::MachineEncodedTrapBehavior as Trap;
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
        let fail = |reason: &str| StreamedFatalFaultCheck::FaultSurface {
            machine: selected.machine,
            instruction: instruction.instruction,
            detail: Arc::from(format!(
                "{reason}; selected={:?}, encoded={:?}",
                source.kind, instruction.alternative.encoded
            )),
        };
        if let Some(target) = source.kind.call_target() {
            let Some(callee) = target.machine() else {
                return fail("dynamic call has no closed fault analysis");
            };
            if ordered_machines.binary_search(&callee).is_err() {
                return fail("callee is outside the exact retained body closure");
            }
        }
        match instruction.alternative.encoded.trap {
            Trap::NeverV1 => {}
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
                    return fail(
                        "architectural fault source is not discharged by checked RAM/stack or CPL0",
                    );
                }
            }
            Trap::ExplicitCrashV1
            | Trap::TrappingIntegerV1
            | Trap::HostedExitReturnedV1
            | Trap::HostedWriteFailureV1 => {
                return fail("instruction retains an architectural trap or hosted failure route");
            }
        }
    }
    if physical_count != selected_count {
        return StreamedFatalFaultCheck::Mismatch(
            "installed physical closure omits a selected instruction",
        );
    }
    StreamedFatalFaultCheck::Verified
}

fn measure_function_traffic(function: &SelectedFunction) -> AllocationTrafficMetrics {
    let mut metrics = AllocationTrafficMetrics::default();
    for instruction in function.instructions_and_terminators() {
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
