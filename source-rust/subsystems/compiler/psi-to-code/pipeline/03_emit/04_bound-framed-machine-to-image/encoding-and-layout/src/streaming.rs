// Streaming per-function Stage 07+08 (`SelectedFunction + MachineRows + FrameRecipe`
// -> encoded bytes, resolved layout, exit-contract verification, frame application,
// PGO layout, post-alloc peephole, branch patching, PCC witness, and compact
// text-placement handoff) without whole-program `SelectedFormEncoding`,
// `ResolvedMachineLayout`, or `FunctionFragmentEmissionPlan` retention.
//
// Each function runs Stages 07 and 08 immediately after Stage 06 on its worker
// thread, invokes the caller's `project_fragment` closure while `FunctionFragment`
// is live, and drops all working IR before returning. At finalization,
// `finalize_and_publish_streamed_body` verifies layout budgets, links internal
// calls into one dense `.text` section, assembles `FunctionObjectSections`, and
// seals the flat POD `PSINWIT\0` lowering witness.
//
// When `retain_stage_inputs` is true (replay/audit tests), per-function audit
// snapshots are assembled into full `EncodedMachineProgram` and
// `RetainedFrameApplication` records so every independent validator passes.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

use std::sync::Arc;

use encoding_admission::layout::OptimizedResolvedSelectedFormLayoutError;
use encoding_admission::program_context;
use frame_admission::frame_layout::TargetFrameLayoutPlan;
use machine_code::layout::relaxation_policy::{
    SelectedLayoutRules, X86BranchRelaxationWorkAxis, selected_layout_rules,
};
use machine_code::placed_body::{
    NativeBodyReadback, PlacedInstructionEffectEntry, PlacedInstructionEffectsTable,
};
use machine_code::{
    EncodedControlIndex, FunctionAppliedFrameProtocol, FunctionFragment,
    FunctionFragmentControlProvenance, FunctionFragmentEmissionPlan,
    FunctionFragmentInternalMachineFixup, FunctionFragmentNormalizedForeignCallFixupState,
    FunctionTargetFrameLayout, FunctionTargetFrameProtocolEncoding, PlacedBlockSpan,
    PlacedFunctionFragment, PlacedImageAddress, PlacedInstructionSpan,
    PlacedNormalizedForeignCallResolution, RelocationFreeTextSectionPlacement,
    ResolvedMachineLayout, ResolvedSelectedFunctionLayout, SelectedFormEncodedRowStore,
    SelectedFormEncoding, SelectedFormEncodingCounts, SelectedFormEncodingRow,
    SelectedFunctionLayoutPolicy, TargetFrameProtocolEncodingPlan, TextSectionPlacementPolicy,
    TextSectionRelocationRequirements,
};
use optimization_core::{
    Optimization, OptimizationExecutionPhase, OptimizationSelections, OptimizationWorkBudget,
    OptimizationWorkUsage,
};
use physical_recipes::frame_protocol::FrameRecipe;
use post_allocation_machine::{MachineRows, PostAllocationMachinePlanHandle};
use published_object::placed_body::{PlacedBodyEvidence, PlacedFunctionText};
use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instructions::{
    MachineAlternativeFamily, SelectedBlockId, SelectedCallSummary, SelectedCallTarget,
    SelectedFunction, SelectedInstructionId, SelectedProgramContracts, SelectedTerminator,
};
use semantic_vocabulary::MachineId;
use target::{Architecture, NativeTarget};

use crate::encoding::body::batch_encoder::{WorkerBatchState, add_counts};
use crate::encoding::body::frame_protocol::{
    EncodedFunctionFrameProtocol, FunctionBodyEncodingError, append as append_protocol_bytes,
    append_steps as append_protocol_steps, encode_body_bindings, encode_single_frame_protocol,
};
use crate::exit_contract::{StreamedExitCheckContext, check_streamed_function_exits};
use crate::fragment_emission::{emit_function_from_selected, emit_function_from_selected_taking};
use crate::frame_application::{
    BranchPatchScratch, FrameWriter, branch_origins, patch_branches_with_scratch,
};
use crate::jump_threading::{self, Destination as JumpDestination};
use crate::ordinary::{BranchEffectsInternTable, BranchReadsInternTable, OrdinaryOrderScratch};
use crate::pcc_witness::{
    PccViewHomeLut, PccWitnessScratch, StreamedFunctionWitness,
    capture_function_witness_with_scratch, finalize_witness,
};
use crate::pgo_layout::{PgoProfile, PgoScratch, ResolvedControls};
use crate::post_alloc_opt::{PlacementContext, PostAllocScratch};
use crate::relative_branches::FunctionFrameBranchOrigins;
use crate::text_placement::{
    MachineOffsetTable, RelocationFreeTextSectionPlacementError, X86_64_FUNCTION_ALIGNMENT,
    padded_function_byte_count, place_image_address, pure_tail_call_trampoline_target, resolve,
    resolve_foreign, resolve_trampoline_target, usize_to_u64, validate_alignment,
    validate_invocation_site, write_x86_64_nop_padding,
};
use crate::x86_branch_relaxation::{
    RelaxationFunctionStats, charge_count, finalize_relaxation_budget, relax_one_function,
};
use crate::x86_fallthrough;
use crate::{FunctionTextLayoutError, LayoutError, PublishedBodyResolution};

/// Error produced by streaming Stage 07+08 encoding, layout, or object publication.
#[derive(Debug)]
pub enum StreamedEmissionError {
    Encoding(FunctionBodyEncodingError),
    Layout(FunctionTextLayoutError),
}

impl StreamedEmissionError {
    pub fn unimplemented_optimization(&self) -> Option<Optimization> {
        match self {
            Self::Layout(FunctionTextLayoutError::Layout(error)) => {
                error.unimplemented_optimization()
            }
            Self::Encoding(_) | Self::Layout(_) => None,
        }
    }
}

impl std::fmt::Display for StreamedEmissionError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Encoding(error) => write!(formatter, "streamed encoding failed: {error:?}"),
            Self::Layout(error) => write!(formatter, "{error}"),
        }
    }
}

impl std::error::Error for StreamedEmissionError {}

/// Configuration for creating a `PreparedEmissionSession`.
pub struct StreamingEmissionConfig {
    pub target: NativeTarget,
    pub environment: ValidatedTargetRegisterEnvironment,
    pub contracts: Arc<SelectedProgramContracts>,
    pub selections: OptimizationSelections,
    pub budget: OptimizationWorkBudget,
    pub ordered_machines: Vec<MachineId>,
    pub code_layout_machines: Vec<MachineId>,
    pub call_summaries: Vec<SelectedCallSummary>,
    pub has_fixed_activations: bool,
    pub retain_stage_inputs: bool,
    pub retain_readback: bool,
    pub check_installed_branches: bool,
}

/// Read-only session shared across worker threads during streaming Stage 07+08.
pub struct PreparedEmissionSession {
    target: NativeTarget,
    environment: ValidatedTargetRegisterEnvironment,
    contracts: Arc<SelectedProgramContracts>,
    selections: OptimizationSelections,
    budget: OptimizationWorkBudget,
    layout_rules: SelectedLayoutRules,
    use_x86_64_simd_batch: bool,
    use_aarch64_fast_batch: bool,
    allows_adjacent_tails: bool,
    run_pgo_layout: bool,
    run_post_alloc_peephole: bool,
    run_ipra: bool,
    tail_call_trampoline_bypass: bool,
    pgo_profile: PgoProfile,
    ipra_callees: Vec<MachineId>,
    ordered_machines: Vec<MachineId>,
    code_layout_machines: Vec<MachineId>,
    exit_check: StreamedExitCheckContext,
    pcc_view_lut: PccViewHomeLut,
    retain_stage_inputs: bool,
    retain_readback: bool,
    check_installed_branches: bool,
}

pub use crate::post_alloc_opt::EmitScratch;

type LayoutBlocks = Vec<machine_code::ResolvedSelectedBlockLayout>;
type FragmentBlocks = Vec<machine_code::FunctionFragmentBlockSpan>;

/// Recycled thread-local scratch owned by one streaming worker across functions.
pub struct EmissionWorkerScratch {
    batch_encoder: WorkerBatchState,
    order_scratch: OrdinaryOrderScratch,
    branch_effects: BranchEffectsInternTable,
    branch_reads: BranchReadsInternTable,
    block_offsets: Vec<(SelectedBlockId, u64)>,
    jt_indices: Vec<(SelectedBlockId, usize)>,
    jt_exits: Vec<JumpDestination>,
    pgo_scratch: PgoScratch,
    post_alloc_scratch: PostAllocScratch,
    peephole_rewritten: Vec<bool>,
    branch_patch_scratch: BranchPatchScratch,
    pcc_scratch: PccWitnessScratch,
    layout_blocks: LayoutBlocks,
    fragment_blocks: FragmentBlocks,
}
impl EmissionWorkerScratch {
    fn recycle_blocks(&mut self, limit: usize) {
        fn bytes<T>(rows: &Vec<T>) -> usize {
            rows.capacity() * size_of::<T>()
        }
        let mut retained = bytes(&self.layout_blocks);
        for block in &mut self.layout_blocks {
            retained += bytes(&block.instructions);
            block.instructions.clear();
        }
        if retained > limit {
            self.layout_blocks = Vec::new();
        }
        let mut retained = bytes(&self.fragment_blocks);
        for block in &mut self.fragment_blocks {
            retained += bytes(&block.instructions);
            block.instructions.clear();
        }
        if retained > limit {
            self.fragment_blocks = Vec::new();
        }
    }
    pub fn clear_function(&mut self, limit: usize) {
        self.recycle_blocks(limit);
        fn clear_column<T>(column: &mut Vec<T>, limit: usize) {
            column.clear();
            if column.capacity() * size_of::<T>() > limit {
                *column = Vec::new();
            }
        }
        clear_column(&mut self.block_offsets, limit);
        clear_column(&mut self.jt_indices, limit);
        clear_column(&mut self.jt_exits, limit);
        clear_column(&mut self.peephole_rewritten, limit);
        if self.order_scratch.buffer_bytes() > limit {
            self.order_scratch = Default::default();
        }
        self.post_alloc_scratch.emit.clear();
        if self.post_alloc_scratch.retained_bytes() > limit {
            self.post_alloc_scratch = Default::default();
        }
        if self.pgo_scratch.retained_bytes() > limit {
            self.pgo_scratch = Default::default();
        }
        if self.branch_patch_scratch.buffer_bytes() > limit {
            self.branch_patch_scratch = Default::default();
        }
        if self.pcc_scratch.buffer_bytes() > limit {
            self.pcc_scratch = Default::default();
        }
    }
}

impl EmissionWorkerScratch {
    pub fn new() -> Self {
        Self {
            batch_encoder: WorkerBatchState::new(256),
            order_scratch: OrdinaryOrderScratch::default(),
            branch_effects: Vec::new(),
            branch_reads: Vec::new(),
            block_offsets: Vec::new(),
            jt_indices: Vec::new(),
            jt_exits: Vec::new(),
            pgo_scratch: PgoScratch::default(),
            post_alloc_scratch: PostAllocScratch::default(),
            peephole_rewritten: Vec::new(),
            branch_patch_scratch: BranchPatchScratch::default(),
            pcc_scratch: PccWitnessScratch::default(),
            layout_blocks: Vec::new(),
            fragment_blocks: Vec::new(),
        }
    }
}

impl Default for EmissionWorkerScratch {
    fn default() -> Self {
        Self::new()
    }
}

/// Compact internal-call fixup captured per function before `FunctionFragment` is dropped.
struct StreamedInternalCallSite {
    block: SelectedBlockId,
    instruction: SelectedInstructionId,
    owner: target_vocabulary::CallSiteOwner,
    callee: MachineId,
    instruction_offset: u64,
    instruction_bytes: [u8; 5],
    instruction_byte_len: u8,
    is_elided_tail: bool,
    fixup: FunctionFragmentInternalMachineFixup,
}

/// Policy shape flags folded across functions to recover the exact
/// `SelectedFunctionLayoutPolicy` without retaining `SelectedFunctions`.
#[derive(Clone, Copy)]
struct FunctionPolicyShape {
    is_single_return: bool,
    entry_is_cond_branch: bool,
    entry_is_less_than_branch: bool,
}

struct ReadbackEffect {
    instruction: SelectedInstructionId,
    footprint: Option<Arc<machine_code::SelectedFormDecodedFootprint>>,
}

/// Optional per-function readback retained ONLY when `retain_readback == true`
/// (audits, installed interrupt handlers, private callbacks, component exports,
/// or CPU-state observation tests).
struct RetainedFunctionReadback {
    fragment: FunctionFragment,
    resolved_layout: ResolvedSelectedFunctionLayout,
    effects: Box<[ReadbackEffect]>,
}

/// Optional per-function audit payload retained ONLY when `retain_stage_inputs == true`.
struct RetainedFunctionEmissionAudit {
    enc_rows: Vec<SelectedFormEncodingRow>,
    enc_store: SelectedFormEncodedRowStore,
}

/// Compact per-function Stage 07+08 result retained until final text placement.
/// Holds NO `SelectedFunction`, `MachineRows`, `SelectedFormEncoding`,
/// `ResolvedSelectedFunctionLayout`, or `FunctionFragment` on normal builds.
pub struct StreamedFunctionEmission {
    pub machine: MachineId,
    pub occupied_byte_count: u64,
    bytes: Vec<u8>,
    applied_frame: FunctionAppliedFrameProtocol,
    encoded_protocol: EncodedFunctionFrameProtocol,
    encoding_counts: SelectedFormEncodingCounts,
    policy_shape: FunctionPolicyShape,
    jt_usage: OptimizationWorkUsage,
    relax_stats: RelaxationFunctionStats,
    elide_usage: OptimizationWorkUsage,
    pure_tail_trampoline: Option<MachineId>,
    has_fixed_activation_fixup: bool,
    internal_calls: Vec<StreamedInternalCallSite>,
    foreign_calls: Vec<PlacedNormalizedForeignCallResolution>, // Function-relative offsets (shifted at finalize).
    image_addresses: Vec<PlacedImageAddress>, // Function-relative offsets (shifted at finalize).
    placed_blocks: Vec<PlacedBlockSpan>, // Function-relative offsets (sparse on normal builds, full on foreign/code-layout/readback).
    branch_origins: Option<FunctionFrameBranchOrigins>,
    pcc_witness: StreamedFunctionWitness,
    readback: Option<Box<RetainedFunctionReadback>>,
    audit: Option<Box<RetainedFunctionEmissionAudit>>,
}

impl PreparedEmissionSession {
    pub fn prepare(config: StreamingEmissionConfig) -> Result<Self, StreamedEmissionError> {
        let layout_selections = config
            .selections
            .project_phase(OptimizationExecutionPhase::FunctionRelativeLayout);
        let layout_rules = selected_layout_rules(&layout_selections, config.target.architecture)
            .map_err(|error| {
                StreamedEmissionError::Layout(FunctionTextLayoutError::Layout(
                    LayoutError::Relaxation(crate::ResolvedLayoutOptimizationError::Catalog(error)),
                ))
            })?;
        let exit_check = StreamedExitCheckContext::new(&config.environment).map_err(|error| {
            StreamedEmissionError::Layout(FunctionTextLayoutError::Realization(
                crate::FunctionRelativeOptimizationRealizationError::ExitContract(error),
            ))
        })?;
        let use_x86_64_simd_batch = config.target.architecture == Architecture::X86_64
            && config.environment.physical().identity()
                == isa_x86_64::validated_x86_64_physical_register_model().identity();
        let use_aarch64_fast_batch = config.target.architecture == Architecture::Aarch64
            && config.environment.physical().identity()
                == isa_aarch64::validated_aarch64_physical_register_model().identity();
        let pcc_view_lut =
            PccViewHomeLut::build(config.target.architecture, config.environment.physical());
        let run_pgo_layout = config.selections.contains(Optimization::PgoBlockLayout);
        let run_post_alloc_peephole = config.selections.contains(Optimization::PostAllocPeephole);
        let run_ipra = config
            .selections
            .contains(Optimization::InterproceduralRegisterAllocation);
        let tail_call_trampoline_bypass = config
            .selections
            .contains(Optimization::TailCallTrampolineBypass);
        let allows_adjacent_tails = (config.target == NativeTarget::macos_arm64()
            || config.target == NativeTarget::linux_arm64())
            && run_post_alloc_peephole
            && !config.has_fixed_activations;
        let ipra_callees = if run_post_alloc_peephole
            && matches!(
                config.target.architecture,
                Architecture::Aarch64 | Architecture::X86_64
            )
            && config.ordered_machines.len() >= 2
            && run_ipra
        {
            let mut callees = Vec::new();
            for summary in &config.call_summaries {
                for &(callee, non_tail) in &summary.direct {
                    if non_tail && callee != summary.machine {
                        callees.push(callee);
                    }
                }
            }
            callees.sort_unstable();
            callees.dedup();
            callees
        } else {
            Vec::new()
        };
        let pgo_profile = config.contracts.pgo_profile().clone();
        let mut code_layout_machines = config.code_layout_machines;
        if !code_layout_machines.is_sorted() {
            code_layout_machines.sort_unstable();
        }
        code_layout_machines.dedup();

        Ok(Self {
            target: config.target,
            environment: config.environment,
            contracts: config.contracts,
            selections: config.selections,
            budget: config.budget,
            layout_rules,
            use_x86_64_simd_batch,
            use_aarch64_fast_batch,
            allows_adjacent_tails,
            run_pgo_layout,
            run_post_alloc_peephole,
            run_ipra,
            tail_call_trampoline_bypass,
            pgo_profile,
            ipra_callees,
            ordered_machines: config.ordered_machines,
            code_layout_machines,
            exit_check,
            pcc_view_lut,
            retain_stage_inputs: config.retain_stage_inputs,
            retain_readback: config.retain_readback,
            check_installed_branches: config.check_installed_branches,
        })
    }

    pub fn new_worker_scratch(&self) -> EmissionWorkerScratch {
        EmissionWorkerScratch::new()
    }

    /// Streams Stage 07 + Stage 08 for one function, runs `project_fragment`
    /// while `FunctionFragment` is live, and drops all heavy per-function IR
    /// before returning compact `StreamedFunctionEmission` + caller projection.
    #[allow(clippy::too_many_arguments)]
    pub fn encode_and_emit_function<Projection, ProjectionError>(
        &self,
        sorted_index: usize,
        selected: &SelectedFunction,
        value_ranges: Option<&selected_instructions::SelectedValueRanges>,
        machine_rows: &MachineRows,
        frame_layout: &FunctionTargetFrameLayout,
        protocol_recipe: &FrameRecipe,
        private_windows_x64: bool,
        scratch: &mut EmissionWorkerScratch,
        emit: &mut EmitScratch,
        project_fragment: impl FnOnce(
            &FunctionFragment,
            &FunctionAppliedFrameProtocol,
        ) -> Result<Projection, ProjectionError>,
    ) -> Result<
        (StreamedFunctionEmission, Projection),
        Result<StreamedEmissionError, ProjectionError>,
    > {
        let physical = self.environment.physical();
        let machine_fn = machine_rows.functions().at(0);

        // --- Stage 07: Row encoding & frame protocol encoding ---
        let encoding_counts = scratch
            .batch_encoder
            .encode_single_function(
                self.target,
                self.use_x86_64_simd_batch,
                self.use_aarch64_fast_batch,
                selected,
                &machine_fn,
                Some(frame_layout),
                physical,
            )
            .map_err(|error| {
                Ok(StreamedEmissionError::Encoding(
                    FunctionBodyEncodingError::Encoding(error),
                ))
            })?;

        let encoded_protocol = encode_single_frame_protocol(protocol_recipe, &self.environment)
            .map_err(|error| {
                Ok(StreamedEmissionError::Encoding(
                    FunctionBodyEncodingError::FrameProtocol(error),
                ))
            })?;

        let enc_rows = scratch.batch_encoder.rows();
        let encoded = scratch.batch_encoder.encoded();

        let audit_encoding = self
            .retain_stage_inputs
            .then(|| scratch.batch_encoder.snapshot_function_encoding());

        // --- Stage 08a: Baseline function-relative layout ---
        if selected.blocks.is_empty()
            || !selected
                .blocks
                .iter()
                .any(|block| block.id == selected.entry_block)
        {
            return Err(Ok(StreamedEmissionError::Layout(
                FunctionTextLayoutError::Layout(LayoutError::Baseline(
                    OptimizedResolvedSelectedFormLayoutError::UnsupportedFunctionShape(
                        selected.machine,
                    ),
                )),
            )));
        }
        let policy_shape = FunctionPolicyShape {
            is_single_return: selected.blocks.len() == 1
                && selected.blocks[0].id == selected.entry_block
                && matches!(
                    selected.blocks[0].terminator,
                    SelectedTerminator::Return { .. }
                ),
            entry_is_cond_branch: matches!(
                selected.blocks.first().map(|block| &block.terminator),
                Some(SelectedTerminator::ConditionalBranch { .. })
            ),
            entry_is_less_than_branch: matches!(
                selected.blocks.first().map(|block| &block.terminator),
                Some(
                    SelectedTerminator::ConditionalBranchU64LessThan { .. }
                        | SelectedTerminator::ConditionalBranchI64LessThan { .. }
                )
            ),
        };

        let (mut resolved, has_deferred_control) = scratch
            .order_scratch
            .layout_selected_streamed(
                self.target.architecture,
                selected,
                machine_fn,
                enc_rows,
                encoded,
                &mut scratch.branch_effects,
                &mut scratch.branch_reads,
                std::mem::take(&mut scratch.layout_blocks),
            )
            .map_err(|error| {
                Ok(StreamedEmissionError::Layout(
                    FunctionTextLayoutError::Layout(LayoutError::Baseline(error)),
                ))
            })?;

        let controls = if has_deferred_control {
            EncodedControlIndex::new(enc_rows).map_err(|_| {
                Ok(StreamedEmissionError::Layout(
                    FunctionTextLayoutError::Layout(LayoutError::Baseline(
                        OptimizedResolvedSelectedFormLayoutError::RootMismatch,
                    )),
                ))
            })?
        } else {
            EncodedControlIndex::new(&[]).expect("empty control rows cannot contain duplicates")
        };

        let function_abi = self.contracts.function_abi(selected.machine);
        let is_verbatim_or_hardware_entry = function_abi
            .is_some_and(|abi| abi.assembly_verbatim || abi.assembly_hardware_entry.is_some());
        let is_checked_assembly = function_abi.is_some_and(|abi| {
            abi.assembly_verbatim
                || abi.assembly_return.is_some()
                || abi.assembly_hardware_entry.is_some()
        });

        // --- Stage 08b: Function-relative layout optimizations ---
        let jt_usage = if self.layout_rules.thread_direct_branches && !is_verbatim_or_hardware_entry
        {
            jump_threading::thread_one_function(
                &mut resolved,
                &controls,
                self.budget,
                &mut scratch.jt_indices,
                &mut scratch.jt_exits,
            )
            .map_err(|error| {
                Ok(StreamedEmissionError::Layout(
                    FunctionTextLayoutError::Layout(LayoutError::Relaxation(
                        crate::ResolvedLayoutOptimizationError::Relaxation(error),
                    )),
                ))
            })?
        } else {
            OptimizationWorkUsage::default()
        };
        let relax_stats = if self.layout_rules.relax_conditional_branches {
            relax_one_function(
                &mut resolved,
                &controls,
                self.budget,
                &mut scratch.block_offsets,
            )
            .map_err(|error| {
                Ok(StreamedEmissionError::Layout(
                    FunctionTextLayoutError::Layout(LayoutError::Relaxation(
                        crate::ResolvedLayoutOptimizationError::Relaxation(error),
                    )),
                ))
            })?
        } else {
            RelaxationFunctionStats::default()
        };
        let elide_usage =
            if self.layout_rules.elide_fallthrough_jumps && !is_verbatim_or_hardware_entry {
                x86_fallthrough::elide_one_function(
                    &mut resolved,
                    &controls,
                    self.budget,
                    &mut scratch.block_offsets,
                )
                .map_err(|error| {
                    Ok(StreamedEmissionError::Layout(
                        FunctionTextLayoutError::Layout(LayoutError::Relaxation(
                            crate::ResolvedLayoutOptimizationError::Relaxation(error),
                        )),
                    ))
                })?
            } else {
                OptimizationWorkUsage::default()
            };

        // Check the final relaxed offsets and bytes before FrameWriter can
        // change them or report a later error. Layout visits rows before
        // relaxation and emission can visit blocks in a different order.
        check_streamed_function_exits(
            &self.exit_check,
            physical,
            selected,
            machine_fn,
            enc_rows,
            encoded,
            &resolved,
            frame_layout,
            private_windows_x64,
            self.layout_rules.relax_conditional_branches,
        )
        .map_err(|error| {
            Ok(StreamedEmissionError::Layout(
                FunctionTextLayoutError::Realization(
                    crate::FunctionRelativeOptimizationRealizationError::ExitContract(error),
                ),
            ))
        })?;

        // --- Stage 08d: Frame application, PGO layout, post-alloc peephole, branch patching ---
        let dit_foreign_wrap =
            crate::frame_application::Aarch64DitForeignCallWrap::for_aarch64_dit_slot(
                self.target.architecture,
                frame_layout.aarch64_dit_save_offset_bytes,
            )
            .map_err(|error| Ok(StreamedEmissionError::Layout(error.into())))?;
        let writer = FrameWriter::new(
            selected.machine,
            resolved.byte_count,
            &encoded_protocol.prologue,
            &encoded_protocol.epilogue,
        )
        .map_err(|error| Ok(StreamedEmissionError::Layout(error.into())))?
        .with_aarch64_dit_foreign_call_wrap(dit_foreign_wrap);
        let (mut fragment, mut applied_frame) = if self.retain_readback {
            emit_function_from_selected(
                selected,
                &resolved,
                std::mem::take(&mut scratch.fragment_blocks),
                writer,
            )
        } else {
            emit_function_from_selected_taking(
                selected,
                &mut resolved,
                std::mem::take(&mut scratch.fragment_blocks),
                writer,
            )
        }
        .map_err(|error| Ok(StreamedEmissionError::Layout(error)))?;

        let mut resolved_controls = if self.run_pgo_layout && !is_checked_assembly {
            scratch
                .pgo_scratch
                .reorder_function_fragment(
                    &mut fragment,
                    &mut applied_frame.epilogues,
                    self.target.architecture,
                    &controls,
                    &self.pgo_profile,
                )
                .map_err(|error| Ok(StreamedEmissionError::Layout(error.into())))?
        } else {
            ResolvedControls::unchanged(&controls)
        };

        let next_machine = self
            .ordered_machines
            .get(sorted_index + 1)
            .copied()
            .filter(|_| self.allows_adjacent_tails);
        let has_secret_registers =
            selected.payloads.has_secret_registers() || selected.has_explicit_aarch64_timing_ops();
        scratch.peephole_rewritten.clear();
        if self.run_post_alloc_peephole && !is_checked_assembly && !has_secret_registers {
            emit.snapshot(&fragment);
            let peephole_changed = scratch
                .post_alloc_scratch
                .optimize_function_fragment_tracked(
                    &mut fragment,
                    &mut applied_frame.epilogues,
                    self.target.architecture,
                    Some(PlacementContext {
                        controls: &mut resolved_controls,
                        contracts: Some(&self.contracts),
                        value_ranges,
                        next_machine,
                        preserve_unwritten_volatiles: self
                            .ipra_callees
                            .binary_search(&selected.machine)
                            .is_ok(),
                        ipra_enabled: self.run_ipra,
                    }),
                    Some(frame_layout),
                )
                .map_err(|error| Ok(StreamedEmissionError::Layout(error.into())))?;
            if peephole_changed {
                emit.compare(&fragment, &mut scratch.peephole_rewritten);
            }
        }

        let captured_branch_origins = self
            .check_installed_branches
            .then(|| branch_origins(&fragment, &resolved_controls));
        let patched = patch_branches_with_scratch(
            &mut fragment,
            &mut applied_frame.epilogues,
            self.target.architecture,
            &resolved_controls,
            &mut scratch.branch_patch_scratch,
        )
        .map_err(|error| Ok(StreamedEmissionError::Layout(error.into())))?;

        // --- Stage 08e: Extract compact placement fixups & call caller projection ---
        let pure_tail_trampoline =
            pure_tail_call_trampoline_target(self.target.architecture, &fragment);
        let is_code_layout = self
            .code_layout_machines
            .binary_search(&selected.machine)
            .is_ok();
        let retain_full_blocks = self.retain_readback || is_code_layout || patched.foreign_calls;
        let mut has_fixed_activation_fixup = false;
        let mut internal_calls = Vec::new();
        let mut foreign_calls = Vec::new();
        let mut image_addresses = Vec::new();
        let mut placed_blocks = Vec::new();
        if fragment.bytes.len() as u64 != fragment.byte_count {
            return Err(Ok(StreamedEmissionError::Layout(
                FunctionTextLayoutError::Placement(
                    RelocationFreeTextSectionPlacementError::SourceShapeMismatch,
                ),
            )));
        }
        // Frame code and post-allocation rewrites are now present. Check the complete
        // instruction stream before publishing any bytes for an AVX-disabled target.
        if self.target.architecture == Architecture::X86_64
            && self
                .contracts
                .x86_disabled_features()
                .contains(target::X86TargetFeature::Avx)
        {
            check_no_vex(fragment.machine, &fragment.bytes)
                .map_err(|error| Ok(StreamedEmissionError::Layout(error)))?;
        }
        if self.target.architecture == Architecture::Aarch64 {
            crate::encoding::body::frame_protocol::verify_final_aarch64_timing_state(
                &fragment,
                &applied_frame,
                self.contracts.aarch64_disabled_features(),
                frame_layout.aarch64_dit_save_offset_bytes,
                selected.payloads.has_secret_registers(),
            )
            .map_err(|error| Ok(StreamedEmissionError::Layout(error)))?;
        }
        let mut placement = PlacementCapture {
            architecture: self.target.architecture,
            function: &fragment,
            next_machine,
            retain_full_blocks,
            has_fixed_activation_fixup: &mut has_fixed_activation_fixup,
            internal_calls: &mut internal_calls,
            foreign_calls: &mut foreign_calls,
            image_addresses: &mut image_addresses,
            placed_blocks: &mut placed_blocks,
            monotonic: patched.monotonic,
        };
        let pcc_witness = capture_function_witness_with_scratch(
            selected,
            &self.contracts,
            machine_fn,
            Some(frame_layout),
            physical,
            &self.pcc_view_lut,
            &fragment,
            &applied_frame,
            is_checked_assembly,
            self.target.architecture,
            &scratch.peephole_rewritten,
            &mut scratch.pcc_scratch,
            &mut placement,
        )
        .map_err(|error| Ok(StreamedEmissionError::Layout(error)))?;

        let projection = project_fragment(&fragment, &applied_frame).map_err(Err)?;

        let occupied_byte_count = fragment.byte_count;
        let bytes = if self.retain_readback {
            fragment.bytes.clone()
        } else {
            std::mem::take(&mut fragment.bytes)
        };
        let audit = if self.retain_stage_inputs {
            let (enc_rows, enc_store) =
                audit_encoding.expect("retain_stage_inputs captured encoding snapshot");
            Some(Box::new(RetainedFunctionEmissionAudit {
                enc_rows,
                enc_store,
            }))
        } else {
            None
        };
        let readback = if self.retain_readback {
            Some(Box::new(RetainedFunctionReadback {
                fragment,
                resolved_layout: resolved,
                // Keep only referenced footprints, independent of which other
                // functions have passed through this worker in earlier waves.
                effects: enc_rows
                    .iter()
                    .map(|row| ReadbackEffect {
                        instruction: row.instruction,
                        footprint: encoded.share_footprint(row.footprint),
                    })
                    .collect(),
            }))
        } else {
            // Release all row payloads before the next function. Only empty storage survives.
            scratch.layout_blocks = resolved.blocks;
            scratch.fragment_blocks = fragment.blocks;
            scratch.recycle_blocks(4 * 1024 * 1024);
            None
        };

        Ok((
            StreamedFunctionEmission {
                machine: selected.machine,
                occupied_byte_count,
                bytes,
                applied_frame,
                encoded_protocol,
                encoding_counts,
                policy_shape,
                jt_usage,
                relax_stats,
                elide_usage,
                pure_tail_trampoline,
                has_fixed_activation_fixup,
                internal_calls,
                foreign_calls,
                image_addresses,
                placed_blocks,
                branch_origins: captured_branch_origins,
                pcc_witness,
                readback,
                audit,
            },
            projection,
        ))
    }

    /// Finalize streamed emissions into a published `PublishedFunctionObject`
    /// and sealed `PSINWIT\0` witness.
    pub fn finalize_and_publish_streamed_body<FrameOrigin, ImportOrigin, Installations>(
        &self,
        bound: bound_framed_machine::BoundFunctionBody<
            FrameOrigin,
            ImportOrigin,
            Installations,
            Arc<physical_program::BoundBodyContracts>,
        >,
        emissions: Vec<StreamedFunctionEmission>,
        fragments_entered: &std::sync::atomic::AtomicU64,
    ) -> Result<PublishedBodyResolution, StreamedEmissionError> {
        let (program, fixed_activation_plans, requirements) = bound.into_encoding_parts();
        let fixed_activations: Arc<[encoded_body::entries::IssuedFixedActivationCall]> =
            fixed_activation_plans
                .iter()
                .map(crate::encoding::entries::fixed_activation::encode_call)
                .collect::<Result<Vec<_>, _>>()
                .map_err(|_| {
                    StreamedEmissionError::Encoding(FunctionBodyEncodingError::FixedActivation(
                        "could not encode the checked fixed activation routine",
                    ))
                })?
                .into();

        let (bindings, frame_program) =
            encode_body_bindings(program).map_err(StreamedEmissionError::Encoding)?;

        // Verify layout optimization budgets identically to `settled::settle`.
        let jt_total = if self.layout_rules.thread_direct_branches {
            let mut usage = OptimizationWorkUsage {
                iterations: 1,
                ..Default::default()
            };
            for emission in &emissions {
                charge_count(
                    &mut usage.rule_evaluations,
                    emission.jt_usage.rule_evaluations,
                    self.budget.rule_evaluations(),
                    X86BranchRelaxationWorkAxis::RuleEvaluations,
                )
                .map_err(layout_relaxation_error)?;
                charge_count(
                    &mut usage.candidates,
                    emission.jt_usage.candidates,
                    self.budget.candidates(),
                    X86BranchRelaxationWorkAxis::Candidates,
                )
                .map_err(layout_relaxation_error)?;
                charge_count(
                    &mut usage.validation_steps,
                    emission.jt_usage.validation_steps,
                    self.budget.validation_steps(),
                    X86BranchRelaxationWorkAxis::ValidationSteps,
                )
                .map_err(layout_relaxation_error)?;
                charge_count(
                    &mut usage.commits,
                    emission.jt_usage.commits,
                    self.budget.commits(),
                    X86BranchRelaxationWorkAxis::Commits,
                )
                .map_err(layout_relaxation_error)?;
            }
            Some(usage)
        } else {
            None
        };
        let relax_total = if self.layout_rules.relax_conditional_branches {
            let stats: Vec<RelaxationFunctionStats> = emissions
                .iter()
                .map(|emission| emission.relax_stats.clone())
                .collect();
            Some(finalize_relaxation_budget(&stats, self.budget).map_err(layout_relaxation_error)?)
        } else {
            None
        };
        let elide_total = if self.layout_rules.elide_fallthrough_jumps {
            let mut usage = OptimizationWorkUsage {
                iterations: 1,
                ..Default::default()
            };
            for emission in &emissions {
                charge_count(
                    &mut usage.rule_evaluations,
                    emission.elide_usage.rule_evaluations,
                    self.budget.rule_evaluations(),
                    X86BranchRelaxationWorkAxis::RuleEvaluations,
                )
                .map_err(layout_relaxation_error)?;
                charge_count(
                    &mut usage.candidates,
                    emission.elide_usage.candidates,
                    self.budget.candidates(),
                    X86BranchRelaxationWorkAxis::Candidates,
                )
                .map_err(layout_relaxation_error)?;
                charge_count(
                    &mut usage.commits,
                    emission.elide_usage.commits,
                    self.budget.commits(),
                    X86BranchRelaxationWorkAxis::Commits,
                )
                .map_err(layout_relaxation_error)?;
            }
            Some(usage)
        } else {
            None
        };
        let _ = (jt_total, relax_total, elide_total);

        let any_fixed_activation = emissions
            .iter()
            .any(|emission| emission.has_fixed_activation_fixup);
        if any_fixed_activation && self.allows_adjacent_tails {
            return Err(StreamedEmissionError::Layout(
                FunctionTextLayoutError::Placement(
                    RelocationFreeTextSectionPlacementError::SourceShapeMismatch,
                ),
            ));
        }

        let layout_policy = fold_layout_policy(&emissions);

        // Assemble compact TargetFrameProtocolEncodingPlan from streamed per-function protocols.
        let physical_recipes::frame_protocol::PhysicalFrameProgram {
            instructions: instructions_program,
            storage,
            frame: validated_frame,
            protocols: header_protocols,
            entry_cpu: _,
        } = frame_program;
        let frame_plan = validated_frame.shared_plan();
        let frame_demands = validated_frame.shared_demands();
        let protocol = assemble_protocol_plan(&emissions, &frame_plan, &header_protocols).map_err(
            |error| {
                StreamedEmissionError::Encoding(FunctionBodyEncodingError::FrameProtocol(error))
            },
        )?;
        let protocol = Arc::new(protocol);

        let original_for_audit = requirements.capture_original(&instructions_program);
        let audit = original_for_audit.is_some();
        if audit != self.retain_stage_inputs {
            return Err(StreamedEmissionError::Encoding(
                FunctionBodyEncodingError::BodyContracts(
                    "streamed emission audit flag differs from bound body requirements",
                ),
            ));
        }

        if audit {
            // Full audit replay path: reconstruct exact `EncodedMachineProgram`
            // and delegate to `publish_function_body` validation contracts so
            // `RetainedFrameApplication`, `baseline_for_audit`, and
            // `encoding_admission` replay pass 100%.
            encoding_admission::frame_protocol::validate_target_frame_protocol_encoding(
                &validated_frame,
                &instructions_program.environment,
                &protocol,
            )
            .map_err(|error| {
                StreamedEmissionError::Encoding(FunctionBodyEncodingError::FrameProtocol(error))
            })?;
            let full_encoding = assemble_audit_encoding(
                &instructions_program.machine,
                &frame_plan,
                emissions.iter().map(|emission| {
                    let audit = emission.audit.as_ref().expect("audit snapshot present");
                    (
                        emission.encoding_counts,
                        audit.enc_rows.as_slice(),
                        &audit.enc_store,
                    )
                }),
            )
            .map_err(|error| {
                StreamedEmissionError::Encoding(FunctionBodyEncodingError::Encoding(error))
            })?;
            let full_encoding = Arc::new(full_encoding);
            encoding_admission::validate_current_selected_form_encoding(
                &instructions_program,
                &frame_plan,
                &full_encoding,
            )
            .map_err(|error| {
                StreamedEmissionError::Encoding(FunctionBodyEncodingError::Encoding(error))
            })?;
            let context = Arc::new(program_context(
                &instructions_program,
                Arc::clone(&frame_demands),
                machine_code::SelectedFormEncodingHandle::of(&full_encoding),
            ));
            let encoded_program = machine_code::EncodedMachineProgram {
                bindings,
                source: Arc::new(instructions_program),
                frame_demands,
                storage,
                context,
                frame: frame_plan,
                protocol,
                encoding: full_encoding,
            };
            let contracts = requirements
                .finish(&encoded_program, original_for_audit)
                .map_err(|reason| {
                    StreamedEmissionError::Encoding(FunctionBodyEncodingError::BodyContracts(
                        reason,
                    ))
                })?;
            let issued = encoded_body::EncodedFunctionBody::from_encoding(
                encoded_body::issuer::ENCODER,
                encoded_program,
                contracts,
                fixed_activations,
            );
            return crate::publish_function_body(issued, fragments_entered)
                .map_err(StreamedEmissionError::Layout);
        }

        // --- Non-audit streamed publication path (zero working-IR retention) ---
        let mut total_counts = SelectedFormEncodingCounts::default();
        for emission in &emissions {
            total_counts = add_counts(total_counts, emission.encoding_counts).map_err(|error| {
                StreamedEmissionError::Encoding(FunctionBodyEncodingError::Encoding(error))
            })?;
        }
        let mut empty_store = SelectedFormEncodedRowStore::new();
        empty_store.seal();
        let header_encoding = Arc::new(SelectedFormEncoding {
            machine: PostAllocationMachinePlanHandle::of(&instructions_program.machine),
            rows: Vec::new(),
            encoded: Arc::new(empty_store),
            frame: Some(Arc::clone(&frame_plan)),
            counts: total_counts,
        });
        let context = Arc::new(program_context(
            &instructions_program,
            Arc::clone(&frame_demands),
            machine_code::SelectedFormEncodingHandle::of(&header_encoding),
        ));
        let psi = instructions_program.psi;
        let work_schedule = instructions_program.work_schedule;
        let entry = instructions_program.entry;
        let selected_handle = selected_instructions::SelectedInstructionPlanHandle::of(
            &instructions_program.machine.selected,
        );
        let machine_handle = PostAllocationMachinePlanHandle::of(&instructions_program.machine);
        let pre_layout_handle = machine_code::SelectedFormEncodingHandle::of(&header_encoding);

        let placement_contracts = requirements
            .finish_for_placement(&context, &frame_plan, &header_encoding, None)
            .map_err(|reason| {
                StreamedEmissionError::Encoding(FunctionBodyEncodingError::BodyContracts(reason))
            })?;

        let readback_layout_functions = if self.retain_readback {
            emissions
                .iter()
                .map(|emission| {
                    emission
                        .readback
                        .as_ref()
                        .expect("retain_readback captured resolved layout")
                        .resolved_layout
                        .clone()
                })
                .collect()
        } else {
            Vec::new()
        };
        let header_layout = Arc::new(ResolvedMachineLayout {
            machine: machine_handle,
            selected: selected_handle.clone(),
            pre_layout: pre_layout_handle,
            target: self.target,
            policy: layout_policy,
            functions: readback_layout_functions,
        });
        drop(instructions_program);
        drop(frame_demands);
        drop(storage);
        drop(header_encoding);

        fragments_entered.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let selections_id = self.selections.identity();

        // Place all streamed functions into one dense `.text` section, patching
        // internal calls and shifting foreign-call / image-address fixups.
        let section = place_streamed_fixed_frame(
            psi,
            work_schedule,
            selected_handle.clone(),
            self.target,
            entry,
            &emissions,
            self.tail_call_trampoline_bypass && !any_fixed_activation,
        )
        .map_err(|error| {
            StreamedEmissionError::Layout(FunctionTextLayoutError::Placement(error))
        })?;

        let mut applied_frames = Vec::with_capacity(emissions.len());
        let mut readback_fragments = Vec::with_capacity(if self.retain_readback {
            emissions.len()
        } else {
            0
        });
        let mut readback_effect_store = SelectedFormEncodedRowStore::new();
        let mut readback_effect_entries = Vec::new();
        let mut branches = Vec::with_capacity(if self.check_installed_branches {
            emissions.len()
        } else {
            0
        });
        let mut pcc_witnesses = Vec::with_capacity(emissions.len());

        for emission in emissions {
            let machine = emission.machine;
            applied_frames.push(emission.applied_frame);
            if let Some(branch_origin) = emission.branch_origins {
                branches.push(branch_origin);
            }
            pcc_witnesses.push(emission.pcc_witness);
            if let Some(rb) = emission.readback {
                readback_fragments.push(rb.fragment);
                for ReadbackEffect {
                    instruction,
                    footprint,
                } in rb.effects
                {
                    let footprint_handle = footprint
                        .as_ref()
                        .map(|shared| readback_effect_store.intern_shared_footprint(shared))
                        .unwrap_or_default();
                    readback_effect_entries.push(PlacedInstructionEffectEntry {
                        machine,
                        instruction,
                        footprint_handle,
                    });
                }
            }
        }
        let instruction_effects = if readback_effect_entries.is_empty() {
            PlacedInstructionEffectsTable::from_parts(Arc::from([]), Arc::from([]))
        } else {
            PlacedInstructionEffectsTable::from_parts(
                readback_effect_store.snapshot_footprints(),
                readback_effect_entries.into(),
            )
        };

        let native_layouts =
            crate::code_layout::requested_native_code_layouts(&section, &applied_frames);

        let fragment_emission_plan = FunctionFragmentEmissionPlan {
            psi,
            work_schedule,
            selected: selected_handle,
            target: self.target,
            entry,
            functions: readback_fragments,
        };
        let installed_branches = placement_contracts.check_installed_branches.then(|| {
            crate::relative_branches::validate_all_published_relative_branches(
                &fragment_emission_plan,
                &branches,
            )
        });
        let frame_application = Arc::new(machine_code::FunctionFragmentFrameApplication {
            fragments: fragment_emission_plan,
            functions: applied_frames,
        });
        let body_evidence = Arc::new(PlacedBodyEvidence::from_placement(
            published_object::placed_body::issuer::PLACER,
            bindings,
            Arc::new(NativeBodyReadback {
                environment: self.environment.clone(),
                instruction_effects,
                layout: header_layout,
                frame: frame_plan,
                protocol,
                frame_application,
                allocation: Arc::clone(&context.publication),
            }),
            installed_branches,
        ));

        let placed_text_artifact = PlacedFunctionText::from_placement(
            published_object::placed_body::issuer::PLACER,
            placement_contracts.publication,
            placement_contracts.encoded,
            body_evidence,
            Arc::new(section),
            native_layouts,
            fixed_activations,
            selections_id,
        );
        let published =
            crate::fragment_container::publish_function_object(placed_text_artifact, None)
                .map_err(|error| {
                    StreamedEmissionError::Layout(FunctionTextLayoutError::Object(error))
                })?;

        let placed_text = published.publication().text();
        let function_code_len = placed_text.bytes.len();
        let pcc_witness = finalize_witness(
            placed_text.psi,
            placed_text.target,
            &published.sections().text_bytes[..function_code_len],
            &placed_text.functions,
            &pcc_witnesses,
        )
        .map_err(|error| {
            StreamedEmissionError::Layout(FunctionTextLayoutError::PccWitness(error))
        })?;

        Ok(PublishedBodyResolution {
            published,
            encoding_for_audit: None,
            baseline_for_audit: None,
            pcc_witness,
        })
    }
}

fn layout_relaxation_error(
    error: machine_code::layout::relaxation_policy::OptimizedX86BranchRelaxationError,
) -> StreamedEmissionError {
    StreamedEmissionError::Layout(FunctionTextLayoutError::Layout(LayoutError::Relaxation(
        crate::ResolvedLayoutOptimizationError::Relaxation(error),
    )))
}

fn fold_layout_policy(emissions: &[StreamedFunctionEmission]) -> SelectedFunctionLayoutPolicy {
    let single_entry_count = emissions
        .iter()
        .filter(|emission| emission.policy_shape.is_single_return)
        .count();
    if single_entry_count == emissions.len() {
        SelectedFunctionLayoutPolicy::SingleEntryBlockV1
    } else if single_entry_count == 0
        && emissions
            .iter()
            .all(|emission| emission.policy_shape.entry_is_cond_branch)
    {
        SelectedFunctionLayoutPolicy::EntryThenZeroFallthroughThenNonzeroV1
    } else if single_entry_count == 0
        && emissions
            .iter()
            .all(|emission| emission.policy_shape.entry_is_less_than_branch)
    {
        SelectedFunctionLayoutPolicy::EntryThenNotLessFallthroughThenLessV1
    } else {
        SelectedFunctionLayoutPolicy::PerFunctionCanonicalShapeV1
    }
}

fn assemble_protocol_plan<Origin>(
    emissions: &[StreamedFunctionEmission],
    frame_plan: &Arc<TargetFrameLayoutPlan>,
    header_protocols: &physical_recipes::frame_protocol::PlannedTargetFrameProtocols<Origin>,
) -> Result<
    TargetFrameProtocolEncodingPlan,
    frame_admission::frame_protocol::TargetFrameProtocolEncodingError,
> {
    let mut bytes = Vec::with_capacity(emissions.len().saturating_mul(16));
    let mut steps = Vec::with_capacity(emissions.len().saturating_mul(4));
    let mut functions = Vec::with_capacity(emissions.len());
    for emission in emissions {
        let encoded = &emission.encoded_protocol;
        functions.push(FunctionTargetFrameProtocolEncoding {
            machine: emission.machine,
            prologue: append_protocol_bytes(&mut bytes, &encoded.prologue)?,
            epilogue: append_protocol_bytes(&mut bytes, &encoded.epilogue)?,
            prologue_steps: append_protocol_steps(&mut steps, &encoded.prologue_steps)?,
            epilogue_steps: append_protocol_steps(&mut steps, &encoded.epilogue_steps)?,
        });
    }
    Ok(TargetFrameProtocolEncodingPlan {
        frame_layout: Arc::clone(frame_plan),
        register_environment: header_protocols.register_environment(),
        physical_register_model: header_protocols.physical_register_model(),
        target: header_protocols.target(),
        policy: header_protocols.policy(),
        functions,
        bytes,
        steps,
    })
}

pub(crate) fn assemble_audit_encoding<'audit>(
    machine: &Arc<post_allocation_machine::PostAllocationMachinePlan>,
    frame_plan: &Arc<TargetFrameLayoutPlan>,
    snapshots: impl Iterator<
        Item = (
            SelectedFormEncodingCounts,
            &'audit [SelectedFormEncodingRow],
            &'audit SelectedFormEncodedRowStore,
        ),
    > + Clone,
) -> Result<SelectedFormEncoding, encoding_admission::OptimizedSelectedFormEncodingError> {
    let total_rows: usize = snapshots.clone().map(|(_, rows, _)| rows.len()).sum();
    let mut rows = Vec::with_capacity(total_rows);
    let mut merged_store = SelectedFormEncodedRowStore::with_row_capacity(total_rows);
    let mut counts = SelectedFormEncodingCounts::default();
    for (function_counts, function_rows, store) in snapshots {
        counts = add_counts(counts, function_counts)?;
        let (byte_base, addr_base, handle_map) = merged_store.merge_store(store);
        let start = rows.len();
        rows.extend_from_slice(function_rows);
        SelectedFormEncodedRowStore::remap_rows(
            &mut rows[start..],
            byte_base,
            addr_base,
            &handle_map,
        );
    }
    merged_store.seal();
    Ok(SelectedFormEncoding {
        machine: PostAllocationMachinePlanHandle::of(machine),
        rows,
        encoded: Arc::new(merged_store),
        frame: Some(Arc::clone(frame_plan)),
        counts,
    })
}

pub(crate) struct PlacementCapture<'a> {
    pub(crate) monotonic: bool,
    architecture: Architecture,
    function: &'a FunctionFragment,
    next_machine: Option<MachineId>,
    retain_full_blocks: bool,
    has_fixed_activation_fixup: &'a mut bool,
    internal_calls: &'a mut Vec<StreamedInternalCallSite>,
    foreign_calls: &'a mut Vec<PlacedNormalizedForeignCallResolution>,
    image_addresses: &'a mut Vec<PlacedImageAddress>,
    placed_blocks: &'a mut Vec<PlacedBlockSpan>,
}
impl PlacementCapture<'_> {
    pub(crate) fn begin_block(
        &mut self,
        block: &machine_code::FunctionFragmentBlockSpan,
    ) -> Result<(), RelocationFreeTextSectionPlacementError> {
        let architecture = self.architecture;
        let function = self.function;
        validate_alignment(architecture, block.offset, block.byte_count)?;
        if block
            .offset
            .checked_add(block.byte_count)
            .ok_or(RelocationFreeTextSectionPlacementError::SourceShapeMismatch)?
            > function.byte_count
        {
            return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
        }
        if self.retain_full_blocks {
            self.keep_block(block, block.instructions.len());
        }
        Ok(())
    }
    fn keep_block(&mut self, block: &machine_code::FunctionFragmentBlockSpan, capacity: usize) {
        self.placed_blocks.push(PlacedBlockSpan {
            block: block.block,
            function_offset: block.offset,
            section_offset: block.offset,
            byte_count: block.byte_count,
            instructions: Vec::with_capacity(capacity),
        });
    }
    pub(crate) fn record(
        &mut self,
        block: &machine_code::FunctionFragmentBlockSpan,
        instruction: &machine_code::FunctionFragmentInstructionSpan,
    ) -> Result<(), RelocationFreeTextSectionPlacementError> {
        let architecture = self.architecture;
        let function = self.function;
        let next_machine = self.next_machine;
        let retain_full_blocks = self.retain_full_blocks;
        if let Some(fixup) = instruction.internal_machine_fixup() {
            let (callee, owner) = match instruction.control {
                FunctionFragmentControlProvenance::InternalCall {
                    target: SelectedCallTarget::Machine(callee),
                    owner,
                }
                | FunctionFragmentControlProvenance::TailCall {
                    target: SelectedCallTarget::Machine(callee),
                    owner,
                    ..
                } => (callee, owner),
                FunctionFragmentControlProvenance::EliminateEmpty { .. }
                | FunctionFragmentControlProvenance::OperationTrap { .. }
                | FunctionFragmentControlProvenance::Crash { .. }
                | FunctionFragmentControlProvenance::PrivilegeExit { .. }
                | FunctionFragmentControlProvenance::HostedExitProcess { .. }
                | FunctionFragmentControlProvenance::None
                | FunctionFragmentControlProvenance::Jump { .. }
                | FunctionFragmentControlProvenance::InternalCall { .. }
                | FunctionFragmentControlProvenance::TailCall { .. }
                | FunctionFragmentControlProvenance::NormalizedForeignCall { .. }
                | FunctionFragmentControlProvenance::ConditionalBranch { .. }
                | FunctionFragmentControlProvenance::Return { .. } => {
                    return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
                }
            };
            if callee != fixup.callee {
                return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
            }
            let is_elided_tail = instruction.bytes.is_empty();
            if is_elided_tail
                && (!matches!(
                    instruction.control,
                    FunctionFragmentControlProvenance::TailCall { .. }
                ) || next_machine != Some(callee))
            {
                return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
            }
            match owner {
                target_vocabulary::CallSiteOwner::Operation(operation)
                    if instruction
                        .provenance
                        .operations_slice()
                        .contains(&operation) => {}
                target_vocabulary::CallSiteOwner::InvokeNoNormal(edge) => {
                    validate_invocation_site(
                        semantic_vocabulary::InvocationSite::InvokeNoNormal(edge),
                        instruction.provenance.operations_slice(),
                        instruction.provenance.edges_slice(),
                    )?;
                }
                target_vocabulary::CallSiteOwner::ExternalCompletion(edge) => {
                    validate_invocation_site(
                        semantic_vocabulary::InvocationSite::ExternalCompletion(edge),
                        instruction.provenance.operations_slice(),
                        instruction.provenance.edges_slice(),
                    )?;
                }
                target_vocabulary::CallSiteOwner::Installation { operation, .. }
                    if instruction
                        .provenance
                        .operations_slice()
                        .contains(&operation) => {}
                target_vocabulary::CallSiteOwner::CleanupAction { edge, .. }
                    if instruction.provenance.edges_slice().contains(&edge) => {}
                target_vocabulary::CallSiteOwner::Operation(_)
                | target_vocabulary::CallSiteOwner::CleanupAction { .. }
                | target_vocabulary::CallSiteOwner::Installation { .. } => {
                    return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
                }
            }
            if instruction.bytes.len() > 5 {
                return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
            }
            let mut call_bytes = [0u8; 5];
            call_bytes[..instruction.bytes.len()].copy_from_slice(&instruction.bytes);
            self.internal_calls.push(StreamedInternalCallSite {
                block: block.block,
                instruction: instruction.instruction,
                owner,
                callee,
                instruction_offset: instruction.offset,
                instruction_bytes: call_bytes,
                instruction_byte_len: instruction.bytes.len() as u8,
                is_elided_tail,
                fixup,
            });
        }
        if let Some(fixup) = instruction.normalized_foreign_call_fixup() {
            if fixup.state
                == FunctionFragmentNormalizedForeignCallFixupState::UnresolvedFixedActivationFieldV1
            {
                *self.has_fixed_activation_fixup = true;
            }
            let FunctionFragmentControlProvenance::NormalizedForeignCall {
                invocation_site,
                boundary,
                ordinal,
            } = instruction.control
            else {
                return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
            };
            if boundary != fixup.boundary || ordinal != fixup.ordinal {
                return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
            }
            validate_invocation_site(
                invocation_site,
                instruction.provenance.operations_slice(),
                instruction.provenance.edges_slice(),
            )?;
            self.foreign_calls.push(resolve_foreign(
                architecture,
                function.machine,
                block.block,
                instruction.instruction,
                invocation_site,
                instruction.offset,
                &instruction.bytes,
                0,
                fixup,
                &function.bytes,
            )?);
        }
        if let Some(fixup) = instruction.image_address_fixup() {
            self.image_addresses.push(place_image_address(
                function.machine,
                block.block,
                instruction,
                0,
                fixup,
                &function.bytes,
            )?);
        }
        let byte_count = usize_to_u64(instruction.bytes.len())?;
        validate_alignment(architecture, instruction.offset, byte_count)?;
        if instruction
            .offset
            .checked_add(byte_count)
            .ok_or(RelocationFreeTextSectionPlacementError::SourceShapeMismatch)?
            > function.byte_count
        {
            return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
        }
        let keep_span = retain_full_blocks
            || instruction.alternative.family == MachineAlternativeFamily::CpuFeatureProbe
            || matches!(
                instruction.control,
                FunctionFragmentControlProvenance::InternalCall {
                    target: SelectedCallTarget::Callable { .. },
                    ..
                } | FunctionFragmentControlProvenance::TailCall {
                    target: SelectedCallTarget::Callable { .. },
                    ..
                }
            );
        if keep_span {
            if !retain_full_blocks
                && self.placed_blocks.last().map(|placed| placed.block) != Some(block.block)
            {
                self.keep_block(block, 1);
            }
            self.placed_blocks
                .last_mut()
                .ok_or(RelocationFreeTextSectionPlacementError::SourceShapeMismatch)?
                .instructions
                .push(PlacedInstructionSpan {
                    instruction: instruction.instruction,
                    alternative: instruction.alternative,
                    function_offset: instruction.offset,
                    section_offset: instruction.offset,
                    byte_count,
                });
        }
        Ok(())
    }
}

fn resolve_streamed_trampolines(
    emissions: &[StreamedFunctionEmission],
    offsets: &MachineOffsetTable,
) -> Vec<(MachineId, MachineId)> {
    let mut raw = Vec::new();
    for emission in emissions {
        if let Some(target) = emission.pure_tail_trampoline
            && offsets.contains(target)
        {
            raw.push((emission.machine, target));
        }
    }
    if raw.is_empty() {
        return raw;
    }
    if raw.len() > 1 && !raw.is_sorted_by_key(|&(machine, _)| machine) {
        raw.sort_unstable_by_key(|&(machine, _)| machine);
    }
    let mut resolved = Vec::with_capacity(raw.len());
    for &(start, first_target) in &raw {
        let mut current = first_target;
        let mut hops = 0usize;
        let mut cycled = current == start;
        while !cycled {
            let Ok(index) = raw.binary_search_by_key(&current, |&(machine, _)| machine) else {
                break;
            };
            let next = raw[index].1;
            hops += 1;
            if next == start || hops > raw.len() {
                cycled = true;
                break;
            }
            current = next;
        }
        if !cycled && current != start {
            resolved.push((start, current));
        }
    }
    resolved
}

fn shift_foreign_call(
    mut call: PlacedNormalizedForeignCallResolution,
    section_offset: u64,
) -> Result<PlacedNormalizedForeignCallResolution, RelocationFreeTextSectionPlacementError> {
    let shift = |offset: u64| {
        section_offset
            .checked_add(offset)
            .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)
    };
    call.call_section_offset = shift(call.call_function_offset)?;
    call.opcode_section_offset = shift(call.opcode_function_offset)?;
    call.field_section_offset = shift(call.field_function_offset)?;
    call.next_instruction_section_offset = shift(call.next_instruction_function_offset)?;
    for callback in &mut call.callback_materializations {
        callback.code_section_offset = shift(callback.code_function_offset)?;
        match &mut callback.encoding {
            machine_code::PlacedCallbackAddressEncoding::X86_64Relative32 {
                relocation_function_offset,
                relocation_section_offset,
            } => {
                *relocation_section_offset = shift(*relocation_function_offset)?;
            }
            machine_code::PlacedCallbackAddressEncoding::Aarch64PageAddress {
                page_relocation_function_offset,
                page_relocation_section_offset,
                page_offset_relocation_function_offset,
                page_offset_relocation_section_offset,
            } => {
                *page_relocation_section_offset = shift(*page_relocation_function_offset)?;
                *page_offset_relocation_section_offset =
                    shift(*page_offset_relocation_function_offset)?;
            }
        }
    }
    Ok(call)
}

fn shift_image_address(
    mut address: PlacedImageAddress,
    section_offset: u64,
) -> Result<PlacedImageAddress, RelocationFreeTextSectionPlacementError> {
    address.instruction_section_offset = section_offset
        .checked_add(address.instruction_function_offset)
        .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)?;
    address.fields = address
        .fields
        .shifted(section_offset)
        .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)?;
    Ok(address)
}

fn place_streamed_fixed_frame(
    psi: terminal_psi::TerminalPsiIdentity,
    work_schedule: semantic_vocabulary::WorkScheduleIdentity,
    selected: selected_instructions::SelectedInstructionPlanHandle,
    target: NativeTarget,
    semantic_entry: MachineId,
    emissions: &[StreamedFunctionEmission],
    allow_trampoline_bypass: bool,
) -> Result<RelocationFreeTextSectionPlacement, RelocationFreeTextSectionPlacementError> {
    let architecture = target.architecture;
    let section_alignment = match architecture {
        Architecture::Aarch64 => 4,
        Architecture::X86_64 => X86_64_FUNCTION_ALIGNMENT,
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => {
            return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
        }
    };
    let mut offsets = MachineOffsetTable::new(emissions.len())?;
    let mut next_offset = 0_u64;
    let mut internal_count = 0usize;
    let mut foreign_count = 0usize;
    let mut address_count = 0usize;
    let mut starts = Vec::with_capacity(emissions.len() + 1);
    for emission in emissions {
        starts.push(next_offset);
        if !offsets.insert(emission.machine, next_offset) {
            return Err(RelocationFreeTextSectionPlacementError::DuplicateFunction(
                emission.machine,
            ));
        }
        validate_alignment(architecture, next_offset, emission.occupied_byte_count)?;
        if usize_to_u64(emission.bytes.len())? != emission.occupied_byte_count {
            return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
        }
        internal_count += emission.internal_calls.len();
        foreign_count += emission.foreign_calls.len();
        address_count += emission.image_addresses.len();
        let padded_byte_count =
            padded_function_byte_count(architecture, emission.occupied_byte_count)?;
        next_offset = next_offset
            .checked_add(padded_byte_count)
            .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)?;
    }
    let semantic_entry_offset = offsets
        .get(semantic_entry)
        .ok_or(RelocationFreeTextSectionPlacementError::MissingSemanticEntry(semantic_entry))?;
    let trampolines = if allow_trampoline_bypass {
        resolve_streamed_trampolines(emissions, &offsets)
    } else {
        Vec::new()
    };
    let total_bytes = usize::try_from(next_offset)
        .map_err(|_| RelocationFreeTextSectionPlacementError::OffsetOverflow)?;
    starts.push(next_offset);
    let mut bytes = vec![0; total_bytes];
    let mut functions = Vec::with_capacity(emissions.len());
    let mut resolved = Vec::with_capacity(internal_count);
    let mut unresolved_foreign = Vec::with_capacity(foreign_count);
    let mut unresolved_addresses = Vec::with_capacity(address_count);

    use worker_budget::prelude::*;
    // One contiguous text range per job. Indexed collection preserves both
    // metadata order and the first error in source order.
    let job_count = worker_budget::current_workers().saturating_mul(4).max(1);
    let chunk_size = emissions.len().div_ceil(job_count).max(1);
    let mut remaining = bytes.as_mut_slice();
    let mut jobs = Vec::new();
    for first in (0..emissions.len()).step_by(chunk_size) {
        let end = (first + chunk_size).min(emissions.len());
        let (chunk, rest) = remaining.split_at_mut((starts[end] - starts[first]) as usize);
        remaining = rest;
        jobs.push((first..end, chunk));
    }
    let results: Vec<_> = jobs
        .into_par_iter()
        .map(|(range, chunk)| {
            let mut functions = Vec::with_capacity(range.len());
            let mut resolved = Vec::new();
            let mut unresolved_foreign = Vec::new();
            let mut unresolved_addresses = Vec::new();
            let base = starts[range.start];
            for source_function_index in range {
                let emission = &emissions[source_function_index];
                let section_offset = starts[source_function_index];
                let padded_byte_count = starts[source_function_index + 1] - section_offset;
                let start = (section_offset - base) as usize;
                let (function_bytes, padding) = chunk[start..start + padded_byte_count as usize]
                    .split_at_mut(emission.bytes.len());
                function_bytes.copy_from_slice(&emission.bytes);
                write_x86_64_nop_padding(padding);
                for call in &emission.internal_calls {
                    let callee_section_offset = if trampolines.is_empty() || call.is_elided_tail {
                        offsets.get(call.callee).ok_or(
                            RelocationFreeTextSectionPlacementError::MissingInternalMachineTarget(
                                call.callee,
                            ),
                        )?
                    } else {
                        if !offsets.contains(call.callee) {
                            return Err(RelocationFreeTextSectionPlacementError::MissingInternalMachineTarget(call.callee));
                        }
                        let effective_callee = resolve_trampoline_target(&trampolines, call.callee);
                        offsets.get(effective_callee).ok_or(
                            RelocationFreeTextSectionPlacementError::MissingInternalMachineTarget(
                                effective_callee,
                            ),
                        )?
                    };
                    let call_bytes =
                        &call.instruction_bytes[..usize::from(call.instruction_byte_len)];
                    resolved.push(resolve(
                        architecture,
                        emission.machine,
                        call.block,
                        call.instruction,
                        call.owner,
                        call.instruction_offset,
                        call_bytes,
                        section_offset,
                        callee_section_offset,
                        call.fixup,
                        function_bytes,
                    )?);
                }
                for foreign in &emission.foreign_calls {
                    unresolved_foreign.push(shift_foreign_call(foreign.clone(), section_offset)?);
                }
                for address in &emission.image_addresses {
                    unresolved_addresses.push(shift_image_address(*address, section_offset)?);
                }
                let mut blocks = Vec::with_capacity(emission.placed_blocks.len());
                for block in &emission.placed_blocks {
                    let block_section_offset = section_offset
                        .checked_add(block.function_offset)
                        .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)?;
                    let mut instructions = Vec::with_capacity(block.instructions.len());
                    for span in &block.instructions {
                        instructions.push(PlacedInstructionSpan {
                            instruction: span.instruction,
                            alternative: span.alternative,
                            function_offset: span.function_offset,
                            section_offset: section_offset
                                .checked_add(span.function_offset)
                                .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)?,
                            byte_count: span.byte_count,
                        });
                    }
                    blocks.push(PlacedBlockSpan {
                        block: block.block,
                        function_offset: block.function_offset,
                        section_offset: block_section_offset,
                        byte_count: block.byte_count,
                        instructions,
                    });
                }

                functions.push(PlacedFunctionFragment {
                    source_function_index: usize_to_u64(source_function_index)?,
                    machine: emission.machine,
                    section_offset,
                    byte_count: padded_byte_count,
                    blocks,
                });
            }

            Ok::<_, RelocationFreeTextSectionPlacementError>((
                functions,
                resolved,
                unresolved_foreign,
                unresolved_addresses,
            ))
        })
        .collect();
    for result in results {
        let (placed, calls, foreign, addresses) = result?;
        functions.extend(placed);
        resolved.extend(calls);
        unresolved_foreign.extend(foreign);
        unresolved_addresses.extend(addresses);
    }
    let relocation_requirements = if !unresolved_addresses.is_empty()
        || unresolved_foreign.iter().any(|call| {
            call.state
                == machine_code::NormalizedForeignCallResolutionState::UnresolvedFixedActivationFieldV1
        }) {
        TextSectionRelocationRequirements::UnresolvedObjectSymbolFieldsV1
    } else if unresolved_foreign.is_empty() {
        TextSectionRelocationRequirements::ProvenNoneForFullyResolvedInternalControlV1
    } else {
        TextSectionRelocationRequirements::UnresolvedNormalizedForeignImportFieldsV1
    };

    Ok(RelocationFreeTextSectionPlacement {
        psi,
        work_schedule,
        selected,
        target,
        semantic_entry,
        semantic_entry_offset,
        policy: TextSectionPlacementPolicy::DenseValidatedFragmentOrderNoPaddingV1,
        section_alignment,
        byte_count: next_offset,
        bytes,
        functions,
        resolved_internal_machine_calls: resolved,
        relocation_requirements,
        unresolved_normalized_foreign_calls: unresolved_foreign,
        unresolved_image_addresses: unresolved_addresses,
    })
}

#[test]
fn streamed_returns_match_direct_encoding_and_reject_misplaced_exits() {
    use crate::exit_contract::WholeFunctionExitContractError;
    use isa_x86_64::simd_batch::{BatchEffectsTemplate, canonical_batch_effects};
    use machine_code::{
        FrameUnwindPlan, OutgoingAbiFrameArea, ReturnAddressFrameCustody, StackProbePlan,
    };
    use post_allocation_machine::editable::{EditableBlock, EditableFunction, EditableInstruction};
    use selected_instructions::{
        MachineAlternative, MachineAlternativeApplicability, MachineAlternativeKey,
        MachineLatencyKnowledge, MachineSizeKnowledge, SelectedBlock, SelectedBlockOrigin,
        SelectedFunctionContracts, SelectedInstruction, SelectedInstructionKind,
    };
    let target = NativeTarget::linux_x64();
    let environment = register_environment::baseline_target_register_environment(target).unwrap();
    let physical = environment.physical();
    let context = StreamedExitCheckContext::new(&environment).unwrap();
    let alternative = Arc::new(MachineAlternative {
        key: MachineAlternativeKey {
            family: MachineAlternativeFamily::ReturnUnit,
            variant: 0,
        },
        applicability: MachineAlternativeApplicability::Always,
        size: MachineSizeKnowledge::ExactBytes(1),
        latency: MachineLatencyKnowledge::StableBaselineUnavailable,
        encoded: canonical_batch_effects(BatchEffectsTemplate::Return).clone(),
    });
    let mut scratch = EmissionWorkerScratch::new();
    let mut worker = WorkerBatchState::new(2);
    for count in [1u32, 2, 1] {
        let function = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                structural_block_parameters: vec![],
                local_storage_slots: vec![],
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                boundary_settlements: vec![],
                virtual_registers: vec![],
            }),
            entry_block: SelectedBlockId(0),
            blocks: (0..count)
                .map(|index| SelectedBlock {
                    id: SelectedBlockId(index),
                    origin: SelectedBlockOrigin::Source(
                        semantic_vocabulary::BlockId::new(u64::from(index) + 1).unwrap(),
                    ),
                    instructions: vec![],
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(index),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: isa_x86_64::X86_64_SYSTEM_V_RETURN_UNIT,
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: Default::default(),
                        },
                        psi_return_edge: semantic_vocabulary::EdgeId::new(u64::from(index) + 1)
                            .unwrap(),
                    },
                })
                .collect::<Vec<_>>()
                .into(),
        };
        let rows = MachineRows::from_editable(&[EditableFunction {
            machine: function.machine,
            local_storage_slots: vec![],
            outgoing_arguments: vec![],
            blocks: (0..count)
                .map(|index| EditableBlock {
                    block: SelectedBlockId(index),
                    instructions: vec![EditableInstruction {
                        instruction: SelectedInstructionId(index),
                        alternative: Arc::clone(&alternative),
                        operands: vec![],
                        address: None,
                        implicit_unit_uses: Default::default(),
                        implicit_unit_defs: Default::default(),
                        implicit_unit_clobbers: Default::default(),
                        unit_uses: Default::default(),
                        unit_defs: Default::default(),
                        unit_clobbers: Default::default(),
                    }],
                })
                .collect(),
        }]);
        let machine = rows.functions().at(0);
        let frame = FunctionTargetFrameLayout {
            machine: function.machine,
            contains_call: false,
            stack_pointer: physical.model().view_named("rsp").unwrap().id,
            pre_call_stack_alignment: 16,
            frame_size_bytes: 0,
            red_zone_resident_bytes: 0,
            abi_stack_alignment_bytes: 16,
            outgoing_abi_area: OutgoingAbiFrameArea {
                byte_size: 0,
                shadow_bytes: 0,
            },
            local_storage_slots: Vec::new(),
            stable_address_loans: Vec::new(),
            allocated_facts: Default::default(),
            callee_save_slots: Vec::new(),
            return_address: ReturnAddressFrameCustody::CallerActivationStack {
                post_prologue_offset_bytes: 0,
                size_bytes: 8,
            },
            stack_probe: StackProbePlan {
                interval_bytes: 4096,
                touches: 0,
            },
            unwind: FrameUnwindPlan {
                restores: Vec::new(),
                released_bytes: 0,
                return_address: ReturnAddressFrameCustody::CallerActivationStack {
                    post_prologue_offset_bytes: 0,
                    size_bytes: 8,
                },
            },
            use_vex_xmm_saves: false,
            aarch64_dit_save_offset_bytes: None,
        };
        for batched in [false, true] {
            worker
                .encode_single_function(target, batched, false, &function, &machine, None, physical)
                .unwrap();
            assert_eq!(worker.rows().len(), count as usize);
            for row in worker.rows() {
                assert_eq!(worker.encoded().bytes(row.code), &[0xc3]);
            }
            let (mut layout, _) = OrdinaryOrderScratch::default()
                .layout_selected_streamed(
                    target.architecture,
                    &function,
                    machine,
                    worker.rows(),
                    worker.encoded(),
                    &mut Vec::new(),
                    &mut Vec::new(),
                    std::mem::take(&mut scratch.layout_blocks),
                )
                .unwrap();
            let check = |layout: &ResolvedSelectedFunctionLayout| {
                check_streamed_function_exits(
                    &context,
                    physical,
                    &function,
                    machine,
                    worker.rows(),
                    worker.encoded(),
                    layout,
                    &frame,
                    false,
                    false,
                )
            };
            check(&layout).unwrap();
            let writer = FrameWriter::new(function.machine, layout.byte_count, &[], &[]).unwrap();
            let (fragment, _) = emit_function_from_selected(
                &function,
                &layout,
                std::mem::take(&mut scratch.fragment_blocks),
                writer,
            )
            .unwrap();
            assert_eq!(fragment.blocks.len(), count as usize);
            assert_eq!(fragment.bytes, vec![0xc3; count as usize]);
            assert!(
                fragment
                    .blocks
                    .iter()
                    .all(|block| block.instructions.len() == 1)
            );
            scratch.fragment_blocks = fragment.blocks;
            layout.blocks[0].byte_count += 1;
            assert_eq!(
                check(&layout),
                Err(WholeFunctionExitContractError::ReturnPlacementMismatch(
                    SelectedInstructionId(0)
                ))
            );
            scratch.layout_blocks = layout.blocks;
            scratch.clear_function(usize::MAX);
            assert!(scratch.layout_blocks.iter().all(|block|block.instructions.is_empty() && block.instructions.capacity()>0));
            assert!(scratch.fragment_blocks.iter().all(|block|block.instructions.is_empty() && block.instructions.capacity()>0));
        }
    }
    scratch.clear_function(0);
    assert_eq!(scratch.layout_blocks.capacity(), 0);
    assert_eq!(scratch.fragment_blocks.capacity(), 0);
}

#[test]
fn streamed_text_patches_cross_chunk_calls_in_source_order() {
    use machine_code::{
        FunctionFragmentInternalMachineFixupState as State,
        SelectedFormInternalMachineFixupKind as Kind,
    };
    let plan = selected_instructions::test_support::placeholder_plan(1);
    let target = NativeTarget::linux_x64();
    let psi = terminal_psi::TerminalPsiIdentity {
        vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
        program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([7; 32]),
    };
    let count = 131u64;
    let mut expected = Vec::new();
    let emissions: Vec<_> = (0..count)
        .map(|index| {
            let machine = MachineId::new(index + 1).unwrap();
            let destination = count - 1 - index;
            let callee = MachineId::new(destination + 1).unwrap();
            let displacement = (destination as i32 - index as i32) * 16 - 5;
            expected.push(0xe8);
            expected.extend(displacement.to_le_bytes());
            expected.push(0xc3);
            crate::text_placement::append_x86_64_nop_padding(&mut expected, 10);
            StreamedFunctionEmission {
                machine,
                occupied_byte_count: 6,
                bytes: vec![0xe8, 0, 0, 0, 0, 0xc3],
                applied_frame: FrameWriter::new(machine, 6, &[], &[]).unwrap().frame,
                encoded_protocol: EncodedFunctionFrameProtocol {
                    prologue: vec![],
                    epilogue: vec![],
                    prologue_steps: vec![],
                    epilogue_steps: vec![],
                },
                encoding_counts: Default::default(),
                policy_shape: FunctionPolicyShape {
                    is_single_return: true,
                    entry_is_cond_branch: false,
                    entry_is_less_than_branch: false,
                },
                jt_usage: Default::default(),
                relax_stats: Default::default(),
                elide_usage: Default::default(),
                pure_tail_trampoline: None,
                has_fixed_activation_fixup: false,
                internal_calls: vec![StreamedInternalCallSite {
                    block: SelectedBlockId(0),
                    instruction: SelectedInstructionId(0),
                    owner: target_vocabulary::CallSiteOwner::Operation(
                        semantic_vocabulary::OperationId::new(1).unwrap(),
                    ),
                    callee,
                    instruction_offset: 0,
                    instruction_bytes: [0xe8, 0, 0, 0, 0],
                    instruction_byte_len: 5,
                    is_elided_tail: false,
                    fixup: FunctionFragmentInternalMachineFixup {
                        kind: Kind::X86Relative32FromNextInstructionToInternalMachineV1,
                        state: State::UnresolvedZeroFieldV1,
                        callee,
                        opcode_function_offset: 0,
                        patch_function_offset: 1,
                        reference_function_offset: 5,
                        patch_byte_width: 4,
                        addend: 0,
                    },
                }],
                foreign_calls: vec![],
                image_addresses: vec![],
                placed_blocks: vec![],
                branch_origins: None,
                pcc_witness: StreamedFunctionWitness {
                    machine,
                    code_byte_count: 6,
                    prologue_len: 0,
                    epilogue_count: 0,
                    committed_frame_bytes: 0,
                    red_zone_bytes: 0,
                    stack_probe_touches: 0,
                    callee_saved_gpr_mask: 0,
                    callee_saved_vec_mask: 0,
                    function_flags: 0,
                    op_spans: Arc::from([]),
                    homes: Arc::from([]),
                    obligations: Arc::from([]),
                },
                readback: None,
                audit: None,
            }
        })
        .collect();
    let place = |workers| {
        worker_budget::ExecutionBudget::with_workers(workers)
            .unwrap()
            .run(|| {
                place_streamed_fixed_frame(
                    psi,
                    semantic_vocabulary::WorkScheduleIdentity::new(1).unwrap(),
                    selected_instructions::SelectedInstructionPlanHandle::of(&plan),
                    target,
                    emissions[0].machine,
                    &emissions,
                    true,
                )
                .unwrap()
            })
    };
    let serial = place(1);
    assert_eq!(serial.bytes, expected);
    assert_eq!(
        serial.resolved_internal_machine_calls.len(),
        emissions.len()
    );
    assert_eq!(serial, place(16));
}

// Immediates, displacements and ModRM bytes can all look like prefixes.
// Only decode candidate functions, and only for an explicit prohibition.
fn check_no_vex(machine: MachineId, bytes: &[u8]) -> Result<(), FunctionTextLayoutError> {
    if !bytes.iter().any(|byte| matches!(byte, 0xc4 | 0xc5 | 0x62)) {
        return Ok(());
    }
    let mut decoder = iced_x86::Decoder::new(64, bytes, iced_x86::DecoderOptions::NONE);
    while decoder.can_decode() {
        let offset = decoder.position() as u64;
        let instruction = decoder.decode();
        if instruction.is_invalid() {
            return Err(FunctionTextLayoutError::InvalidX86Instruction { machine, offset });
        }
        if matches!(
            instruction.encoding(),
            iced_x86::EncodingKind::VEX | iced_x86::EncodingKind::EVEX
        ) {
            return Err(FunctionTextLayoutError::DisabledAvxEncoding { machine, offset });
        }
    }
    Ok(())
}

#[test]
fn disabled_avx_checks_instruction_boundaries() {
    let machine = MachineId::new(1).unwrap();
    let immediate = [0xb8, 0xc4, 0xc5, 0x62, 0x00];
    check_no_vex(machine, &immediate).unwrap();
    for encoding in [
        &[0xc5, 0xf8, 0x77][..],
        &[0xc4, 0xe1, 0xf9, 0x6e, 0xc0],
        &[0x62, 0xf1, 0x7d, 0x48, 0xef, 0xc0],
    ] {
        let bytes = [immediate.as_slice(), encoding].concat();
        assert!(matches!(
            check_no_vex(machine, &bytes),
            Err(FunctionTextLayoutError::DisabledAvxEncoding { offset: 5, .. })
        ));
    }
    assert!(matches!(
        check_no_vex(machine, &[0xc5]),
        Err(FunctionTextLayoutError::InvalidX86Instruction { offset: 0, .. })
    ));
}
