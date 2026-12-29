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
use encoding_admission::layout::geometry::InstructionRows;
use encoding_admission::program_context;
use frame_admission::frame_layout::TargetFrameLayoutPlan;
use machine_code::layout::relaxation_policy::{
    SelectedLayoutRules, X86BranchRelaxationWorkAxis, selected_layout_rules,
};
use machine_code::layout_requirements::{EncodedLayoutBlock, EncodedLayoutFunction};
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
use crate::fragment_emission::{emit_function_from_selected, hash_span_bytes};
use crate::frame_application::{FrameWriter, branch_origins, patch_branches};
use crate::jump_threading::{self, Destination as JumpDestination};
use crate::ordinary::{
    BranchEffectsInternTable, BranchReadsInternTable, OrdinaryLayoutInputs, OrdinaryOrderScratch,
    instructions as layout_instructions,
};
use crate::pcc_witness::{
    PccViewHomeLut, PccWitnessScratch, StreamedFunctionWitness,
    capture_function_witness_with_scratch, finalize_witness,
};
use crate::pgo_layout::{PgoProfile, PgoScratch, ResolvedControls};
use crate::post_alloc_opt::{PlacementContext, PostAllocScratch};
use crate::relative_branches::FunctionFrameBranchOrigins;
use crate::text_placement::{
    MachineOffsetTable, RelocationFreeTextSectionPlacementError, X86_64_FUNCTION_ALIGNMENT,
    append_x86_64_nop_padding, padded_function_byte_count, place_image_address,
    pure_tail_call_trampoline_target, resolve, resolve_foreign, resolve_trampoline_target,
    usize_to_u64, validate_alignment, validate_invocation_site,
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

/// Recycled thread-local scratch owned by one streaming worker across functions.
pub struct EmissionWorkerScratch {
    batch_encoder: WorkerBatchState,
    order_scratch: OrdinaryOrderScratch,
    branch_effects: BranchEffectsInternTable,
    branch_reads: BranchReadsInternTable,
    fn_blocks_buf: Vec<EncodedLayoutBlock>,
    block_offsets: Vec<(SelectedBlockId, u64)>,
    jt_indices: Vec<(SelectedBlockId, usize)>,
    jt_exits: Vec<JumpDestination>,
    pgo_scratch: PgoScratch,
    post_alloc_scratch: PostAllocScratch,
    pre_peephole_hashes: Vec<u64>,
    peephole_rewritten: Vec<bool>,
    pcc_scratch: PccWitnessScratch,
}

impl EmissionWorkerScratch {
    pub fn new() -> Self {
        Self {
            batch_encoder: WorkerBatchState::new(256),
            order_scratch: OrdinaryOrderScratch::default(),
            branch_effects: Vec::new(),
            branch_reads: Vec::new(),
            fn_blocks_buf: Vec::new(),
            block_offsets: Vec::new(),
            jt_indices: Vec::new(),
            jt_exits: Vec::new(),
            pgo_scratch: PgoScratch::default(),
            post_alloc_scratch: PostAllocScratch::default(),
            pre_peephole_hashes: Vec::new(),
            peephole_rewritten: Vec::new(),
            pcc_scratch: PccWitnessScratch::default(),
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
        let pgo_profile = if !config.contracts.pgo_profile().is_empty() {
            config.contracts.pgo_profile().clone()
        } else if run_pgo_layout
            || worker_budget::experiment::<optimization_core::emission::Comparison>().is_some()
        {
            PgoProfile::from_env()
        } else {
            PgoProfile::empty()
        };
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
        project_fragment: impl FnOnce(
            &FunctionFragment,
            &FunctionAppliedFrameProtocol,
        ) -> Result<Projection, ProjectionError>,
    ) -> Result<
        (StreamedFunctionEmission, Projection),
        Result<StreamedEmissionError, ProjectionError>,
    > {
        if scratch.post_alloc_scratch.retained_bytes() + scratch.pgo_scratch.retained_bytes()
            > 256 * 1024
        {
            scratch.post_alloc_scratch = PostAllocScratch::default();
            scratch.pgo_scratch = PgoScratch::default();
        }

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

        scratch.fn_blocks_buf.clear();
        scratch.fn_blocks_buf.extend(
            selected
                .blocks
                .iter()
                .map(encoding_admission::layout_requirements::prepare_block_control),
        );
        let layout_fn = EncodedLayoutFunction {
            machine: selected.machine,
            entry_block: selected.entry_block,
            blocks: std::mem::take(&mut scratch.fn_blocks_buf),
        };
        let mut pre_collected = Vec::with_capacity(enc_rows.len());
        let mut rows_iter = enc_rows.iter();
        for block in &layout_fn.blocks {
            for instruction in layout_instructions(block) {
                let row = rows_iter
                    .next()
                    .filter(|row| row.instruction == instruction.id)
                    .ok_or_else(|| {
                        Ok(StreamedEmissionError::Layout(
                            FunctionTextLayoutError::Layout(LayoutError::Baseline(
                                OptimizedResolvedSelectedFormLayoutError::MissingInstruction(
                                    instruction.id,
                                ),
                            )),
                        ))
                    })?;
                pre_collected.push((instruction.id, row));
            }
        }
        if rows_iter.next().is_some() {
            return Err(Ok(StreamedEmissionError::Layout(
                FunctionTextLayoutError::Layout(LayoutError::Baseline(
                    OptimizedResolvedSelectedFormLayoutError::RootMismatch,
                )),
            )));
        }
        let function_pre_rows = InstructionRows::new(pre_collected).map_err(|instruction| {
            Ok(StreamedEmissionError::Layout(
                FunctionTextLayoutError::Layout(LayoutError::Baseline(
                    OptimizedResolvedSelectedFormLayoutError::DuplicateInstruction(instruction),
                )),
            ))
        })?;
        let mut alt_collected = Vec::with_capacity(enc_rows.len());
        for block in &machine_fn.blocks {
            for instruction in &block.instructions {
                alt_collected.push((instruction.instruction, instruction.alternative.as_ref()));
            }
        }
        let machine_alt_rows = InstructionRows::new(alt_collected).map_err(|instruction| {
            Ok(StreamedEmissionError::Layout(
                FunctionTextLayoutError::Layout(LayoutError::Baseline(
                    OptimizedResolvedSelectedFormLayoutError::DuplicateInstruction(instruction),
                )),
            ))
        })?;
        // `PerFunctionCanonicalShapeV1` produces bit-for-bit identical ordering
        // and offsets to all 3 specialized single-shape policies for every valid
        // function; the final whole-body policy is recovered from `policy_shape`.
        let mut resolved = scratch
            .order_scratch
            .layout(
                &OrdinaryLayoutInputs {
                    architecture: self.target.architecture,
                    function: &layout_fn,
                    pre_rows: &function_pre_rows,
                    machine_rows: &machine_alt_rows,
                    policy: SelectedFunctionLayoutPolicy::PerFunctionCanonicalShapeV1,
                    encoded,
                },
                &mut scratch.branch_effects,
                &mut scratch.branch_reads,
            )
            .map_err(|error| {
                Ok(StreamedEmissionError::Layout(
                    FunctionTextLayoutError::Layout(LayoutError::Baseline(error)),
                ))
            })?;
        scratch.fn_blocks_buf = layout_fn.blocks;

        let controls = EncodedControlIndex::new(enc_rows).map_err(|_| {
            Ok(StreamedEmissionError::Layout(
                FunctionTextLayoutError::Layout(LayoutError::Baseline(
                    OptimizedResolvedSelectedFormLayoutError::RootMismatch,
                )),
            ))
        })?;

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

        // --- Stage 08c: Per-function whole-function exit contract check ---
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
        let writer = FrameWriter::new(
            selected.machine,
            resolved.byte_count,
            &encoded_protocol.prologue,
            &encoded_protocol.epilogue,
        )
        .map_err(|error| Ok(StreamedEmissionError::Layout(error.into())))?;
        let (mut fragment, mut applied_frame) =
            emit_function_from_selected(selected, &resolved, writer)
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
        scratch.peephole_rewritten.clear();
        if self.run_post_alloc_peephole && !is_checked_assembly {
            let max_insn_slot = fragment
                .blocks
                .iter()
                .flat_map(|block| block.instructions.iter())
                .map(|span| span.instruction.0 as usize)
                .max()
                .map_or(0, |max_id| max_id + 1);
            scratch.pre_peephole_hashes.clear();
            scratch.pre_peephole_hashes.resize(max_insn_slot, 0);
            for block in &fragment.blocks {
                for span in &block.instructions {
                    let slot = span.instruction.0 as usize;
                    if slot < max_insn_slot {
                        scratch.pre_peephole_hashes[slot] = hash_span_bytes(span.bytes.as_slice());
                    }
                }
            }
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
                scratch.peephole_rewritten.resize(max_insn_slot, false);
                for block in &fragment.blocks {
                    for span in &block.instructions {
                        let slot = span.instruction.0 as usize;
                        if slot < max_insn_slot
                            && scratch.pre_peephole_hashes[slot]
                                != hash_span_bytes(span.bytes.as_slice())
                        {
                            scratch.peephole_rewritten[slot] = true;
                        }
                    }
                }
            }
        }

        let captured_branch_origins = self
            .check_installed_branches
            .then(|| branch_origins(&fragment, &resolved_controls));
        patch_branches(
            &mut fragment,
            &mut applied_frame.epilogues,
            self.target.architecture,
            &resolved_controls,
        )
        .map_err(|error| Ok(StreamedEmissionError::Layout(error.into())))?;

        if let Some(state) = worker_budget::experiment::<optimization_core::emission::Comparison>()
            && state.measuring(fragment.machine.get())
        {
            let microarch_model =
                selected_instruction_analyses::simd_cost::MicroarchModel::for_microarch(
                    self.contracts.effective_microarch_profile(self.target),
                );
            state.record(
                fragment.machine.get(),
                crate::post_alloc_opt::cost::estimate_with_model(
                    &fragment,
                    &self.pgo_profile,
                    microarch_model,
                ),
            );
        }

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
        );

        // --- Stage 08e: Extract compact placement fixups & call caller projection ---
        let pure_tail_trampoline =
            pure_tail_call_trampoline_target(self.target.architecture, &fragment);
        let is_code_layout = self
            .code_layout_machines
            .binary_search(&selected.machine)
            .is_ok();
        let has_foreign_calls = fragment.blocks.iter().any(|block| {
            block.instructions.iter().any(|span| {
                matches!(
                    span.control,
                    FunctionFragmentControlProvenance::NormalizedForeignCall { .. }
                )
            })
        });
        let retain_full_placed_blocks = self.retain_readback || is_code_layout || has_foreign_calls;
        let (
            has_fixed_activation_fixup,
            internal_calls,
            foreign_calls,
            image_addresses,
            placed_blocks,
        ) = extract_function_placement_facts(
            self.target.architecture,
            &fragment,
            next_machine,
            retain_full_placed_blocks,
        )
        .map_err(|error| {
            Ok(StreamedEmissionError::Layout(
                FunctionTextLayoutError::Placement(error),
            ))
        })?;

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
            // Drop `fragment`, `resolved`, and `controls` right here!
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
            let full_encoding =
                assemble_audit_encoding(&instructions_program.machine, &frame_plan, &emissions)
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

        let header_encoded_program = machine_code::EncodedMachineProgram {
            bindings: bindings.clone(),
            source: Arc::new(instructions_program),
            frame_demands: Arc::clone(&frame_demands),
            storage: Arc::clone(&storage),
            context: Arc::clone(&context),
            frame: Arc::clone(&frame_plan),
            protocol: Arc::clone(&protocol),
            encoding: Arc::clone(&header_encoding),
        };
        let contracts = requirements
            .finish(&header_encoded_program, None)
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
        let header_resolved_program = machine_code::ResolvedMachineProgram {
            control_alternatives: Arc::from([]),
            bindings: bindings.clone(),
            source: header_encoded_program.source,
            frame_demands,
            storage,
            context: Arc::clone(&context),
            encoding: header_encoding,
            layout: Arc::clone(&header_layout),
            frame: Arc::clone(&frame_plan),
            protocol: Arc::clone(&protocol),
        };
        let placement_contracts = contracts.into_placement(&header_resolved_program).ok_or(
            StreamedEmissionError::Layout(FunctionTextLayoutError::Placement(
                RelocationFreeTextSectionPlacementError::ArtifactMismatch,
            )),
        )?;
        drop(header_resolved_program);

        fragments_entered.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let selections_id = self.selections.identity();
        #[cfg(feature = "recovery-trace")]
        let occupied_bytes: u64 = emissions
            .iter()
            .map(|emission| emission.occupied_byte_count)
            .sum();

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
            #[cfg(feature = "recovery-trace")]
            occupied_bytes,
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

fn assemble_audit_encoding(
    machine: &Arc<post_allocation_machine::PostAllocationMachinePlan>,
    frame_plan: &Arc<TargetFrameLayoutPlan>,
    emissions: &[StreamedFunctionEmission],
) -> Result<SelectedFormEncoding, encoding_admission::OptimizedSelectedFormEncodingError> {
    let total_rows: usize = emissions
        .iter()
        .map(|emission| {
            emission
                .audit
                .as_ref()
                .expect("audit snapshot present")
                .enc_rows
                .len()
        })
        .sum();
    let mut rows = Vec::with_capacity(total_rows);
    let mut merged_store = SelectedFormEncodedRowStore::with_row_capacity(total_rows);
    let mut counts = SelectedFormEncodingCounts::default();
    for emission in emissions {
        counts = add_counts(counts, emission.encoding_counts)?;
        let audit = emission.audit.as_ref().expect("audit snapshot present");
        let (byte_base, addr_base, handle_map) = merged_store.merge_store(&audit.enc_store);
        let start = rows.len();
        rows.extend(audit.enc_rows.iter().cloned());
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

fn extract_function_placement_facts(
    architecture: Architecture,
    function: &FunctionFragment,
    next_machine: Option<MachineId>,
    retain_full_blocks: bool,
) -> Result<
    (
        bool,
        Vec<StreamedInternalCallSite>,
        Vec<PlacedNormalizedForeignCallResolution>,
        Vec<PlacedImageAddress>,
        Vec<PlacedBlockSpan>,
    ),
    RelocationFreeTextSectionPlacementError,
> {
    if usize_to_u64(function.bytes.len())? != function.byte_count {
        return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
    }
    let mut has_fixed_activation_fixup = false;
    let mut internal_calls = Vec::new();
    let mut foreign_calls = Vec::new();
    let mut image_addresses = Vec::new();
    let mut placed_blocks = Vec::with_capacity(if retain_full_blocks {
        function.blocks.len()
    } else {
        0
    });

    for block in &function.blocks {
        validate_alignment(architecture, block.offset, block.byte_count)?;
        if block
            .offset
            .checked_add(block.byte_count)
            .is_none_or(|end| end > function.byte_count)
        {
            return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
        }
        let mut block_instructions = Vec::with_capacity(if retain_full_blocks {
            block.instructions.len()
        } else {
            0
        });
        for instruction in &block.instructions {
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
                        if instruction.provenance.operations.contains(&operation) => {}
                    target_vocabulary::CallSiteOwner::InvokeNoNormal(edge) => {
                        validate_invocation_site(
                            semantic_vocabulary::InvocationSite::InvokeNoNormal(edge),
                            &instruction.provenance.operations,
                            &instruction.provenance.edges,
                        )?;
                    }
                    target_vocabulary::CallSiteOwner::ExternalCompletion(edge) => {
                        validate_invocation_site(
                            semantic_vocabulary::InvocationSite::ExternalCompletion(edge),
                            &instruction.provenance.operations,
                            &instruction.provenance.edges,
                        )?;
                    }
                    target_vocabulary::CallSiteOwner::Installation { operation, .. }
                        if instruction.provenance.operations.contains(&operation) => {}
                    target_vocabulary::CallSiteOwner::CleanupAction { edge, .. }
                        if instruction.provenance.edges.contains(&edge) => {}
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
                internal_calls.push(StreamedInternalCallSite {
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
                    has_fixed_activation_fixup = true;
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
                    &instruction.provenance.operations,
                    &instruction.provenance.edges,
                )?;
                foreign_calls.push(resolve_foreign(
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
                image_addresses.push(place_image_address(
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
                .is_none_or(|end| end > function.byte_count)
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
                block_instructions.push(PlacedInstructionSpan {
                    instruction: instruction.instruction,
                    alternative: instruction.alternative,
                    function_offset: instruction.offset,
                    section_offset: instruction.offset,
                    byte_count,
                });
            }
        }
        if retain_full_blocks || !block_instructions.is_empty() {
            placed_blocks.push(PlacedBlockSpan {
                block: block.block,
                function_offset: block.offset,
                section_offset: block.offset,
                byte_count: block.byte_count,
                instructions: block_instructions,
            });
        }
    }

    Ok((
        has_fixed_activation_fixup,
        internal_calls,
        foreign_calls,
        image_addresses,
        placed_blocks,
    ))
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
    for emission in emissions {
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
    let mut bytes = Vec::with_capacity(total_bytes);
    let mut functions = Vec::with_capacity(emissions.len());
    let mut resolved = Vec::with_capacity(internal_count);
    let mut unresolved_foreign = Vec::with_capacity(foreign_count);
    let mut unresolved_addresses = Vec::with_capacity(address_count);

    for (source_function_index, emission) in emissions.iter().enumerate() {
        let start = bytes.len();
        let section_offset = usize_to_u64(start)?;
        bytes.extend_from_slice(&emission.bytes);
        let function_bytes = &mut bytes[start..];

        for call in &emission.internal_calls {
            let callee_section_offset = if trampolines.is_empty() || call.is_elided_tail {
                offsets.get(call.callee).ok_or(
                    RelocationFreeTextSectionPlacementError::MissingInternalMachineTarget(
                        call.callee,
                    ),
                )?
            } else {
                if !offsets.contains(call.callee) {
                    return Err(
                        RelocationFreeTextSectionPlacementError::MissingInternalMachineTarget(
                            call.callee,
                        ),
                    );
                }
                let effective_callee = resolve_trampoline_target(&trampolines, call.callee);
                offsets.get(effective_callee).ok_or(
                    RelocationFreeTextSectionPlacementError::MissingInternalMachineTarget(
                        effective_callee,
                    ),
                )?
            };
            let call_bytes = &call.instruction_bytes[..usize::from(call.instruction_byte_len)];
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

        let padded_byte_count =
            padded_function_byte_count(architecture, emission.occupied_byte_count)?;
        let padding = (padded_byte_count - emission.occupied_byte_count) as usize;
        if padding != 0 {
            append_x86_64_nop_padding(&mut bytes, padding);
        }
        functions.push(PlacedFunctionFragment {
            source_function_index: usize_to_u64(source_function_index)?,
            machine: emission.machine,
            section_offset,
            byte_count: padded_byte_count,
            blocks,
        });
    }

    if usize_to_u64(bytes.len())? != next_offset {
        return Err(RelocationFreeTextSectionPlacementError::UnresolvedInternalMachineFixups);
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
