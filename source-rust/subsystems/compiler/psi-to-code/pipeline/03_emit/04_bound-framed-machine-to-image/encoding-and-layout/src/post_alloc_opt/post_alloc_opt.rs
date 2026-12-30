// Post-allocation machine-code peephole, spill-reload forwarding, branch
// compaction, and (on x86-64) local basic-block latency list scheduling over
// framed `FunctionFragment`s. We run right before `frame_application::patch_branches`
// so branch displacements and instruction fixups track the compacted layout.
// Within each basic block, we partition instructions into straight-line pure
// regions bounded by control flow, fixups, and foreign-call argument setup
// (`ForeignSiteSet`), run target-specific peepholes, and then repack
// `fragment.bytes`, shift every row's fixups by signed delta, and update
// epilogue offsets in `rebuild_fragment_layout` whenever bytes change.
//
// Scope boundary: this module only transforms framed fragments for x86-64 and
// AArch64. It never reorders across calls, branches, barriers, or foreign-call
// sites, skips local list scheduling on AArch64 (wide out-of-order cores
// schedule locally and prefer flag producers adjacent to branches), and leaves
// checked-assembly functions untouched (enforced by `fragment_emission`).
//
// Provenance: `frame_application::validate` replays this pass deterministically
// on unframed source fragments via `replay_optimized_source` under
// `--every-validator`. Unit tests live in `tests.rs` and
// `tests/aarch64_control.rs`.

mod aarch64;
pub(crate) mod cost;
mod scheduler;
mod spill_reload;
mod x86;

use crate::frame_application::FunctionFragmentFrameApplicationError;
use aarch64::decode::{DecodedInsn, REG_FLAGS};
use aarch64::ldpstp::optimize_aarch64_region;
use bound_framed_machine::FrameSlotEscapeFacts;
use machine_code::{
    FunctionAppliedFrameEpilogue, FunctionFragment, FunctionFragmentBranchEvidence,
    FunctionFragmentControlProvenance, FunctionFragmentInstructionSpan, FunctionTargetFrameLayout,
};
use scheduler::{MAX_SCHED_REGION, ScheduleRegionOptions, schedule_region_into};
use selected_instruction_analyses::simd_cost::SimdProfile;
use selected_instructions::SelectedBlockId;
use target::{Architecture, MicroarchProfile};
use x86::decode::decode_x86_64_for_model;
use x86::peephole::{decode_vex_simd_gpr_reads, is_partial_gpr_write};

/// Resolve the active `SimdProfile` for `architecture` and optional program
/// `contracts`, honoring any explicit `MicroarchProfile` selected for this build.
fn resolve_microarch_model(
    architecture: Architecture,
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
) -> &'static SimdProfile {
    if let Some(program) = contracts {
        if let Some(explicit) = program.microarch_profile()
            && explicit.is_compatible_with(architecture)
        {
            return SimdProfile::for_microarch(explicit);
        }
        if let Some(target_profile) = program.profile() {
            let native_target = target_profile.native_target();
            if native_target.architecture == architecture {
                return SimdProfile::for_microarch(
                    program.effective_microarch_profile(native_target),
                );
            }
        }
    }
    let fallback = match architecture {
        Architecture::X86_64 => MicroarchProfile::X86_64Zen4,
        Architecture::Aarch64 => MicroarchProfile::AppleM4,
        Architecture::Riscv64 => MicroarchProfile::Riscv64Rvv,
        Architecture::Alpha | Architecture::Wasm32 | Architecture::Wasm64 => {
            MicroarchProfile::Generic
        }
    };
    SimdProfile::for_microarch(fallback)
}

/// Join the selected spill ledger to bytes by machine and instruction ID.
/// Offsets are relative to the function and are final only after layout.
#[cfg(feature = "recovery-trace")]
fn trace_spans(fragment: &FunctionFragment, stage: &str) {
    if std::env::var_os("OMEGA_RECOVERY_TRACE").is_none() {
        return;
    }
    for span in fragment.instructions() {
        eprintln!(
            "span {stage} {} {} {} {:02x?}",
            fragment.machine.get(),
            span.instruction.0,
            span.offset,
            span.bytes
        );
    }
}

#[derive(Clone, Copy, Default)]
struct LivenessBlock {
    live_in: u32,
    live_out: u32,
    exit_live: u32,
    transfer_pass: u32,
    transfer_gen: u32,
    succ_start: u32,
    succ_end: u32,
    pred_start: u32,
    pred_end: u32,
    row_transfer_start: u32,
    row_transfer_end: u32,
    succ_seen_stamp: u32,
    in_worklist: bool,
}

#[derive(Default)]
struct LivenessScratch {
    blocks: Vec<LivenessBlock>,
    has_row_transfers: bool,
}

impl LivenessScratch {
    #[inline]
    fn clear_blocks(&mut self) {
        self.blocks.clear();
        self.has_row_transfers = false;
    }

    #[inline]
    fn reset_blocks_all_live(&mut self, n: usize, mask: u32) {
        self.blocks.clear();
        self.blocks.resize(
            n,
            LivenessBlock {
                live_in: mask,
                live_out: mask,
                ..LivenessBlock::default()
            },
        );
        self.has_row_transfers = false;
    }
}

const EMIT_INLINE_UNPOPULATED: u16 = u16::MAX;
const EMIT_INLINE_SPILLED: u16 = u16::MAX - 1;
const EMIT_INLINE_WIDE: u16 = u16::MAX - 2;

/// Instruction IDs survive layout changes. Store spans up to 8 bytes inline
/// (100% of AArch64 4-byte rows and ~90% of x86-64 rows) without touching
/// `post_pgo_bytes`, spilling only rows > 8 bytes while keeping oversized
/// spans exact without a u16 span limit or u32 aggregate offset limit.
#[derive(Default)]
pub struct EmitScratch {
    post_pgo_bytes: Vec<u8>,
    post_pgo_span_inline: Vec<([u8; 8], u16)>,
    wide: Vec<(usize, usize, usize)>,
}

impl EmitScratch {
    pub fn retained_bytes(&self) -> usize {
        self.post_pgo_bytes.capacity()
            + self.post_pgo_span_inline.capacity() * size_of::<([u8; 8], u16)>()
            + self.wide.capacity() * size_of::<(usize, usize, usize)>()
    }

    pub fn clear(&mut self) {
        self.post_pgo_bytes.clear();
        self.post_pgo_span_inline.clear();
        self.wide.clear();
    }

    pub(crate) fn snapshot(&mut self, fragment: &FunctionFragment) {
        self.clear();
        let mut max_slot = 0usize;
        let mut any_span = false;
        for block in &fragment.blocks {
            for span in &block.instructions {
                any_span = true;
                let slot = span.instruction.0 as usize;
                if slot > max_slot {
                    max_slot = slot;
                }
            }
        }
        if !any_span {
            return;
        }
        self.post_pgo_span_inline
            .resize(max_slot + 1, ([0u8; 8], EMIT_INLINE_UNPOPULATED));
        for block in &fragment.blocks {
            for span in &block.instructions {
                let slot = span.instruction.0 as usize;
                let bytes = span.bytes.as_slice();
                let length = bytes.len();
                if length <= 8 {
                    let mut inline = [0u8; 8];
                    inline[..length].copy_from_slice(bytes);
                    self.post_pgo_span_inline[slot] = (inline, length as u16);
                } else {
                    let start = self.post_pgo_bytes.len();
                    if let (Ok(offset), Ok(count)) = (u32::try_from(start), u32::try_from(length)) {
                        let mut packed = [0u8; 8];
                        packed[..4].copy_from_slice(&offset.to_ne_bytes());
                        packed[4..8].copy_from_slice(&count.to_ne_bytes());
                        self.post_pgo_span_inline[slot] = (packed, EMIT_INLINE_SPILLED);
                    } else {
                        self.post_pgo_span_inline[slot] = ([0u8; 8], EMIT_INLINE_WIDE);
                        self.wide.push((slot, start, length));
                    }
                    self.post_pgo_bytes.extend_from_slice(bytes);
                }
            }
        }
    }

    pub(crate) fn compare(&self, fragment: &FunctionFragment, rewritten: &mut Vec<bool>) {
        rewritten.clear();
        rewritten.resize(self.post_pgo_span_inline.len(), false);
        for block in &fragment.blocks {
            for span in &block.instructions {
                let slot = span.instruction.0 as usize;
                // Loop hoisting creates fresh reload IDs above the input roster.
                // They have no original operands to certify, even if their bytes
                // happen to equal another instruction's snapshot.
                let Some(&(data, tag)) = self.post_pgo_span_inline.get(slot) else {
                    if rewritten.len() <= slot {
                        rewritten.resize(slot + 1, true);
                    }
                    continue;
                };
                if tag == EMIT_INLINE_UNPOPULATED {
                    rewritten[slot] = true;
                    continue;
                }
                let bytes = span.bytes.as_slice();
                rewritten[slot] = if tag <= 8 {
                    bytes != &data[..usize::from(tag)]
                } else if tag == EMIT_INLINE_SPILLED {
                    let start = u32::from_ne_bytes([data[0], data[1], data[2], data[3]]) as usize;
                    let length = u32::from_ne_bytes([data[4], data[5], data[6], data[7]]) as usize;
                    bytes != &self.post_pgo_bytes[start..start + length]
                } else {
                    debug_assert_eq!(tag, EMIT_INLINE_WIDE);
                    let &(_, start, length) = self
                        .wide
                        .iter()
                        .find(|row| row.0 == slot)
                        .expect("optimizer preserves span identities");
                    bytes != &self.post_pgo_bytes[start..start + length]
                };
            }
        }
    }
}

#[derive(Default)]
pub(crate) struct PostAllocScratch {
    pub(crate) emit: EmitScratch,
    foreign_sites: ForeignSiteSet,
    forward_reload: spill_reload::ForwardReloadScratch,
    dead_store: spill_reload::DeadStoreScratch,
    liveness: LivenessScratch,
    sched: scheduler::SchedulerScratch,
    row_transfers: Vec<(u32, u32)>,
    live_after_row: Vec<u32>,
    aarch64_words: Vec<Option<u32>>,
    x86_live_after: Vec<u32>,
}

impl PostAllocScratch {
    pub(crate) fn retained_bytes(&self) -> usize {
        size_of::<Self>()
            + self.emit.retained_bytes()
            + self.foreign_sites.sites.capacity() * size_of::<ForeignSiteKey>()
            + self.forward_reload.buffer_bytes()
            + self.dead_store.buffer_bytes()
            + self.liveness.blocks.capacity() * size_of::<LivenessBlock>()
            + self.row_transfers.capacity() * size_of::<(u32, u32)>()
            + self.live_after_row.capacity() * size_of::<u32>()
            + self.aarch64_words.capacity() * size_of::<Option<u32>>()
            + self.x86_live_after.capacity() * size_of::<u32>()
    }

    /// Optimize a framed `FunctionFragment` in place, reusing `self` scratch
    /// buffers across functions.
    pub(crate) fn optimize_function_fragment(
        &mut self,
        fragment: &mut FunctionFragment,
        epilogues: &mut [FunctionAppliedFrameEpilogue],
        architecture: Architecture,
        placement: Option<PlacementContext<'_, '_>>,
        frame_layout: Option<&FunctionTargetFrameLayout>,
    ) -> Result<(), FunctionFragmentFrameApplicationError> {
        optimize_fragment_into(
            fragment,
            epilogues,
            architecture,
            placement,
            frame_layout,
            self,
        )?;
        Ok(())
    }

    /// Optimize a framed `FunctionFragment` in place, returning `true` iff any
    /// instruction span bytes or layout changed.
    pub(crate) fn optimize_function_fragment_tracked(
        &mut self,
        fragment: &mut FunctionFragment,
        epilogues: &mut [FunctionAppliedFrameEpilogue],
        architecture: Architecture,
        placement: Option<PlacementContext<'_, '_>>,
        frame_layout: Option<&FunctionTargetFrameLayout>,
    ) -> Result<bool, FunctionFragmentFrameApplicationError> {
        optimize_fragment_into(
            fragment,
            epilogues,
            architecture,
            placement,
            frame_layout,
            self,
        )
    }
}

/// The allocator binds each scan operand to its home at this exact instruction.
/// Block IDs survive layout reordering, unlike positions in the fragment.
#[derive(Clone, Copy)]
struct BitScanFacts<'a> {
    block: SelectedBlockId,
    ranges: &'a selected_instructions::SelectedValueRanges,
    frame: &'a FunctionTargetFrameLayout,
}

pub(crate) struct PlacementContext<'a, 'controls> {
    pub controls: &'a mut crate::pgo_layout::ResolvedControls<'controls>, // Mutable so AArch64 loop rotation and bound pruning can record new branch forms.
    pub contracts: Option<&'a selected_instructions::SelectedProgramContracts>, // Deployment features and ABI scratch-register queries.
    // A streamed function can have newer facts than the shared program header.
    // Retained validation and materialized emission read the sealed contracts.
    pub value_ranges: Option<&'a selected_instructions::SelectedValueRanges>,
    pub next_machine: Option<semantic_vocabulary::MachineId>, // Immediately following function in `.text` when adjacent-tail elision is enabled.
    pub preserve_unwritten_volatiles: bool, // True for IPRA callees whose callers may keep live values in unwritten caller-saved registers.
    pub ipra_enabled: bool, // True when InterproceduralRegisterAllocation is active so callers may keep caller-saved registers live across direct internal calls.
}

const AARCH64_IPRA_FRAME_SCRATCH_GPRS: u32 = (1 << 16) | (1 << 17);

pub(crate) fn direct_internal_callee(
    control: &FunctionFragmentControlProvenance,
) -> Option<semantic_vocabulary::MachineId> {
    match control {
        FunctionFragmentControlProvenance::InternalCall {
            target: selected_instructions::SelectedCallTarget::Machine(callee),
            ..
        }
        | FunctionFragmentControlProvenance::TailCall {
            target: selected_instructions::SelectedCallTarget::Machine(callee),
            ..
        } => Some(*callee),
        FunctionFragmentControlProvenance::EliminateEmpty { .. }
        | FunctionFragmentControlProvenance::OperationTrap { .. }
        | FunctionFragmentControlProvenance::Crash { .. }
        | FunctionFragmentControlProvenance::PrivilegeExit { .. }
        | FunctionFragmentControlProvenance::HostedExitProcess { .. }
        | FunctionFragmentControlProvenance::None
        | FunctionFragmentControlProvenance::Jump { .. }
        | FunctionFragmentControlProvenance::InternalCall {
            target: selected_instructions::SelectedCallTarget::Callable { .. },
            ..
        }
        | FunctionFragmentControlProvenance::TailCall {
            target: selected_instructions::SelectedCallTarget::Callable { .. },
            ..
        }
        | FunctionFragmentControlProvenance::NormalizedForeignCall { .. }
        | FunctionFragmentControlProvenance::ConditionalBranch { .. }
        | FunctionFragmentControlProvenance::Return { .. } => None,
    }
}

/// Conservative under-approximation of AArch64 GPRs (`x0..=x30`) and SIMD
/// vectors (`v0..=v31`) already written by pure body instructions prior to
/// post-allocation rewrites. Used to keep IPRA callees from introducing writes
/// to caller-saved registers that Stage 03 reported as preserved.
fn aarch64_written_registers(fragment: &FunctionFragment) -> (u32, u32) {
    let mut writes = 0u128;
    for block in &fragment.blocks {
        for row in &block.instructions {
            if row.branch.is_some()
                || !matches!(row.control, FunctionFragmentControlProvenance::None)
                || row.internal_machine_fixup.is_some()
                || row.normalized_foreign_call_fixup.is_some()
                || row.bytes.len() % 4 != 0
            {
                continue;
            }
            for &bytes in row.bytes.as_chunks::<4>().0 {
                let word = u32::from_le_bytes(bytes);
                if let Some((_, w)) = aarch64::ramp::registers(word) {
                    writes |= w;
                } else {
                    let decoded = aarch64::decode::decode_aarch64(word);
                    if !decoded.is_barrier {
                        writes |= decoded.writes;
                    }
                }
            }
        }
    }
    ((writes as u32) & 0x7fff_ffff, (writes >> 32) as u32)
}

/// Optimize a framed `FunctionFragment` in place. Both targets elide fallthrough
/// jumps. AArch64 also folds loop tests and pairs transfers. x86-64 relaxes
/// conditional branches and schedules instructions within basic blocks.
/// Update fragment bytes, offsets, fixups, and epilogues when the layout changes.
#[cfg(test)]
pub(crate) fn optimize_function_fragment(
    fragment: &mut FunctionFragment,
    epilogues: &mut [FunctionAppliedFrameEpilogue],
    architecture: Architecture,
    placement: Option<PlacementContext<'_, '_>>,
    frame_layout: Option<&FunctionTargetFrameLayout>,
) -> Result<(), FunctionFragmentFrameApplicationError> {
    PostAllocScratch::default().optimize_function_fragment(
        fragment,
        epilogues,
        architecture,
        placement,
        frame_layout,
    )
}

fn optimize_fragment_into(
    fragment: &mut FunctionFragment,
    epilogues: &mut [FunctionAppliedFrameEpilogue],
    architecture: Architecture,
    mut placement: Option<PlacementContext<'_, '_>>,
    frame_layout: Option<&FunctionTargetFrameLayout>,
    scratch: &mut PostAllocScratch,
) -> Result<bool, FunctionFragmentFrameApplicationError> {
    if !matches!(architecture, Architecture::Aarch64 | Architecture::X86_64) {
        return Ok(false);
    }

    #[cfg(feature = "recovery-trace")]
    trace_spans(fragment, "framed");
    let Some(mut successors) = spill_reload::build_successors(fragment) else {
        return Ok(false);
    };
    let preserve_unwritten_volatiles = placement
        .as_ref()
        .is_some_and(|context| context.preserve_unwritten_volatiles);
    let ipra_enabled = placement
        .as_ref()
        .is_some_and(|context| context.ipra_enabled);
    let frame_layout = frame_layout.filter(|frame| frame.machine == fragment.machine);
    let scan_inputs = frame_layout.zip(placement.as_ref().and_then(|context| {
        context
            .value_ranges
            .or_else(|| context.contracts?.selected_value_ranges(fragment.machine))
    }));
    let (writable_gprs, writable_vectors) =
        if architecture == Architecture::Aarch64 && preserve_unwritten_volatiles {
            let (written_gprs, written_vectors) = aarch64_written_registers(fragment);
            (
                written_gprs | AARCH64_IPRA_FRAME_SCRATCH_GPRS,
                written_vectors,
            )
        } else {
            (u32::MAX, u32::MAX)
        };
    // Physical homes and their address-taken status do not change when
    // forwarding replaces a load or a peephole removes a frame address.
    let escape = frame_layout
        .map(FrameSlotEscapeFacts::from_layout)
        .unwrap_or_default();
    let mut changed = scratch.forward_reload.forward_reloads(
        fragment,
        architecture,
        &successors,
        &escape,
        &mut scratch.foreign_sites,
    );
    if architecture == Architecture::X86_64
        && !escape.is_empty()
        && spill_reload::dedup_write_once_stack_slots(
            fragment,
            &successors,
            &escape,
            &mut scratch.forward_reload,
            &mut scratch.foreign_sites,
        )
    {
        changed = true;
        changed |= scratch.forward_reload.forward_reloads(
            fragment,
            architecture,
            &successors,
            &escape,
            &mut scratch.foreign_sites,
        );
    }
    if !escape.is_empty() {
        changed |= scratch.dead_store.eliminate_dead_stack_stores(
            fragment,
            architecture,
            &successors,
            &escape,
            &mut scratch.foreign_sites,
        );
    }
    #[cfg(feature = "recovery-trace")]
    trace_spans(fragment, "forwarded");
    if architecture == Architecture::Aarch64 {
        let contracts = placement.as_ref().and_then(|context| context.contracts);
        changed |= aarch64::vector_copy::fold(fragment, &successors);
        changed |= aarch64::neon::fold_shift_add(fragment, &successors, contracts);
        changed |= aarch64::neon::fold_vec_rotates_and_lane_ext(fragment, &successors, contracts);
    } else if architecture == Architecture::X86_64 {
        let contracts = placement.as_ref().and_then(|context| context.contracts);
        let entry_avx_proven = frame_layout.is_some_and(|frame| frame.use_vex_xmm_saves);
        changed |= x86::vex_promote::promote_legacy_sse_to_vex(
            fragment,
            &successors,
            contracts,
            entry_avx_proven,
        );
    }
    scratch.row_transfers.clear();
    scratch.liveness.has_row_transfers = false;
    let x86_return_live = if architecture == Architecture::X86_64 {
        let contracts = placement.as_ref().and_then(|context| context.contracts);
        let return_live = x86_64_return_live_out(fragment.machine, contracts);
        compute_x86_64_live_in_out_into(
            fragment,
            contracts,
            return_live,
            ipra_enabled,
            &mut scratch.liveness,
            &mut scratch.row_transfers,
        );
        return_live
    } else {
        if architecture != Architecture::Aarch64 {
            scratch.liveness.clear_blocks();
        }
        DEFAULT_X86_RETURN_LIVE
    };
    if architecture == Architecture::X86_64
        && !preserve_unwritten_volatiles
        && (2..=512).contains(&fragment.blocks.len())
        && scratch.liveness.blocks.len() == fragment.blocks.len()
        && spill_reload::has_any_cycle(
            fragment.blocks.len(),
            &successors,
            &mut scratch.forward_reload,
        )
    {
        let live_in: Vec<u32> = scratch
            .liveness
            .blocks
            .iter()
            .map(|block| block.live_in)
            .collect();
        if spill_reload::promote_loop_invariant_reloads(fragment, &successors, &live_in, &escape) {
            changed = true;
            let contracts = placement.as_ref().and_then(|context| context.contracts);
            compute_x86_64_live_in_out_into(
                fragment,
                contracts,
                x86_return_live,
                ipra_enabled,
                &mut scratch.liveness,
                &mut scratch.row_transfers,
            );
        }
    }
    let contracts = placement.as_ref().and_then(|context| context.contracts);
    let deployment = contracts.map_or(target::X86FeatureSet::EMPTY, |contracts| {
        contracts.x86_deployment_features()
    });
    let single_block = fragment.blocks.len() == 1;
    let aarch64_return_live = if architecture == Architecture::Aarch64 {
        let return_live = aarch64_return_live_out(fragment.machine, contracts);
        compute_aarch64_live_in_out_into(
            fragment,
            return_live,
            ipra_enabled,
            &mut scratch.liveness,
            &mut scratch.row_transfers,
        );
        return_live
    } else {
        AARCH64_ALL_GPRS
    };
    scratch.live_after_row.clear();
    scratch.aarch64_words.clear();
    scratch.x86_live_after.clear();
    let mut blocks_changed = false;
    for (block_index, block) in fragment.blocks.iter_mut().enumerate() {
        let block_liveness = scratch.liveness.blocks.get(block_index);
        let block_live_out = block_liveness.map(|b| b.live_out).unwrap_or(
            if architecture == Architecture::Aarch64 {
                u32::MAX
            } else {
                0xffff | LIVE_FLAGS_BIT
            },
        );
        let block_row_transfers = if scratch.liveness.has_row_transfers {
            block_liveness.map(|b| {
                let start = b.row_transfer_start as usize;
                let end = b.row_transfer_end as usize;
                &scratch.row_transfers[start..end]
            })
        } else {
            None
        };
        blocks_changed |= optimize_block(
            &mut block.instructions,
            architecture,
            block_live_out,
            aarch64_return_live,
            x86_return_live,
            contracts,
            ipra_enabled,
            &escape,
            deployment,
            &mut scratch.foreign_sites,
            single_block,
            &mut scratch.live_after_row,
            &mut scratch.aarch64_words,
            &mut scratch.x86_live_after,
            &mut scratch.sched,
            block_row_transfers,
            scan_inputs.map(|(frame, ranges)| BitScanFacts {
                block: block.block,
                frame,
                ranges,
            }),
        );
    }
    // Address folding can turn an indirect store into a frame store. Dead
    // writes and scheduling can also expose a reload across region boundaries.
    // The edges are still intact here. Recompute slot agreement on the new
    // instructions, retaining the original address-escape evidence.
    changed |= blocks_changed;
    if blocks_changed && spill_reload::has_stack_reload(fragment, architecture) {
        changed |= scratch.forward_reload.forward_reloads(
            fragment,
            architecture,
            &successors,
            &escape,
            &mut scratch.foreign_sites,
        );
    }
    if blocks_changed && !escape.is_empty() {
        changed |= scratch.dead_store.eliminate_dead_stack_stores(
            fragment,
            architecture,
            &successors,
            &escape,
            &mut scratch.foreign_sites,
        );
    }
    changed |= elide_fallthrough_jumps(fragment);
    if architecture == Architecture::Aarch64 {
        let contracts = placement.as_ref().and_then(|context| context.contracts);
        let vectors = aarch64::neon::return_scratch(fragment, contracts);
        if let (Some(c), Some(ctx)) = (contracts, placement.as_mut()) {
            changed |= aarch64::pairwise::fold(fragment, c);
            changed |=
                aarch64::borrow::promote(fragment, &successors, c, ctx.controls, writable_gprs)
                    .is_some();
        }
        changed |= aarch64::ramp::fold(
            fragment,
            &successors,
            contracts,
            vectors,
            frame_layout,
            writable_gprs,
            writable_vectors,
        );

        if aarch64::control::fold_tests(fragment, &successors) {
            changed = true;
            if let Some(rebuilt) = spill_reload::build_successors(fragment) {
                successors = rebuilt;
            } else {
                if let Some(context) = placement.as_mut()
                    && let Some(contracts) = context.contracts
                {
                    changed |= aarch64::arguments::shorten_tail_copies(fragment, contracts);
                }
                if changed {
                    rebuild_fragment_layout(fragment, epilogues)?;
                }
                if let Some(context) = placement {
                    let pre_tail_bytes = fragment.byte_count;
                    crate::text_placement::elide_adjacent_tail(
                        fragment,
                        architecture,
                        context.next_machine,
                    );
                    changed |= fragment.byte_count != pre_tail_bytes;
                }
                return Ok(changed);
            }
        }
        if let Some(context) = placement.as_mut() {
            if let Some(abi) = context
                .contracts
                .and_then(|contracts| contracts.function_abi(fragment.machine))
                && !abi.assembly_verbatim
                && abi.assembly_return.is_none()
                && abi.assembly_hardware_entry.is_none()
                && abi.assembly_register_versions.is_empty()
            {
                let scratch = aarch64::arguments::return_scratch(&abi.call_plan);
                changed |= aarch64::bounds::prune_redundant_bounds(
                    fragment,
                    &successors,
                    context.controls,
                    scratch,
                );
            }
            changed |= aarch64::control::rotate_loop_tests(fragment, context.controls, &successors);
            if let Some(contracts) = context.contracts {
                changed |= aarch64::arguments::shorten_tail_copies(fragment, contracts);
            }
        }
    } else if let Some(context) = placement.as_ref() {
        changed |= shorten_x86_64_conditional_branches(fragment, context.controls);
    }
    if changed {
        rebuild_fragment_layout(fragment, epilogues)?;
    }
    if let Some(context) = placement {
        let pre_tail_bytes = fragment.byte_count;
        crate::text_placement::elide_adjacent_tail(fragment, architecture, context.next_machine);
        changed |= fragment.byte_count != pre_tail_bytes;
    }
    #[cfg(feature = "recovery-trace")]
    trace_spans(fragment, "layout");
    Ok(changed)
}

/// Deterministic replay of `PostAllocScratch::optimize_function_fragment` on an
/// unframed source `FunctionFragment` for `FixedFrameCorrespondence` validation.
pub(crate) fn replay_optimized_source(
    source: &FunctionFragment,
    architecture: Architecture,
    placement: Option<PlacementContext<'_, '_>>,
    frame_layout: Option<&FunctionTargetFrameLayout>,
) -> Result<FunctionFragment, FunctionFragmentFrameApplicationError> {
    let mut optimized = source.clone();
    PostAllocScratch::default().optimize_function_fragment(
        &mut optimized,
        &mut [],
        architecture,
        placement,
        frame_layout,
    )?;
    Ok(optimized)
}

const LIVE_FLAGS_BIT: u32 = 1 << 16;
const LIVE_ALL_MASK: u32 = 0xffff | LIVE_FLAGS_BIT;
const AARCH64_ALL_GPRS: u32 = 0x7fff_ffff;
const AARCH64_LIVE_FLAGS_BIT: u32 = 1u32 << 31;
const AARCH64_LIVE_ALL_MASK: u32 = AARCH64_ALL_GPRS | AARCH64_LIVE_FLAGS_BIT;

/// Conservative live-out GPR bitmask (`x0..=x30`) at an AArch64 `Return`.
/// Only bits explicitly reported as caller-saved non-result scratch by
/// `aarch64::arguments::return_scratch` (within `x0..=x17`) are marked dead;
/// `x18` (platform register), `x19..=x30`, result registers, and any unknown or
/// checked-assembly ABI stay live.
fn aarch64_return_live_out(
    machine: semantic_vocabulary::MachineId,
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
) -> u32 {
    let Some(abi) = contracts.and_then(|c| c.function_abi(machine)) else {
        return AARCH64_ALL_GPRS;
    };
    if !abi.call_plan.policy.is_aapcs64()
        || abi.assembly_verbatim
        || abi.assembly_return.is_some()
        || abi.assembly_hardware_entry.is_some()
        || !abi.assembly_register_versions.is_empty()
    {
        return AARCH64_ALL_GPRS;
    }
    let disposable = aarch64::arguments::return_scratch(&abi.call_plan);
    AARCH64_ALL_GPRS & !disposable
}

#[inline]
fn aarch64_row_liveness_transfer(
    row: &FunctionFragmentInstructionSpan,
    return_live_out: u32,
    ipra_enabled: bool,
) -> (u32, u32) {
    if row.bytes.is_empty() {
        return (u32::MAX, 0);
    }
    if row.branch.is_some() {
        let (chunks, tail) = row.bytes.as_chunks::<4>();
        if !tail.is_empty() {
            return (0, AARCH64_LIVE_ALL_MASK);
        }
        let mut pass = u32::MAX;
        let mut use_mask = 0u32;
        for &chunk in chunks.iter().rev() {
            let word = u32::from_le_bytes(chunk);
            let (keep, reads) = if (word & 0xfc00_0000) == 0x1400_0000 {
                // `b imm26`
                (u32::MAX, 0)
            } else if (word & 0xff00_0010) == 0x5400_0000 {
                // `b.cond imm19`
                (u32::MAX, AARCH64_LIVE_FLAGS_BIT)
            } else if (word & 0x7e00_0000) == 0x3400_0000 || (word & 0x7e00_0000) == 0x3600_0000 {
                // `cbz`/`cbnz`/`tbz`/`tbnz Rt, ...`
                (u32::MAX, aarch64::decode::gpr_or_zr(word & 31) as u32)
            } else {
                return (0, AARCH64_LIVE_ALL_MASK);
            };
            pass &= keep;
            use_mask = (use_mask & keep) | reads;
        }
        return (pass, use_mask);
    }
    if !matches!(row.control, FunctionFragmentControlProvenance::None) {
        return match row.control {
            FunctionFragmentControlProvenance::Return { .. } => (0, return_live_out),
            FunctionFragmentControlProvenance::InternalCall {
                target: selected_instructions::SelectedCallTarget::Machine(_),
                ..
            } => (
                if ipra_enabled { AARCH64_ALL_GPRS } else { 0 },
                AARCH64_ALL_GPRS,
            ),
            FunctionFragmentControlProvenance::NormalizedForeignCall { .. } => {
                (0, AARCH64_ALL_GPRS)
            }
            FunctionFragmentControlProvenance::TailCall { .. }
            | FunctionFragmentControlProvenance::InternalCall {
                target: selected_instructions::SelectedCallTarget::Callable { .. },
                ..
            }
            | FunctionFragmentControlProvenance::None
            | FunctionFragmentControlProvenance::Jump { .. }
            | FunctionFragmentControlProvenance::ConditionalBranch { .. }
            | FunctionFragmentControlProvenance::EliminateEmpty { .. }
            | FunctionFragmentControlProvenance::OperationTrap { .. }
            | FunctionFragmentControlProvenance::Crash { .. }
            | FunctionFragmentControlProvenance::PrivilegeExit { .. }
            | FunctionFragmentControlProvenance::HostedExitProcess { .. } => {
                (0, AARCH64_LIVE_ALL_MASK)
            }
        };
    }
    if row.alternative.family.is_external_effect_barrier() {
        return (0, AARCH64_LIVE_ALL_MASK);
    }
    let (chunks, tail) = row.bytes.as_chunks::<4>();
    if !tail.is_empty() {
        return (0, AARCH64_LIVE_ALL_MASK);
    }
    let mut pass = u32::MAX;
    let mut use_mask = 0u32;
    for &chunk in chunks.iter().rev() {
        let word = u32::from_le_bytes(chunk);
        let (writes_gpr, writes_flags, reads_gpr, reads_flags) =
            if (word & 0x9f00_0000) == 0x9000_0000 {
                // `adrp Xd, #imm`
                (
                    aarch64::decode::gpr_or_zr(word & 31) as u32,
                    0u32,
                    0u32,
                    0u32,
                )
            } else {
                let d = aarch64::decode::decode_aarch64(word);
                if d.is_barrier {
                    return (0, AARCH64_LIVE_ALL_MASK);
                }
                (
                    (d.writes as u32) & AARCH64_ALL_GPRS,
                    if (d.writes & REG_FLAGS) != 0 {
                        AARCH64_LIVE_FLAGS_BIT
                    } else {
                        0
                    },
                    (d.reads as u32) & AARCH64_ALL_GPRS,
                    if (d.reads & REG_FLAGS) != 0 {
                        AARCH64_LIVE_FLAGS_BIT
                    } else {
                        0
                    },
                )
            };
        let keep = !(writes_gpr | writes_flags);
        let reads = reads_gpr | reads_flags;
        pass &= keep;
        use_mask = (use_mask & keep) | reads;
    }
    (pass, use_mask)
}

fn step_backward_aarch64_liveness(
    row: &FunctionFragmentInstructionSpan,
    return_live_out: u32,
    live: &mut u32,
) {
    let (keep, use_mask) = aarch64_row_liveness_transfer(row, return_live_out, true);
    *live = (*live & keep) | use_mask;
}

/// Backward dataflow analysis computing conservative live-out bitmasks (`u32`)
/// for each block in an AArch64 `FunctionFragment`: bits `0..=30` are GPRs
/// `x0..=x30` and bit `31` (`AARCH64_LIVE_FLAGS_BIT`) is `NZCV`.
fn compute_aarch64_live_in_out_into(
    fragment: &FunctionFragment,
    return_live_out: u32,
    ipra_enabled: bool,
    scratch: &mut LivenessScratch,
    row_transfers: &mut Vec<(u32, u32)>,
) {
    scratch.clear_blocks();
    row_transfers.clear();
    let block_count = fragment.blocks.len();
    if block_count == 0 {
        return;
    }
    if block_count == 1 {
        let block = &fragment.blocks[0];
        let mut self_loop = false;
        let mut exit_mask = 0u32;
        let mut terminated = false;
        for row in &block.instructions {
            if let Some(branch) = row.branch.as_deref() {
                match branch {
                    FunctionFragmentBranchEvidence::Jump(jump) => {
                        if jump.target_block == block.block {
                            self_loop = true;
                            break;
                        }
                        exit_mask = AARCH64_LIVE_ALL_MASK;
                        terminated = true;
                    }
                    FunctionFragmentBranchEvidence::Conditional(cond) => {
                        if cond.when_taken_block == block.block
                            || cond.when_fallthrough_block == block.block
                        {
                            self_loop = true;
                            break;
                        }
                        exit_mask = AARCH64_LIVE_ALL_MASK;
                        terminated = true;
                    }
                }
            }
            if matches!(
                row.control,
                FunctionFragmentControlProvenance::Return { .. }
            ) {
                exit_mask |= return_live_out;
                terminated = true;
            } else if matches!(
                row.control,
                FunctionFragmentControlProvenance::TailCall { .. }
                    | FunctionFragmentControlProvenance::EliminateEmpty { .. }
                    | FunctionFragmentControlProvenance::OperationTrap { .. }
                    | FunctionFragmentControlProvenance::Crash { .. }
                    | FunctionFragmentControlProvenance::PrivilegeExit { .. }
                    | FunctionFragmentControlProvenance::HostedExitProcess { .. }
                    | FunctionFragmentControlProvenance::InternalCall {
                        owner: target_vocabulary::CallSiteOwner::InvokeNoNormal(_),
                        ..
                    }
            ) {
                exit_mask |= AARCH64_ALL_GPRS;
                terminated = true;
            }
        }
        if !self_loop {
            if !terminated {
                exit_mask = AARCH64_LIVE_ALL_MASK;
            }
            scratch.blocks.push(LivenessBlock {
                live_in: AARCH64_LIVE_ALL_MASK,
                live_out: exit_mask,
                ..LivenessBlock::default()
            });
            return;
        }
    }
    if block_count >= u32::MAX as usize {
        scratch.reset_blocks_all_live(block_count, AARCH64_LIVE_ALL_MASK);
        return;
    }
    let blocks_sorted = fragment.blocks.is_sorted_by_key(|block| block.block);
    let id_to_index: Vec<(SelectedBlockId, u32)> = if blocks_sorted {
        Vec::new()
    } else {
        let mut entries: Vec<(SelectedBlockId, u32)> = fragment
            .blocks
            .iter()
            .enumerate()
            .map(|(idx, block)| (block.block, idx as u32))
            .collect();
        entries.sort_unstable_by_key(|&(id, _)| id);
        entries
    };
    let index_of = |id: SelectedBlockId| -> Option<u32> {
        if blocks_sorted {
            let direct = id.0 as usize;
            if fragment
                .blocks
                .get(direct)
                .is_some_and(|block| block.block == id)
            {
                return Some(id.0);
            }
            fragment
                .blocks
                .binary_search_by_key(&id, |block| block.block)
                .ok()
                .map(|pos| pos as u32)
        } else {
            id_to_index
                .binary_search_by_key(&id, |&(bid, _)| bid)
                .ok()
                .map(|pos| id_to_index[pos].1)
        }
    };

    scratch.blocks.resize(block_count, LivenessBlock::default());
    let mut succ_targets: Vec<u32> = Vec::new();
    let mut succ_stamp: u32 = 0;
    let mut transfers_ok = true;
    for (source, block) in fragment.blocks.iter().enumerate() {
        succ_stamp += 1;
        let Ok(edge_start) = u32::try_from(succ_targets.len()) else {
            scratch.reset_blocks_all_live(block_count, AARCH64_LIVE_ALL_MASK);
            return;
        };
        let mut exit_live = 0u32;
        let mut terminated = false;
        for row in &block.instructions {
            if let Some(branch) = row.branch.as_deref() {
                match branch {
                    FunctionFragmentBranchEvidence::Jump(jump) => {
                        if let Some(dst) = index_of(jump.target_block) {
                            let destination_index = dst as usize;
                            if scratch.blocks[destination_index].succ_seen_stamp != succ_stamp {
                                scratch.blocks[destination_index].succ_seen_stamp = succ_stamp;
                                succ_targets.push(dst);
                            }
                        } else {
                            exit_live = AARCH64_LIVE_ALL_MASK;
                        }
                        terminated = true;
                    }
                    FunctionFragmentBranchEvidence::Conditional(cond) => {
                        if let Some(taken) = index_of(cond.when_taken_block) {
                            let taken_index = taken as usize;
                            if scratch.blocks[taken_index].succ_seen_stamp != succ_stamp {
                                scratch.blocks[taken_index].succ_seen_stamp = succ_stamp;
                                succ_targets.push(taken);
                            }
                        } else {
                            exit_live = AARCH64_LIVE_ALL_MASK;
                        }
                        if let Some(fallthrough) = index_of(cond.when_fallthrough_block) {
                            let fallthrough_index = fallthrough as usize;
                            if scratch.blocks[fallthrough_index].succ_seen_stamp != succ_stamp {
                                scratch.blocks[fallthrough_index].succ_seen_stamp = succ_stamp;
                                succ_targets.push(fallthrough);
                            }
                        } else {
                            exit_live = AARCH64_LIVE_ALL_MASK;
                        }
                        terminated = true;
                    }
                }
            }
            if matches!(
                row.control,
                FunctionFragmentControlProvenance::Return { .. }
            ) {
                exit_live |= return_live_out;
                terminated = true;
            } else if matches!(
                row.control,
                FunctionFragmentControlProvenance::TailCall { .. }
                    | FunctionFragmentControlProvenance::EliminateEmpty { .. }
                    | FunctionFragmentControlProvenance::OperationTrap { .. }
                    | FunctionFragmentControlProvenance::Crash { .. }
                    | FunctionFragmentControlProvenance::PrivilegeExit { .. }
                    | FunctionFragmentControlProvenance::HostedExitProcess { .. }
                    | FunctionFragmentControlProvenance::InternalCall {
                        owner: target_vocabulary::CallSiteOwner::InvokeNoNormal(_),
                        ..
                    }
            ) {
                exit_live |= AARCH64_ALL_GPRS;
                terminated = true;
            }
        }
        if !terminated {
            if source + 1 < block_count {
                if scratch.blocks[source + 1].succ_seen_stamp != succ_stamp {
                    scratch.blocks[source + 1].succ_seen_stamp = succ_stamp;
                    succ_targets.push((source + 1) as u32);
                }
            } else {
                exit_live = AARCH64_LIVE_ALL_MASK;
            }
        }
        let Ok(edge_end) = u32::try_from(succ_targets.len()) else {
            scratch.reset_blocks_all_live(block_count, AARCH64_LIVE_ALL_MASK);
            return;
        };

        let mut pass = u32::MAX;
        let mut gen_mask = 0u32;
        let block_row_start = row_transfers.len();
        if transfers_ok {
            row_transfers.resize(block_row_start + block.instructions.len(), (u32::MAX, 0));
        }
        for (rev_offset, row) in block.instructions.iter().rev().enumerate() {
            let (keep, use_mask) =
                aarch64_row_liveness_transfer(row, return_live_out, ipra_enabled);
            pass &= keep;
            gen_mask = (gen_mask & keep) | use_mask;
            if transfers_ok {
                let dst = block_row_start + (block.instructions.len() - 1 - rev_offset);
                row_transfers[dst] = (keep, use_mask);
            }
        }
        let mut row_transfer_start = 0u32;
        let mut row_transfer_end = 0u32;
        if transfers_ok {
            if let (Ok(start), Ok(end)) = (
                u32::try_from(block_row_start),
                u32::try_from(row_transfers.len()),
            ) {
                row_transfer_start = start;
                row_transfer_end = end;
            } else {
                transfers_ok = false;
            }
        }
        let entry = &mut scratch.blocks[source];
        entry.exit_live = exit_live;
        entry.succ_start = edge_start;
        entry.succ_end = edge_end;
        entry.transfer_pass = pass;
        entry.transfer_gen = gen_mask;
        entry.row_transfer_start = row_transfer_start;
        entry.row_transfer_end = row_transfer_end;
    }
    scratch.has_row_transfers = transfers_ok;

    solve_liveness_worklist_into(&succ_targets, &mut scratch.blocks);
}

/// Backward dataflow analysis computing conservative live-out bitmasks (`u32`)
/// for each block in an x86-64 `FunctionFragment`: bits `0..15` are GPRs and
/// bit `16` (`LIVE_FLAGS_BIT`) is `RFLAGS`. Reuses `scratch` buffers and saves
/// per-row `(keep, use_mask)` transfer pairs for `optimize_block`.
fn compute_x86_64_live_in_out_into(
    fragment: &FunctionFragment,
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
    return_live_out: u32,
    ipra_enabled: bool,
    scratch: &mut LivenessScratch,
    row_transfers: &mut Vec<(u32, u32)>,
) {
    scratch.clear_blocks();
    row_transfers.clear();
    let block_count = fragment.blocks.len();
    if block_count == 0 {
        return;
    }
    if block_count == 1 {
        let block = &fragment.blocks[0];
        let mut self_loop = false;
        let mut exit_mask = 0u32;
        let mut terminated = false;
        for row in &block.instructions {
            if let Some(branch) = row.branch.as_deref() {
                match branch {
                    FunctionFragmentBranchEvidence::Jump(jump) => {
                        if jump.target_block == block.block {
                            self_loop = true;
                            break;
                        }
                        exit_mask = LIVE_ALL_MASK;
                        terminated = true;
                    }
                    FunctionFragmentBranchEvidence::Conditional(cond) => {
                        if cond.when_taken_block == block.block
                            || cond.when_fallthrough_block == block.block
                        {
                            self_loop = true;
                            break;
                        }
                        exit_mask = LIVE_ALL_MASK;
                        terminated = true;
                    }
                }
            }
            if matches!(
                row.control,
                FunctionFragmentControlProvenance::Return { .. }
            ) {
                exit_mask |= return_live_out;
                terminated = true;
            } else if matches!(
                row.control,
                FunctionFragmentControlProvenance::EliminateEmpty { .. }
                    | FunctionFragmentControlProvenance::OperationTrap { .. }
                    | FunctionFragmentControlProvenance::Crash { .. }
            ) {
                exit_mask |= X86_64_CALLEE_SAVED_UNION_AND_RSP;
                terminated = true;
            } else if matches!(
                row.control,
                FunctionFragmentControlProvenance::TailCall { .. }
                    | FunctionFragmentControlProvenance::PrivilegeExit { .. }
                    | FunctionFragmentControlProvenance::HostedExitProcess { .. }
                    | FunctionFragmentControlProvenance::InternalCall {
                        owner: target_vocabulary::CallSiteOwner::InvokeNoNormal(_),
                        ..
                    }
            ) {
                exit_mask |= 0xffff;
                terminated = true;
            }
        }
        if !self_loop {
            if !terminated {
                exit_mask = LIVE_ALL_MASK;
            }
            scratch.blocks.push(LivenessBlock {
                live_in: LIVE_ALL_MASK,
                live_out: exit_mask,
                ..LivenessBlock::default()
            });
            return;
        }
    }
    if block_count >= u32::MAX as usize {
        scratch.reset_blocks_all_live(block_count, LIVE_ALL_MASK);
        return;
    }
    let blocks_sorted = fragment.blocks.is_sorted_by_key(|block| block.block);
    let id_to_index: Vec<(SelectedBlockId, u32)> = if blocks_sorted {
        Vec::new()
    } else {
        let mut entries: Vec<(SelectedBlockId, u32)> = fragment
            .blocks
            .iter()
            .enumerate()
            .map(|(idx, block)| (block.block, idx as u32))
            .collect();
        entries.sort_unstable_by_key(|&(id, _)| id);
        entries
    };
    let index_of = |id: SelectedBlockId| -> Option<u32> {
        if blocks_sorted {
            let direct = id.0 as usize;
            if fragment
                .blocks
                .get(direct)
                .is_some_and(|block| block.block == id)
            {
                return Some(id.0);
            }
            fragment
                .blocks
                .binary_search_by_key(&id, |block| block.block)
                .ok()
                .map(|pos| pos as u32)
        } else {
            id_to_index
                .binary_search_by_key(&id, |&(bid, _)| bid)
                .ok()
                .map(|pos| id_to_index[pos].1)
        }
    };

    // Flat CSR successor storage avoids N per-block Vec allocations, and
    // per-block affine `(pass, gen)` summaries decode each instruction once
    // instead of once per fixpoint iteration or again inside `optimize_block`.
    scratch.blocks.resize(block_count, LivenessBlock::default());
    let mut succ_targets: Vec<u32> = Vec::new();
    let mut succ_stamp: u32 = 0;
    let mut transfers_ok = true;
    for (source, block) in fragment.blocks.iter().enumerate() {
        succ_stamp += 1;
        let Ok(edge_start) = u32::try_from(succ_targets.len()) else {
            scratch.reset_blocks_all_live(block_count, LIVE_ALL_MASK);
            return;
        };
        let mut exit_live = 0u32;
        let mut terminated = false;
        for row in &block.instructions {
            if let Some(branch) = row.branch.as_deref() {
                match branch {
                    FunctionFragmentBranchEvidence::Jump(jump) => {
                        if let Some(dst) = index_of(jump.target_block) {
                            let destination_index = dst as usize;
                            if scratch.blocks[destination_index].succ_seen_stamp != succ_stamp {
                                scratch.blocks[destination_index].succ_seen_stamp = succ_stamp;
                                succ_targets.push(dst);
                            }
                        } else {
                            exit_live = LIVE_ALL_MASK;
                        }
                        terminated = true;
                    }
                    FunctionFragmentBranchEvidence::Conditional(cond) => {
                        if let Some(t) = index_of(cond.when_taken_block) {
                            let t_idx = t as usize;
                            if scratch.blocks[t_idx].succ_seen_stamp != succ_stamp {
                                scratch.blocks[t_idx].succ_seen_stamp = succ_stamp;
                                succ_targets.push(t);
                            }
                        } else {
                            exit_live = LIVE_ALL_MASK;
                        }
                        if let Some(f) = index_of(cond.when_fallthrough_block) {
                            let f_idx = f as usize;
                            if scratch.blocks[f_idx].succ_seen_stamp != succ_stamp {
                                scratch.blocks[f_idx].succ_seen_stamp = succ_stamp;
                                succ_targets.push(f);
                            }
                        } else {
                            exit_live = LIVE_ALL_MASK;
                        }
                        terminated = true;
                    }
                }
            }
            if matches!(
                row.control,
                FunctionFragmentControlProvenance::Return { .. }
            ) {
                exit_live |= return_live_out;
                terminated = true;
            } else if matches!(
                row.control,
                FunctionFragmentControlProvenance::EliminateEmpty { .. }
                    | FunctionFragmentControlProvenance::OperationTrap { .. }
                    | FunctionFragmentControlProvenance::Crash { .. }
            ) {
                exit_live |= X86_64_CALLEE_SAVED_UNION_AND_RSP;
                terminated = true;
            } else if matches!(
                row.control,
                FunctionFragmentControlProvenance::TailCall { .. }
                    | FunctionFragmentControlProvenance::PrivilegeExit { .. }
                    | FunctionFragmentControlProvenance::HostedExitProcess { .. }
                    | FunctionFragmentControlProvenance::InternalCall {
                        owner: target_vocabulary::CallSiteOwner::InvokeNoNormal(_),
                        ..
                    }
            ) {
                exit_live |= 0xffff;
                terminated = true;
            }
        }
        if !terminated {
            if source + 1 < block_count {
                if scratch.blocks[source + 1].succ_seen_stamp != succ_stamp {
                    scratch.blocks[source + 1].succ_seen_stamp = succ_stamp;
                    succ_targets.push((source + 1) as u32);
                }
            } else {
                exit_live = LIVE_ALL_MASK;
            }
        }
        let Ok(edge_end) = u32::try_from(succ_targets.len()) else {
            scratch.reset_blocks_all_live(block_count, LIVE_ALL_MASK);
            return;
        };

        let mut pass = u32::MAX;
        let mut gen_mask = 0u32;
        let block_row_start = row_transfers.len();
        if transfers_ok {
            row_transfers.resize(block_row_start + block.instructions.len(), (u32::MAX, 0));
        }
        for (rev_offset, row) in block.instructions.iter().rev().enumerate() {
            let (keep, use_mask) =
                x86_64_row_liveness_transfer(row, return_live_out, contracts, ipra_enabled);
            pass &= keep;
            gen_mask = (gen_mask & keep) | use_mask;
            if transfers_ok {
                let dst = block_row_start + (block.instructions.len() - 1 - rev_offset);
                row_transfers[dst] = (keep, use_mask);
            }
        }
        let mut row_transfer_start = 0u32;
        let mut row_transfer_end = 0u32;
        if transfers_ok {
            if let (Ok(start), Ok(end)) = (
                u32::try_from(block_row_start),
                u32::try_from(row_transfers.len()),
            ) {
                row_transfer_start = start;
                row_transfer_end = end;
            } else {
                transfers_ok = false;
            }
        }
        let entry = &mut scratch.blocks[source];
        entry.exit_live = exit_live;
        entry.succ_start = edge_start;
        entry.succ_end = edge_end;
        entry.transfer_pass = pass;
        entry.transfer_gen = gen_mask;
        entry.row_transfer_start = row_transfer_start;
        entry.row_transfer_end = row_transfer_end;
    }
    scratch.has_row_transfers = transfers_ok;

    solve_liveness_worklist_into(&succ_targets, &mut scratch.blocks);
}

#[cfg(test)]
fn solve_x86_64_liveness_worklist(
    n: usize,
    succ_offsets: &[u32],
    succ_targets: &[u32],
    exit_live: &[u32],
    block_transfer: &[(u32, u32)],
) -> (Vec<u32>, Vec<u32>) {
    let mut blocks: Vec<LivenessBlock> = (0..n)
        .map(|b| LivenessBlock {
            exit_live: exit_live[b],
            transfer_pass: block_transfer[b].0,
            transfer_gen: block_transfer[b].1,
            succ_start: succ_offsets[b],
            succ_end: succ_offsets[b + 1],
            ..LivenessBlock::default()
        })
        .collect();
    solve_liveness_worklist_into(succ_targets, &mut blocks);
    let live_in = blocks.iter().map(|b| b.live_in).collect();
    let live_out = blocks.iter().map(|b| b.live_out).collect();
    (live_in, live_out)
}

fn solve_liveness_worklist_into(succ_targets: &[u32], blocks: &mut [LivenessBlock]) {
    let block_count = blocks.len();
    if block_count == 0 {
        return;
    }
    for block in blocks.iter_mut() {
        block.pred_start = 0;
        block.pred_end = 0;
    }
    for &dst in succ_targets {
        blocks[dst as usize].pred_end += 1;
    }
    let mut total = 0u32;
    for block in blocks.iter_mut() {
        let count = block.pred_end;
        block.pred_start = total;
        block.pred_end = total;
        total += count;
    }
    let mut pred_targets = vec![0u32; total as usize];
    for source in 0..block_count {
        let src_u32 = source as u32;
        let start = blocks[source].succ_start as usize;
        let end = blocks[source].succ_end as usize;
        for &dst in &succ_targets[start..end] {
            let destination_index = dst as usize;
            let slot = blocks[destination_index].pred_end as usize;
            pred_targets[slot] = src_u32;
            blocks[destination_index].pred_end += 1;
        }
    }

    for block in blocks.iter_mut() {
        block.live_in = 0;
        block.live_out = 0;
        block.in_worklist = true;
    }
    let mut worklist: Vec<u32> = (0..block_count as u32).collect();
    while let Some(b_u32) = worklist.pop() {
        let b = b_u32 as usize;
        blocks[b].in_worklist = false;
        let mut out = blocks[b].exit_live;
        let succ_start = blocks[b].succ_start as usize;
        let succ_end = blocks[b].succ_end as usize;
        for &s in &succ_targets[succ_start..succ_end] {
            out |= blocks[s as usize].live_in;
        }
        blocks[b].live_out = out;
        let live = (out & blocks[b].transfer_pass) | blocks[b].transfer_gen;
        if live != blocks[b].live_in {
            blocks[b].live_in = live;
            let pred_start = blocks[b].pred_start as usize;
            let pred_end = blocks[b].pred_end as usize;
            for &pred_u32 in &pred_targets[pred_start..pred_end] {
                let pred = pred_u32 as usize;
                if !blocks[pred].in_worklist {
                    blocks[pred].in_worklist = true;
                    worklist.push(pred_u32);
                }
            }
        }
    }
}

/// Returns the affine backward liveness transfer `(keep, use_mask)` for one
/// x86-64 instruction row so `live_before = (live_after & keep) | use_mask`.
fn x86_64_gpr_bit(register: calling_conventions::MachineRegister) -> Option<u8> {
    use calling_conventions::MachineRegister;
    match register {
        MachineRegister::X86Rax => Some(0),
        MachineRegister::X86Rcx => Some(1),
        MachineRegister::X86Rdx => Some(2),
        MachineRegister::X86Rbx => Some(3),
        MachineRegister::X86Rsp => Some(4),
        MachineRegister::X86Rbp => Some(5),
        MachineRegister::X86Rsi => Some(6),
        MachineRegister::X86Rdi => Some(7),
        MachineRegister::X86R8 => Some(8),
        MachineRegister::X86R9 => Some(9),
        MachineRegister::X86R10 => Some(10),
        MachineRegister::X86R11 => Some(11),
        MachineRegister::X86R12 => Some(12),
        MachineRegister::X86R13 => Some(13),
        MachineRegister::X86R14 => Some(14),
        MachineRegister::X86R15 => Some(15),
        MachineRegister::X86Xmm(_)
        | MachineRegister::Aarch64X(_)
        | MachineRegister::Aarch64V(_)
        | MachineRegister::Alpha(_)
        | MachineRegister::RiscvX(_)
        | MachineRegister::RiscvF(_) => None,
    }
}

/// Union of System V AMD64 and Win64 callee-saved GPRs plus `rsp`:
/// `rbx (3), rsp (4), rbp (5), rsi (6), rdi (7), r12..=r15 (12..=15)`.
/// Backward liveness must keep the union live so dead-write elimination never
/// drops a Win64 non-volatile restore of `rsi` or `rdi` (unlike forward
/// spill-slot tracking, which conservatively keeps only the intersection).
const X86_64_CALLEE_SAVED_UNION_AND_RSP: u32 = (1u32 << 3)
    | (1u32 << 4)
    | (1u32 << 5)
    | (1u32 << 6)
    | (1u32 << 7)
    | (1u32 << 12)
    | (1u32 << 13)
    | (1u32 << 14)
    | (1u32 << 15);

fn x86_64_call_arg_live_mask(
    callee: semantic_vocabulary::MachineId,
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
) -> u32 {
    use calling_conventions::{IndirectPointerLocation, ValueLocation};
    let Some(abi) = contracts.and_then(|c| c.function_abi(callee)) else {
        return 0xffff;
    };
    if !abi.call_plan.callback_materializations.is_empty()
        || abi.assembly_verbatim
        || abi.assembly_hardware_entry.is_some()
        || !abi.assembly_register_versions.is_empty()
    {
        return 0xffff;
    }
    let mut live = X86_64_CALLEE_SAVED_UNION_AND_RSP;
    for parameter in &abi.call_plan.parameters {
        for loc in &parameter.locations {
            match loc {
                ValueLocation::Register { register, .. } => {
                    if let Some(index) = x86_64_gpr_bit(*register) {
                        live |= 1u32 << index;
                    }
                }
                ValueLocation::Stack { .. } => {}
                ValueLocation::Indirect {
                    pointer: IndirectPointerLocation::Register(register),
                    ..
                } => {
                    if let Some(index) = x86_64_gpr_bit(*register) {
                        live |= 1u32 << index;
                    }
                }
                ValueLocation::Indirect {
                    pointer: IndirectPointerLocation::Stack { .. },
                    ..
                } => {}
            }
        }
    }
    if let Some(result) = &abi.call_plan.result {
        for loc in &result.locations {
            if let ValueLocation::Indirect {
                pointer: IndirectPointerLocation::Register(register),
                ..
            } = loc
                && let Some(index) = x86_64_gpr_bit(*register)
            {
                live |= 1u32 << index;
            }
        }
    }
    live
}

const DEFAULT_X86_RETURN_LIVE: u32 = (1u32 << 0) | (1u32 << 2) | X86_64_CALLEE_SAVED_UNION_AND_RSP;

/// Conservative live-out GPR bitmask at an x86-64 `Return`.
/// When the callee's ABI is known and has no custom assembly return/entry
/// contract or callback materialization, only the declared GPR result
/// registers (or `rax` for an indirect sret pointer) plus the System V/Win64
/// callee-saved union and `rsp` stay live.
fn x86_64_return_live_out(
    machine: semantic_vocabulary::MachineId,
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
) -> u32 {
    use calling_conventions::ValueLocation;
    let Some(abi) = contracts.and_then(|c| c.function_abi(machine)) else {
        return DEFAULT_X86_RETURN_LIVE;
    };
    if !abi.call_plan.callback_materializations.is_empty()
        || abi.assembly_verbatim
        || abi.assembly_return.is_some()
        || abi.assembly_hardware_entry.is_some()
        || !abi.assembly_register_versions.is_empty()
    {
        return DEFAULT_X86_RETURN_LIVE;
    }
    let mut live = X86_64_CALLEE_SAVED_UNION_AND_RSP;
    if let Some(result) = &abi.call_plan.result {
        for loc in &result.locations {
            match loc {
                ValueLocation::Register { register, .. } => {
                    if let Some(index) = x86_64_gpr_bit(*register) {
                        live |= 1u32 << index;
                    }
                }
                ValueLocation::Stack { .. } => {}
                ValueLocation::Indirect { .. } => {
                    // System V AMD64 and Win64 both return the hidden sret address in rax (bit 0), never rdx.
                    live |= 1u32 << 0;
                }
            }
        }
    }
    live
}

fn x86_64_call_result_def_mask(
    callee: semantic_vocabulary::MachineId,
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
) -> u32 {
    use calling_conventions::ValueLocation;
    let Some(abi) = contracts.and_then(|c| c.function_abi(callee)) else {
        return 0;
    };
    if !abi.call_plan.callback_materializations.is_empty()
        || abi.assembly_verbatim
        || abi.assembly_return.is_some()
        || abi.assembly_hardware_entry.is_some()
        || !abi.assembly_register_versions.is_empty()
    {
        return 0;
    }
    let mut defs = 0u32;
    if let Some(result) = &abi.call_plan.result {
        for loc in &result.locations {
            if let ValueLocation::Register {
                register,
                byte_size,
                ..
            } = loc
                && *byte_size >= 4
                && let Some(index) = x86_64_gpr_bit(*register)
            {
                defs |= 1u32 << index;
            }
        }
    }
    defs
}

#[inline]
fn x86_64_row_liveness_transfer(
    row: &FunctionFragmentInstructionSpan,
    return_live_out: u32,
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
    ipra_enabled: bool,
) -> (u32, u32) {
    if let Some(branch) = row.branch.as_deref() {
        let use_mask = if matches!(branch, FunctionFragmentBranchEvidence::Conditional(_)) {
            LIVE_FLAGS_BIT
        } else {
            0
        };
        return (u32::MAX, use_mask);
    }
    if row.bytes.is_empty() {
        return (u32::MAX, 0);
    }
    if !matches!(row.control, FunctionFragmentControlProvenance::None) {
        let (keep, live) = match row.control {
            FunctionFragmentControlProvenance::InternalCall {
                target: selected_instructions::SelectedCallTarget::Machine(callee),
                ..
            } => (
                if ipra_enabled {
                    0xffff & !x86_64_call_result_def_mask(callee, contracts)
                } else {
                    0
                },
                x86_64_call_arg_live_mask(callee, contracts),
            ),
            FunctionFragmentControlProvenance::NormalizedForeignCall { .. } => {
                // Direct import/fixed-activation calls follow System V AMD64 or Win64
                // C ABI (never passing arguments in r10/r11); syscalls (r10) and table
                // dispatch calls have no direct call fixup and may read any GPR.
                let mask = if row.normalized_foreign_call_fixup.is_some() {
                    0xffff & !((1u32 << 10) | (1u32 << 11))
                } else {
                    0xffff
                };
                (0, mask)
            }
            FunctionFragmentControlProvenance::Return { .. } => (0, return_live_out),
            FunctionFragmentControlProvenance::TailCall { .. }
            | FunctionFragmentControlProvenance::InternalCall {
                target: selected_instructions::SelectedCallTarget::Callable { .. },
                ..
            } => (0, 0xffff),
            FunctionFragmentControlProvenance::None
            | FunctionFragmentControlProvenance::Jump { .. }
            | FunctionFragmentControlProvenance::ConditionalBranch { .. }
            | FunctionFragmentControlProvenance::EliminateEmpty { .. }
            | FunctionFragmentControlProvenance::OperationTrap { .. }
            | FunctionFragmentControlProvenance::Crash { .. }
            | FunctionFragmentControlProvenance::PrivilegeExit { .. }
            | FunctionFragmentControlProvenance::HostedExitProcess { .. } => (0, LIVE_ALL_MASK),
        };
        return (keep, live);
    }
    if row.alternative.family.is_external_effect_barrier() {
        return (0, LIVE_ALL_MASK);
    }
    if row.bytes.as_slice() == [0xc5, 0xf8, 0x77] {
        // `vzeroupper` neither reads nor writes GPRs or RFLAGS.
        return (u32::MAX, 0);
    }
    let d = x86::decode::decode_liveness(&row.bytes);
    if !d.is_barrier {
        let writes_gpr = if is_partial_gpr_write(&row.bytes) {
            0
        } else {
            (d.writes as u32) & 0xffff & !(1u32 << 4)
        };
        let writes_flags = if (d.writes & REG_FLAGS) != 0 {
            LIVE_FLAGS_BIT
        } else {
            0
        };
        let reads_gpr = (d.reads as u32) & 0xffff;
        let reads_flags = if (d.reads & REG_FLAGS) != 0 {
            LIVE_FLAGS_BIT
        } else {
            0
        };
        return (!(writes_gpr | writes_flags), reads_gpr | reads_flags);
    }
    if let Some(gpr_reads) = decode_vex_simd_gpr_reads(&row.bytes) {
        return (u32::MAX, u32::from(gpr_reads));
    }
    (0, LIVE_ALL_MASK)
}

fn step_backward_x86_64_liveness(
    row: &FunctionFragmentInstructionSpan,
    return_live_out: u32,
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
    ipra_enabled: bool,
    live: &mut u32,
) {
    let (keep, use_mask) =
        x86_64_row_liveness_transfer(row, return_live_out, contracts, ipra_enabled);
    *live = (*live & keep) | use_mask;
}

/// Elide trailing unconditional jumps whose destination is the
/// immediately following block. `frame_application::patch_branches` and
/// `frame_application::validate` already preserve and verify zero-byte
/// fallthrough jumps.
fn elide_fallthrough_jumps(fragment: &mut FunctionFragment) -> bool {
    let mut changed = false;
    for block_index in 0..fragment.blocks.len().saturating_sub(1) {
        let next_block = fragment.blocks[block_index + 1].block;
        let Some(row) = fragment.blocks[block_index].instructions.last_mut() else {
            continue;
        };
        let Some(FunctionFragmentBranchEvidence::Jump(jump)) = row.branch.as_deref() else {
            continue;
        };
        if !row.bytes.is_empty() && jump.target_block == next_block {
            row.bytes.clear();
            changed = true;
        }
    }
    changed
}

/// Optimistically select 2-byte `jcc rel8` alternatives for x86-64 conditional
/// branches. `frame_application::patch_branches` (and `validate_widths`) run
/// the exact widening fixed point afterward to widen any out-of-range branches
/// back to 6-byte `jcc rel32`.
fn shorten_x86_64_conditional_branches(
    fragment: &mut FunctionFragment,
    controls: &crate::pgo_layout::ResolvedControls<'_>,
) -> bool {
    let mut changed = false;
    for block in &mut fragment.blocks {
        for row in &mut block.instructions {
            let Some(FunctionFragmentBranchEvidence::Conditional(_)) = row.branch.as_deref() else {
                continue;
            };
            if row.bytes.is_empty() {
                continue;
            }
            let Some(short) = controls
                .get(row.instruction)
                .and_then(|forms| forms.shortened.as_ref())
            else {
                continue;
            };
            if short.bytes.len() < row.bytes.len() {
                row.alternative = short.alternative;
                row.bytes = short.bytes.clone().into();
                changed = true;
            }
        }
    }
    changed
}

const FOREIGN_SITE_HAS_OPS: u8 = 1 << 0;
const FOREIGN_SITE_HAS_EDGES: u8 = 1 << 1;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum ForeignSiteKey {
    Operation(semantic_vocabulary::OperationId),
    Edge(semantic_vocabulary::EdgeId),
}

// Tracks Psi operations and edges owned by normalized foreign calls in the
// current block so scheduling and peepholes never split a foreign call's
// stack-argument setup from the call site.
#[derive(Default)]
pub(super) struct ForeignSiteSet {
    sites: Vec<ForeignSiteKey>, // Sorted, deduplicated for binary search.
    present_flags: u8,
}

impl ForeignSiteSet {
    pub(super) fn populate_from_rows(&mut self, rows: &[FunctionFragmentInstructionSpan]) {
        self.sites.clear();
        self.present_flags = 0;
        for row in rows {
            if let FunctionFragmentControlProvenance::NormalizedForeignCall {
                invocation_site,
                ..
            } = row.control
            {
                match invocation_site {
                    semantic_vocabulary::InvocationSite::Operation(operation) => {
                        self.sites.push(ForeignSiteKey::Operation(operation));
                        self.present_flags |= FOREIGN_SITE_HAS_OPS;
                    }
                    semantic_vocabulary::InvocationSite::ExternalCompletion(edge)
                    | semantic_vocabulary::InvocationSite::InvokeNoNormal(edge)
                    | semantic_vocabulary::InvocationSite::Cleanup { edge, .. } => {
                        self.sites.push(ForeignSiteKey::Edge(edge));
                        self.present_flags |= FOREIGN_SITE_HAS_EDGES;
                    }
                }
            }
        }
        if self.sites.len() > 1 {
            if !self.sites.is_sorted() {
                self.sites.sort_unstable();
            }
            self.sites.dedup();
        }
    }

    #[inline]
    pub(super) fn is_empty(&self) -> bool {
        self.sites.is_empty()
    }

    #[inline]
    pub(super) fn matches_row(&self, row: &FunctionFragmentInstructionSpan) -> bool {
        ((self.present_flags & FOREIGN_SITE_HAS_OPS) != 0
            && row.provenance.operations_slice().iter().any(|&operation| {
                self.sites
                    .binary_search(&ForeignSiteKey::Operation(operation))
                    .is_ok()
            }))
            || ((self.present_flags & FOREIGN_SITE_HAS_EDGES) != 0
                && row.provenance.edges_slice().iter().any(|&edge| {
                    self.sites
                        .binary_search(&ForeignSiteKey::Edge(edge))
                        .is_ok()
                }))
    }
}

fn has_instruction_boundary(
    row: &FunctionFragmentInstructionSpan,
    foreign_sites: &ForeignSiteSet,
) -> bool {
    row.branch.is_some()
        || row.internal_machine_fixup.is_some()
        || row.normalized_foreign_call_fixup.is_some()
        || row.image_address_fixup.is_some()
        || !matches!(row.control, FunctionFragmentControlProvenance::None)
        || row.alternative.family.is_external_effect_barrier()
        || (!foreign_sites.is_empty() && foreign_sites.matches_row(row))
}

fn is_region_eligible(
    row: &FunctionFragmentInstructionSpan,
    architecture: Architecture,
    foreign_sites: &ForeignSiteSet,
) -> bool {
    if has_instruction_boundary(row, foreign_sites) {
        return false;
    }
    match architecture {
        Architecture::Aarch64 => {
            let byte_count = row.bytes.len();
            byte_count == 4
                || (byte_count >= 8
                    && byte_count.is_multiple_of(4)
                    && row.bytes.as_chunks::<4>().0.iter().all(|bytes| {
                        !aarch64::decode::decode_aarch64(u32::from_le_bytes(*bytes)).is_barrier
                    }))
        }
        Architecture::X86_64 => !row.bytes.is_empty(),
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => false,
    }
}

fn optimize_block(
    rows: &mut [FunctionFragmentInstructionSpan],
    architecture: Architecture,
    block_live_out: u32,
    aarch64_return_live_out: u32,
    x86_return_live_out: u32,
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
    ipra_enabled: bool,
    escape: &FrameSlotEscapeFacts,
    deployment: target::X86FeatureSet,
    foreign_sites: &mut ForeignSiteSet,
    foreign_sites_populated: bool,
    live_after_row: &mut Vec<u32>,
    aarch64_words: &mut Vec<Option<u32>>,
    x86_live_after: &mut Vec<u32>,
    sched_scratch: &mut scheduler::SchedulerScratch,
    row_transfers: Option<&[(u32, u32)]>,
    scan_facts: Option<BitScanFacts<'_>>,
) -> bool {
    if rows.is_empty() {
        return false;
    }
    let microarch_model = resolve_microarch_model(architecture, contracts);
    if !foreign_sites_populated {
        foreign_sites.populate_from_rows(rows);
    }
    let Some(first_eligible) = rows
        .iter()
        .position(|row| is_region_eligible(row, architecture, foreign_sites))
    else {
        return false;
    };
    live_after_row.clear();
    if architecture == Architecture::X86_64 || architecture == Architecture::Aarch64 {
        let default_live = if architecture == Architecture::Aarch64 {
            AARCH64_LIVE_ALL_MASK
        } else {
            LIVE_ALL_MASK
        };
        live_after_row.resize(rows.len(), default_live);
        let mut live = block_live_out;
        if let Some(transfers) = row_transfers
            && transfers.len() == rows.len()
        {
            for live_after_row_index in (0..rows.len()).rev() {
                live_after_row[live_after_row_index] = live;
                let (keep, use_mask) = transfers[live_after_row_index];
                live = (live & keep) | use_mask;
            }
        } else if architecture == Architecture::Aarch64 {
            for live_after_row_index in (0..rows.len()).rev() {
                live_after_row[live_after_row_index] = live;
                step_backward_aarch64_liveness(
                    &rows[live_after_row_index],
                    aarch64_return_live_out,
                    &mut live,
                );
            }
        } else {
            for live_after_row_index in (0..rows.len()).rev() {
                live_after_row[live_after_row_index] = live;
                step_backward_x86_64_liveness(
                    &rows[live_after_row_index],
                    x86_return_live_out,
                    contracts,
                    ipra_enabled,
                    &mut live,
                );
            }
        }
    }
    let mut changed = false;
    let row_count = rows.len();
    let mut start = first_eligible;

    while start < row_count {
        if !is_region_eligible(&rows[start], architecture, foreign_sites) {
            start += 1;
            continue;
        }
        let mut end = start + 1;
        while end < row_count && is_region_eligible(&rows[end], architecture, foreign_sites) {
            end += 1;
        }
        let live_at_end = live_after_row.get(end - 1).copied().unwrap_or(
            if architecture == Architecture::Aarch64 {
                AARCH64_LIVE_ALL_MASK
            } else {
                LIVE_ALL_MASK
            },
        );
        let flags_dead_at_end = if architecture == Architecture::Aarch64 {
            (live_at_end & AARCH64_LIVE_FLAGS_BIT) == 0
        } else {
            (live_at_end & LIVE_FLAGS_BIT) == 0
        };
        let live_gpr_at_end = if architecture == Architecture::Aarch64 {
            live_at_end & AARCH64_ALL_GPRS
        } else {
            live_at_end & 0xffff
        };
        if architecture == Architecture::X86_64
            && deployment.contains(target::X86TargetFeature::Bmi2)
        {
            changed |= x86::peephole::fold_masked_shifts(&mut rows[start..end], flags_dead_at_end);
        }
        // The branch lies outside the region. It is the last flag reader
        // only when the union of successor demands excludes flags.
        let (before, after) = rows.split_at_mut(end);
        let final_branch = after
            .first()
            .filter(|row| {
                architecture == Architecture::X86_64
                    && matches!(
                        row.branch.as_deref(),
                        Some(FunctionFragmentBranchEvidence::Conditional(_))
                    )
                    && live_after_row[end] & LIVE_FLAGS_BIT == 0
            })
            .map(|row| row.bytes.as_slice());
        changed |= optimize_region(
            &mut before[start..],
            architecture,
            microarch_model,
            flags_dead_at_end,
            final_branch,
            live_gpr_at_end,
            escape,
            live_after_row,
            aarch64_words,
            x86_live_after,
            sched_scratch,
            scan_facts,
        );
        start = end;
    }

    changed |= spill_reload::remove_overwritten_stores(rows, architecture, foreign_sites, escape);
    changed
}

fn optimize_region(
    region: &mut [FunctionFragmentInstructionSpan],
    architecture: Architecture,
    microarch_model: &SimdProfile,
    flags_dead_at_end: bool,
    final_branch: Option<&[u8]>,
    live_gpr_at_end: u32,
    escape: &FrameSlotEscapeFacts,
    aarch64_row_counts: &mut Vec<u32>,
    aarch64_words: &mut Vec<Option<u32>>,
    x86_live_after: &mut Vec<u32>,
    sched_scratch: &mut scheduler::SchedulerScratch,
    scan_facts: Option<BitScanFacts<'_>>,
) -> bool {
    let mut changed = false;

    // AArch64: flatten straight-line 4-byte-aligned rows (including multi-word
    // frame access sequences), fold register/address/forwarding operations,
    // eliminate `str q -> ldr` sub-lane store-forwarding stalls, then run
    // load/store pairing and post-index writeback.
    if architecture == Architecture::Aarch64 {
        aarch64_words.clear();
        aarch64_row_counts.clear();
        for row in region.iter() {
            let (chunks, tail) = row.bytes.as_chunks::<4>();
            debug_assert!(tail.is_empty());
            aarch64_row_counts.push(chunks.len() as u32);
            for &bytes in chunks {
                aarch64_words.push(Some(u32::from_le_bytes(bytes)));
            }
        }
        let folded = aarch64::arithmetic::fold_register_operations_with_liveness(
            aarch64_words,
            live_gpr_at_end,
        );
        let q_forwarded = aarch64::arithmetic::fold_q_copy_loads(aarch64_words, escape);
        let paired = optimize_aarch64_region(aarch64_words);
        let post_s2l = paired && aarch64::arithmetic::fold_store_to_load(aarch64_words);
        if folded || q_forwarded || paired || post_s2l {
            changed = true;
            let mut cursor = 0usize;
            for (row, &count) in region.iter_mut().zip(aarch64_row_counts.iter()) {
                let count = count as usize;
                let slice = &aarch64_words[cursor..cursor + count];
                cursor += count;
                if count == 1 {
                    match slice[0] {
                        Some(word) => {
                            let encoded = word.to_le_bytes();
                            if row.bytes.len() == 4 {
                                row.bytes.copy_from_slice(&encoded);
                            } else {
                                row.bytes.clear();
                                row.bytes.extend_from_slice(&encoded);
                            }
                        }
                        None => row.bytes.clear(),
                    }
                } else {
                    let existing = row.bytes.as_chunks::<4>().0;
                    let row_changed = slice.len() != existing.len()
                        || slice
                            .iter()
                            .zip(existing.iter())
                            .any(|(&opt, &raw)| opt != Some(u32::from_le_bytes(raw)));
                    if row_changed {
                        row.bytes.clear();
                        for &maybe_word in slice {
                            if let Some(word) = maybe_word {
                                row.bytes.extend_from_slice(&word.to_le_bytes());
                            }
                        }
                    }
                }
            }
        }
        aarch64_row_counts.clear();
    }

    // Wide out-of-order AArch64 cores schedule locally and benefit from keeping
    // flag producers adjacent to their conditional branches.
    if architecture == Architecture::Aarch64 {
        return changed;
    }

    // Pass 1 (x86-64): redundant `test` elision, `mov r32, 0 -> xor r32, r32`,
    // double-`sete` collapse, and memory-operand folding.
    let live_x86_gpr = (live_gpr_at_end & 0xffff) as u16;
    if x86::peephole::optimize_with_branch_with_scratch(
        region,
        flags_dead_at_end,
        live_x86_gpr,
        final_branch,
        x86_live_after,
        scan_facts,
    ) {
        changed = true;
    }

    let carry_changed = x86::peephole::fuse_carry(region, flags_dead_at_end, live_x86_gpr);
    changed |= carry_changed;
    let mut sched_changed = false;
    if region.len() >= 3 {
        let mut active_indices = [0usize; MAX_SCHED_REGION];
        let mut decoded = [DecodedInsn::BARRIER; MAX_SCHED_REGION];
        let mut order = [0usize; MAX_SCHED_REGION];
        let mut sub_start = 0;
        while sub_start < region.len() {
            let mut active_len = 0usize;
            let mut cursor = sub_start;
            while cursor < region.len() && active_len < MAX_SCHED_REGION {
                if region[cursor].bytes.is_empty() {
                    cursor += 1;
                    continue;
                }
                let decoded_insn = decode_x86_64_for_model(&region[cursor].bytes, microarch_model);
                if decoded_insn.is_barrier {
                    break;
                }
                active_indices[active_len] = cursor;
                decoded[active_len] = decoded_insn;
                active_len += 1;
                cursor += 1;
            }
            // Keep cmp/test adjacent to a branch at the region boundary.
            if active_len > 0 && decoded[active_len - 1].writes & REG_FLAGS != 0 {
                active_len -= 1;
            }
            if active_len >= 3
                && schedule_region_into(
                    &decoded[..active_len],
                    &mut order,
                    ScheduleRegionOptions {
                        model: microarch_model,
                        scratch: Some(sched_scratch),
                    },
                )
            {
                sched_changed = true;
                // Apply `new[active[k]] = old[active[order[k]]]` in place via
                // cycle decomposition: zero heap allocations and zero deep clones.
                let mut visited = [false; MAX_SCHED_REGION];
                for start in 0..active_len {
                    if visited[start] || order[start] == start {
                        visited[start] = true;
                        continue;
                    }
                    let mut cur = start;
                    while order[cur] != start {
                        let next = order[cur];
                        region.swap(active_indices[cur], active_indices[next]);
                        visited[cur] = true;
                        cur = next;
                    }
                    visited[cur] = true;
                }
            }
            sub_start = if cursor == sub_start {
                sub_start + 1
            } else {
                cursor
            };
        }
    }
    changed |= sched_changed;

    let lanes_changed = x86::peephole::forward_stack_lanes(region);
    changed |= lanes_changed;
    if carry_changed || sched_changed || lanes_changed {
        changed |= x86::peephole::fuse_carry(region, flags_dead_at_end, live_x86_gpr);
    }
    changed
}

fn rebuild_fragment_layout(
    fragment: &mut FunctionFragment,
    epilogues: &mut [FunctionAppliedFrameEpilogue],
) -> Result<(), FunctionFragmentFrameApplicationError> {
    let old_bytes = std::mem::take(&mut fragment.bytes);
    let prologue_len = fragment
        .blocks
        .first()
        .map_or(old_bytes.len() as u64, |b| b.offset);
    let prologue_end = usize::try_from(prologue_len)
        .map_err(|_| FunctionFragmentFrameApplicationError::OffsetOverflow)?;
    let prologue = old_bytes
        .get(..prologue_end)
        .ok_or(FunctionFragmentFrameApplicationError::ArtifactMismatch)?;

    let mut new_bytes = Vec::with_capacity(old_bytes.len());
    new_bytes.extend_from_slice(prologue);

    let mut epilogue_cursor = 0usize;
    for block in &mut fragment.blocks {
        let block_start = new_bytes.len() as u64;
        for row in &mut block.instructions {
            if let Some(epilogue) = epilogues.get_mut(epilogue_cursor)
                && epilogue.block == block.block
                && epilogue.return_instruction == row.instruction
            {
                let ep_start = usize::try_from(epilogue.function_offset)
                    .map_err(|_| FunctionFragmentFrameApplicationError::OffsetOverflow)?;
                let ep_len = usize::try_from(epilogue.byte_count)
                    .map_err(|_| FunctionFragmentFrameApplicationError::OffsetOverflow)?;
                let ep_end = ep_start
                    .checked_add(ep_len)
                    .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)?;
                let ep_bytes = old_bytes
                    .get(ep_start..ep_end)
                    .ok_or(FunctionFragmentFrameApplicationError::ArtifactMismatch)?;
                epilogue.function_offset = new_bytes.len() as u64;
                new_bytes.extend_from_slice(ep_bytes);
                epilogue_cursor += 1;
            }
            let old_offset = row.offset;
            let new_offset = new_bytes.len() as u64;
            let delta = i128::from(new_offset) - i128::from(old_offset);
            if delta != 0 {
                shift_row_fixups_signed(row, delta)?;
            }
            row.offset = new_offset;
            new_bytes.extend_from_slice(&row.bytes);
        }
        block.offset = block_start;
        block.byte_count = new_bytes.len() as u64 - block_start;
    }

    if epilogue_cursor != epilogues.len() {
        return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
    }

    fragment.byte_count = new_bytes.len() as u64;
    fragment.bytes = new_bytes;
    Ok(())
}

fn shift_signed(
    offset: &mut u64,
    delta: i128,
) -> Result<(), FunctionFragmentFrameApplicationError> {
    let shifted = i128::from(*offset) + delta;
    *offset = u64::try_from(shifted)
        .map_err(|_| FunctionFragmentFrameApplicationError::OffsetOverflow)?;
    Ok(())
}

fn shift_row_fixups_signed(
    row: &mut FunctionFragmentInstructionSpan,
    delta: i128,
) -> Result<(), FunctionFragmentFrameApplicationError> {
    if let Some(fixup) = row
        .internal_machine_fixup
        .as_mut()
        .map(std::sync::Arc::make_mut)
    {
        shift_signed(&mut fixup.opcode_function_offset, delta)?;
        shift_signed(&mut fixup.patch_function_offset, delta)?;
        shift_signed(&mut fixup.reference_function_offset, delta)?;
    }
    if let Some(fixup) = row
        .normalized_foreign_call_fixup
        .as_mut()
        .map(std::sync::Arc::make_mut)
    {
        shift_signed(&mut fixup.opcode_function_offset, delta)?;
        shift_signed(&mut fixup.patch_function_offset, delta)?;
        shift_signed(&mut fixup.reference_function_offset, delta)?;
        for callback in &mut fixup.callbacks {
            shift_signed(&mut callback.code_function_offset, delta)?;
            match &mut callback.encoding {
                machine_code::FunctionFragmentCallbackMaterializationEncoding::X86_64Relative32 {
                    patch_function_offset,
                } => shift_signed(patch_function_offset, delta)?,
                machine_code::FunctionFragmentCallbackMaterializationEncoding::Aarch64PageAddress {
                    page_patch_function_offset,
                    page_offset_patch_function_offset,
                } => {
                    shift_signed(page_patch_function_offset, delta)?;
                    shift_signed(page_offset_patch_function_offset, delta)?;
                }
            }
        }
    }
    if let Some(fixup) = row
        .image_address_fixup
        .as_mut()
        .map(std::sync::Arc::make_mut)
    {
        match &mut fixup.fields {
            machine_code::ImageAddressFields::X86_64Relative32 { patch_offset } => {
                shift_signed(patch_offset, delta)?;
            }
            machine_code::ImageAddressFields::Aarch64PageAddress {
                page_patch_offset,
                page_offset_patch_offset,
            } => {
                shift_signed(page_patch_offset, delta)?;
                shift_signed(page_offset_patch_offset, delta)?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod worklist_liveness_tests {
    use super::solve_x86_64_liveness_worklist;

    #[test]
    fn liveness_worklist_converges_on_loop_and_diamond() {
        // B0 -> B1; B1 -> {B2, B3}; B2 -> B1; B3 exits with bit 0 live.
        // B0: pass=!0, gen=0
        // B1: pass=!(1<<1), gen=1<<2
        // B2: pass=!0, gen=1<<3
        // B3: pass=!0, gen=1<<4, exit_live=1<<0
        let succ_offsets = [0, 1, 3, 4, 4];
        let succ_targets = [1, 2, 3, 1];
        let exit_live = [0u32, 0, 0, 1 << 0];
        let block_transfer = [
            (u32::MAX, 0u32),
            (!(1u32 << 1), 1u32 << 2),
            (u32::MAX, 1u32 << 3),
            (u32::MAX, 1u32 << 4),
        ];
        let (_live_in, live_out) = solve_x86_64_liveness_worklist(
            4,
            &succ_offsets,
            &succ_targets,
            &exit_live,
            &block_transfer,
        );
        // B3: live_out = {0}, live_in = {0, 4}
        // B1: live_out = live_in[B2] | live_in[B3] = {0, 2, 3, 4}, live_in = {0, 2, 3, 4}
        // B2: live_out = live_in[B1] = {0, 2, 3, 4}, live_in = {0, 2, 3, 4}
        // B0: live_out = live_in[B1] = {0, 2, 3, 4}
        let expected_loop_bits = (1u32 << 0) | (1u32 << 2) | (1u32 << 3) | (1u32 << 4);
        assert_eq!(live_out[3], 1u32 << 0);
        assert_eq!(live_out[2], expected_loop_bits);
        assert_eq!(live_out[1], expected_loop_bits);
        assert_eq!(live_out[0], expected_loop_bits);
    }

    #[test]
    fn aarch64_liveness_fuses_mul_sub_across_ret_and_branch_and_respects_cbz() {
        use super::{
            AARCH64_ALL_GPRS, ForeignSiteSet, FrameSlotEscapeFacts, LivenessScratch,
            compute_aarch64_live_in_out_into, optimize_block, scheduler::SchedulerScratch,
        };
        use crate::post_alloc_opt::tests::make_row;
        use machine_code::{
            FunctionFragment, FunctionFragmentBlockSpan, FunctionFragmentBranchEvidence,
            FunctionFragmentConditionalBranchEvidence, FunctionFragmentConditionalBranchPredicate,
            FunctionFragmentControlProvenance,
        };
        use selected_instructions::{MachineEncodedEffects, SelectedBlockId};
        use semantic_vocabulary::{EdgeId, MachineId};
        use target::{Architecture, X86FeatureSet};

        let mul_x2 = 0x9b02_7c62u32; // mul x2, x3, x2
        let sub_x0 = 0xcb02_0000u32; // sub x0, x0, x2
        let indexed_byte_load = 0x3860_6820u32; // ldrb w0, [x1, x0]
        let ret = 0xd65f_03c0u32;
        let msub_x0 = 0x9b02_8060u32; // msub x0, x3, x2, x0
        let ret_control = || FunctionFragmentControlProvenance::Return {
            psi_return_edge: EdgeId::new(1).unwrap(),
        };

        // Positive: single-block `ret` with return_live_out = {x0} fuses `mul+sub -> msub`.
        let mut frag = FunctionFragment {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            byte_count: 16,
            bytes: Vec::new(),
            blocks: vec![FunctionFragmentBlockSpan {
                block: SelectedBlockId(0),
                offset: 0,
                byte_count: 16,
                instructions: vec![
                    make_row(
                        0,
                        0,
                        mul_x2.to_le_bytes().to_vec(),
                        FunctionFragmentControlProvenance::None,
                    ),
                    make_row(
                        1,
                        4,
                        sub_x0.to_le_bytes().to_vec(),
                        FunctionFragmentControlProvenance::None,
                    ),
                    make_row(
                        2,
                        8,
                        indexed_byte_load.to_le_bytes().to_vec(),
                        FunctionFragmentControlProvenance::None,
                    ),
                    make_row(3, 12, ret.to_le_bytes().to_vec(), ret_control()),
                ],
            }],
        };
        let mut scratch = LivenessScratch::default();
        let mut all_row_transfers: Vec<(u32, u32)> = Vec::new();
        let escape = FrameSlotEscapeFacts::default();
        compute_aarch64_live_in_out_into(
            &frag,
            1u32 << 0,
            false,
            &mut scratch,
            &mut all_row_transfers,
        );
        assert!(optimize_block(
            &mut frag.blocks[0].instructions,
            Architecture::Aarch64,
            scratch.blocks[0].live_out,
            1u32 << 0,
            0,
            None,
            true,
            &escape,
            X86FeatureSet::EMPTY,
            &mut ForeignSiteSet::default(),
            false,
            &mut Vec::new(),
            &mut Vec::new(),
            &mut Vec::new(),
            &mut SchedulerScratch::default(),
            None,
            None,
        ));
        assert!(frag.blocks[0].instructions[0].bytes.is_empty());
        assert_eq!(
            frag.blocks[0].instructions[1].bytes.as_slice(),
            msub_x0.to_le_bytes()
        );

        // Negative: `cbz x2, L` reads `x2`, so `mul+sub` MUST NOT fuse!
        let cbz_x2 = 0xb400_0042u32;
        let mut cbz_row = make_row(
            2,
            8,
            cbz_x2.to_le_bytes().to_vec(),
            FunctionFragmentControlProvenance::None,
        );
        cbz_row.branch = Some(std::sync::Arc::new(
            FunctionFragmentBranchEvidence::Conditional(
                FunctionFragmentConditionalBranchEvidence {
                    predicate: FunctionFragmentConditionalBranchPredicate::ZeroV1,
                    source_block: SelectedBlockId(0),
                    when_taken_edge: None,
                    when_taken_block: SelectedBlockId(1),
                    when_taken_offset: 0,
                    when_fallthrough_edge: None,
                    when_fallthrough_block: SelectedBlockId(2),
                    when_fallthrough_offset: 0,
                    byte_displacement: 0,
                    decoded_effects: std::sync::Arc::new(MachineEncodedEffects::fallthrough_v1(
                        vec![],
                        vec![],
                    )),
                    decoded_register_reads: std::sync::Arc::from([]),
                },
            ),
        ));
        let mut cbz_frag = FunctionFragment {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            byte_count: 20,
            bytes: Vec::new(),
            blocks: vec![
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(0),
                    offset: 0,
                    byte_count: 12,
                    instructions: vec![
                        make_row(
                            0,
                            0,
                            mul_x2.to_le_bytes().to_vec(),
                            FunctionFragmentControlProvenance::None,
                        ),
                        make_row(
                            1,
                            4,
                            sub_x0.to_le_bytes().to_vec(),
                            FunctionFragmentControlProvenance::None,
                        ),
                        cbz_row,
                    ],
                },
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(1),
                    offset: 12,
                    byte_count: 4,
                    instructions: vec![make_row(3, 12, ret.to_le_bytes().to_vec(), ret_control())],
                },
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(2),
                    offset: 16,
                    byte_count: 4,
                    instructions: vec![make_row(4, 16, ret.to_le_bytes().to_vec(), ret_control())],
                },
            ],
        };
        compute_aarch64_live_in_out_into(
            &cbz_frag,
            1u32 << 0,
            false,
            &mut scratch,
            &mut all_row_transfers,
        );
        let row_transfers = {
            let start = scratch.blocks[0].row_transfer_start as usize;
            let end = scratch.blocks[0].row_transfer_end as usize;
            all_row_transfers[start..end].to_vec()
        };
        assert!(!optimize_block(
            &mut cbz_frag.blocks[0].instructions,
            Architecture::Aarch64,
            scratch.blocks[0].live_out,
            AARCH64_ALL_GPRS,
            0,
            None,
            true,
            &escape,
            X86FeatureSet::EMPTY,
            &mut ForeignSiteSet::default(),
            false,
            &mut Vec::new(),
            &mut Vec::new(),
            &mut Vec::new(),
            &mut SchedulerScratch::default(),
            Some(&row_transfers),
            None,
        ));
        assert_eq!(
            cbz_frag.blocks[0].instructions[0].bytes.as_slice(),
            mul_x2.to_le_bytes()
        );
        assert_eq!(
            cbz_frag.blocks[0].instructions[1].bytes.as_slice(),
            sub_x0.to_le_bytes()
        );
    }
}

#[cfg(test)]
mod tests;
