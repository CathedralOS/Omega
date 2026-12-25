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
use machine_code::{
    FunctionAppliedFrameEpilogue, FunctionFragment, FunctionFragmentBranchEvidence,
    FunctionFragmentControlProvenance, FunctionFragmentInstructionSpan, FunctionTargetFrameLayout,
};
use scheduler::{MAX_SCHED_REGION, ScheduleRegionOptions, schedule_region_into};
use selected_instructions::SelectedBlockId;
use target::Architecture;
use x86::decode::decode_x86_64;
use x86::peephole::{decode_vex_simd_gpr_reads, is_partial_gpr_write};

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

#[derive(Default)]
struct LivenessScratch {
    id_to_idx: Vec<(SelectedBlockId, u32)>,
    succ_offsets: Vec<u32>,
    succ_targets: Vec<u32>,
    succ_seen_stamp: Vec<u32>,
    exit_live: Vec<u32>,
    block_transfer: Vec<(u32, u32)>,
    pred_offsets: Vec<u32>,
    pred_targets: Vec<u32>,
    pred_cursors: Vec<u32>,
    worklist: Vec<u32>,
    in_worklist: Vec<bool>,
    live_in: Vec<u32>,
    live_out: Vec<u32>,
    row_transfers: Vec<(u32, u32)>,
    row_transfer_offsets: Vec<u32>,
    has_row_transfers: bool,
}

#[derive(Default)]
pub(crate) struct PostAllocScratch {
    foreign_sites: ForeignSiteSet,
    live_after_row: Vec<u32>,
    aarch64_words: Vec<Option<u32>>,
    forward_reload: spill_reload::ForwardReloadScratch,
    liveness: LivenessScratch,
    sched: scheduler::SchedulerScratch,
}

pub(crate) struct PlacementContext<'a, 'controls> {
    pub controls: &'a mut crate::pgo_layout::ResolvedControls<'controls>, // Mutable so AArch64 loop rotation and bound pruning can record new branch forms.
    pub contracts: Option<&'a selected_instructions::SelectedProgramContracts>, // Deployment features and ABI scratch-register queries.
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
pub(crate) fn optimize_function_fragment(
    fragment: &mut FunctionFragment,
    epilogues: &mut [FunctionAppliedFrameEpilogue],
    architecture: Architecture,
    placement: Option<PlacementContext<'_, '_>>,
    frame_layout: Option<&FunctionTargetFrameLayout>,
) -> Result<(), FunctionFragmentFrameApplicationError> {
    let mut scratch = PostAllocScratch::default();
    optimize_function_fragment_with_scratch(
        fragment,
        epilogues,
        architecture,
        placement,
        frame_layout,
        &mut scratch,
    )
}

pub(crate) fn optimize_function_fragment_with_scratch(
    fragment: &mut FunctionFragment,
    epilogues: &mut [FunctionAppliedFrameEpilogue],
    architecture: Architecture,
    mut placement: Option<PlacementContext<'_, '_>>,
    frame_layout: Option<&FunctionTargetFrameLayout>,
    scratch: &mut PostAllocScratch,
) -> Result<(), FunctionFragmentFrameApplicationError> {
    if !matches!(architecture, Architecture::Aarch64 | Architecture::X86_64) {
        return Ok(());
    }

    #[cfg(feature = "recovery-trace")]
    trace_spans(fragment, "framed");
    let Some(mut successors) = spill_reload::build_successors(fragment) else {
        return Ok(());
    };
    let preserve_unwritten_volatiles = placement
        .as_ref()
        .is_some_and(|context| context.preserve_unwritten_volatiles);
    let ipra_enabled = placement
        .as_ref()
        .is_some_and(|context| context.ipra_enabled);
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
    let escape = spill_reload::StackEscapeInfo::build(fragment, architecture, frame_layout);
    let mut changed = spill_reload::forward_reloads_with_escape(
        fragment,
        architecture,
        &successors,
        &escape,
        &mut scratch.foreign_sites,
        &mut scratch.forward_reload,
    );
    #[cfg(feature = "recovery-trace")]
    trace_spans(fragment, "forwarded");
    if architecture == Architecture::Aarch64 {
        let contracts = placement.as_ref().and_then(|context| context.contracts);
        changed |= aarch64::vector_copy::fold(fragment, &successors);
        changed |= aarch64::neon::fold_shift_add(fragment, &successors, contracts);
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
    scratch.liveness.has_row_transfers = false;
    if architecture == Architecture::X86_64 {
        let contracts = placement.as_ref().and_then(|context| context.contracts);
        compute_x86_64_live_in_out_into(fragment, contracts, ipra_enabled, &mut scratch.liveness);
    } else if architecture != Architecture::Aarch64 {
        scratch.liveness.live_in.clear();
        scratch.liveness.live_out.clear();
    }
    let mut rebuilt_escape = None;
    if architecture == Architecture::X86_64
        && !preserve_unwritten_volatiles
        && (2..=512).contains(&fragment.blocks.len())
        && scratch.liveness.live_in.len() == fragment.blocks.len()
        && spill_reload::has_any_cycle(
            fragment.blocks.len(),
            &successors,
            &mut scratch.forward_reload.dfs_state,
        )
    {
        let escape_ref = if changed {
            rebuilt_escape.insert(spill_reload::StackEscapeInfo::build(
                fragment,
                Architecture::X86_64,
                frame_layout,
            ))
        } else {
            &escape
        };
        if spill_reload::promote_loop_invariant_reloads_with_escape(
            fragment,
            &successors,
            &scratch.liveness.live_in,
            escape_ref,
        ) {
            changed = true;
            let contracts = placement.as_ref().and_then(|context| context.contracts);
            compute_x86_64_live_in_out_into(
                fragment,
                contracts,
                ipra_enabled,
                &mut scratch.liveness,
            );
        }
    }
    let deployment = placement
        .as_ref()
        .and_then(|context| context.contracts)
        .map_or(target::X86FeatureSet::EMPTY, |contracts| {
            contracts.x86_deployment_features()
        });
    let single_block = fragment.blocks.len() == 1;
    let aarch64_return_live = if architecture == Architecture::Aarch64 {
        let contracts = placement.as_ref().and_then(|context| context.contracts);
        let return_live = aarch64_return_live_out(fragment.machine, contracts);
        compute_aarch64_live_in_out_into(
            fragment,
            return_live,
            ipra_enabled,
            &mut scratch.liveness,
        );
        return_live
    } else {
        AARCH64_ALL_GPRS
    };
    for (block_idx, block) in fragment.blocks.iter_mut().enumerate() {
        let block_live_out = scratch.liveness.live_out.get(block_idx).copied().unwrap_or(
            if architecture == Architecture::Aarch64 {
                u32::MAX
            } else {
                0xffff | LIVE_FLAGS_BIT
            },
        );
        let row_transfers = if scratch.liveness.has_row_transfers {
            let start = scratch.liveness.row_transfer_offsets[block_idx] as usize;
            let end = scratch.liveness.row_transfer_offsets[block_idx + 1] as usize;
            Some(&scratch.liveness.row_transfers[start..end])
        } else {
            None
        };
        changed |= optimize_block(
            &mut block.instructions,
            architecture,
            block_live_out,
            aarch64_return_live,
            &escape,
            deployment,
            &mut scratch.foreign_sites,
            single_block,
            &mut scratch.live_after_row,
            &mut scratch.aarch64_words,
            &mut scratch.sched,
            row_transfers,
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
                    crate::text_placement::elide_adjacent_tail(
                        fragment,
                        architecture,
                        context.next_machine,
                    );
                }
                return Ok(());
            }
        }
        if let Some(context) = placement.as_mut() {
            if let Some(abi) = context
                .contracts
                .and_then(|contracts| contracts.function_abi(fragment.machine))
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
        crate::text_placement::elide_adjacent_tail(fragment, architecture, context.next_machine);
    }
    #[cfg(feature = "recovery-trace")]
    trace_spans(fragment, "layout");
    Ok(())
}

/// Deterministic replay of `optimize_function_fragment` on an unframed source
/// `FunctionFragment` for `FixedFrameCorrespondence` validation.
pub(crate) fn replay_optimized_source(
    source: &FunctionFragment,
    architecture: Architecture,
    placement: Option<PlacementContext<'_, '_>>,
    frame_layout: Option<&FunctionTargetFrameLayout>,
) -> Result<FunctionFragment, FunctionFragmentFrameApplicationError> {
    let mut optimized = source.clone();
    optimize_function_fragment(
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
) {
    scratch.live_in.clear();
    scratch.live_out.clear();
    scratch.row_transfers.clear();
    scratch.row_transfer_offsets.clear();
    scratch.has_row_transfers = false;
    let n = fragment.blocks.len();
    if n == 0 {
        return;
    }
    if n == 1 {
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
            scratch.live_in.push(AARCH64_LIVE_ALL_MASK);
            scratch.live_out.push(exit_mask);
            return;
        }
    }
    if n >= u32::MAX as usize {
        scratch.live_in.resize(n, AARCH64_LIVE_ALL_MASK);
        scratch.live_out.resize(n, AARCH64_LIVE_ALL_MASK);
        return;
    }
    let blocks_sorted = fragment.blocks.is_sorted_by_key(|block| block.block);
    scratch.id_to_idx.clear();
    if !blocks_sorted {
        scratch.id_to_idx.reserve(n);
        for (idx, block) in fragment.blocks.iter().enumerate() {
            scratch.id_to_idx.push((block.block, idx as u32));
        }
        scratch.id_to_idx.sort_unstable_by_key(|&(id, _)| id);
    }
    let id_to_idx = &scratch.id_to_idx;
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
            id_to_idx
                .binary_search_by_key(&id, |&(bid, _)| bid)
                .ok()
                .map(|pos| id_to_idx[pos].1)
        }
    };

    scratch.succ_offsets.clear();
    scratch.succ_targets.clear();
    scratch.succ_seen_stamp.clear();
    scratch.succ_seen_stamp.resize(n, 0);
    let mut succ_stamp: u32 = 0;
    scratch.exit_live.clear();
    scratch.exit_live.resize(n, 0);
    scratch.block_transfer.clear();
    scratch.row_transfer_offsets.push(0);
    scratch.succ_offsets.push(0);
    let mut transfers_ok = true;
    for (src, block) in fragment.blocks.iter().enumerate() {
        succ_stamp += 1;
        let mut terminated = false;
        for row in &block.instructions {
            if let Some(branch) = row.branch.as_deref() {
                match branch {
                    FunctionFragmentBranchEvidence::Jump(jump) => {
                        if let Some(dst) = index_of(jump.target_block) {
                            let dst_idx = dst as usize;
                            if scratch.succ_seen_stamp[dst_idx] != succ_stamp {
                                scratch.succ_seen_stamp[dst_idx] = succ_stamp;
                                scratch.succ_targets.push(dst);
                            }
                        } else {
                            scratch.exit_live[src] = AARCH64_LIVE_ALL_MASK;
                        }
                        terminated = true;
                    }
                    FunctionFragmentBranchEvidence::Conditional(cond) => {
                        if let Some(taken) = index_of(cond.when_taken_block) {
                            let taken_idx = taken as usize;
                            if scratch.succ_seen_stamp[taken_idx] != succ_stamp {
                                scratch.succ_seen_stamp[taken_idx] = succ_stamp;
                                scratch.succ_targets.push(taken);
                            }
                        } else {
                            scratch.exit_live[src] = AARCH64_LIVE_ALL_MASK;
                        }
                        if let Some(fallthrough) = index_of(cond.when_fallthrough_block) {
                            let fallthrough_idx = fallthrough as usize;
                            if scratch.succ_seen_stamp[fallthrough_idx] != succ_stamp {
                                scratch.succ_seen_stamp[fallthrough_idx] = succ_stamp;
                                scratch.succ_targets.push(fallthrough);
                            }
                        } else {
                            scratch.exit_live[src] = AARCH64_LIVE_ALL_MASK;
                        }
                        terminated = true;
                    }
                }
            }
            if matches!(
                row.control,
                FunctionFragmentControlProvenance::Return { .. }
            ) {
                scratch.exit_live[src] |= return_live_out;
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
                scratch.exit_live[src] |= AARCH64_ALL_GPRS;
                terminated = true;
            }
        }
        if !terminated {
            if src + 1 < n {
                if scratch.succ_seen_stamp[src + 1] != succ_stamp {
                    scratch.succ_seen_stamp[src + 1] = succ_stamp;
                    scratch.succ_targets.push((src + 1) as u32);
                }
            } else {
                scratch.exit_live[src] = AARCH64_LIVE_ALL_MASK;
            }
        }
        let Ok(edge_end) = u32::try_from(scratch.succ_targets.len()) else {
            scratch.live_in.resize(n, AARCH64_LIVE_ALL_MASK);
            scratch.live_out.resize(n, AARCH64_LIVE_ALL_MASK);
            return;
        };
        scratch.succ_offsets.push(edge_end);

        let mut pass = u32::MAX;
        let mut gen_mask = 0u32;
        let block_row_start = scratch.row_transfers.len();
        if transfers_ok {
            scratch
                .row_transfers
                .resize(block_row_start + block.instructions.len(), (u32::MAX, 0));
        }
        for (rev_offset, row) in block.instructions.iter().rev().enumerate() {
            let (keep, use_mask) =
                aarch64_row_liveness_transfer(row, return_live_out, ipra_enabled);
            pass &= keep;
            gen_mask = (gen_mask & keep) | use_mask;
            if transfers_ok {
                let dst = block_row_start + (block.instructions.len() - 1 - rev_offset);
                scratch.row_transfers[dst] = (keep, use_mask);
            }
        }
        if transfers_ok {
            if let Ok(end) = u32::try_from(scratch.row_transfers.len()) {
                scratch.row_transfer_offsets.push(end);
            } else {
                transfers_ok = false;
            }
        }
        scratch.block_transfer.push((pass, gen_mask));
    }
    scratch.has_row_transfers = transfers_ok;

    solve_x86_64_liveness_worklist_into(n, scratch);
}

/// Backward dataflow analysis computing conservative live-out bitmasks (`u32`)
/// for each block in an x86-64 `FunctionFragment`: bits `0..15` are GPRs and
/// bit `16` (`LIVE_FLAGS_BIT`) is `RFLAGS`. Reuses `scratch` buffers and saves
/// per-row `(keep, use_mask)` transfer pairs for `optimize_block`.
fn compute_x86_64_live_in_out_into(
    fragment: &FunctionFragment,
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
    ipra_enabled: bool,
    scratch: &mut LivenessScratch,
) {
    scratch.live_in.clear();
    scratch.live_out.clear();
    scratch.row_transfers.clear();
    scratch.row_transfer_offsets.clear();
    scratch.has_row_transfers = false;
    let n = fragment.blocks.len();
    if n == 0 {
        return;
    }
    if n == 1 {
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
                    | FunctionFragmentControlProvenance::TailCall { .. }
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
                exit_mask |= 0xffff;
                terminated = true;
            }
        }
        if !self_loop {
            if !terminated {
                exit_mask = LIVE_ALL_MASK;
            }
            scratch.live_in.push(LIVE_ALL_MASK);
            scratch.live_out.push(exit_mask);
            return;
        }
    }
    if n >= u32::MAX as usize {
        scratch.live_in.resize(n, LIVE_ALL_MASK);
        scratch.live_out.resize(n, LIVE_ALL_MASK);
        return;
    }
    let blocks_sorted = fragment.blocks.is_sorted_by_key(|block| block.block);
    scratch.id_to_idx.clear();
    if !blocks_sorted {
        scratch.id_to_idx.reserve(n);
        for (idx, block) in fragment.blocks.iter().enumerate() {
            scratch.id_to_idx.push((block.block, idx as u32));
        }
        scratch.id_to_idx.sort_unstable_by_key(|&(id, _)| id);
    }
    let id_to_idx = &scratch.id_to_idx;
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
            id_to_idx
                .binary_search_by_key(&id, |&(bid, _)| bid)
                .ok()
                .map(|pos| id_to_idx[pos].1)
        }
    };

    // Flat CSR successor storage avoids N per-block Vec allocations, and
    // per-block affine `(pass, gen)` summaries decode each instruction once
    // instead of once per fixpoint iteration or again inside `optimize_block`.
    scratch.succ_offsets.clear();
    scratch.succ_targets.clear();
    scratch.succ_seen_stamp.clear();
    scratch.succ_seen_stamp.resize(n, 0);
    let mut succ_stamp: u32 = 0;
    scratch.exit_live.clear();
    scratch.exit_live.resize(n, 0);
    scratch.block_transfer.clear();
    scratch.row_transfer_offsets.push(0);
    scratch.succ_offsets.push(0);
    let mut transfers_ok = true;
    for (src, block) in fragment.blocks.iter().enumerate() {
        succ_stamp += 1;
        let mut terminated = false;
        for row in &block.instructions {
            if let Some(branch) = row.branch.as_deref() {
                match branch {
                    FunctionFragmentBranchEvidence::Jump(jump) => {
                        if let Some(dst) = index_of(jump.target_block) {
                            let dst_idx = dst as usize;
                            if scratch.succ_seen_stamp[dst_idx] != succ_stamp {
                                scratch.succ_seen_stamp[dst_idx] = succ_stamp;
                                scratch.succ_targets.push(dst);
                            }
                        } else {
                            scratch.exit_live[src] = LIVE_ALL_MASK;
                        }
                        terminated = true;
                    }
                    FunctionFragmentBranchEvidence::Conditional(cond) => {
                        if let Some(t) = index_of(cond.when_taken_block) {
                            let t_idx = t as usize;
                            if scratch.succ_seen_stamp[t_idx] != succ_stamp {
                                scratch.succ_seen_stamp[t_idx] = succ_stamp;
                                scratch.succ_targets.push(t);
                            }
                        } else {
                            scratch.exit_live[src] = LIVE_ALL_MASK;
                        }
                        if let Some(f) = index_of(cond.when_fallthrough_block) {
                            let f_idx = f as usize;
                            if scratch.succ_seen_stamp[f_idx] != succ_stamp {
                                scratch.succ_seen_stamp[f_idx] = succ_stamp;
                                scratch.succ_targets.push(f);
                            }
                        } else {
                            scratch.exit_live[src] = LIVE_ALL_MASK;
                        }
                        terminated = true;
                    }
                }
            }
            if matches!(
                row.control,
                FunctionFragmentControlProvenance::Return { .. }
            ) {
                scratch.exit_live[src] |=
                    (1u32 << 0) | (1u32 << 2) | X86_64_CALLEE_SAVED_UNION_AND_RSP;
                terminated = true;
            } else if matches!(
                row.control,
                FunctionFragmentControlProvenance::EliminateEmpty { .. }
                    | FunctionFragmentControlProvenance::OperationTrap { .. }
                    | FunctionFragmentControlProvenance::Crash { .. }
            ) {
                scratch.exit_live[src] |= X86_64_CALLEE_SAVED_UNION_AND_RSP;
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
                scratch.exit_live[src] |= 0xffff;
                terminated = true;
            }
        }
        if !terminated {
            if src + 1 < n {
                if scratch.succ_seen_stamp[src + 1] != succ_stamp {
                    scratch.succ_seen_stamp[src + 1] = succ_stamp;
                    scratch.succ_targets.push((src + 1) as u32);
                }
            } else {
                scratch.exit_live[src] = LIVE_ALL_MASK;
            }
        }
        let Ok(edge_end) = u32::try_from(scratch.succ_targets.len()) else {
            scratch.live_in.resize(n, LIVE_ALL_MASK);
            scratch.live_out.resize(n, LIVE_ALL_MASK);
            return;
        };
        scratch.succ_offsets.push(edge_end);

        let mut pass = u32::MAX;
        let mut gen_mask = 0u32;
        let block_row_start = scratch.row_transfers.len();
        if transfers_ok {
            scratch
                .row_transfers
                .resize(block_row_start + block.instructions.len(), (u32::MAX, 0));
        }
        for (rev_offset, row) in block.instructions.iter().rev().enumerate() {
            let (keep, use_mask) = x86_64_row_liveness_transfer(row, contracts, ipra_enabled);
            pass &= keep;
            gen_mask = (gen_mask & keep) | use_mask;
            if transfers_ok {
                // `step_backward_x86_64_liveness` passes `contracts = None` for calls;
                // store the exact `optimize_block` pair for non-call rows and the
                // conservative call pair when `row.control` is `InternalCall`.
                let row_pair = if !row.bytes.is_empty()
                    && matches!(
                        row.control,
                        FunctionFragmentControlProvenance::InternalCall {
                            target: selected_instructions::SelectedCallTarget::Machine(_),
                            ..
                        }
                    ) {
                    (0, 0xffff)
                } else {
                    (keep, use_mask)
                };
                let dst = block_row_start + (block.instructions.len() - 1 - rev_offset);
                scratch.row_transfers[dst] = row_pair;
            }
        }
        if transfers_ok {
            if let Ok(end) = u32::try_from(scratch.row_transfers.len()) {
                scratch.row_transfer_offsets.push(end);
            } else {
                transfers_ok = false;
            }
        }
        scratch.block_transfer.push((pass, gen_mask));
    }
    scratch.has_row_transfers = transfers_ok;

    solve_x86_64_liveness_worklist_into(n, scratch);
}

#[cfg(test)]
fn solve_x86_64_liveness_worklist(
    n: usize,
    succ_offsets: &[u32],
    succ_targets: &[u32],
    exit_live: &[u32],
    block_transfer: &[(u32, u32)],
) -> (Vec<u32>, Vec<u32>) {
    let mut scratch = LivenessScratch {
        succ_offsets: succ_offsets.to_vec(),
        succ_targets: succ_targets.to_vec(),
        exit_live: exit_live.to_vec(),
        block_transfer: block_transfer.to_vec(),
        ..LivenessScratch::default()
    };
    solve_x86_64_liveness_worklist_into(n, &mut scratch);
    (scratch.live_in, scratch.live_out)
}

fn solve_x86_64_liveness_worklist_into(n: usize, scratch: &mut LivenessScratch) {
    if n == 0 {
        return;
    }
    scratch.pred_offsets.clear();
    scratch.pred_offsets.resize(n + 1, 0);
    for &dst in &scratch.succ_targets {
        scratch.pred_offsets[dst as usize + 1] += 1;
    }
    for block_index in 0..n {
        scratch.pred_offsets[block_index + 1] += scratch.pred_offsets[block_index];
    }
    scratch.pred_targets.clear();
    scratch.pred_targets.resize(scratch.succ_targets.len(), 0);
    scratch.pred_cursors.clear();
    scratch
        .pred_cursors
        .extend_from_slice(&scratch.pred_offsets[..n]);
    for src in 0..n {
        let src_u32 = src as u32;
        let start = scratch.succ_offsets[src] as usize;
        let end = scratch.succ_offsets[src + 1] as usize;
        for &dst in &scratch.succ_targets[start..end] {
            let dst_idx = dst as usize;
            let slot = scratch.pred_cursors[dst_idx] as usize;
            scratch.pred_targets[slot] = src_u32;
            scratch.pred_cursors[dst_idx] += 1;
        }
    }

    scratch.live_in.clear();
    scratch.live_in.resize(n, 0);
    scratch.live_out.clear();
    scratch.live_out.resize(n, 0);
    scratch.worklist.clear();
    scratch.worklist.extend(0..n as u32);
    scratch.in_worklist.clear();
    scratch.in_worklist.resize(n, true);
    while let Some(b_u32) = scratch.worklist.pop() {
        let b = b_u32 as usize;
        scratch.in_worklist[b] = false;
        let mut out = scratch.exit_live[b];
        let succ_start = scratch.succ_offsets[b] as usize;
        let succ_end = scratch.succ_offsets[b + 1] as usize;
        for &s in &scratch.succ_targets[succ_start..succ_end] {
            out |= scratch.live_in[s as usize];
        }
        scratch.live_out[b] = out;
        let (pass, gen_mask) = scratch.block_transfer[b];
        let live = (out & pass) | gen_mask;
        if live != scratch.live_in[b] {
            scratch.live_in[b] = live;
            let pred_start = scratch.pred_offsets[b] as usize;
            let pred_end = scratch.pred_offsets[b + 1] as usize;
            for &pred_u32 in &scratch.pred_targets[pred_start..pred_end] {
                let pred = pred_u32 as usize;
                if !scratch.in_worklist[pred] {
                    scratch.in_worklist[pred] = true;
                    scratch.worklist.push(pred_u32);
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
        || abi.assembly_hardware_entry.is_some()
        || !abi.assembly_register_versions.is_empty()
    {
        return 0xffff;
    }
    let mut live = X86_64_CALLEE_SAVED_UNION_AND_RSP;
    for param in &abi.call_plan.parameters {
        for loc in &param.locations {
            match loc {
                ValueLocation::Register { register, .. } => {
                    if let Some(index) = x86_64_gpr_bit(*register) {
                        live |= 1u32 << index;
                    }
                }
                ValueLocation::Stack { .. } => {}
                ValueLocation::Indirect { .. } => return 0xffff,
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

#[inline]
fn x86_64_row_liveness_transfer(
    row: &FunctionFragmentInstructionSpan,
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
                if ipra_enabled { 0xffff } else { 0 },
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
            FunctionFragmentControlProvenance::Return { .. }
            | FunctionFragmentControlProvenance::TailCall { .. }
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

fn step_backward_x86_64_liveness(row: &FunctionFragmentInstructionSpan, live: &mut u32) {
    let (keep, use_mask) = x86_64_row_liveness_transfer(row, None, true);
    *live = (*live & keep) | use_mask;
}

/// Elide trailing unconditional jumps whose destination is the
/// immediately following block. `frame_application::patch_branches` and
/// `frame_application::validate` already preserve and verify zero-byte
/// fallthrough jumps.
fn elide_fallthrough_jumps(fragment: &mut FunctionFragment) -> bool {
    let mut changed = false;
    for i in 0..fragment.blocks.len().saturating_sub(1) {
        let next_block = fragment.blocks[i + 1].block;
        let Some(row) = fragment.blocks[i].instructions.last_mut() else {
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

// Tracks Psi operations and edges owned by normalized foreign calls in the
// current block so scheduling and peepholes never split a foreign call's
// stack-argument setup from the call site.
#[derive(Default)]
pub(super) struct ForeignSiteSet {
    operations: Vec<semantic_vocabulary::OperationId>, // Sorted, deduplicated for binary search.
    edges: Vec<semantic_vocabulary::EdgeId>,           // Sorted, deduplicated for binary search.
}

impl ForeignSiteSet {
    pub(super) fn populate_from_rows(&mut self, rows: &[FunctionFragmentInstructionSpan]) {
        self.operations.clear();
        self.edges.clear();
        for row in rows {
            if let FunctionFragmentControlProvenance::NormalizedForeignCall {
                invocation_site,
                ..
            } = row.control
            {
                match invocation_site {
                    semantic_vocabulary::InvocationSite::Operation(operation) => {
                        self.operations.push(operation);
                    }
                    semantic_vocabulary::InvocationSite::ExternalCompletion(edge)
                    | semantic_vocabulary::InvocationSite::InvokeNoNormal(edge)
                    | semantic_vocabulary::InvocationSite::Cleanup { edge, .. } => {
                        self.edges.push(edge);
                    }
                }
            }
        }
        if self.operations.len() > 1 {
            if !self.operations.is_sorted() {
                self.operations.sort_unstable();
            }
            self.operations.dedup();
        }
        if self.edges.len() > 1 {
            if !self.edges.is_sorted() {
                self.edges.sort_unstable();
            }
            self.edges.dedup();
        }
    }

    #[inline]
    pub(super) fn is_empty(&self) -> bool {
        self.operations.is_empty() && self.edges.is_empty()
    }

    #[inline]
    pub(super) fn matches_row(&self, row: &FunctionFragmentInstructionSpan) -> bool {
        (!self.operations.is_empty()
            && row
                .provenance
                .operations
                .iter()
                .any(|operation| self.operations.binary_search(operation).is_ok()))
            || (!self.edges.is_empty()
                && row
                    .provenance
                    .edges
                    .iter()
                    .any(|edge| self.edges.binary_search(edge).is_ok()))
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
            let len = row.bytes.len();
            len == 4
                || (len >= 8
                    && len.is_multiple_of(4)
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
    escape: &spill_reload::StackEscapeInfo,
    deployment: target::X86FeatureSet,
    foreign_sites: &mut ForeignSiteSet,
    foreign_sites_populated: bool,
    live_after_row: &mut Vec<u32>,
    aarch64_words: &mut Vec<Option<u32>>,
    sched_scratch: &mut scheduler::SchedulerScratch,
    row_transfers: Option<&[(u32, u32)]>,
) -> bool {
    if rows.is_empty() {
        return false;
    }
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
            for idx in (0..rows.len()).rev() {
                live_after_row[idx] = live;
                let (keep, use_mask) = transfers[idx];
                live = (live & keep) | use_mask;
            }
        } else if architecture == Architecture::Aarch64 {
            for idx in (0..rows.len()).rev() {
                live_after_row[idx] = live;
                step_backward_aarch64_liveness(&rows[idx], aarch64_return_live_out, &mut live);
            }
        } else {
            for idx in (0..rows.len()).rev() {
                live_after_row[idx] = live;
                step_backward_x86_64_liveness(&rows[idx], &mut live);
            }
        }
    }
    let mut changed = false;
    let len = rows.len();
    let mut start = first_eligible;

    while start < len {
        if !is_region_eligible(&rows[start], architecture, foreign_sites) {
            start += 1;
            continue;
        }
        let mut end = start + 1;
        while end < len && is_region_eligible(&rows[end], architecture, foreign_sites) {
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
            flags_dead_at_end,
            final_branch,
            live_gpr_at_end,
            escape,
            live_after_row,
            aarch64_words,
            sched_scratch,
        );
        start = end;
    }

    changed
}

fn optimize_region(
    region: &mut [FunctionFragmentInstructionSpan],
    architecture: Architecture,
    flags_dead_at_end: bool,
    final_branch: Option<&[u8]>,
    live_gpr_at_end: u32,
    escape: &spill_reload::StackEscapeInfo,
    aarch64_row_counts: &mut Vec<u32>,
    aarch64_words: &mut Vec<Option<u32>>,
    sched_scratch: &mut scheduler::SchedulerScratch,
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
    if x86::peephole::optimize_with_branch(region, flags_dead_at_end, live_x86_gpr, final_branch) {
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
                let d = decode_x86_64(&region[cursor].bytes);
                if d.is_barrier {
                    break;
                }
                active_indices[active_len] = cursor;
                decoded[active_len] = d;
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
                        scratch: Some(sched_scratch),
                        ..ScheduleRegionOptions::default()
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
    if let Some(fixup) = &mut row.internal_machine_fixup {
        shift_signed(&mut fixup.opcode_function_offset, delta)?;
        shift_signed(&mut fixup.patch_function_offset, delta)?;
        shift_signed(&mut fixup.reference_function_offset, delta)?;
    }
    if let Some(fixup) = &mut row.normalized_foreign_call_fixup {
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
    if let Some(fixup) = &mut row.image_address_fixup {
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
            AARCH64_ALL_GPRS, ForeignSiteSet, LivenessScratch, compute_aarch64_live_in_out_into,
            optimize_block, scheduler::SchedulerScratch, spill_reload::StackEscapeInfo,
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
        let ldrb_idx = 0x3860_6820u32; // ldrb w0, [x1, x0]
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
                        ldrb_idx.to_le_bytes().to_vec(),
                        FunctionFragmentControlProvenance::None,
                    ),
                    make_row(3, 12, ret.to_le_bytes().to_vec(), ret_control()),
                ],
            }],
        };
        let mut scratch = LivenessScratch::default();
        let escape = StackEscapeInfo::build(&frag, Architecture::Aarch64, None);
        compute_aarch64_live_in_out_into(&frag, 1u32 << 0, false, &mut scratch);
        assert!(optimize_block(
            &mut frag.blocks[0].instructions,
            Architecture::Aarch64,
            scratch.live_out[0],
            1u32 << 0,
            &escape,
            X86FeatureSet::EMPTY,
            &mut ForeignSiteSet::default(),
            false,
            &mut Vec::new(),
            &mut Vec::new(),
            &mut SchedulerScratch::default(),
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
        cbz_row.branch = Some(Box::new(FunctionFragmentBranchEvidence::Conditional(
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
        )));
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
        compute_aarch64_live_in_out_into(&cbz_frag, 1u32 << 0, false, &mut scratch);
        let row_transfers = {
            let start = scratch.row_transfer_offsets[0] as usize;
            let end = scratch.row_transfer_offsets[1] as usize;
            scratch.row_transfers[start..end].to_vec()
        };
        assert!(!optimize_block(
            &mut cbz_frag.blocks[0].instructions,
            Architecture::Aarch64,
            scratch.live_out[0],
            AARCH64_ALL_GPRS,
            &escape,
            X86FeatureSet::EMPTY,
            &mut ForeignSiteSet::default(),
            false,
            &mut Vec::new(),
            &mut Vec::new(),
            &mut SchedulerScratch::default(),
            Some(&row_transfers),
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
