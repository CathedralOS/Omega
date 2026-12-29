// We perform profile-guided hot/cold basic-block layout on framed
// `FunctionFragment`s right before `post_alloc_opt` and
// `frame_application::patch_branches`, and replay it deterministically inside
// `frame_application::validate` under `--every-validator`. `compute_block_order`
// runs Pettis-Hansen trace chaining in three phases: (1) greedily flip
// conditional branches when the taken arm is hotter than fallthrough (or
// fallthrough is cold and taken is not), (2) merge unconditional jump chains in
// descending edge-weight order without pulling cold blocks onto warm chains,
// and (3) emit the entry chain first, greedily pick remaining warm chains by
// incoming affinity from already-placed blocks, and sink all cold chains to the
// tail. `reorder_function_fragment` then applies the flips, permutes blocks,
// updates jump elision/un-elision for the new adjacency, and rebuilds bytes,
// offsets, fixups, and epilogues.

// We strictly pin `entry_block` at index 0, preserve every conditional branch's
// fallthrough adjacency invariant, and fall back to identity order whenever a
// fragment contains a mid-block branch or an implicit fallthrough cycle.

// Branch-inversion helpers and `ResolvedControls` live in `branch_flip.rs`,
// edge-weight analysis and profile parsing live in `profile.rs`, and unit tests
// live in `tests.rs`.

pub(crate) mod branch_flip;
pub(crate) mod profile;

pub(crate) use branch_flip::ResolvedControls;
#[allow(unused_imports)]
pub(crate) use profile::{FunctionBranchWeights, PgoProfile, PgoProfileExt};

use crate::frame_application::FunctionFragmentFrameApplicationError;
use branch_flip::{family_for_predicate, invert_control_alternatives, invert_predicate};
use machine_code::{
    EncodedControlAlternatives, EncodedControlIndex, FunctionAppliedFrameEpilogue,
    FunctionFragment, FunctionFragmentBranchEvidence, FunctionFragmentInstructionSpan,
};
use profile::WEIGHT_HOT;
use selected_instructions::{SelectedBlockId, SelectedInstructionId};
use target::Architecture;

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct BlockLayoutPlan {
    /// Permutation of original block indices (`0..blocks.len()`), always with `order[0] == 0`.
    pub(crate) order: Vec<usize>,
    /// Indexed by original block index: `true` if that block's conditional branch was inverted.
    pub(crate) flipped_conditionals: Vec<bool>,
}

/// Compute a deterministic hot/cold basic-block layout plan using Pettis-Hansen
/// trace chaining with safe conditional-branch sense inversion.
#[derive(Default)]
struct BlockOrderScratch {
    block_index: Vec<(SelectedBlockId, u32)>,
    following: Vec<u32>,
    preceding: Vec<u32>,
    conditionals: Vec<(u32, u32, u32)>,
    jumps: Vec<(u32, u32)>,
    visited: Vec<bool>,
    flip_candidates: Vec<(u32, u32, u32, bool, u64, u64)>,
    jump_candidates: Vec<(u32, u32, u64)>,
    block_ids: Vec<SelectedBlockId>,
}

impl BlockOrderScratch {
    fn buffer_bytes(&self) -> usize {
        self.block_index.capacity() * size_of::<(SelectedBlockId, u32)>()
            + (self.following.capacity() + self.preceding.capacity()) * size_of::<u32>()
            + self.conditionals.capacity() * size_of::<(u32, u32, u32)>()
            + self.jumps.capacity() * size_of::<(u32, u32)>()
            + self.visited.capacity()
            + self.flip_candidates.capacity() * size_of::<(u32, u32, u32, bool, u64, u64)>()
            + self.jump_candidates.capacity() * size_of::<(u32, u32, u64)>()
            + self.block_ids.capacity() * size_of::<SelectedBlockId>()
    }
}

#[cfg(test)]
pub(crate) fn compute_block_order(
    fragment: &FunctionFragment,
    weights: &FunctionBranchWeights,
    can_flip: impl Fn(usize) -> bool,
) -> BlockLayoutPlan {
    let mut plan = BlockLayoutPlan::default();
    let mut order_scratch = BlockOrderScratch::default();
    compute_block_order_into(fragment, weights, can_flip, &mut plan, &mut order_scratch);
    plan
}

fn compute_block_order_into(
    fragment: &FunctionFragment,
    weights: &FunctionBranchWeights,
    can_flip: impl Fn(usize) -> bool,
    plan: &mut BlockLayoutPlan,
    scratch: &mut BlockOrderScratch,
) {
    let count = fragment.blocks.len();
    let set_identity = |plan: &mut BlockLayoutPlan| {
        plan.order.clear();
        plan.order.extend(0..count);
        plan.flipped_conditionals.clear();
        plan.flipped_conditionals.resize(count, false);
    };
    const NONE_BLOCK: u32 = u32::MAX;
    if count <= 1 || count >= NONE_BLOCK as usize {
        set_identity(plan);
        return;
    }

    let blocks_sorted = fragment.blocks.is_sorted_by_key(|block| block.block);
    scratch.block_index.clear();
    if !blocks_sorted {
        scratch.block_index.extend(
            fragment
                .blocks
                .iter()
                .enumerate()
                .map(|(block_pos, block)| (block.block, block_pos as u32)),
        );
        scratch.block_index.sort_unstable_by_key(|(id, _)| *id);
    }
    let block_index = &scratch.block_index;
    let index_of = |id: SelectedBlockId| -> Option<u32> {
        if blocks_sorted {
            let direct = id.0 as usize;
            if fragment
                .blocks
                .get(direct)
                .is_some_and(|block| block.block == id)
            {
                return Some(direct as u32);
            }
            fragment
                .blocks
                .binary_search_by_key(&id, |block| block.block)
                .ok()
                .map(|position| position as u32)
        } else {
            block_index
                .binary_search_by_key(&id, |(block_id, _)| *block_id)
                .ok()
                .map(|position| block_index[position].1)
        }
    };

    // Extract CFG terminator structure and seed mandatory conditional fallthrough chains.
    let following = &mut scratch.following;
    following.clear();
    following.resize(count, NONE_BLOCK);
    let preceding = &mut scratch.preceding;
    preceding.clear();
    preceding.resize(count, NONE_BLOCK);
    let conditionals = &mut scratch.conditionals;
    conditionals.clear();
    let jumps = &mut scratch.jumps;
    jumps.clear();

    for (source_index, block) in fragment.blocks.iter().enumerate() {
        let source = source_index as u32;
        let non_last_len = block.instructions.len().saturating_sub(1);
        if block.instructions[..non_last_len]
            .iter()
            .any(|row| row.branch.is_some())
        {
            set_identity(plan);
            return;
        }
        let Some(branch) = block
            .instructions
            .last()
            .and_then(|row| row.branch.as_deref())
        else {
            let exits = block
                .instructions
                .iter()
                .any(|row| profile::is_exiting_control(&row.control));
            if !exits && source_index + 1 < count {
                let fall_index = source_index + 1;
                if preceding[fall_index] != NONE_BLOCK {
                    set_identity(plan);
                    return;
                }
                following[source_index] = fall_index as u32;
                preceding[fall_index] = source;
            }
            continue;
        };
        match branch {
            FunctionFragmentBranchEvidence::Jump(jump) => {
                let Some(destination) = index_of(jump.target_block) else {
                    set_identity(plan);
                    return;
                };
                jumps.push((source, destination));
            }
            FunctionFragmentBranchEvidence::Conditional(cond) => {
                let Some(taken) = index_of(cond.when_taken_block) else {
                    set_identity(plan);
                    return;
                };
                let Some(fall) = index_of(cond.when_fallthrough_block) else {
                    set_identity(plan);
                    return;
                };
                if fall == 0 || fall == source || preceding[fall as usize] != NONE_BLOCK {
                    set_identity(plan);
                    return;
                }
                following[source_index] = fall;
                preceding[fall as usize] = source;
                conditionals.push((source, taken, fall));
            }
        }
    }

    // Straight-line / fallthrough-only warm CFG has strictly ascending edges
    // (`src -> src + 1`), so layout is already canonical identity without
    // allocating `visited`, `placed`, or chain-ordering tables.
    if conditionals.is_empty()
        && jumps.is_empty()
        && !weights.is_cold[1..].iter().any(|&is_cold| is_cold)
    {
        set_identity(plan);
        return;
    }

    // Verify initial fallthrough chains are acyclic.
    let visited = &mut scratch.visited;
    visited.clear();
    visited.resize(count, false);
    for (root, &pred) in preceding.iter().enumerate() {
        if pred == NONE_BLOCK {
            let mut current = root as u32;
            while current != NONE_BLOCK {
                let block_index = current as usize;
                if std::mem::replace(&mut visited[block_index], true) {
                    set_identity(plan);
                    return;
                }
                current = following[block_index];
            }
        }
    }
    if visited.iter().any(|&seen| !seen) {
        set_identity(plan);
        return;
    }

    // Phase 1: Greedily flip conditional branches when the taken arm is hotter than
    // the fallthrough arm (or when the fallthrough arm is cold and the taken arm is not).
    plan.flipped_conditionals.clear();
    plan.flipped_conditionals.resize(count, false);
    if !conditionals.is_empty() {
        let flip_candidates = &mut scratch.flip_candidates;
        flip_candidates.clear();
        for &(source, taken, fall) in conditionals.iter() {
            let source_index = source as usize;
            let taken_index = taken as usize;
            let fall_index = fall as usize;
            if !can_flip(source_index) {
                continue;
            }
            let taken_weight = weights.edge_weight(source_index, taken_index);
            let fall_weight = weights.edge_weight(source_index, fall_index);
            let cold_fall_hot_taken = weights.is_cold[fall_index] && !weights.is_cold[taken_index];
            if taken_weight > fall_weight || (cold_fall_hot_taken && taken_weight >= fall_weight) {
                flip_candidates.push((
                    source,
                    taken,
                    fall,
                    cold_fall_hot_taken,
                    taken_weight.saturating_sub(fall_weight),
                    taken_weight,
                ));
            }
        }
        if flip_candidates.len() > 1 {
            flip_candidates.sort_unstable_by(|left, right| {
                right
                    .3
                    .cmp(&left.3)
                    .then_with(|| right.4.cmp(&left.4))
                    .then_with(|| right.5.cmp(&left.5))
                    .then_with(|| left.0.cmp(&right.0))
            });
        }

        for &(source, taken, fall, _, _, _) in flip_candidates.iter() {
            // Check legality: `taken` must not be entry (0), self, already preceded by
            // another chain edge, or the head of `src`'s own chain (which would form a cycle).
            if taken == 0
                || taken == source
                || preceding[taken as usize] != NONE_BLOCK
                || chain_head(preceding, source) == taken
            {
                continue;
            }
            // Commit the swap: detach `src -> fall`, attach `src -> taken`.
            following[source as usize] = taken;
            preceding[fall as usize] = NONE_BLOCK;
            preceding[taken as usize] = source;
            plan.flipped_conditionals[source as usize] = true;
        }
    }

    // Phase 2: Greedily merge unconditional jump chains in descending edge-weight order,
    // without pulling cold blocks onto the end of hot/warm chains.
    if !jumps.is_empty() {
        let jump_candidates = &mut scratch.jump_candidates;
        jump_candidates.clear();
        jump_candidates.extend(jumps.iter().map(|&(source, destination)| {
            (
                source,
                destination,
                weights.edge_weight(source as usize, destination as usize),
            )
        }));
        if jump_candidates.len() > 1 {
            jump_candidates.sort_unstable_by(|left, right| {
                right
                    .2
                    .cmp(&left.2)
                    .then_with(|| {
                        (!weights.is_cold[right.1 as usize])
                            .cmp(&(!weights.is_cold[left.1 as usize]))
                    })
                    .then_with(|| left.0.cmp(&right.0))
            });
        }

        for &(source, destination, _weight) in jump_candidates.iter() {
            if following[source as usize] != NONE_BLOCK
                || destination == 0
                || destination == source
                || preceding[destination as usize] != NONE_BLOCK
                || chain_head(preceding, source) == destination
            {
                continue;
            }
            // A cold predecessor must not claim a warm join before its hot
            // predecessor, even when both jumps have the same edge weight.
            if weights.is_cold[source as usize] != weights.is_cold[destination as usize] {
                continue;
            }
            following[source as usize] = destination;
            preceding[destination as usize] = source;
        }
    }

    // Phase 3: Order chains — entry chain strictly first, then hot/warm traces greedily
    // by edge affinity from already-placed blocks, then cold chains strictly at the tail.
    let mut warm_heads: Vec<u32> = Vec::new();
    let mut cold_heads: Vec<u32> = Vec::new();
    for (root, &pred) in preceding.iter().enumerate().take(count).skip(1) {
        if pred == NONE_BLOCK {
            if weights.is_cold[root] {
                cold_heads.push(root as u32);
            } else {
                warm_heads.push(root as u32);
            }
        }
    }

    plan.order.clear();
    plan.order.reserve(count);
    visited.fill(false);
    let placed = &mut *visited;
    let emit_chain = |root: u32, order: &mut Vec<usize>, placed: &mut [bool]| {
        let mut current = root;
        while current != NONE_BLOCK {
            let block_index = current as usize;
            order.push(block_index);
            placed[block_index] = true;
            current = following[block_index];
        }
    };

    // Entry chain is always first (entry_block strictly at index 0).
    emit_chain(0, &mut plan.order, placed);

    // Greedily pick the next hot/warm chain with highest incoming affinity from placed blocks.
    if warm_heads.len() == 1 {
        emit_chain(warm_heads[0], &mut plan.order, placed);
    } else if warm_heads.len() > 1 {
        // Build flat CSR incoming-edge table lazily with zero-scratch in-place scatter.
        let mut incoming_offsets = vec![0u32; count + 1];
        for &(_source, destination) in jumps.iter() {
            let Some(next) = incoming_offsets[destination as usize].checked_add(1) else {
                set_identity(plan);
                return;
            };
            incoming_offsets[destination as usize] = next;
        }
        for &(_source, taken, fall) in conditionals.iter() {
            let Some(next_taken) = incoming_offsets[taken as usize].checked_add(1) else {
                set_identity(plan);
                return;
            };
            incoming_offsets[taken as usize] = next_taken;
            let Some(next_fall) = incoming_offsets[fall as usize].checked_add(1) else {
                set_identity(plan);
                return;
            };
            incoming_offsets[fall as usize] = next_fall;
        }
        let mut total_incoming_u32 = 0u32;
        for offset in &mut incoming_offsets[..count] {
            let Some(next) = total_incoming_u32.checked_add(*offset) else {
                set_identity(plan);
                return;
            };
            total_incoming_u32 = next;
            *offset = next;
        }
        incoming_offsets[count] = total_incoming_u32;
        let total_incoming = total_incoming_u32 as usize;
        let mut incoming_edges = vec![(0u32, 0u64); total_incoming];
        for &(source, taken, fall) in conditionals.iter().rev() {
            let fall_slot = incoming_offsets[fall as usize] - 1;
            incoming_offsets[fall as usize] = fall_slot;
            incoming_edges[fall_slot as usize] =
                (source, weights.edge_weight(source as usize, fall as usize));
            let taken_slot = incoming_offsets[taken as usize] - 1;
            incoming_offsets[taken as usize] = taken_slot;
            incoming_edges[taken_slot as usize] =
                (source, weights.edge_weight(source as usize, taken as usize));
        }
        for &(source, destination) in jumps.iter().rev() {
            let slot = incoming_offsets[destination as usize] - 1;
            incoming_offsets[destination as usize] = slot;
            incoming_edges[slot as usize] = (
                source,
                weights.edge_weight(source as usize, destination as usize),
            );
        }

        while warm_heads.len() > 1 {
            let last_placed = *plan.order.last().unwrap_or(&0) as u32;
            let mut best_position = 0usize;
            let mut best_key = (0u64, 0u64, u32::MAX);
            for (position, &head) in warm_heads.iter().enumerate() {
                let head_index = head as usize;
                let mut placed_affinity = 0u64;
                let mut from_last = 0u64;
                let start = incoming_offsets[head_index] as usize;
                let end = incoming_offsets[head_index + 1] as usize;
                for &(predecessor, weight) in &incoming_edges[start..end] {
                    if placed[predecessor as usize] {
                        placed_affinity = placed_affinity.saturating_add(weight);
                        if predecessor == last_placed {
                            from_last = from_last.saturating_add(weight);
                        }
                    }
                }
                let loop_bonus = if weights.in_loop[head_index] {
                    WEIGHT_HOT
                } else {
                    0
                };
                let score = placed_affinity
                    .saturating_add(from_last)
                    .saturating_add(loop_bonus);
                let key = (score, from_last, u32::MAX - head);
                if position == 0 || key > best_key {
                    best_key = key;
                    best_position = position;
                }
            }
            // Selection breaks ties strictly by unique `head`, so O(1) `swap_remove` is deterministic.
            let chosen = warm_heads.swap_remove(best_position);
            emit_chain(chosen, &mut plan.order, placed);
        }
        if let Some(last_head) = warm_heads.pop() {
            emit_chain(last_head, &mut plan.order, placed);
        }
    }

    // Sink all cold chains strictly to the tail of the function in deterministic order.
    for head in cold_heads {
        emit_chain(head, &mut plan.order, placed);
    }

    if plan.order.len() != count || plan.order.first() != Some(&0) {
        set_identity(plan);
    }
}

fn chain_head(preceding: &[u32], mut node: u32) -> u32 {
    while preceding[node as usize] != u32::MAX {
        node = preceding[node as usize];
    }
    node
}

/// Recycled layout buffers for [`PgoScratch::reorder_function_fragment`].
#[derive(Default)]
pub(crate) struct PgoScratch {
    weights: FunctionBranchWeights,
    plan: BlockLayoutPlan,
    order_scratch: BlockOrderScratch,
}

impl PgoScratch {
    pub(crate) fn retained_bytes(&self) -> usize {
        size_of::<Self>()
            + self.weights.buffer_bytes()
            + self.plan.order.capacity() * size_of::<usize>()
            + self.plan.flipped_conditionals.capacity()
            + self.order_scratch.buffer_bytes()
    }

    /// Reorder basic blocks of `fragment` in place using static priors or
    /// empirical PGO weights, reusing `self` buffers across functions.
    pub(crate) fn reorder_function_fragment<'controls>(
        &mut self,
        fragment: &mut FunctionFragment,
        epilogues: &mut Vec<FunctionAppliedFrameEpilogue>,
        architecture: Architecture,
        controls: &'controls EncodedControlIndex,
        profile: &PgoProfile,
    ) -> Result<ResolvedControls<'controls>, FunctionFragmentFrameApplicationError> {
        reorder_fragment_into(fragment, epilogues, architecture, controls, profile, self)
    }
}

fn reorder_fragment_into<'controls>(
    fragment: &mut FunctionFragment,
    epilogues: &mut Vec<FunctionAppliedFrameEpilogue>,
    architecture: Architecture,
    controls: &'controls EncodedControlIndex,
    profile: &PgoProfile,
    scratch: &mut PgoScratch,
) -> Result<ResolvedControls<'controls>, FunctionFragmentFrameApplicationError> {
    if fragment.blocks.len() <= 1
        || !matches!(architecture, Architecture::Aarch64 | Architecture::X86_64)
    {
        return Ok(ResolvedControls::unchanged(controls));
    }

    scratch.weights.analyze_into(fragment, profile);
    let can_flip = |block_idx: usize| -> bool {
        let Some(row) = fragment.blocks[block_idx].instructions.last() else {
            return false;
        };
        let Some(FunctionFragmentBranchEvidence::Conditional(cond)) = row.branch.as_deref() else {
            return false;
        };
        let Some(orig_forms) = controls.get(row.instruction) else {
            return false;
        };
        let flipped_pred = invert_predicate(cond.predicate);
        let Some(inverted) = invert_control_alternatives(architecture, orig_forms, flipped_pred)
        else {
            return false;
        };
        let mut flipped_alt = row.alternative;
        flipped_alt.family = family_for_predicate(flipped_pred);
        inverted.matching(flipped_alt, row.bytes.len()).is_some()
    };

    compute_block_order_into(
        fragment,
        &scratch.weights,
        can_flip,
        &mut scratch.plan,
        &mut scratch.order_scratch,
    );
    let order_changed = scratch
        .plan
        .order
        .iter()
        .enumerate()
        .any(|(new_idx, &old_idx)| new_idx != old_idx);
    let any_flipped = scratch
        .plan
        .flipped_conditionals
        .iter()
        .any(|&flipped| flipped);

    // Check if any jump elision state would change even if order is unchanged.
    let mut jump_elision_changed = false;
    if !order_changed && !any_flipped {
        for (block_index, block) in fragment.blocks.iter().enumerate() {
            let Some(row) = block.instructions.last() else {
                continue;
            };
            let Some(FunctionFragmentBranchEvidence::Jump(jump)) = row.branch.as_deref() else {
                continue;
            };
            let next_block = fragment
                .blocks
                .get(block_index + 1)
                .map(|block| block.block);
            let should_elide = next_block == Some(jump.target_block);
            if should_elide != row.bytes.is_empty() {
                jump_elision_changed = true;
                break;
            }
        }
        if !jump_elision_changed {
            return Ok(ResolvedControls::unchanged(controls));
        }
    }

    // 1. Apply conditional branch flips and collect inverted control-alternative overrides.
    let mut control_overrides: Vec<(SelectedInstructionId, EncodedControlAlternatives)> =
        Vec::new();
    for (orig_idx, &flipped) in scratch.plan.flipped_conditionals.iter().enumerate() {
        if !flipped {
            continue;
        }
        let row = fragment.blocks[orig_idx]
            .instructions
            .last_mut()
            .ok_or(FunctionFragmentFrameApplicationError::ArtifactMismatch)?;
        let Some(FunctionFragmentBranchEvidence::Conditional(cond)) =
            row.branch.as_mut().map(std::sync::Arc::make_mut)
        else {
            return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
        };
        let orig_forms = controls
            .get(row.instruction)
            .ok_or(FunctionFragmentFrameApplicationError::ArtifactMismatch)?;
        let flipped_pred = invert_predicate(cond.predicate);
        let inverted_forms = invert_control_alternatives(architecture, orig_forms, flipped_pred)
            .ok_or(FunctionFragmentFrameApplicationError::ArtifactMismatch)?;

        cond.predicate = flipped_pred;
        std::mem::swap(&mut cond.when_taken_edge, &mut cond.when_fallthrough_edge);
        std::mem::swap(&mut cond.when_taken_block, &mut cond.when_fallthrough_block);
        std::mem::swap(
            &mut cond.when_taken_offset,
            &mut cond.when_fallthrough_offset,
        );
        row.alternative.family = family_for_predicate(flipped_pred);
        let template = inverted_forms
            .matching(row.alternative, row.bytes.len())
            .ok_or(FunctionFragmentFrameApplicationError::ArtifactMismatch)?;
        row.bytes = template.bytes.clone().into();
        control_overrides.push((row.instruction, inverted_forms));
    }

    let resolved_controls = ResolvedControls::with_overrides(controls, control_overrides);

    // 2. Permute blocks according to `plan.order` (entry block stays at index 0).
    if order_changed {
        let mut old_blocks: Vec<Option<_>> = fragment.blocks.drain(..).map(Some).collect();
        let mut new_blocks = Vec::with_capacity(old_blocks.len());
        for &old_idx in &scratch.plan.order {
            let block = old_blocks[old_idx]
                .take()
                .ok_or(FunctionFragmentFrameApplicationError::ArtifactMismatch)?;
            new_blocks.push(block);
        }
        fragment.blocks = new_blocks;
    }

    // 3. Update unconditional jump elision/un-elision for the new block adjacency.
    scratch.order_scratch.block_ids.clear();
    scratch
        .order_scratch
        .block_ids
        .extend(fragment.blocks.iter().map(|block| block.block));
    let block_ids = &scratch.order_scratch.block_ids;
    for (block_index, block) in fragment.blocks.iter_mut().enumerate() {
        let Some(row) = block.instructions.last_mut() else {
            continue;
        };
        let Some(FunctionFragmentBranchEvidence::Jump(jump)) = row.branch.as_deref() else {
            continue;
        };
        let next_block = block_ids.get(block_index + 1).copied();
        let form = resolved_controls
            .get(row.instruction)
            .ok_or(FunctionFragmentFrameApplicationError::ArtifactMismatch)?;
        if next_block == Some(jump.target_block) {
            row.alternative = form.baseline.alternative;
            row.bytes.clear();
        } else if row.bytes.is_empty() {
            row.alternative = form.baseline.alternative;
            row.bytes = form.baseline.bytes.clone().into();
        }
    }

    // 4. Rebuild `fragment.bytes`, block/instruction offsets, shifted fixups, and reordered epilogues.
    rebuild_reordered_fragment(fragment, epilogues)?;

    Ok(resolved_controls)
}

/// Reorder basic blocks of `fragment` in place using PGO hot/cold layout,
/// flipping conditional branches and eliding/un-eliding jumps as needed, and
/// returning `ResolvedControls` with any inverted conditional branch templates.
#[cfg(test)]
pub(crate) fn reorder_function_fragment<'controls>(
    fragment: &mut FunctionFragment,
    epilogues: &mut Vec<FunctionAppliedFrameEpilogue>,
    architecture: Architecture,
    controls: &'controls EncodedControlIndex,
    profile: &PgoProfile,
) -> Result<ResolvedControls<'controls>, FunctionFragmentFrameApplicationError> {
    PgoScratch::default().reorder_function_fragment(
        fragment,
        epilogues,
        architecture,
        controls,
        profile,
    )
}

/// Deterministic replay of `PgoScratch::reorder_function_fragment` on an
/// unframed source `FunctionFragment` for `FixedFrameCorrespondence` validation.
pub(crate) fn replay_reordered_source<'controls>(
    source: &FunctionFragment,
    architecture: Architecture,
    controls: &'controls EncodedControlIndex,
    profile: &PgoProfile,
) -> Result<(FunctionFragment, ResolvedControls<'controls>), FunctionFragmentFrameApplicationError>
{
    let mut reordered = source.clone();
    let mut epilogues = Vec::new();
    let resolved_controls = PgoScratch::default().reorder_function_fragment(
        &mut reordered,
        &mut epilogues,
        architecture,
        controls,
        profile,
    )?;
    Ok((reordered, resolved_controls))
}

fn rebuild_reordered_fragment(
    fragment: &mut FunctionFragment,
    epilogues: &mut Vec<FunctionAppliedFrameEpilogue>,
) -> Result<(), FunctionFragmentFrameApplicationError> {
    let old_bytes = std::mem::take(&mut fragment.bytes);
    // Entry block is always at index 0, so its original offset is the prologue length.
    let prologue_len = fragment
        .blocks
        .first()
        .map_or(old_bytes.len() as u64, |block| block.offset);
    let prologue_end = usize::try_from(prologue_len)
        .map_err(|_| FunctionFragmentFrameApplicationError::OffsetOverflow)?;
    let prologue = old_bytes
        .get(..prologue_end)
        .ok_or(FunctionFragmentFrameApplicationError::ArtifactMismatch)?;

    // Index old epilogues by `(block, return_instruction)` so they follow their reordered blocks.
    let mut old_epilogues: Vec<(
        (SelectedBlockId, SelectedInstructionId),
        Option<FunctionAppliedFrameEpilogue>,
    )> = epilogues
        .drain(..)
        .map(|ep| ((ep.block, ep.return_instruction), Some(ep)))
        .collect();
    if old_epilogues.len() > 1 {
        if !old_epilogues.is_sorted_by_key(|&(key, _)| key) {
            old_epilogues.sort_unstable_by_key(|&(key, _)| key);
        }
        if old_epilogues.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
        }
    }

    let mut new_bytes = Vec::with_capacity(old_bytes.len());
    new_bytes.extend_from_slice(prologue);
    let mut new_epilogues = Vec::with_capacity(old_epilogues.len());
    let mut matched_epilogues = 0usize;

    for block in &mut fragment.blocks {
        let block_start = new_bytes.len() as u64;
        for row in &mut block.instructions {
            if !old_epilogues.is_empty()
                && let Ok(position) = old_epilogues
                    .binary_search_by_key(&(block.block, row.instruction), |&(key, _)| key)
                && let Some(mut epilogue) = old_epilogues[position].1.take()
            {
                matched_epilogues += 1;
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
                new_epilogues.push(epilogue);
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

    if matched_epilogues != old_epilogues.len() {
        return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
    }

    *epilogues = new_epilogues;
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
mod tests;
