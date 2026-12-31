// Computes per-function `FunctionAllocationLegality`, with incremental reuse of
// unchanged virtual registers from a prior live-range snapshot.

use register_model::{ValidatedPhysicalRegisterModel, ValidatedRegisterReservationProfile};

use super::{
    early_clobbers, fixed_views, live_points,
    view_candidates::{CandidateViews, CandidateViewsScratch},
};
use crate::{AllocationLegalityError, ValidatedAllocatorAvailability};
use register_homes::{
    FunctionAllocationLegality, LegalitySpanSlice, VirtualLegalitySpan,
    VirtualRegisterAllocationLegality,
};
use selected_instructions::{FunctionLiveRanges, LiveRangePoint};

#[inline]
fn shift_point(point: LiveRangePoint, delta: i64) -> Option<LiveRangePoint> {
    let shifted = i64::from(point.0).checked_add(delta)?;
    u32::try_from(shifted).ok().map(LiveRangePoint)
}

#[derive(Default)]
struct BlockDeltaPlan {
    block_id_to_idx: Vec<u32>,
    block_delta: Vec<i64>,
    block_unchanged: Vec<bool>,
}

impl BlockDeltaPlan {
    fn build(
        &mut self,
        prev_ranges: &FunctionLiveRanges,
        curr_ranges: &FunctionLiveRanges,
    ) -> bool {
        let block_count = curr_ranges.block_domains.len();
        if block_count == 0 || prev_ranges.block_domains.len() != block_count {
            return false;
        }
        let mut max_block_id = 0usize;
        for (prev_dom, curr_dom) in prev_ranges
            .block_domains
            .iter()
            .zip(&curr_ranges.block_domains)
        {
            if prev_dom.block != curr_dom.block || prev_dom.source_block != curr_dom.source_block {
                return false;
            }
            max_block_id = max_block_id.max(curr_dom.block.0 as usize);
        }
        self.block_id_to_idx.clear();
        self.block_id_to_idx.resize(max_block_id + 1, u32::MAX);
        self.block_delta.clear();
        self.block_delta.reserve(block_count);
        self.block_unchanged.clear();
        self.block_unchanged.reserve(block_count);
        let mut any_unchanged = false;
        for (idx, (prev_dom, curr_dom)) in prev_ranges
            .block_domains
            .iter()
            .zip(&curr_ranges.block_domains)
            .enumerate()
        {
            let prev_len = prev_dom.end.0.saturating_sub(prev_dom.start.0);
            let curr_len = curr_dom.end.0.saturating_sub(curr_dom.start.0);
            let delta = i64::from(curr_dom.start.0) - i64::from(prev_dom.start.0);
            let same_len = prev_len == curr_len;
            self.block_id_to_idx[curr_dom.block.0 as usize] = idx as u32;
            self.block_delta.push(delta);
            self.block_unchanged.push(same_len);
            any_unchanged |= same_len;
        }
        if !any_unchanged {
            return false;
        }

        // Verify architectural units per block: any unit whose fragments, actions, or
        // edge connectors differ modulo `block_delta` marks the touched block dirty.
        let mut mark_block_dirty = |block: selected_instructions::SelectedBlockId| {
            if let Some(&idx) = self.block_id_to_idx.get(block.0 as usize)
                && idx != u32::MAX
            {
                self.block_unchanged[idx as usize] = false;
            }
        };
        let mut prev_idx = 0usize;
        let mut curr_idx = 0usize;
        while prev_idx < prev_ranges.architectural_units.len()
            && curr_idx < curr_ranges.architectural_units.len()
        {
            let left = &prev_ranges.architectural_units[prev_idx];
            let right = &curr_ranges.architectural_units[curr_idx];
            match left.unit.cmp(&right.unit) {
                std::cmp::Ordering::Equal => {
                    let left_frags = prev_ranges.arch_fragments(left);
                    let right_frags = curr_ranges.arch_fragments(right);
                    let mut fi = 0usize;
                    let mut fj = 0usize;
                    while fi < left_frags.len() && fj < right_frags.len() {
                        let a = left_frags[fi];
                        let b = right_frags[fj];
                        let idx_a = self
                            .block_id_to_idx
                            .get(a.block.0 as usize)
                            .copied()
                            .unwrap_or(u32::MAX);
                        let idx_b = self
                            .block_id_to_idx
                            .get(b.block.0 as usize)
                            .copied()
                            .unwrap_or(u32::MAX);
                        if idx_a == u32::MAX || idx_b == u32::MAX {
                            return false;
                        }
                        match idx_a.cmp(&idx_b) {
                            std::cmp::Ordering::Equal => {
                                let delta = self.block_delta[idx_a as usize];
                                if shift_point(a.start, delta) != Some(b.start)
                                    || shift_point(a.end, delta) != Some(b.end)
                                {
                                    mark_block_dirty(a.block);
                                }
                                fi += 1;
                                fj += 1;
                            }
                            std::cmp::Ordering::Less => {
                                mark_block_dirty(a.block);
                                fi += 1;
                            }
                            std::cmp::Ordering::Greater => {
                                mark_block_dirty(b.block);
                                fj += 1;
                            }
                        }
                    }
                    for extra in &left_frags[fi..] {
                        mark_block_dirty(extra.block);
                    }
                    for extra in &right_frags[fj..] {
                        mark_block_dirty(extra.block);
                    }

                    let left_acts = prev_ranges.arch_actions(left);
                    let right_acts = curr_ranges.arch_actions(right);
                    let mut ai = 0usize;
                    let mut aj = 0usize;
                    while ai < left_acts.len() && aj < right_acts.len() {
                        let a = &left_acts[ai];
                        let b = &right_acts[aj];
                        let idx_a = self
                            .block_id_to_idx
                            .get(a.block.0 as usize)
                            .copied()
                            .unwrap_or(u32::MAX);
                        let idx_b = self
                            .block_id_to_idx
                            .get(b.block.0 as usize)
                            .copied()
                            .unwrap_or(u32::MAX);
                        if idx_a == u32::MAX || idx_b == u32::MAX {
                            return false;
                        }
                        match idx_a.cmp(&idx_b) {
                            std::cmp::Ordering::Equal => {
                                let delta = self.block_delta[idx_a as usize];
                                if a.instruction != b.instruction
                                    || a.kind != b.kind
                                    || shift_point(a.point, delta) != Some(b.point)
                                {
                                    mark_block_dirty(a.block);
                                }
                                ai += 1;
                                aj += 1;
                            }
                            std::cmp::Ordering::Less => {
                                mark_block_dirty(a.block);
                                ai += 1;
                            }
                            std::cmp::Ordering::Greater => {
                                mark_block_dirty(b.block);
                                aj += 1;
                            }
                        }
                    }
                    for extra in &left_acts[ai..] {
                        mark_block_dirty(extra.block);
                    }
                    for extra in &right_acts[aj..] {
                        mark_block_dirty(extra.block);
                    }

                    let left_edges = prev_ranges.arch_edge_connectors(left);
                    let right_edges = curr_ranges.arch_edge_connectors(right);
                    if left_edges != right_edges {
                        for edge in left_edges {
                            mark_block_dirty(edge.source);
                            mark_block_dirty(edge.target);
                        }
                        for edge in right_edges {
                            mark_block_dirty(edge.source);
                            mark_block_dirty(edge.target);
                        }
                    }

                    prev_idx += 1;
                    curr_idx += 1;
                }
                std::cmp::Ordering::Less => {
                    for frag in prev_ranges.arch_fragments(left) {
                        mark_block_dirty(frag.block);
                    }
                    for act in prev_ranges.arch_actions(left) {
                        mark_block_dirty(act.block);
                    }
                    for edge in prev_ranges.arch_edge_connectors(left) {
                        mark_block_dirty(edge.source);
                        mark_block_dirty(edge.target);
                    }
                    prev_idx += 1;
                }
                std::cmp::Ordering::Greater => {
                    for frag in curr_ranges.arch_fragments(right) {
                        mark_block_dirty(frag.block);
                    }
                    for act in curr_ranges.arch_actions(right) {
                        mark_block_dirty(act.block);
                    }
                    for edge in curr_ranges.arch_edge_connectors(right) {
                        mark_block_dirty(edge.source);
                        mark_block_dirty(edge.target);
                    }
                    curr_idx += 1;
                }
            }
        }
        for left in &prev_ranges.architectural_units[prev_idx..] {
            for frag in prev_ranges.arch_fragments(left) {
                mark_block_dirty(frag.block);
            }
            for act in prev_ranges.arch_actions(left) {
                mark_block_dirty(act.block);
            }
            for edge in prev_ranges.arch_edge_connectors(left) {
                mark_block_dirty(edge.source);
                mark_block_dirty(edge.target);
            }
        }
        for right in &curr_ranges.architectural_units[curr_idx..] {
            for frag in curr_ranges.arch_fragments(right) {
                mark_block_dirty(frag.block);
            }
            for act in curr_ranges.arch_actions(right) {
                mark_block_dirty(act.block);
            }
            for edge in curr_ranges.arch_edge_connectors(right) {
                mark_block_dirty(edge.source);
                mark_block_dirty(edge.target);
            }
        }
        self.block_unchanged.iter().any(|&flag| flag)
    }

    #[inline]
    fn unchanged_delta(&self, block: selected_instructions::SelectedBlockId) -> Option<i64> {
        let idx = *self.block_id_to_idx.get(block.0 as usize)?;
        if idx == u32::MAX || !self.block_unchanged[idx as usize] {
            return None;
        }
        Some(self.block_delta[idx as usize])
    }

    fn fragments_match_shifted(
        &self,
        prev_frags: &[selected_instructions::LiveRangeFragment],
        curr_frags: &[selected_instructions::LiveRangeFragment],
    ) -> bool {
        if prev_frags.len() != curr_frags.len() {
            return false;
        }
        prev_frags.iter().zip(curr_frags).all(|(a, b)| {
            if a.block != b.block {
                return false;
            }
            let Some(delta) = self.unchanged_delta(a.block) else {
                return false;
            };
            shift_point(a.start, delta) == Some(b.start) && shift_point(a.end, delta) == Some(b.end)
        })
    }

    fn occurrences_match_shifted(
        &self,
        prev_occs: &[selected_instructions::VirtualOccurrence],
        curr_occs: &[selected_instructions::VirtualOccurrence],
        prev_frags: &[selected_instructions::LiveRangeFragment],
    ) -> bool {
        if prev_occs.len() != curr_occs.len() {
            return false;
        }
        let mut frag_cursor = 0usize;
        prev_occs.iter().zip(curr_occs).all(|(prev_occ, curr_occ)| {
            if prev_occ.access != curr_occ.access {
                return false;
            }
            if prev_occ.access == register_model::RegisterOperandAccess::Use {
                return true;
            }
            while frag_cursor < prev_frags.len() && prev_frags[frag_cursor].end <= prev_occ.point {
                frag_cursor += 1;
            }
            let frag = if frag_cursor < prev_frags.len()
                && prev_frags[frag_cursor].start <= prev_occ.point
                && prev_occ.point < prev_frags[frag_cursor].end
            {
                &prev_frags[frag_cursor]
            } else {
                let Some(found) = prev_frags
                    .iter()
                    .find(|frag| frag.start <= prev_occ.point && prev_occ.point < frag.end)
                else {
                    return false;
                };
                found
            };
            let Some(delta) = self.unchanged_delta(frag.block) else {
                return false;
            };
            shift_point(prev_occ.point, delta) == Some(curr_occ.point)
        })
    }
}

/// Caller-owned reusable workspace for `compute_reusing_with_scratch`.
#[derive(Default)]
pub struct LegalityScratch {
    retained_availability_identity: Option<register_homes::AllocatorAvailabilityIdentity>,
    views_by_bank: Vec<[Option<CandidateViewsScratch>; 2]>,
    write_points: Vec<LiveRangePoint>,
    boundaries: Vec<LiveRangePoint>,
    early_counts: Vec<usize>,
    early_offsets: Vec<usize>,
    early_item_indices: Vec<usize>,
    prev_to_curr_candidates: Vec<u32>,
    block_plan: BlockDeltaPlan,
}
impl LegalityScratch {
    pub(crate) fn buffer_bytes(&self) -> usize {
        self.views_by_bank.capacity() * size_of::<[Option<CandidateViewsScratch>; 2]>()
            + self.write_points.capacity() * size_of::<LiveRangePoint>()
            + self.boundaries.capacity() * size_of::<LiveRangePoint>()
            + self.early_counts.capacity() * size_of::<usize>()
            + self.early_offsets.capacity() * size_of::<usize>()
            + self.early_item_indices.capacity() * size_of::<usize>()
            + self.prev_to_curr_candidates.capacity() * size_of::<u32>()
    }
}

impl LegalityScratch {
    fn store_views(
        &mut self,
        class_index: usize,
        allow_vl_index: usize,
        recycled: CandidateViewsScratch,
    ) {
        if let Some(pair) = self.views_by_bank.get_mut(class_index) {
            pair[allow_vl_index] = Some(recycled);
        }
    }
}

pub(crate) struct FunctionLegalityInputs<'a> {
    pub(crate) function_index: usize,
    pub(crate) function: &'a FunctionLiveRanges,
    pub(crate) blocks: &'a selected_instructions::SelectedBlocks,
    pub(crate) evex_eligible: &'a [bool],
    pub(crate) availability: &'a ValidatedAllocatorAvailability,
    pub(crate) physical: &'a ValidatedPhysicalRegisterModel,
    pub(crate) reservations: &'a ValidatedRegisterReservationProfile,
    pub(crate) previous: Option<(&'a FunctionLiveRanges, &'a FunctionAllocationLegality)>,
}

impl LegalityScratch {
    pub(crate) fn compute_function(
        &mut self,
        inputs: FunctionLegalityInputs<'_>,
    ) -> Result<FunctionAllocationLegality, AllocationLegalityError> {
        let scratch = self;
        let FunctionLegalityInputs {
            function_index,
            function,
            blocks,
            evex_eligible,
            availability,
            physical,
            reservations,
            previous,
        } = inputs;
        let availability_identity = availability.receipt().identity();
        if scratch.retained_availability_identity != Some(availability_identity) {
            for pair in &mut scratch.views_by_bank {
                for entry in pair.iter_mut().flatten() {
                    entry.clear_mask_views();
                }
            }
            scratch
                .views_by_bank
                .resize_with(availability.classes.len(), || [None, None]);
            scratch.retained_availability_identity = Some(availability_identity);
        } else if scratch.views_by_bank.len() < availability.classes.len() {
            scratch
                .views_by_bank
                .resize_with(availability.classes.len(), || [None, None]);
        }
        // Reuse is only sound when the machine/register-count shape matches and
        // every fragment/action/edge-connector for a register's blocks matches
        // modulo its block's start-point delta.
        let reuse_state = previous.and_then(|(prev_ranges, prev_legality)| {
            if prev_ranges.machine != function.machine
                || prev_legality.machine != function.machine
                || prev_ranges.virtual_registers.len() != prev_legality.virtual_registers.len()
            {
                return None;
            }
            if !scratch.block_plan.build(prev_ranges, function) {
                return None;
            }
            scratch.prev_to_curr_candidates.clear();
            scratch
                .prev_to_curr_candidates
                .resize(prev_legality.candidate_sets.len(), u32::MAX);
            Some((prev_ranges, prev_legality))
        });
        // Allocate boundary cells only on the first unreused register of a class.
        let mut banks: Vec<[Option<CandidateViews<'_>>; 2]> = Vec::new();
        // Group early-clobber constraints by `def_virtual_register` into a flat CSR
        // table (`early_offsets` / `early_item_indices`) without heap allocation per function.
        scratch.early_offsets.clear();
        scratch.early_item_indices.clear();
        if !function.early_clobbers.is_empty() {
            let max_early_register = function
                .early_clobbers
                .iter()
                .map(|early| early.def_virtual_register.0 as usize)
                .max()
                .unwrap_or(0);
            let register_slots = max_early_register + 1;
            scratch.early_counts.clear();
            scratch.early_counts.resize(register_slots, 0);
            for early in &function.early_clobbers {
                scratch.early_counts[early.def_virtual_register.0 as usize] += 1;
            }
            scratch.early_offsets.reserve(register_slots + 1);
            let mut total = 0usize;
            scratch.early_offsets.push(0);
            for &count in &scratch.early_counts {
                total += count;
                scratch.early_offsets.push(total);
            }
            scratch.early_item_indices.resize(total, 0);
            scratch
                .early_counts
                .copy_from_slice(&scratch.early_offsets[..register_slots]);
            for (item_idx, early) in function.early_clobbers.iter().enumerate() {
                let reg_slot = early.def_virtual_register.0 as usize;
                let cursor = scratch.early_counts[reg_slot];
                scratch.early_item_indices[cursor] = item_idx;
                scratch.early_counts[reg_slot] = cursor + 1;
            }
        }
        // The after-point of a direct call can lose every view to ABI clobbers.
        // Retain that exact point for bottom-up IPRA. No view is admitted here.
        let after_direct_call = |block: selected_instructions::SelectedBlockId,
                                 point: LiveRangePoint| {
            let index = block.0 as usize;
            let Some(selected) = blocks.get(index).filter(|row| row.id == block) else {
                return false;
            };
            let Some(domain) = function
                .block_domains
                .get(index)
                .filter(|domain| domain.block == block)
            else {
                return false;
            };
            let Some(offset) = point.0.checked_sub(domain.start.0) else {
                return false;
            };
            offset % 2 == 1
                && selected
                    .instructions
                    .get((offset / 2) as usize)
                    .is_some_and(|instruction| instruction.kind.machine_callee().is_some())
        };
        let mut early_scratch: Vec<&selected_instructions::EarlyClobberConstraint> = Vec::new();
        let mut spans_local: Vec<VirtualLegalitySpan> = Vec::with_capacity(
            function
                .virtual_fragments
                .len()
                .max(function.virtual_registers.len()),
        );
        let spans_buf = &mut spans_local;
        let mut candidate_sets: Vec<std::sync::Arc<[register_model::RegisterViewId]>> = Vec::new();
        let mut point_count = 0usize;
        let mut candidate_count = 0usize;
        let mut entry_transition_count = 0usize;
        let overflow = || AllocationLegalityError::PointOverflow {
            function: function_index,
        };
        let result = (|| -> Result<FunctionAllocationLegality, AllocationLegalityError> {
            let mut virtual_registers = Vec::with_capacity(function.virtual_registers.len());
            for (reg_index, register) in function.virtual_registers.iter().enumerate() {
                let class_index = usize::from(register.class.0);
                let prepared = availability.classes.get(class_index).ok_or(
                    AllocationLegalityError::UnknownClass {
                        function: function_index,
                        register: register.virtual_register.0,
                        class: register.class.0,
                    },
                )?;
                let allow_vl = prepared.requires_vl_check()
                    && evex_eligible
                        .get(register.virtual_register.0 as usize)
                        .copied()
                        .unwrap_or(false);
                let occurrences = function.occurrences(register);
                let fixed_constraints = function.fixed_constraints(register);
                let fragments = function.fragments(register);
                let early_reg_slot = register.virtual_register.0 as usize;
                let has_early = early_reg_slot + 1 < scratch.early_offsets.len()
                    && scratch.early_offsets[early_reg_slot]
                        < scratch.early_offsets[early_reg_slot + 1];
                if let Some((prev_ranges, prev_legality)) = reuse_state
                    && !prepared.requires_vl_check()
                    && !has_early
                    && let Some(prev_reg) = prev_ranges.virtual_registers.get(reg_index)
                    && let Some(prev_leg) = prev_legality.virtual_registers.get(reg_index)
                    && prev_leg.early_clobber_points.is_empty()
                    && prev_reg.virtual_register == register.virtual_register
                    && prev_reg.class == register.class
                    && prev_leg.virtual_register == register.virtual_register
                    && prev_leg.class == register.class
                    && prev_legality
                        .spans(prev_leg)
                        .iter()
                        .all(|span| !prev_legality.span_candidates(span).is_empty())
                    && {
                        let prev_frags = prev_ranges.fragments(prev_reg);
                        let prev_fixed = prev_ranges.fixed_constraints(prev_reg);
                        let prev_occs = prev_ranges.occurrences(prev_reg);
                        let exact_fixed_match = prev_fixed.len() == fixed_constraints.len()
                            && prev_fixed.iter().zip(fixed_constraints).all(|(a, b)| {
                                use selected_instructions::VirtualFixedConstraintSite as Site;
                                if a.view != b.view {
                                    return false;
                                }
                                match (a.site, b.site) {
                                    (Site::Entry, Site::Entry) => true,
                                    (
                                        Site::Operand {
                                            point: pta,
                                            instruction: ia,
                                            operand: oa,
                                            access: aa,
                                            ..
                                        },
                                        Site::Operand {
                                            point: ptb,
                                            instruction: ib,
                                            operand: ob,
                                            access: ab,
                                            ..
                                        },
                                    ) => {
                                        if ia != ib || oa != ob || aa != ab {
                                            return false;
                                        }
                                        prev_frags
                                            .iter()
                                            .find(|frag| frag.start <= pta && pta < frag.end)
                                            .and_then(|frag| {
                                                scratch.block_plan.unchanged_delta(frag.block)
                                            })
                                            .is_some_and(|delta| {
                                                shift_point(pta, delta) == Some(ptb)
                                            })
                                    }
                                    (Site::Entry, Site::Operand { .. })
                                    | (Site::Operand { .. }, Site::Entry) => false,
                                }
                            });
                        scratch
                            .block_plan
                            .fragments_match_shifted(prev_frags, fragments)
                            && exact_fixed_match
                            && scratch.block_plan.occurrences_match_shifted(
                                prev_occs,
                                occurrences,
                                prev_frags,
                            )
                    }
                {
                    let start = spans_buf.len();
                    let mut all_shifted = true;
                    for span in prev_legality.spans(prev_leg) {
                        let Some(delta) = scratch.block_plan.unchanged_delta(span.block) else {
                            all_shifted = false;
                            break;
                        };
                        let (Some(new_start), Some(new_end)) =
                            (shift_point(span.start, delta), shift_point(span.end, delta))
                        else {
                            all_shifted = false;
                            break;
                        };
                        let prev_cid = span.candidates_id as usize;
                        let mapped = scratch.prev_to_curr_candidates[prev_cid];
                        let candidates_id = if mapped != u32::MAX {
                            mapped
                        } else {
                            let interned = FunctionAllocationLegality::intern_candidate_set(
                                &mut candidate_sets,
                                prev_legality.span_candidates_arc(span),
                            );
                            scratch.prev_to_curr_candidates[prev_cid] = interned;
                            interned
                        };
                        spans_buf.push(VirtualLegalitySpan {
                            block: span.block,
                            start: new_start,
                            end: new_end,
                            candidates_id,
                        });
                    }
                    if all_shifted {
                        let entry_transitions = fixed_views::entry_transitions(fixed_constraints);
                        entry_transition_count = entry_transition_count
                            .checked_add(entry_transitions.len())
                            .ok_or_else(overflow)?;
                        for span in &spans_buf[start..] {
                            let width = usize::try_from(span.end.0 - span.start.0)
                                .map_err(|_| overflow())?;
                            point_count = point_count.checked_add(width).ok_or_else(overflow)?;
                            let candidates = width
                                .checked_mul(candidate_sets[span.candidates_id as usize].len())
                                .ok_or_else(overflow)?;
                            candidate_count = candidate_count
                                .checked_add(candidates)
                                .ok_or_else(overflow)?;
                        }
                        virtual_registers.push(VirtualRegisterAllocationLegality {
                            virtual_register: prev_leg.virtual_register,
                            class: prev_leg.class,
                            spans: LegalitySpanSlice::from_parts(start, spans_buf.len() - start),
                            early_clobber_points: Vec::new(),
                            entry_transitions,
                        });
                        continue;
                    }
                    spans_buf.truncate(start);
                }
                let available = availability.unconstrained_views(register.class).ok_or(
                    AllocationLegalityError::UnknownClass {
                        function: function_index,
                        register: register.virtual_register.0,
                        class: register.class.0,
                    },
                )?;
                let entry_point = fragments
                    .first()
                    .map(|fragment| (fragment.block, fragment.start));
                if banks.is_empty() {
                    banks.resize_with(availability.classes.len(), || [None, None]);
                }
                let allow_vl_index = usize::from(allow_vl);
                let candidates = banks[class_index][allow_vl_index].get_or_insert_with(|| {
                    let recycled = scratch.views_by_bank[class_index][allow_vl_index]
                        .take()
                        .unwrap_or_default();
                    CandidateViews::new_reusing(
                        function,
                        prepared.get(allow_vl),
                        physical,
                        reservations,
                        recycled,
                    )
                });
                let spans = live_points::compute(
                    live_points::LivePointInputs {
                        function_index,
                        register,
                        occurrences,
                        fixed_constraints,
                        fragments,
                        available,
                        entry_point,
                    },
                    candidates,
                    &after_direct_call,
                    &mut scratch.write_points,
                    &mut scratch.boundaries,
                    spans_buf,
                    &mut candidate_sets,
                )?;
                let early_slice = if has_early {
                    early_scratch.clear();
                    let range = scratch.early_offsets[early_reg_slot]
                        ..scratch.early_offsets[early_reg_slot + 1];
                    for &item_idx in &scratch.early_item_indices[range] {
                        early_scratch.push(&function.early_clobbers[item_idx]);
                    }
                    early_scratch.as_slice()
                } else {
                    &[]
                };
                let early_clobber_points = early_clobbers::compute(
                    function_index,
                    early_slice,
                    register,
                    fixed_constraints,
                    candidates,
                )?;
                let entry_transitions = fixed_views::entry_transitions(fixed_constraints);
                entry_transition_count = entry_transition_count
                    .checked_add(entry_transitions.len())
                    .ok_or_else(overflow)?;
                for span in &spans_buf[spans.as_range()] {
                    let width =
                        usize::try_from(span.end.0 - span.start.0).map_err(|_| overflow())?;
                    point_count = point_count.checked_add(width).ok_or_else(overflow)?;
                    let candidates = width
                        .checked_mul(candidate_sets[span.candidates_id as usize].len())
                        .ok_or_else(overflow)?;
                    candidate_count = candidate_count
                        .checked_add(candidates)
                        .ok_or_else(overflow)?;
                }
                virtual_registers.push(VirtualRegisterAllocationLegality {
                    virtual_register: register.virtual_register,
                    class: register.class,
                    spans,
                    early_clobber_points,
                    entry_transitions,
                });
            }
            Ok(FunctionAllocationLegality {
                machine: function.machine,
                virtual_registers,
                spans: spans_buf.as_slice().into(),
                candidate_sets,
            })
        })();
        for (class_index, pair) in banks.into_iter().enumerate() {
            for (allow_vl_index, slot) in pair.into_iter().enumerate() {
                if let Some(candidate_views) = slot {
                    scratch.store_views(
                        class_index,
                        allow_vl_index,
                        candidate_views.into_scratch(),
                    );
                }
            }
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::{FunctionLegalityInputs, LegalityScratch};
    use crate::materialize_allocator_availability;
    use register_environment::baseline_target_register_environment;
    use register_homes::AllocatorAvailabilityPolicy;
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        ArchitecturalUnitLiveRange, BlockPointDomain, FunctionLiveRanges, LiveRangeFragment,
        LiveRangePoint, LivenessPosition, SelectedBlockId, SelectedInstructionId, VirtualLiveRange,
        VirtualOccurrence, VirtualRegisterId,
    };
    use semantic_vocabulary::{BlockId, MachineId};
    use target::NativeTarget;

    #[test]
    fn compute_reusing_recomputes_when_write_occurrence_changes_with_extra_write_units() {
        let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let availability = materialize_allocator_availability(
            env.identity(),
            env.target(),
            env.physical(),
            env.constraints(),
            env.reservations(),
            &env.allocation_constraint_keys(),
            AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1,
        )
        .unwrap();
        let model = env.physical().model();
        let reserved = env.reservations().reserved_units();

        // Pick any allocatable class + view that has an extra write-only unit
        // (e.g., x86-64 32-bit GPR writing the upper half of its 64-bit register
        // or 128-bit XMM writing the upper half of its YMM register).
        let (class_id, target_view_id, extra_write_unit) = model
            .classes
            .iter()
            .find_map(|class| {
                let unconstrained = availability.unconstrained_views(class.id)?;
                class.views.iter().find_map(|&view_id| {
                    if unconstrained.binary_search(&view_id).is_err() {
                        return None;
                    }
                    let view = model.view(view_id)?;
                    if !view.allocatable
                        || view
                            .units
                            .iter()
                            .chain(&view.write_units)
                            .any(|u| reserved.binary_search(u).is_ok())
                    {
                        return None;
                    }
                    let extra = view
                        .write_units
                        .iter()
                        .copied()
                        .find(|u| !view.units.contains(u))?;
                    Some((class.id, view_id, extra))
                })
            })
            .expect("x86-64 register model has a class with extra write units");

        let make_ranges = |access: RegisterOperandAccess| FunctionLiveRanges {
            machine: MachineId::new(1).unwrap(),
            block_domains: vec![BlockPointDomain {
                block: SelectedBlockId(0),
                source_block: BlockId::new(1).unwrap(),
                start: LiveRangePoint(0),
                end: LiveRangePoint(6),
            }]
            .into(),
            virtual_registers: vec![VirtualLiveRange {
                virtual_register: VirtualRegisterId(0),
                class: class_id,
                fragments: selected_instructions::LiveRangeSlice::from_parts(0, 1),
                edge_connectors: selected_instructions::LiveRangeSlice::EMPTY,
                occurrences: selected_instructions::LiveRangeSlice::from_parts(0, 1),
                fixed_constraints: selected_instructions::LiveRangeSlice::EMPTY,
            }],
            virtual_fragments: Box::new([LiveRangeFragment {
                block: SelectedBlockId(0),
                start: LiveRangePoint(0),
                end: LiveRangePoint(5),
            }]),
            virtual_edge_connectors: Box::new([]),
            virtual_occurrences: Box::new([VirtualOccurrence {
                position: LivenessPosition(1),
                instruction: SelectedInstructionId(1),
                operand: 0,
                point: LiveRangePoint(2),
                access,
            }]),
            virtual_fixed_constraints: Box::new([]),
            architectural_units: vec![ArchitecturalUnitLiveRange {
                unit: extra_write_unit,
                fragments: selected_instructions::LiveRangeSlice::from_parts(0, 1),
                edge_connectors: selected_instructions::LiveRangeSlice::EMPTY,
                actions: selected_instructions::LiveRangeSlice::EMPTY,
            }],
            arch_fragments: Box::new([LiveRangeFragment {
                block: SelectedBlockId(0),
                start: LiveRangePoint(2),
                end: LiveRangePoint(3),
            }]),
            arch_edge_connectors: Box::new([]),
            arch_actions: Box::new([]),
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities: Vec::new(),
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
            interference: Default::default(),
        };

        let empty_blocks = selected_instructions::SelectedBlocks::default();
        let mut scratch = LegalityScratch::default();
        let prev_ranges = make_ranges(RegisterOperandAccess::Use);
        let prev_legality = scratch
            .compute_function(FunctionLegalityInputs {
                function_index: 0,
                function: &prev_ranges,
                blocks: &empty_blocks,
                evex_eligible: &[],
                availability: &availability,
                physical: env.physical(),
                reservations: env.reservations(),
                previous: None,
            })
            .unwrap();
        let prev_row = &prev_legality.virtual_registers[0];
        let prev_span = prev_legality
            .spans(prev_row)
            .iter()
            .find(|s| s.start <= LiveRangePoint(2) && LiveRangePoint(2) < s.end)
            .unwrap();
        assert!(
            prev_legality
                .span_candidates(prev_span)
                .contains(&target_view_id),
            "read-only Use at point 2 must allow view whose extra write unit is active"
        );

        let next_ranges = make_ranges(RegisterOperandAccess::UseDef);
        let fresh = scratch
            .compute_function(FunctionLegalityInputs {
                function_index: 0,
                function: &next_ranges,
                blocks: &empty_blocks,
                evex_eligible: &[],
                availability: &availability,
                physical: env.physical(),
                reservations: env.reservations(),
                previous: None,
            })
            .unwrap();
        let reused = scratch
            .compute_function(FunctionLegalityInputs {
                function_index: 0,
                function: &next_ranges,
                blocks: &empty_blocks,
                evex_eligible: &[],
                availability: &availability,
                physical: env.physical(),
                reservations: env.reservations(),
                previous: Some((&prev_ranges, &prev_legality)),
            })
            .unwrap();

        assert_eq!(reused, fresh);
        let reused_row = &reused.virtual_registers[0];
        let reused_span = reused
            .spans(reused_row)
            .iter()
            .find(|s| s.start <= LiveRangePoint(2) && LiveRangePoint(2) < s.end)
            .unwrap();
        assert!(
            !reused
                .span_candidates(reused_span)
                .contains(&target_view_id),
            "UseDef at point 2 must exclude view whose extra write unit is active"
        );
    }

    #[test]
    fn block_delta_reuse_shifts_unchanged_trailing_block_and_invalidates_changed_arch_block() {
        let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let availability = materialize_allocator_availability(
            env.identity(),
            env.target(),
            env.physical(),
            env.constraints(),
            env.reservations(),
            &env.allocation_constraint_keys(),
            AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1,
        )
        .unwrap();
        let model = env.physical().model();
        let reserved = env.reservations().reserved_units();

        let (class_id, target_view_id, conflict_unit) = model
            .classes
            .iter()
            .find_map(|class| {
                let unconstrained = availability.unconstrained_views(class.id)?;
                class.views.iter().find_map(|&view_id| {
                    if unconstrained.binary_search(&view_id).is_err() {
                        return None;
                    }
                    let view = model.view(view_id)?;
                    if !view.allocatable
                        || view
                            .units
                            .iter()
                            .chain(&view.write_units)
                            .any(|u| reserved.binary_search(u).is_ok())
                    {
                        return None;
                    }
                    let unit = view.units.first().copied()?;
                    Some((class.id, view_id, unit))
                })
            })
            .expect("x86-64 register model has an allocatable view with a unit");
        let other_unit = model
            .view(target_view_id)
            .and_then(|_| {
                availability
                    .unconstrained_views(class_id)?
                    .iter()
                    .find_map(|&view_id| {
                        if view_id == target_view_id {
                            return None;
                        }
                        let view = model.view(view_id)?;
                        if view.units.contains(&conflict_unit)
                            || view.write_units.contains(&conflict_unit)
                            || view
                                .units
                                .iter()
                                .chain(&view.write_units)
                                .any(|u| reserved.binary_search(u).is_ok())
                        {
                            return None;
                        }
                        view.units.first().copied()
                    })
            })
            .expect("class has another non-overlapping register unit");

        let make_two_block_ranges = |block0_end: u32, extra_block1_clobber: bool| {
            let delta = block0_end - 6;
            let b1_start = 6 + delta;
            let b1_end = 12 + delta;
            let mut arch_units = vec![ArchitecturalUnitLiveRange {
                unit: other_unit,
                fragments: selected_instructions::LiveRangeSlice::from_parts(0, 1),
                edge_connectors: selected_instructions::LiveRangeSlice::EMPTY,
                actions: selected_instructions::LiveRangeSlice::EMPTY,
            }];
            let mut arch_frags = vec![LiveRangeFragment {
                block: SelectedBlockId(1),
                start: LiveRangePoint(8 + delta),
                end: LiveRangePoint(9 + delta),
            }];
            if extra_block1_clobber {
                arch_units.push(ArchitecturalUnitLiveRange {
                    unit: conflict_unit,
                    fragments: selected_instructions::LiveRangeSlice::from_parts(1, 1),
                    edge_connectors: selected_instructions::LiveRangeSlice::EMPTY,
                    actions: selected_instructions::LiveRangeSlice::EMPTY,
                });
                arch_frags.push(LiveRangeFragment {
                    block: SelectedBlockId(1),
                    start: LiveRangePoint(8 + delta),
                    end: LiveRangePoint(9 + delta),
                });
            }
            arch_units.sort_by_key(|row| row.unit);
            let mut ordered_frags = Vec::with_capacity(arch_frags.len());
            for row in &mut arch_units {
                let src_idx = if row.unit == other_unit { 0 } else { 1 };
                row.fragments =
                    selected_instructions::LiveRangeSlice::from_parts(ordered_frags.len(), 1);
                ordered_frags.push(arch_frags[src_idx]);
            }
            FunctionLiveRanges {
                machine: MachineId::new(1).unwrap(),
                block_domains: vec![
                    BlockPointDomain {
                        block: SelectedBlockId(0),
                        source_block: BlockId::new(1).unwrap(),
                        start: LiveRangePoint(0),
                        end: LiveRangePoint(block0_end),
                    },
                    BlockPointDomain {
                        block: SelectedBlockId(1),
                        source_block: BlockId::new(2).unwrap(),
                        start: LiveRangePoint(b1_start),
                        end: LiveRangePoint(b1_end),
                    },
                ]
                .into(),
                virtual_registers: vec![
                    VirtualLiveRange {
                        virtual_register: VirtualRegisterId(0),
                        class: class_id,
                        fragments: selected_instructions::LiveRangeSlice::from_parts(0, 1),
                        edge_connectors: selected_instructions::LiveRangeSlice::EMPTY,
                        occurrences: selected_instructions::LiveRangeSlice::from_parts(0, 1),
                        fixed_constraints: selected_instructions::LiveRangeSlice::EMPTY,
                    },
                    VirtualLiveRange {
                        virtual_register: VirtualRegisterId(1),
                        class: class_id,
                        fragments: selected_instructions::LiveRangeSlice::from_parts(1, 1),
                        edge_connectors: selected_instructions::LiveRangeSlice::EMPTY,
                        occurrences: selected_instructions::LiveRangeSlice::from_parts(1, 1),
                        fixed_constraints: selected_instructions::LiveRangeSlice::EMPTY,
                    },
                ],
                virtual_fragments: Box::new([
                    LiveRangeFragment {
                        block: SelectedBlockId(0),
                        start: LiveRangePoint(0),
                        end: LiveRangePoint(block0_end - 1),
                    },
                    LiveRangeFragment {
                        block: SelectedBlockId(1),
                        start: LiveRangePoint(b1_start),
                        end: LiveRangePoint(b1_end - 1),
                    },
                ]),
                virtual_edge_connectors: Box::new([]),
                virtual_occurrences: Box::new([
                    VirtualOccurrence {
                        position: LivenessPosition(1),
                        instruction: SelectedInstructionId(1),
                        operand: 0,
                        point: LiveRangePoint(2),
                        access: RegisterOperandAccess::Def,
                    },
                    VirtualOccurrence {
                        position: LivenessPosition(1 + (delta / 2) + 3),
                        instruction: SelectedInstructionId(2),
                        operand: 0,
                        point: LiveRangePoint(8 + delta),
                        access: RegisterOperandAccess::UseDef,
                    },
                ]),
                virtual_fixed_constraints: Box::new([]),
                architectural_units: arch_units,
                arch_fragments: ordered_frags.into_boxed_slice(),
                arch_edge_connectors: Box::new([]),
                arch_actions: Box::new([]),
                tied_pairs: Vec::new(),
                edge_transfers: Vec::new(),
                copy_affinities: Vec::new(),
                consecutive_tuples: Vec::new(),
                early_clobbers: Vec::new(),
                interference: Default::default(),
            }
        };

        let empty_blocks = selected_instructions::SelectedBlocks::default();
        let mut scratch = LegalityScratch::default();
        let prev_ranges = make_two_block_ranges(6, false);
        let prev_legality = scratch
            .compute_function(FunctionLegalityInputs {
                function_index: 0,
                function: &prev_ranges,
                blocks: &empty_blocks,
                evex_eligible: &[],
                availability: &availability,
                physical: env.physical(),
                reservations: env.reservations(),
                previous: None,
            })
            .unwrap();

        // Positive: block 0 grows from [0, 6) to [0, 10), shifting block 1 by +4 to [10, 16).
        let shifted_ranges = make_two_block_ranges(10, false);
        let shifted_fresh = scratch
            .compute_function(FunctionLegalityInputs {
                function_index: 0,
                function: &shifted_ranges,
                blocks: &empty_blocks,
                evex_eligible: &[],
                availability: &availability,
                physical: env.physical(),
                reservations: env.reservations(),
                previous: None,
            })
            .unwrap();
        let shifted_reused = scratch
            .compute_function(FunctionLegalityInputs {
                function_index: 0,
                function: &shifted_ranges,
                blocks: &empty_blocks,
                evex_eligible: &[],
                availability: &availability,
                physical: env.physical(),
                reservations: env.reservations(),
                previous: Some((&prev_ranges, &prev_legality)),
            })
            .unwrap();
        assert_eq!(shifted_reused, shifted_fresh);
        let prev_b1_first = prev_legality.spans(&prev_legality.virtual_registers[1])[0];
        let reused_b1_first = shifted_reused.spans(&shifted_reused.virtual_registers[1])[0];
        assert_eq!(
            reused_b1_first.start,
            LiveRangePoint(prev_b1_first.start.0 + 4)
        );
        assert_eq!(reused_b1_first.end, LiveRangePoint(prev_b1_first.end.0 + 4));

        // Negative: adding an arch clobber in block 1 at shifted point 12 invalidates reuse.
        let clobbered_ranges = make_two_block_ranges(10, true);
        let clobbered_fresh = scratch
            .compute_function(FunctionLegalityInputs {
                function_index: 0,
                function: &clobbered_ranges,
                blocks: &empty_blocks,
                evex_eligible: &[],
                availability: &availability,
                physical: env.physical(),
                reservations: env.reservations(),
                previous: None,
            })
            .unwrap();
        let clobbered_reused = scratch
            .compute_function(FunctionLegalityInputs {
                function_index: 0,
                function: &clobbered_ranges,
                blocks: &empty_blocks,
                evex_eligible: &[],
                availability: &availability,
                physical: env.physical(),
                reservations: env.reservations(),
                previous: Some((&prev_ranges, &prev_legality)),
            })
            .unwrap();
        assert_eq!(clobbered_reused, clobbered_fresh);
        let span_at_12 = clobbered_reused
            .spans(&clobbered_reused.virtual_registers[1])
            .iter()
            .find(|s| s.start <= LiveRangePoint(12) && LiveRangePoint(12) < s.end)
            .unwrap();
        assert!(
            !clobbered_reused
                .span_candidates(span_at_12)
                .contains(&target_view_id),
            "new arch clobber in shifted block 1 must invalidate reuse and exclude conflicting view"
        );
    }
}
