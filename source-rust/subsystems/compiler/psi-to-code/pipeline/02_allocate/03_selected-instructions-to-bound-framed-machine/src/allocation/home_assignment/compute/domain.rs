// Validates physical-register requirements and collapses tied operand pairs
// and block-edge transfers into `AllocationDomain` equivalence classes with
// intersected candidate view sets.

use crate::register_mask::RegisterMask;
use register_model::RegisterViewId;
use selected_instruction_analyses::live_ranges::compute::InterferenceView;
use selected_instructions::VirtualRegisterId;

use crate::allocation::RegisterHomeError;
use register_homes::{FunctionAllocationLegality, VirtualRegisterAllocationLegality};
use selected_instructions::{FunctionLiveRanges, LiveRangePoint};

#[derive(Debug)]
pub(crate) struct AllocationDomain {
    pub(crate) leader: VirtualRegisterId, // Always the lowest VirtualRegisterId in the component.
    pub(crate) class: register_model::RegisterClassId,
    pub(crate) extra_members: Vec<VirtualRegisterId>, // Remaining members sorted by VirtualRegisterId.
    pub(crate) first_point: LiveRangePoint, // Earliest live-range start point across all members.
    pub(crate) candidates_mask: RegisterMask, // Common candidates when all view IDs fit inline.
    pub(crate) candidates: Vec<RegisterViewId>, // Complete sorted candidate set when any ID exceeds the inline range.
}

impl Default for AllocationDomain {
    fn default() -> Self {
        Self {
            leader: VirtualRegisterId(0),
            class: register_model::RegisterClassId(0),
            extra_members: Vec::new(),
            first_point: LiveRangePoint(0),
            candidates_mask: RegisterMask::EMPTY,
            candidates: Vec::new(),
        }
    }
}

impl AllocationDomain {
    #[inline]
    pub(crate) fn leader(&self) -> VirtualRegisterId {
        self.leader
    }

    pub(crate) fn push_candidates_into(&self, out: &mut Vec<RegisterViewId>) {
        if !self.candidates.is_empty() {
            out.extend_from_slice(&self.candidates);
            return;
        }
        out.extend(self.candidates_mask.iter_ones().map(RegisterViewId));
    }
}

struct DomainCandidates {
    mask: RegisterMask,
    overflow: Vec<RegisterViewId>,
}

impl DomainCandidates {
    #[inline]
    fn is_empty(&self) -> bool {
        self.mask == RegisterMask::EMPTY && self.overflow.is_empty()
    }
}

use selected_instructions::scratch::StampMap;

/// The stamped virtual register positions and dense domain rows are local
/// to one worker. Only IDs survive construction, so reusing the arena never
/// retains references to the previous function's legality records.
#[derive(Default)]
pub(crate) struct DomainScratch {
    positions: StampMap<u32>,
    domains: arena::Arena<AllocationDomain>,
    member_head: Vec<u32>,
    member_next: Vec<u32>,
    clobbered_leaders: Vec<(VirtualRegisterId, VirtualRegisterId, VirtualRegisterId)>,
    extra_indices: Vec<usize>,
    pool_masks: Vec<Option<RegisterMask>>,
}

pub(crate) fn build_domains_reusing<'a>(
    function: usize,
    legality: &FunctionAllocationLegality,
    ranges: &FunctionLiveRanges,
    interference: InterferenceView<'_>,
    scratch: &'a mut DomainScratch,
) -> Result<&'a [AllocationDomain], RegisterHomeError> {
    scratch.domains.reset_retain_capacity();
    scratch.domains.reserve(legality.virtual_registers.len());
    scratch.pool_masks.clear();
    scratch.pool_masks.reserve(legality.candidate_sets.len());
    for set in &legality.candidate_sets {
        scratch.pool_masks.push(inline_candidates(set));
    }
    let referenced = legality
        .virtual_registers
        .iter()
        .any(|register| register.spans.is_empty())
        .then(|| super::super::physical_requirement::referenced_in_relations(ranges, interference));
    for (register, range) in legality
        .virtual_registers
        .iter()
        .zip(&ranges.virtual_registers)
    {
        super::super::physical_requirement::validate(
            function,
            register,
            range,
            referenced.as_ref(),
        )?;
    }
    if ranges.tied_pairs.is_empty() && ranges.edge_transfers.is_empty() {
        for early in &ranges.early_clobbers {
            if early
                .uses
                .iter()
                .any(|used| used.virtual_register == early.def_virtual_register)
            {
                return Err(RegisterHomeError::TiedRegistersInterfere {
                    function,
                    lower: early.def_virtual_register.0,
                    higher: early.def_virtual_register.0,
                });
            }
        }

        for register in &legality.virtual_registers {
            if register.spans.is_empty() {
                continue;
            }
            if !register.entry_transitions.is_empty() {
                return Err(RegisterHomeError::UnresolvedEntryTransitions {
                    function,
                    register: register.virtual_register.0,
                    count: register.entry_transitions.len(),
                });
            }
            let (first_point, _) = interval_bounds(function, legality, register)?;
            let cands = common_candidates_repr(function, legality, register, &scratch.pool_masks)?;
            scratch.domains.append(AllocationDomain {
                leader: register.virtual_register,
                class: register.class,
                extra_members: Vec::new(),
                first_point,
                candidates_mask: cands.mask,
                candidates: cands.overflow,
            });
        }
        return Ok(scratch.domains.storage_slice());
    }

    validate_and_group_tied_components(function, legality, ranges, interference, scratch)?;
    let virtual_registers = &legality.virtual_registers;
    let mut extra_refs: Vec<&VirtualRegisterAllocationLegality> = Vec::new();
    for &first_idx in &scratch.member_head {
        if first_idx == u32::MAX {
            continue;
        }
        let mut leader = &virtual_registers[first_idx as usize];
        let mut next_index = scratch.member_next[first_idx as usize];
        scratch.extra_indices.clear();
        while next_index != u32::MAX {
            scratch.extra_indices.push(next_index as usize);
            next_index = scratch.member_next[next_index as usize];
        }
        extra_refs.clear();
        for &member_idx in &scratch.extra_indices {
            extra_refs.push(&virtual_registers[member_idx]);
        }
        if leader.spans.is_empty() && extra_refs.iter().all(|member| member.spans.is_empty()) {
            continue;
        }
        match build_domain(
            function,
            legality,
            &scratch.pool_masks,
            &mut leader,
            &mut extra_refs,
        ) {
            Ok((first_point, cands)) => {
                scratch.domains.append(AllocationDomain {
                    leader: leader.virtual_register,
                    class: leader.class,
                    extra_members: extra_refs
                        .iter()
                        .map(|member| member.virtual_register)
                        .collect(),
                    first_point,
                    candidates_mask: cands.mask,
                    candidates: cands.overflow,
                });
            }
            Err(error) => {
                let edge = || {
                    ranges.edge_transfers.iter().find(|edge| {
                        leader.virtual_register == edge.parameter
                            || extra_refs
                                .iter()
                                .any(|member| member.virtual_register == edge.parameter)
                    })
                };
                if matches!(error, RegisterHomeError::NoCommonTiedComponent { .. })
                    && let Some(edge) = edge()
                {
                    return Err(RegisterHomeError::UnsupportedEdgeTransfer {
                        function,
                        edge: edge.psi_edge.get(),
                    });
                }
                return Err(error);
            }
        }
    }
    Ok(scratch.domains.storage_slice())
}

fn validate_and_group_tied_components(
    function: usize,
    legality: &FunctionAllocationLegality,
    ranges: &FunctionLiveRanges,
    interference: InterferenceView<'_>,
    scratch: &mut DomainScratch,
) -> Result<(), RegisterHomeError> {
    scratch.positions.clear();
    scratch
        .positions
        .prepare_len(legality.virtual_registers.len());
    for (position, register) in legality.virtual_registers.iter().enumerate() {
        scratch
            .positions
            .insert(register.virtual_register.0, position as u32);
    }
    let positions = &scratch.positions;
    let get_pos = |id: VirtualRegisterId| -> Option<usize> {
        positions.get(id.0).map(|&position| position as usize)
    };
    for tie in &ranges.tied_pairs {
        let (Some(used), Some(defined)) = (
            get_pos(tie.use_virtual_register),
            get_pos(tie.def_virtual_register),
        ) else {
            return Err(unsupported_tie(function, tie.instruction.0));
        };
        if used == defined
            || legality.virtual_registers[used].class != tie.class
            || legality.virtual_registers[defined].class != tie.class
        {
            return Err(unsupported_tie(function, tie.instruction.0));
        }
    }
    for transfer in &ranges.edge_transfers {
        let error = || RegisterHomeError::UnsupportedEdgeTransfer {
            function,
            edge: transfer.psi_edge.get(),
        };
        let (Some(argument), Some(parameter)) =
            (get_pos(transfer.argument), get_pos(transfer.parameter))
        else {
            return Err(error());
        };
        if legality.virtual_registers[argument].class != transfer.class
            || legality.virtual_registers[parameter].class != transfer.class
        {
            return Err(error());
        }
    }
    let components =
        crate::allocation::assignment::same_home::SameHomeComponents::from_ranges(ranges);
    let vlen = legality.virtual_registers.len();
    scratch.member_head.clear();
    scratch.member_head.resize(vlen, u32::MAX);
    scratch.member_next.clear();
    scratch.member_next.resize(vlen, u32::MAX);
    let member_head = &mut scratch.member_head;
    let member_next = &mut scratch.member_next;
    // Iterate in reverse so prepending to each intrusive list preserves
    // ascending `legality.virtual_registers` order within every component.
    for register_position in (0..vlen).rev() {
        let register = &legality.virtual_registers[register_position];
        let leader = components.leader(register.virtual_register);
        let leader_pos = if leader == register.virtual_register {
            register_position
        } else {
            get_pos(leader).expect("component leader is a declared virtual register")
        };
        member_next[register_position] = member_head[leader_pos];
        member_head[leader_pos] = register_position as u32;
    }
    scratch.clobbered_leaders.clear();
    let clobbered_leaders = &mut scratch.clobbered_leaders;
    if !ranges.early_clobbers.is_empty() {
        for early in &ranges.early_clobbers {
            let def_leader = components.leader(early.def_virtual_register);
            if let Some(used) = early
                .uses
                .iter()
                .find(|used| components.leader(used.virtual_register) == def_leader)
            {
                let (lower, higher) =
                    ordered_pair(early.def_virtual_register, used.virtual_register);
                clobbered_leaders.push((def_leader, lower, higher));
            }
        }
        if clobbered_leaders.len() > 1 {
            clobbered_leaders.sort_by_key(|&(leader, _, _)| leader);
            clobbered_leaders.dedup_by_key(|entry| entry.0);
        }
    }
    // O(E) pre-scan: distinct interfering virtual registers share a tied
    // component iff their SameHomeComponents leaders match. On valid programs
    // this skips all O(sum(K^2) * log E) pair binary searches while preserving
    // exact component-order error reporting whenever an interference exists.
    let check_interference = interference.iter().any(|edge| {
        edge.lower != edge.higher && components.leader(edge.lower) == components.leader(edge.higher)
    });
    if !clobbered_leaders.is_empty() || check_interference {
        let virtual_registers = &legality.virtual_registers;
        let has_member = |head: u32, reg: VirtualRegisterId| {
            let mut member_index = head;
            while member_index != u32::MAX {
                if virtual_registers[member_index as usize].virtual_register == reg {
                    return true;
                }
                member_index = member_next[member_index as usize];
            }
            false
        };
        for &head in member_head.iter() {
            if head == u32::MAX {
                continue;
            }
            let leader = &virtual_registers[head as usize];
            let has_extra = member_next[head as usize] != u32::MAX;
            if !clobbered_leaders.is_empty() {
                let member_leader = components.leader(leader.virtual_register);
                if let Ok(entry_position) =
                    clobbered_leaders.binary_search_by_key(&member_leader, |&(id, _, _)| id)
                {
                    if has_extra
                        && let Some(edge) = ranges
                            .edge_transfers
                            .iter()
                            .find(|edge| has_member(head, edge.parameter))
                    {
                        return Err(RegisterHomeError::UnsupportedEdgeTransfer {
                            function,
                            edge: edge.psi_edge.get(),
                        });
                    }
                    let (_, lower, higher) = clobbered_leaders[entry_position];
                    return Err(RegisterHomeError::TiedRegistersInterfere {
                        function,
                        lower: lower.0,
                        higher: higher.0,
                    });
                }
            }
            if has_extra && check_interference {
                let reject = |left: VirtualRegisterId, right: VirtualRegisterId| {
                    let (lower, higher) = ordered_pair(left, right);
                    if !interference
                        .contains(selected_instructions::VirtualInterference { lower, higher })
                    {
                        return Ok(());
                    }
                    if let Some(edge) = ranges
                        .edge_transfers
                        .iter()
                        .find(|edge| has_member(head, edge.parameter))
                    {
                        return Err(RegisterHomeError::UnsupportedEdgeTransfer {
                            function,
                            edge: edge.psi_edge.get(),
                        });
                    }
                    Err(RegisterHomeError::TiedRegistersInterfere {
                        function,
                        lower: lower.0,
                        higher: higher.0,
                    })
                };
                let mut left_idx = member_next[head as usize];
                while left_idx != u32::MAX {
                    reject(
                        leader.virtual_register,
                        virtual_registers[left_idx as usize].virtual_register,
                    )?;
                    left_idx = member_next[left_idx as usize];
                }
                let mut outer = member_next[head as usize];
                while outer != u32::MAX {
                    let left_register = virtual_registers[outer as usize].virtual_register;
                    let mut inner = member_next[outer as usize];
                    while inner != u32::MAX {
                        reject(
                            left_register,
                            virtual_registers[inner as usize].virtual_register,
                        )?;
                        inner = member_next[inner as usize];
                    }
                    outer = member_next[outer as usize];
                }
            }
        }
    }
    Ok(())
}

fn build_domain<'a>(
    function: usize,
    legality: &FunctionAllocationLegality,
    pool_masks: &[Option<RegisterMask>],
    leader: &mut &'a VirtualRegisterAllocationLegality,
    extra: &mut Vec<&'a VirtualRegisterAllocationLegality>,
) -> Result<(LiveRangePoint, DomainCandidates), RegisterHomeError> {
    // Canonicalize the minimum VirtualRegisterId as `leader` and keep `extra`
    // sorted so domain identity and tie-breaking do not depend on union-find order.
    if extra.len() == 1 {
        if extra[0].virtual_register < leader.virtual_register {
            std::mem::swap(leader, &mut extra[0]);
        }
    } else if extra.len() > 1 {
        let mut min_index = 0usize;
        for member_index in 1..extra.len() {
            if extra[member_index].virtual_register < extra[min_index].virtual_register {
                min_index = member_index;
            }
        }
        if extra[min_index].virtual_register < leader.virtual_register {
            std::mem::swap(leader, &mut extra[min_index]);
        }
        if !extra.is_sorted_by_key(|member| member.virtual_register) {
            extra.sort_unstable_by_key(|member| member.virtual_register);
        }
    }
    let mut first_point = None;
    let mut shared_mask = RegisterMask::ALL;
    let mut shared_vec = None::<Vec<RegisterViewId>>;
    for (member_index, member) in std::iter::once(*leader)
        .chain(extra.iter().copied())
        .enumerate()
    {
        if !member.entry_transitions.is_empty() {
            return Err(RegisterHomeError::UnresolvedEntryTransitions {
                function,
                register: member.virtual_register.0,
                count: member.entry_transitions.len(),
            });
        }
        let (first, _) = interval_bounds(function, legality, member)?;
        first_point = Some(first_point.map_or(first, |point: LiveRangePoint| point.min(first)));
        let member_cands = common_candidates_repr(function, legality, member, pool_masks)?;
        if shared_vec.is_none() && member_cands.overflow.is_empty() {
            shared_mask &= member_cands.mask;
        } else {
            let member_vec = if member_cands.overflow.is_empty() {
                mask_to_vec(member_cands.mask)
            } else {
                member_cands.overflow
            };
            if let Some(shared) = &mut shared_vec {
                shared.retain(|candidate| member_vec.binary_search(candidate).is_ok());
            } else if member_index == 0 {
                shared_vec = Some(member_vec);
            } else {
                let mut vec = mask_to_vec(shared_mask);
                vec.retain(|candidate| member_vec.binary_search(candidate).is_ok());
                shared_vec = Some(vec);
            }
        }
    }
    let cands = if let Some(vec) = shared_vec {
        if let Some(mask) = inline_candidates(&vec) {
            DomainCandidates {
                mask,
                overflow: Vec::new(),
            }
        } else {
            DomainCandidates {
                mask: RegisterMask::EMPTY,
                overflow: vec,
            }
        }
    } else {
        DomainCandidates {
            mask: shared_mask,
            overflow: Vec::new(),
        }
    };
    if cands.is_empty() {
        if !extra.is_empty() {
            return Err(RegisterHomeError::NoCommonTiedComponent {
                function,
                leader: leader.virtual_register.0,
                member_count: 1 + extra.len(),
            });
        }
        return Err(RegisterHomeError::NoCommonCandidate {
            function,
            register: leader.virtual_register.0,
        });
    }
    Ok((first_point.expect("allocation domain is nonempty"), cands))
}

fn mask_to_vec(mask: RegisterMask) -> Vec<RegisterViewId> {
    let mut views = Vec::with_capacity(mask.count_ones() as usize);
    views.extend(mask.iter_ones().map(RegisterViewId));
    views
}

fn first_span<'a>(
    function: usize,
    legality: &'a FunctionAllocationLegality,
    register: &VirtualRegisterAllocationLegality,
) -> Result<&'a register_homes::VirtualLegalitySpan, RegisterHomeError> {
    legality
        .spans(register)
        .first()
        .ok_or(RegisterHomeError::NoLivePoints {
            function,
            register: register.virtual_register.0,
        })
}

fn interval_bounds(
    function: usize,
    legality: &FunctionAllocationLegality,
    register: &VirtualRegisterAllocationLegality,
) -> Result<(LiveRangePoint, LiveRangePoint), RegisterHomeError> {
    let first = first_span(function, legality, register)?;
    let last = legality
        .spans(register)
        .last()
        .expect("nonempty spans established");
    Ok((first.start, last.end))
}

/// Only a complete inline set can bound the number of homes during recovery.
pub(crate) fn inline_common_views(
    legality: &FunctionAllocationLegality,
    register: &VirtualRegisterAllocationLegality,
) -> Option<RegisterMask> {
    let candidates = common_candidates_repr(0, legality, register, &[]).ok()?;
    candidates.overflow.is_empty().then_some(candidates.mask)
}

fn common_candidates_repr(
    function: usize,
    legality: &FunctionAllocationLegality,
    register: &VirtualRegisterAllocationLegality,
    pool_masks: &[Option<RegisterMask>],
) -> Result<DomainCandidates, RegisterHomeError> {
    let spans = legality.spans(register);
    let first = first_span(function, legality, register)?;
    let first_cands_arc = legality.span_candidates_arc(first);
    let first_cands = first_cands_arc.as_ref();
    let all_same_candidates = spans[1..]
        .iter()
        .all(|point| point.candidates_id == first.candidates_id)
        && register
            .early_clobber_points
            .iter()
            .all(|point| std::sync::Arc::ptr_eq(&point.candidates, first_cands_arc));
    if all_same_candidates {
        if first_cands.is_empty() {
            return Err(RegisterHomeError::NoCommonCandidate {
                function,
                register: register.virtual_register.0,
            });
        }
        if let Some(Some(mask)) = pool_masks.get(first.candidates_id as usize) {
            return Ok(DomainCandidates {
                mask: *mask,
                overflow: Vec::new(),
            });
        }
        if let Some(mask) = inline_candidates(first_cands) {
            return Ok(DomainCandidates {
                mask,
                overflow: Vec::new(),
            });
        }
    }
    if let Some(Some(mut mask)) = pool_masks.get(first.candidates_id as usize).copied() {
        let mut all_inline = true;
        for point in &spans[1..] {
            if point.candidates_id != first.candidates_id {
                if let Some(Some(other_mask)) = pool_masks.get(point.candidates_id as usize) {
                    mask &= *other_mask;
                } else {
                    all_inline = false;
                    break;
                }
            }
        }
        if all_inline {
            for point in &register.early_clobber_points {
                if !std::sync::Arc::ptr_eq(&point.candidates, first_cands_arc) {
                    if let Some(other_mask) = inline_candidates(point.candidates.as_ref()) {
                        mask &= other_mask;
                    } else {
                        all_inline = false;
                        break;
                    }
                }
            }
        }
        if all_inline {
            if mask == RegisterMask::EMPTY {
                if spans
                    .iter()
                    .all(|point| !legality.span_candidates(point).is_empty())
                    && register
                        .early_clobber_points
                        .iter()
                        .all(|point| !point.candidates.is_empty())
                {
                    return Err(RegisterHomeError::NoCompatibleHome {
                        function,
                        register: register.virtual_register.0,
                    });
                }
                return Err(RegisterHomeError::NoCommonCandidate {
                    function,
                    register: register.virtual_register.0,
                });
            }
            return Ok(DomainCandidates {
                mask,
                overflow: Vec::new(),
            });
        }
    }
    let common = intersect_candidates_repr(
        first_cands,
        spans[1..]
            .iter()
            .filter(|point| point.candidates_id != first.candidates_id)
            .map(|point| legality.span_candidates(point))
            .chain(
                register
                    .early_clobber_points
                    .iter()
                    .filter(|point| !std::sync::Arc::ptr_eq(&point.candidates, first_cands_arc))
                    .map(|point| point.candidates.as_ref()),
            ),
    );
    if common.is_empty() {
        if spans
            .iter()
            .all(|point| !legality.span_candidates(point).is_empty())
            && register
                .early_clobber_points
                .iter()
                .all(|point| !point.candidates.is_empty())
        {
            return Err(RegisterHomeError::NoCompatibleHome {
                function,
                register: register.virtual_register.0,
            });
        }
        return Err(RegisterHomeError::NoCommonCandidate {
            function,
            register: register.virtual_register.0,
        });
    }
    Ok(common)
}

fn inline_candidates(views: &[RegisterViewId]) -> Option<RegisterMask> {
    let mut mask = RegisterMask::EMPTY;
    for view in views {
        let index = usize::from(view.0);
        if index >= RegisterMask::CAPACITY {
            return None;
        }
        mask.set(index);
    }
    Some(mask)
}

fn intersect_candidates_repr<'a>(
    first: &[RegisterViewId],
    rest: impl Iterator<Item = &'a [RegisterViewId]>,
) -> DomainCandidates {
    if let Some(mut mask) = inline_candidates(first) {
        for candidates in rest {
            if mask == RegisterMask::EMPTY {
                break;
            }
            // The intersection can only shrink, even if later spans have wide IDs.
            let mut available = RegisterMask::EMPTY;
            for view in candidates {
                let index = usize::from(view.0);
                if index < RegisterMask::CAPACITY {
                    available.set(index);
                }
            }
            mask &= available;
        }
        return DomainCandidates {
            mask,
            overflow: Vec::new(),
        };
    }
    let mut common = first.to_vec();
    if common.windows(2).any(|pair| pair[0] >= pair[1]) {
        common.sort_unstable();
        common.dedup();
    }
    for candidates in rest {
        if common.is_empty() {
            break;
        }
        if candidates != common.as_slice() {
            common.retain(|candidate| candidates.binary_search(candidate).is_ok());
        }
    }
    DomainCandidates {
        mask: RegisterMask::EMPTY,
        overflow: common,
    }
}

#[cfg(test)]
fn intersect_candidates<'a>(
    first: &[RegisterViewId],
    rest: impl Iterator<Item = &'a [RegisterViewId]>,
) -> Vec<RegisterViewId> {
    let cands = intersect_candidates_repr(first, rest);
    if cands.overflow.is_empty() {
        mask_to_vec(cands.mask)
    } else {
        cands.overflow
    }
}

fn ordered_pair(
    left: VirtualRegisterId,
    right: VirtualRegisterId,
) -> (VirtualRegisterId, VirtualRegisterId) {
    if left < right {
        (left, right)
    } else {
        (right, left)
    }
}

fn unsupported_tie(function: usize, instruction: u32) -> RegisterHomeError {
    RegisterHomeError::UnsupportedTiedTopology {
        function,
        instruction,
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod fast_path_tests {
    use super::*;
    use register_homes::VirtualLegalitySpan;
    use register_model::RegisterClassId;
    use semantic_vocabulary::MachineId;
    use std::sync::Arc;

    fn mk_legality(id: u32, start: u32, views: &[u16]) -> FunctionAllocationLegality {
        FunctionAllocationLegality::from_register_spans(
            MachineId::new(1).unwrap(),
            [(
                VirtualRegisterId(id),
                RegisterClassId(0),
                vec![(
                    selected_instructions::SelectedBlockId(0),
                    LiveRangePoint(start),
                    LiveRangePoint(start + 1),
                    Arc::from(
                        views
                            .iter()
                            .copied()
                            .map(RegisterViewId)
                            .collect::<Vec<_>>(),
                    ),
                )],
                Vec::new(),
                Vec::new(),
            )],
        )
    }

    fn merge_legality(parts: Vec<FunctionAllocationLegality>) -> FunctionAllocationLegality {
        let mut virtual_registers = Vec::new();
        let mut spans = Vec::new();
        let mut candidate_sets = Vec::new();
        for part in parts {
            for reg in &part.virtual_registers {
                let start = spans.len();
                for span in part.spans(reg) {
                    let candidates_id = FunctionAllocationLegality::intern_candidate_set(
                        &mut candidate_sets,
                        part.span_candidates_arc(span),
                    );
                    spans.push(VirtualLegalitySpan {
                        block: span.block,
                        start: span.start,
                        end: span.end,
                        candidates_id,
                    });
                }
                virtual_registers.push(VirtualRegisterAllocationLegality {
                    virtual_register: reg.virtual_register,
                    class: reg.class,
                    spans: register_homes::LegalitySpanSlice::from_parts(
                        start,
                        spans.len() - start,
                    ),
                    early_clobber_points: reg.early_clobber_points.clone(),
                    entry_transitions: reg.entry_transitions.clone(),
                });
            }
        }
        FunctionAllocationLegality {
            machine: MachineId::new(1).unwrap(),
            virtual_registers,
            spans: spans.into_boxed_slice(),
            candidate_sets,
        }
    }

    #[test]
    fn full_inline_domain_intersects_wide_candidates_without_adding_views() {
        let all_inline = (0..256).collect::<Vec<_>>();
        let merged = merge_legality(vec![
            mk_legality(0, 1, &all_inline),
            mk_legality(1, 2, &[128, 255, 256]),
        ]);
        let mut leader = &merged.virtual_registers[0];
        let mut extra = vec![&merged.virtual_registers[1]];
        let (_, candidates) = build_domain(0, &merged, &[], &mut leader, &mut extra).unwrap();
        assert!(candidates.overflow.is_empty());
        assert_eq!(
            candidates.mask,
            RegisterMask::bit(128) | RegisterMask::bit(255)
        );
        let wide = common_candidates_repr(0, &merged, &merged.virtual_registers[1], &[]).unwrap();
        assert_eq!(wide.overflow, [128, 255, 256].map(RegisterViewId));
    }

    #[test]
    fn build_domain_normalizes_leader_and_sorted_extra_without_reordering() {
        // Two-member case where extra < leader (swap path).
        let merged2 = merge_legality(vec![
            mk_legality(5, 10, &[1, 2, 3]),
            mk_legality(2, 4, &[2, 3, 4]),
        ]);
        let mut leader = &merged2.virtual_registers[0];
        let mut extra = vec![&merged2.virtual_registers[1]];
        let (first, cands) = build_domain(0, &merged2, &[], &mut leader, &mut extra).unwrap();
        assert_eq!(leader.virtual_register, VirtualRegisterId(2));
        assert_eq!(
            extra
                .iter()
                .map(|member| member.virtual_register)
                .collect::<Vec<_>>(),
            vec![VirtualRegisterId(5)]
        );
        assert_eq!(first, LiveRangePoint(4));
        assert_eq!(cands.mask, RegisterMask::bit(2) | RegisterMask::bit(3));

        // Four-member unsorted case where min is in the middle of extra.
        let merged4 = merge_legality(vec![
            mk_legality(9, 20, &[0, 1, 2]),
            mk_legality(7, 15, &[1, 2]),
            mk_legality(1, 3, &[1, 2, 5]),
            mk_legality(4, 12, &[1, 2, 6]),
        ]);
        let mut leader4 = &merged4.virtual_registers[0];
        let mut extra4 = vec![
            &merged4.virtual_registers[1],
            &merged4.virtual_registers[2],
            &merged4.virtual_registers[3],
        ];
        let (first4, cands4) = build_domain(0, &merged4, &[], &mut leader4, &mut extra4).unwrap();
        assert_eq!(leader4.virtual_register, VirtualRegisterId(1));
        assert_eq!(
            extra4
                .iter()
                .map(|member| member.virtual_register)
                .collect::<Vec<_>>(),
            vec![
                VirtualRegisterId(4),
                VirtualRegisterId(7),
                VirtualRegisterId(9),
            ]
        );
        assert_eq!(first4, LiveRangePoint(3));
        assert_eq!(cands4.mask, RegisterMask::bit(1) | RegisterMask::bit(2));

        // Empty-interference tied component builds cleanly through build_domains.
        let legality = merge_legality(vec![mk_legality(0, 1, &[0, 1]), mk_legality(1, 2, &[1, 2])]);
        let ranges = FunctionLiveRanges {
            machine: MachineId::new(1).unwrap(),
            block_domains: Default::default(),
            virtual_occurrences: Box::new([]),
            virtual_fixed_constraints: Box::new([]),
            virtual_fragments: Box::new([]),
            virtual_edge_connectors: Box::new([]),
            arch_actions: Box::new([]),
            arch_fragments: Box::new([]),
            arch_edge_connectors: Box::new([]),
            virtual_registers: vec![
                selected_instructions::VirtualLiveRange {
                    virtual_register: VirtualRegisterId(0),
                    class: RegisterClassId(0),
                    occurrences: selected_instructions::LiveRangeSlice::EMPTY,
                    fixed_constraints: selected_instructions::LiveRangeSlice::EMPTY,
                    fragments: selected_instructions::LiveRangeSlice::EMPTY,
                    edge_connectors: selected_instructions::LiveRangeSlice::EMPTY,
                },
                selected_instructions::VirtualLiveRange {
                    virtual_register: VirtualRegisterId(1),
                    class: RegisterClassId(0),
                    occurrences: selected_instructions::LiveRangeSlice::EMPTY,
                    fixed_constraints: selected_instructions::LiveRangeSlice::EMPTY,
                    fragments: selected_instructions::LiveRangeSlice::EMPTY,
                    edge_connectors: selected_instructions::LiveRangeSlice::EMPTY,
                },
            ],
            architectural_units: Vec::new(),
            interference: Vec::new().into(),
            tied_pairs: vec![selected_instructions::DistinctUseDefTie {
                block: selected_instructions::SelectedBlockId(0),
                position: selected_instructions::LivenessPosition(0),
                instruction: selected_instructions::SelectedInstructionId(1),
                use_operand: 0,
                use_virtual_register: VirtualRegisterId(0),
                use_point: LiveRangePoint(1),
                def_operand: 1,
                def_virtual_register: VirtualRegisterId(1),
                def_point: LiveRangePoint(2),
                class: RegisterClassId(0),
            }],
            edge_transfers: Vec::new(),
            copy_affinities: Vec::new(),
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
        };
        let mut scratch = DomainScratch::default();
        let domains = build_domains_reusing(
            0,
            &legality,
            &ranges,
            InterferenceView::published(&ranges.interference),
            &mut scratch,
        )
        .unwrap();
        assert_eq!(domains.len(), 1);
        assert_eq!(domains[0].leader(), VirtualRegisterId(0));
        assert_eq!(domains[0].candidates_mask, RegisterMask::bit(1));
    }

    #[test]
    fn build_domains_rejects_early_clobber_conflict_in_tied_and_singleton_domains() {
        let mk_range = |id: u32| selected_instructions::VirtualLiveRange {
            virtual_register: VirtualRegisterId(id),
            class: RegisterClassId(0),
            occurrences: selected_instructions::LiveRangeSlice::EMPTY,
            fixed_constraints: selected_instructions::LiveRangeSlice::EMPTY,
            fragments: selected_instructions::LiveRangeSlice::EMPTY,
            edge_connectors: selected_instructions::LiveRangeSlice::EMPTY,
        };
        let mk_early = |def_id: u32, use_id: u32| selected_instructions::EarlyClobberConstraint {
            block: selected_instructions::SelectedBlockId(0),
            position: selected_instructions::LivenessPosition(1),
            instruction: selected_instructions::SelectedInstructionId(2),
            early_point: LiveRangePoint(2),
            def_operand: 1,
            def_virtual_register: VirtualRegisterId(def_id),
            def_class: RegisterClassId(0),
            def_point: LiveRangePoint(3),
            uses: vec![selected_instructions::EarlyClobberUse {
                operand: 0,
                virtual_register: VirtualRegisterId(use_id),
                class: RegisterClassId(0),
            }],
        };
        let legality = merge_legality(vec![
            mk_legality(0, 1, &[0, 1]),
            mk_legality(1, 2, &[0, 1]),
            mk_legality(2, 3, &[0, 1]),
        ]);
        let base_ranges =
            |tied: bool, early: selected_instructions::EarlyClobberConstraint| FunctionLiveRanges {
                machine: MachineId::new(1).unwrap(),
                block_domains: Default::default(),
                virtual_occurrences: Box::new([]),
                virtual_fixed_constraints: Box::new([]),
                virtual_fragments: Box::new([]),
                virtual_edge_connectors: Box::new([]),
                arch_actions: Box::new([]),
                arch_fragments: Box::new([]),
                arch_edge_connectors: Box::new([]),
                virtual_registers: vec![mk_range(0), mk_range(1), mk_range(2)],
                architectural_units: Vec::new(),
                interference: Vec::new().into(),
                tied_pairs: if tied {
                    vec![selected_instructions::DistinctUseDefTie {
                        block: selected_instructions::SelectedBlockId(0),
                        position: selected_instructions::LivenessPosition(0),
                        instruction: selected_instructions::SelectedInstructionId(1),
                        use_operand: 0,
                        use_virtual_register: VirtualRegisterId(0),
                        use_point: LiveRangePoint(1),
                        def_operand: 1,
                        def_virtual_register: VirtualRegisterId(1),
                        def_point: LiveRangePoint(2),
                        class: RegisterClassId(0),
                    }]
                } else {
                    Vec::new()
                },
                edge_transfers: Vec::new(),
                copy_affinities: Vec::new(),
                consecutive_tuples: Vec::new(),
                early_clobbers: vec![early],
            };

        // Negative 1: tied component with no edge transfers collides on early-clobber def/use.
        let tied_conflict = base_ranges(true, mk_early(1, 0));
        assert_eq!(
            build_domains_reusing(
                0,
                &legality,
                &tied_conflict,
                InterferenceView::published(&tied_conflict.interference),
                &mut DomainScratch::default()
            )
            .unwrap_err(),
            RegisterHomeError::TiedRegistersInterfere {
                function: 0,
                lower: 0,
                higher: 1,
            }
        );

        // Negative 2: singleton fast-path (no ties or edge transfers) rejects self-early-clobber.
        let self_conflict = base_ranges(false, mk_early(0, 0));
        assert_eq!(
            build_domains_reusing(
                0,
                &legality,
                &self_conflict,
                InterferenceView::published(&self_conflict.interference),
                &mut DomainScratch::default()
            )
            .unwrap_err(),
            RegisterHomeError::TiedRegistersInterfere {
                function: 0,
                lower: 0,
                higher: 0,
            }
        );

        // Positive: early-clobber between distinct domains (v2 vs tied {v0, v1}) succeeds.
        let disjoint = base_ranges(true, mk_early(2, 0));
        let mut scratch = DomainScratch::default();
        let domains = build_domains_reusing(
            0,
            &legality,
            &disjoint,
            InterferenceView::published(&disjoint.interference),
            &mut scratch,
        )
        .unwrap();
        assert_eq!(domains.len(), 2);
    }
}
