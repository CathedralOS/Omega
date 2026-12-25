// Failed-domain interference pressure analysis, per-function candidate roster
// bookkeeping, and spill/split/rematerialization ranking for recovery.

#[cfg(feature = "allocation-research")]
use super::retention::Retention;
use super::*;
use crate::register_mask::RegisterMask;

pub(crate) struct FailedDomain<'ranges> {
    function: usize,
    ranges: &'ranges FunctionLiveRanges,
    index: Option<&'ranges BatchFunctionIndex>, // When present, supplies prebuilt adjacency and loop-use tables; otherwise we fall back to owned components and linear range scans.
    pub(super) members: Vec<VirtualRegisterId>, // Sorted members of the failed same-home component (or just the single failing register when `intrinsic` is true).
    components: Option<crate::allocation::assignment::same_home::SameHomeComponents>, // Owned fallback when `index` is None.
    loop_uses: Option<Vec<u64>>, // Owned fallback loop-use counts indexed by VirtualRegisterId when `index` is None.
    pressure: Vec<(VirtualRegisterId, usize)>, // Sorted `(component_leader, overlapping_member_count)` pairs for component-level relief queries.
    pub(super) direct_pressure: Vec<(VirtualRegisterId, usize)>, // Sorted `(register, overlapping_member_count)` pairs including the failed members themselves.
    failed_unit_mask: RegisterMask, // Physical register unit mask of the failed component (`RegisterMask::ALL` when unindexed).
    pub(super) intrinsic: bool, // True for NoCommonCandidate / UnresolvedEntryTransitions, where only the failing register itself can relieve the failure.
}

impl<'ranges> FailedDomain<'ranges> {
    fn components(&self) -> &crate::allocation::assignment::same_home::SameHomeComponents {
        if let Some(index) = self.index {
            &index.components
        } else {
            self.components
                .as_ref()
                .expect("FailedDomain carries either BatchFunctionIndex or owned components")
        }
    }

    pub(crate) fn of_indexed(
        failure: &crate::allocation::RegisterHomeError,
        range_functions: &'ranges [std::sync::Arc<FunctionLiveRanges>],
        batch_indices: &'ranges [Option<BatchFunctionIndex>],
    ) -> Option<Self> {
        let (function, register, intrinsic) = match failure {
            crate::allocation::RegisterHomeError::NoCompatibleHome { function, register } => {
                (*function, *register, false)
            }
            crate::allocation::RegisterHomeError::NoCommonCandidate { function, register }
            | crate::allocation::RegisterHomeError::UnresolvedEntryTransitions {
                function,
                register,
                ..
            } => (*function, *register, true),
            crate::allocation::RegisterHomeError::RootMismatch
            | crate::allocation::RegisterHomeError::FunctionMismatch { .. }
            | crate::allocation::RegisterHomeError::VirtualRegisterMismatch { .. }
            | crate::allocation::RegisterHomeError::NoLivePoints { .. }
            | crate::allocation::RegisterHomeError::IntervalOverflow { .. }
            | crate::allocation::RegisterHomeError::UnknownOrIncompatibleView { .. }
            | crate::allocation::RegisterHomeError::UnsupportedTiedTopology { .. }
            | crate::allocation::RegisterHomeError::UnsupportedEdgeTransfer { .. }
            | crate::allocation::RegisterHomeError::TiedRegistersInterfere { .. }
            | crate::allocation::RegisterHomeError::NoCommonTiedComponent { .. } => return None,
        };
        let function_ranges = range_functions.get(function)?;
        let mut domain = if let Some(index) = batch_indices.get(function).and_then(Option::as_ref) {
            Self::in_function_indexed(
                function,
                function_ranges,
                index,
                VirtualRegisterId(register),
            )
        } else {
            Self::in_function(function, function_ranges, VirtualRegisterId(register))
        };
        if intrinsic {
            domain.members = vec![VirtualRegisterId(register)];
            domain.direct_pressure = vec![(VirtualRegisterId(register), 1)];
            domain.intrinsic = true;
        }
        Some(domain)
    }

    pub(crate) fn in_function_indexed(
        function: usize,
        ranges: &'ranges FunctionLiveRanges,
        index: &'ranges BatchFunctionIndex,
        leader: VirtualRegisterId,
    ) -> Self {
        let members = index.components.members(leader);
        let failed_unit_mask = index.component_unit_mask(leader);
        if let [member] = members.as_slice() {
            let raw_neighbors = index.register_neighbors(ranges, *member);
            let neighbors: Vec<VirtualRegisterId> = raw_neighbors
                .iter()
                .copied()
                .filter(|&neighbor| index.units_overlap_mask(neighbor, failed_unit_mask))
                .collect();
            let split = neighbors.partition_point(|&neighbor| neighbor < *member);
            let mut direct_pressure = Vec::with_capacity(neighbors.len() + 1);
            for &neighbor in &neighbors[..split] {
                direct_pressure.push((neighbor, 1));
            }
            direct_pressure.push((*member, 1));
            for &neighbor in &neighbors[split..] {
                direct_pressure.push((neighbor, 1));
            }
            let pressure = if neighbors
                .iter()
                .all(|&other| index.components.leader(other) == other)
            {
                neighbors.iter().map(|&neighbor| (neighbor, 1)).collect()
            } else {
                let reg_count = index.live_points.len();
                // Use a flat bitset to deduplicate component leaders in O(deg)
                // when neighbor fanout is high and IDs fit in a small table;
                // otherwise sort+dedup avoids allocating a sparse bitset.
                if neighbors.len() > 256 && reg_count <= 65_536 {
                    let mut bits = vec![0u64; reg_count.div_ceil(64)];
                    let mut overflow = false;
                    for &other in neighbors.iter() {
                        let leader = index.components.leader(other).0 as usize;
                        if leader >= reg_count {
                            overflow = true;
                            break;
                        }
                        bits[leader >> 6] |= 1u64 << (leader & 63);
                    }
                    if !overflow {
                        let mut pressure = Vec::with_capacity(neighbors.len());
                        for (word_idx, mut word) in bits.into_iter().enumerate() {
                            while word != 0 {
                                let bit = word.trailing_zeros() as usize;
                                word &= word - 1;
                                pressure
                                    .push((VirtualRegisterId(((word_idx << 6) | bit) as u32), 1));
                            }
                        }
                        pressure
                    } else {
                        let mut covered: Vec<VirtualRegisterId> = neighbors
                            .iter()
                            .map(|&other| index.components.leader(other))
                            .collect();
                        covered.sort_unstable();
                        covered.dedup();
                        covered
                            .into_iter()
                            .map(|component| (component, 1))
                            .collect()
                    }
                } else {
                    let mut covered: Vec<VirtualRegisterId> = neighbors
                        .iter()
                        .map(|&other| index.components.leader(other))
                        .collect();
                    covered.sort_unstable();
                    covered.dedup();
                    covered
                        .into_iter()
                        .map(|component| (component, 1))
                        .collect()
                }
            };
            return Self {
                function,
                ranges,
                index: Some(index),
                members,
                components: None,
                loop_uses: None,
                pressure,
                direct_pressure,
                failed_unit_mask,
                intrinsic: false,
            };
        }
        let reg_count = index.live_points.len();
        let total_neighbors: usize = members
            .iter()
            .map(|&member| index.register_degree(member))
            .sum();
        // Stamp arrays count distinct failed members per neighbor without
        // sorting `(neighbor, member)` pairs; fall back to sort+dedup when the
        // register space or member count exceeds the compact u16 bounds.
        let (pressure, direct_pressure) = if total_neighbors > 256
            && reg_count <= 16_384
            && members.len() < u16::MAX as usize
            && members.iter().all(|member| (member.0 as usize) < reg_count)
        {
            let mut pressure_counts = vec![0u16; reg_count];
            let mut pressure_stamp = vec![0u16; reg_count];
            let mut direct_counts = vec![0u16; reg_count];
            let mut direct_stamp = vec![0u16; reg_count];
            let mut overflow = false;
            for (member_idx, &member) in members.iter().enumerate() {
                let stamp = (member_idx + 1) as u16;
                let m_idx = member.0 as usize;
                if direct_stamp[m_idx] != stamp {
                    direct_stamp[m_idx] = stamp;
                    direct_counts[m_idx] += 1;
                }
                for &other in index.register_neighbors(ranges, member).iter() {
                    if !index.units_overlap_mask(other, failed_unit_mask) {
                        continue;
                    }
                    let o_idx = other.0 as usize;
                    let leader = index.components.leader(other);
                    let l_idx = leader.0 as usize;
                    if o_idx >= reg_count || l_idx >= reg_count {
                        overflow = true;
                        break;
                    }
                    if direct_stamp[o_idx] != stamp {
                        direct_stamp[o_idx] = stamp;
                        direct_counts[o_idx] += 1;
                    }
                    if pressure_stamp[l_idx] != stamp {
                        pressure_stamp[l_idx] = stamp;
                        pressure_counts[l_idx] += 1;
                    }
                }
                if overflow {
                    break;
                }
            }
            if !overflow {
                let pressure = pressure_counts
                    .into_iter()
                    .enumerate()
                    .filter_map(|(id, count)| {
                        (count > 0).then_some((VirtualRegisterId(id as u32), count as usize))
                    })
                    .collect();
                let direct_pressure = direct_counts
                    .into_iter()
                    .enumerate()
                    .filter_map(|(id, count)| {
                        (count > 0).then_some((VirtualRegisterId(id as u32), count as usize))
                    })
                    .collect();
                (pressure, direct_pressure)
            } else {
                Self::collect_multi_member_pressures(&members, failed_unit_mask, ranges, index)
            }
        } else {
            Self::collect_multi_member_pressures(&members, failed_unit_mask, ranges, index)
        };
        Self {
            function,
            ranges,
            index: Some(index),
            members,
            components: None,
            loop_uses: None,
            pressure,
            direct_pressure,
            failed_unit_mask,
            intrinsic: false,
        }
    }

    fn collect_multi_member_pressures(
        members: &[VirtualRegisterId],
        failed_unit_mask: RegisterMask,
        ranges: &FunctionLiveRanges,
        index: &BatchFunctionIndex,
    ) -> (
        Vec<(VirtualRegisterId, usize)>,
        Vec<(VirtualRegisterId, usize)>,
    ) {
        let mut covered = Vec::new();
        let mut direct_covered = Vec::new();
        for &member in members {
            direct_covered.push((member, member));
            for &other in index.register_neighbors(ranges, member).iter() {
                if !index.units_overlap_mask(other, failed_unit_mask) {
                    continue;
                }
                covered.push((index.components.leader(other), member));
                direct_covered.push((other, member));
            }
        }
        covered.sort_unstable();
        covered.dedup();
        let pressure = region_counts(covered);
        direct_covered.sort_unstable();
        direct_covered.dedup();
        let direct_pressure = region_counts(direct_covered);
        (pressure, direct_pressure)
    }

    pub(crate) fn in_function(
        function: usize,
        ranges: &'ranges FunctionLiveRanges,
        leader: VirtualRegisterId,
    ) -> Self {
        let components =
            crate::allocation::assignment::same_home::SameHomeComponents::from_ranges(ranges);
        let members = components.members(leader);
        let mut covered = Vec::new();
        let mut direct_covered = Vec::new();
        for &member in &members {
            direct_covered.push((member, member));
        }
        for pair in &ranges.interference {
            for (member, other) in [(pair.lower, pair.higher), (pair.higher, pair.lower)] {
                if members.binary_search(&member).is_ok() {
                    covered.push((components.leader(other), member));
                    direct_covered.push((other, member));
                }
            }
        }
        covered.sort_unstable();
        covered.dedup();
        let pressure = region_counts(covered);
        direct_covered.sort_unstable();
        direct_covered.dedup();
        let direct_pressure = region_counts(direct_covered);
        let max_reg_id =
            ranges
                .virtual_registers
                .iter()
                .map(|range| range.virtual_register.0 as usize)
                .chain(
                    ranges
                        .interference
                        .iter()
                        .flat_map(|pair| [pair.lower.0 as usize, pair.higher.0 as usize]),
                )
                .chain(ranges.edge_transfers.iter().flat_map(|transfer| {
                    [transfer.argument.0 as usize, transfer.parameter.0 as usize]
                }))
                .max()
                .unwrap_or(0);
        let loop_uses = super::candidates::compute_loop_uses(ranges, None, max_reg_id);
        Self {
            function,
            ranges,
            index: None,
            members,
            components: Some(components),
            loop_uses: Some(loop_uses),
            pressure,
            direct_pressure,
            failed_unit_mask: RegisterMask::ALL,
            intrinsic: false,
        }
    }

    #[cfg(test)]
    pub(crate) fn relief(&self, function: usize, register: VirtualRegisterId) -> usize {
        if function != self.function {
            return 0;
        }
        if self.members.binary_search(&register).is_ok() {
            return 1;
        }
        if self.intrinsic {
            return 0;
        }
        self.pressure
            .binary_search_by_key(&self.components().leader(register), |(component, _)| {
                *component
            })
            .map_or(0, |position| self.pressure[position].1)
    }

    pub(super) fn retain_unrelieved(
        &self,
        victim: VirtualRegisterId,
        pending: &mut Vec<crate::allocation::RegisterHomeError>,
    ) {
        if pending.is_empty() {
            return;
        }
        let components = self.components();
        let component = components.leader(victim);
        if self.members.binary_search(&victim).is_ok() {
            {
                pending.retain(|failure| match failure {
                    crate::allocation::RegisterHomeError::NoCompatibleHome {
                        function,
                        register,
                    } => {
                        *function == self.function
                            && components.leader(VirtualRegisterId(*register)) != component
                    }
                    crate::allocation::RegisterHomeError::RootMismatch
                    | crate::allocation::RegisterHomeError::FunctionMismatch { .. }
                    | crate::allocation::RegisterHomeError::VirtualRegisterMismatch { .. }
                    | crate::allocation::RegisterHomeError::UnresolvedEntryTransitions { .. }
                    | crate::allocation::RegisterHomeError::NoLivePoints { .. }
                    | crate::allocation::RegisterHomeError::IntervalOverflow { .. }
                    | crate::allocation::RegisterHomeError::NoCommonCandidate { .. }
                    | crate::allocation::RegisterHomeError::UnknownOrIncompatibleView { .. }
                    | crate::allocation::RegisterHomeError::UnsupportedTiedTopology { .. }
                    | crate::allocation::RegisterHomeError::UnsupportedEdgeTransfer { .. }
                    | crate::allocation::RegisterHomeError::TiedRegistersInterfere { .. }
                    | crate::allocation::RegisterHomeError::NoCommonTiedComponent { .. } => false,
                });
            };
            return;
        }
        let interferes_with_failed = |leader: VirtualRegisterId| -> bool {
            !self.intrinsic
                && self
                    .pressure
                    .binary_search_by_key(&leader, |&(component, _)| component)
                    .is_ok()
        };
        if let Some(index) = self.index {
            let victim_unit_mask = index.component_unit_mask(victim);
            // Interference is symmetric. The batch already indexed every pending
            // failure and its tied/edge peers. Query those rows instead of scanning
            // the entire graph to build a reverse row for each spill victim.
            let victims = components.members_slice(component);
            let interferes_with_victim = |leader| {
                components.members_slice(leader).iter().any(|&member| {
                    let neighbors = index.register_neighbors(self.ranges, member);
                    if victims.len() == 1 {
                        neighbors.binary_search(&component).is_ok()
                    } else {
                        neighbors
                            .iter()
                            .any(|&other| components.leader(other) == component)
                    }
                })
            };
            pending.retain(|failure| match failure {
                crate::allocation::RegisterHomeError::NoCompatibleHome { function, register } => {
                    let register = VirtualRegisterId(*register);
                    let leader = components.leader(register);
                    *function == self.function
                        && self.members.binary_search(&register).is_err()
                        && leader != component
                        && (!index.units_overlap_mask(register, victim_unit_mask)
                            || interferes_with_failed(leader)
                            || !interferes_with_victim(leader))
                }
                crate::allocation::RegisterHomeError::RootMismatch
                | crate::allocation::RegisterHomeError::FunctionMismatch { .. }
                | crate::allocation::RegisterHomeError::VirtualRegisterMismatch { .. }
                | crate::allocation::RegisterHomeError::UnresolvedEntryTransitions { .. }
                | crate::allocation::RegisterHomeError::NoLivePoints { .. }
                | crate::allocation::RegisterHomeError::IntervalOverflow { .. }
                | crate::allocation::RegisterHomeError::NoCommonCandidate { .. }
                | crate::allocation::RegisterHomeError::UnknownOrIncompatibleView { .. }
                | crate::allocation::RegisterHomeError::UnsupportedTiedTopology { .. }
                | crate::allocation::RegisterHomeError::UnsupportedEdgeTransfer { .. }
                | crate::allocation::RegisterHomeError::TiedRegistersInterfere { .. }
                | crate::allocation::RegisterHomeError::NoCommonTiedComponent { .. } => false,
            });
            return;
        }
        let mut relieved = vec![component];
        for pair in &self.ranges.interference {
            let lower = components.leader(pair.lower);
            let higher = components.leader(pair.higher);
            if lower == component {
                relieved.push(higher);
            }
            if higher == component {
                relieved.push(lower);
            }
        }
        relieved.sort_unstable();
        relieved.dedup();
        pending.retain(|failure| match failure {
            crate::allocation::RegisterHomeError::NoCompatibleHome { function, register } => {
                if *function != self.function {
                    return false;
                }
                let reg = VirtualRegisterId(*register);
                if self.members.binary_search(&reg).is_ok() {
                    return false;
                }
                let leader = components.leader(reg);
                leader != component
                    && (relieved.binary_search(&leader).is_err() || interferes_with_failed(leader))
            }
            crate::allocation::RegisterHomeError::RootMismatch
            | crate::allocation::RegisterHomeError::FunctionMismatch { .. }
            | crate::allocation::RegisterHomeError::VirtualRegisterMismatch { .. }
            | crate::allocation::RegisterHomeError::UnresolvedEntryTransitions { .. }
            | crate::allocation::RegisterHomeError::NoLivePoints { .. }
            | crate::allocation::RegisterHomeError::IntervalOverflow { .. }
            | crate::allocation::RegisterHomeError::NoCommonCandidate { .. }
            | crate::allocation::RegisterHomeError::UnknownOrIncompatibleView { .. }
            | crate::allocation::RegisterHomeError::UnsupportedTiedTopology { .. }
            | crate::allocation::RegisterHomeError::UnsupportedEdgeTransfer { .. }
            | crate::allocation::RegisterHomeError::TiedRegistersInterfere { .. }
            | crate::allocation::RegisterHomeError::NoCommonTiedComponent { .. } => false,
        });
    }

    pub(crate) fn function(&self) -> usize {
        self.function
    }

    pub(super) fn direct_pressure_len(&self) -> usize {
        self.direct_pressure.len()
    }

    #[inline]
    fn neighbor_degree(&self, register: VirtualRegisterId) -> usize {
        self.index
            .map_or(0, |index| index.register_degree(register))
    }

    fn direct_relief(&self, register: VirtualRegisterId) -> usize {
        self.direct_pressure
            .binary_search_by_key(&register, |&(reg, _)| reg)
            .map_or(0, |position| self.direct_pressure[position].1)
    }

    pub(super) fn visit_rewrite_candidates(
        &self,
        scope: RewriteScope,
        mut visit: impl FnMut(VirtualRegisterId, usize),
    ) {
        if matches!(scope, RewriteScope::FailedDomain) {
            for &member in &self.members {
                visit(member, self.direct_relief(member));
            }
        } else {
            self.visit_overlapping_registers_with_direct_relief(visit);
        }
    }

    fn visit_overlapping_registers_with_direct_relief(
        &self,
        mut visit: impl FnMut(VirtualRegisterId, usize),
    ) {
        for &(reg, count) in &self.direct_pressure {
            visit(reg, count);
        }
        if !self.intrinsic {
            let components = self.components();
            for &(component, _) in &self.pressure {
                if components.has_multiple_members(component) {
                    components.visit_members(component, |member| {
                        if self
                            .direct_pressure
                            .binary_search_by_key(&member, |&(register, _)| register)
                            .is_err()
                        {
                            visit(member, 0);
                        }
                    });
                }
            }
        }
    }

    #[inline]
    fn live_points_of(&self, register: VirtualRegisterId) -> u64 {
        if let Some(index) = self.index {
            index
                .live_points
                .get(register.0 as usize)
                .copied()
                .unwrap_or(0)
        } else {
            self.ranges
                .virtual_registers
                .iter()
                .find(|range| range.virtual_register == register)
                .map_or(0, |range| {
                    self.ranges
                        .fragments(range)
                        .iter()
                        .map(|fragment| u64::from(fragment.end.0 - fragment.start.0))
                        .sum()
                })
        }
    }

    #[inline]
    fn occurrence_count_of(&self, register: VirtualRegisterId) -> u32 {
        if let Some(index) = self.index {
            index
                .occurrence_counts
                .get(register.0 as usize)
                .copied()
                .unwrap_or(0)
        } else {
            self.ranges
                .virtual_registers
                .iter()
                .find(|range| range.virtual_register == register)
                .map_or(0, |range| {
                    u32::try_from(range.occurrences.len()).unwrap_or(u32::MAX)
                })
        }
    }

    #[inline]
    fn is_zero_relief(&self, register: VirtualRegisterId) -> bool {
        if let Some(index) = self.index {
            index
                .zero_relief
                .get(register.0 as usize)
                .copied()
                .unwrap_or(false)
        } else {
            if self
                .ranges
                .edge_transfers
                .iter()
                .any(|transfer| transfer.argument == register || transfer.parameter == register)
            {
                return false;
            }
            self.ranges
                .virtual_registers
                .iter()
                .find(|range| range.virtual_register == register)
                .is_some_and(|range| {
                    let points: u64 = self
                        .ranges
                        .fragments(range)
                        .iter()
                        .map(|fragment| u64::from(fragment.end.0 - fragment.start.0))
                        .sum();
                    points > 0
                        && points <= 2
                        && range.fragments.len() == 1
                        && range.edge_connectors.is_empty()
                })
        }
    }

    #[inline]
    fn has_outside_views(&self, register: VirtualRegisterId) -> bool {
        self.index.is_some_and(|index| {
            self.failed_unit_mask != RegisterMask::ALL
                && (index.component_unit_mask(register) & !self.failed_unit_mask)
                    != RegisterMask::EMPTY
        })
    }

    #[inline]
    fn loop_uses_of(&self, register: VirtualRegisterId) -> u64 {
        if let Some(index) = self.index {
            index.loop_uses_of(self.ranges, register)
        } else if let Some(loop_uses) = &self.loop_uses {
            loop_uses.get(register.0 as usize).copied().unwrap_or(0)
        } else {
            0
        }
    }

    #[cfg(test)]
    pub(super) fn spill_priority(
        &self,
        function: usize,
        register: VirtualRegisterId,
    ) -> (bool, std::cmp::Reverse<u64>, usize, u64) {
        let direct_relief = if function == self.function {
            self.direct_relief(register)
        } else {
            0
        };
        (
            direct_relief > 0,
            std::cmp::Reverse(self.loop_uses_of(register)),
            direct_relief,
            self.live_points_of(register),
        )
    }
}

pub(super) fn region_counts(
    pairs: Vec<(VirtualRegisterId, VirtualRegisterId)>,
) -> Vec<(VirtualRegisterId, usize)> {
    let mut counts: Vec<(VirtualRegisterId, usize)> = Vec::new();
    for (register, _) in pairs {
        if let Some((previous, count)) = counts.last_mut()
            && *previous == register
        {
            *count += 1;
        } else {
            counts.push((register, 1));
        }
    }
    counts
}

#[cfg(test)]
pub(super) fn candidate_position<Priority: Ord + Copy>(
    failure: &crate::allocation::RegisterHomeError,
    roster: &[(usize, VirtualRegisterId)],
    mut overlaps: impl FnMut(&(usize, VirtualRegisterId)) -> bool,
    relief: impl Fn(&(usize, VirtualRegisterId)) -> Priority,
) -> Option<usize> {
    match failure {
        crate::allocation::RegisterHomeError::NoCompatibleHome { .. } => {}
        crate::allocation::RegisterHomeError::NoCommonCandidate { function, register }
        | crate::allocation::RegisterHomeError::UnresolvedEntryTransitions {
            function,
            register,
            ..
        } => {
            return roster
                .iter()
                .position(|candidate| *candidate == (*function, VirtualRegisterId(*register)));
        }
        crate::allocation::RegisterHomeError::RootMismatch
        | crate::allocation::RegisterHomeError::FunctionMismatch { .. }
        | crate::allocation::RegisterHomeError::VirtualRegisterMismatch { .. }
        | crate::allocation::RegisterHomeError::NoLivePoints { .. }
        | crate::allocation::RegisterHomeError::IntervalOverflow { .. }
        | crate::allocation::RegisterHomeError::UnknownOrIncompatibleView { .. }
        | crate::allocation::RegisterHomeError::UnsupportedTiedTopology { .. }
        | crate::allocation::RegisterHomeError::UnsupportedEdgeTransfer { .. }
        | crate::allocation::RegisterHomeError::TiedRegistersInterfere { .. }
        | crate::allocation::RegisterHomeError::NoCommonTiedComponent { .. } => return None,
    };
    roster
        .iter()
        .enumerate()
        .filter(|(_, candidate)| overlaps(candidate))
        .map(|(position, candidate)| (position, relief(candidate)))
        .min_by_key(|(position, relief)| (std::cmp::Reverse(*relief), *position))
        .map(|(position, _)| position)
}

const REMAT_UNCACHED: u8 = 0;
const REMAT_NONE: u8 = 1;
const REMAT_CHEAP_IMMEDIATE: u8 = 2;
const REMAT_IMMEDIATE: u8 = 3;
const REMAT_CHEAP_FRAME_ADDRESS: u8 = 4;
const REMAT_FRAME_ADDRESS: u8 = 5;

pub(super) struct FunctionRoster {
    #[cfg(feature = "allocation-research")]
    retention: Retention,
    pub(super) priorities: Vec<VirtualRegisterId>, // Optional frontier-search override ordering.
    function: usize,
    architecture: target::Architecture,
    entries: Vec<(usize, VirtualRegisterId)>,
    pos_by_reg: Vec<u32>, // Maps VirtualRegisterId -> index in `entries`; `u32::MAX` marks removed or non-candidate registers.
    split_inadmissible_bits: Vec<u64>, // Dense bitset indexed by VirtualRegisterId; avoids retrying known-inadmissible splits.
    remat_inadmissible_bits: Vec<u64>, // Dense bitset indexed by VirtualRegisterId; avoids retrying known-inadmissible rematerializations.
    /// Cached per-register `RematerializableKind` (`REMAT_*`) populated once
    /// while `BlockLookup` is warm so spill iterations never rebuild block
    /// lookups just to check defining instruction kinds.
    remat_kind_by_reg: Vec<u8>,
    /// Whether every active roster entry's fixed-definition status has been
    /// prefiltered; when `Some(0)`, no candidate can split.
    remaining_split_candidates: Option<usize>,
    /// Whether every active roster entry's rematerialization kind has been
    /// prefiltered; when `Some(0)`, no candidate can rematerialize.
    remaining_remat_candidates: Option<usize>,
}

impl FunctionRoster {
    pub(super) fn new(function: usize, entries: Vec<(usize, VirtualRegisterId)>) -> Self {
        let max_reg = entries
            .iter()
            .map(|&(_, reg)| reg.0 as usize)
            .max()
            .unwrap_or(0);
        let mut pos_by_reg = vec![u32::MAX; max_reg + 1];
        for (entry_index, &(_, reg)) in entries.iter().enumerate() {
            pos_by_reg[reg.0 as usize] = entry_index as u32;
        }
        Self {
            function,
            #[cfg(feature = "allocation-research")]
            retention: Retention::default(),
            priorities: Vec::new(),
            architecture: target::Architecture::Aarch64,
            entries,
            pos_by_reg,
            split_inadmissible_bits: Vec::new(),
            remat_inadmissible_bits: Vec::new(),
            remat_kind_by_reg: Vec::new(),
            remaining_split_candidates: None,
            remaining_remat_candidates: None,
        }
    }

    pub(super) fn with_function(
        function: usize,
        entries: Vec<(usize, VirtualRegisterId)>,
        body: Option<&selected_instructions::SelectedFunction>,
        architecture: target::Architecture,
    ) -> Self {
        let mut roster = Self::new(function, entries);
        roster.architecture = architecture;
        let Some(body) = body else {
            return roster;
        };
        #[cfg(feature = "allocation-research")]
        {
            roster.retention = Retention::observe(body);
        }
        let len = roster.pos_by_reg.len();
        roster.remat_kind_by_reg = vec![REMAT_NONE; len];
        // Precompute fixed-definition flags and dense instruction locations in a
        // single O(I) pass over `body.blocks` instead of calling `has_fixed_definition`
        // and `instruction_block` (each an O(B) scan over `OnceLock` entries) per register.
        let mut has_fixed_def = vec![false; len];
        let mut total_insts = 0usize;
        let mut max_inst_id = 0usize;
        for block in &body.blocks {
            total_insts += block.instructions.len() + 1;
            for inst in &block.instructions {
                max_inst_id = max_inst_id.max(inst.id.0 as usize);
                for operand in &inst.operands {
                    if operand.fixed_view.is_some()
                        && operand.access != register_model::RegisterOperandAccess::Use
                        && let Some(slot) =
                            has_fixed_def.get_mut(operand.virtual_register.0 as usize)
                    {
                        *slot = true;
                    }
                }
            }
            let term = selected_instructions::terminator_instruction(&block.terminator);
            max_inst_id = max_inst_id.max(term.id.0 as usize);
            for operand in &term.operands {
                if operand.fixed_view.is_some()
                    && operand.access != register_model::RegisterOperandAccess::Use
                    && let Some(slot) = has_fixed_def.get_mut(operand.virtual_register.0 as usize)
                {
                    *slot = true;
                }
            }
        }
        let dense_inst_limit = total_insts.saturating_mul(4).saturating_add(256);
        let inst_locs = if max_inst_id <= dense_inst_limit {
            let mut locs = vec![(u32::MAX, u32::MAX); max_inst_id + 1];
            for (block_idx, block) in body.blocks.iter().enumerate() {
                for (inst_idx, inst) in block.instructions.iter().enumerate() {
                    locs[inst.id.0 as usize] = (block_idx as u32, inst_idx as u32);
                }
            }
            Some(locs)
        } else {
            None
        };
        let mut split_count = 0usize;
        let mut remat_count = 0usize;
        for entry_index in 0..roster.entries.len() {
            let reg = roster.entries[entry_index].1;
            if has_fixed_def[reg.0 as usize] {
                split_count += 1;
            } else {
                roster.mark_split_inadmissible_raw(reg);
            }
            match rematerializable_kind_indexed(
                body,
                roster.architecture,
                reg,
                inst_locs.as_deref(),
            ) {
                Some(RematerializableKind::CheapImmediate) => {
                    roster.remat_kind_by_reg[reg.0 as usize] = REMAT_CHEAP_IMMEDIATE;
                    remat_count += 1;
                }
                Some(RematerializableKind::Immediate) => {
                    roster.remat_kind_by_reg[reg.0 as usize] = REMAT_IMMEDIATE;
                    remat_count += 1;
                }
                Some(RematerializableKind::CheapFrameAddress) => {
                    roster.remat_kind_by_reg[reg.0 as usize] = REMAT_CHEAP_FRAME_ADDRESS;
                    remat_count += 1;
                }
                Some(RematerializableKind::FrameAddress) => {
                    roster.remat_kind_by_reg[reg.0 as usize] = REMAT_FRAME_ADDRESS;
                    remat_count += 1;
                }
                None => {
                    roster.remat_kind_by_reg[reg.0 as usize] = REMAT_NONE;
                    roster.mark_remat_inadmissible_raw(reg);
                }
            }
        }
        roster.remaining_split_candidates = Some(split_count);
        roster.remaining_remat_candidates = Some(remat_count);
        roster
    }

    pub(super) fn for_target(mut self, architecture: target::Architecture) -> Self {
        self.architecture = architecture;
        self
    }

    pub(super) fn active_registers(&self) -> impl Iterator<Item = VirtualRegisterId> + '_ {
        self.entries
            .iter()
            .map(|&(_, register)| register)
            .filter(|&register| self.active_position(register).is_some())
    }

    #[inline]
    pub(super) fn active_position(&self, register: VirtualRegisterId) -> Option<u32> {
        self.pos_by_reg
            .get(register.0 as usize)
            .copied()
            .filter(|&position| position != u32::MAX)
    }

    #[inline]
    pub(super) fn remove_register(&mut self, register: VirtualRegisterId) {
        if let Some(slot) = self.pos_by_reg.get_mut(register.0 as usize)
            && *slot != u32::MAX
        {
            *slot = u32::MAX;
            if !self.is_split_inadmissible(register)
                && let Some(count) = &mut self.remaining_split_candidates
            {
                *count = count.saturating_sub(1);
            }
            if !self.is_remat_inadmissible(register)
                && let Some(count) = &mut self.remaining_remat_candidates
            {
                *count = count.saturating_sub(1);
            }
        }
    }

    #[inline]
    fn is_split_inadmissible(&self, register: VirtualRegisterId) -> bool {
        let word = (register.0 as usize) >> 6;
        self.split_inadmissible_bits
            .get(word)
            .is_some_and(|&bits| (bits & (1u64 << (register.0 & 63))) != 0)
    }

    #[inline]
    fn mark_split_inadmissible_raw(&mut self, register: VirtualRegisterId) -> bool {
        let word = (register.0 as usize) >> 6;
        if word >= self.split_inadmissible_bits.len() {
            self.split_inadmissible_bits.resize(word + 1, 0);
        }
        let mask = 1u64 << (register.0 & 63);
        let was_clear = (self.split_inadmissible_bits[word] & mask) == 0;
        self.split_inadmissible_bits[word] |= mask;
        was_clear
    }

    #[inline]
    fn mark_split_inadmissible(&mut self, register: VirtualRegisterId) {
        if self.mark_split_inadmissible_raw(register)
            && self.active_position(register).is_some()
            && let Some(count) = &mut self.remaining_split_candidates
        {
            *count = count.saturating_sub(1);
        }
    }

    #[inline]
    pub(super) fn is_remat_inadmissible(&self, register: VirtualRegisterId) -> bool {
        let word = (register.0 as usize) >> 6;
        self.remat_inadmissible_bits
            .get(word)
            .is_some_and(|&bits| (bits & (1u64 << (register.0 & 63))) != 0)
    }

    #[inline]
    fn mark_remat_inadmissible_raw(&mut self, register: VirtualRegisterId) -> bool {
        let word = (register.0 as usize) >> 6;
        if word >= self.remat_inadmissible_bits.len() {
            self.remat_inadmissible_bits.resize(word + 1, 0);
        }
        let mask = 1u64 << (register.0 & 63);
        let was_clear = (self.remat_inadmissible_bits[word] & mask) == 0;
        self.remat_inadmissible_bits[word] |= mask;
        was_clear
    }

    #[inline]
    pub(super) fn mark_remat_inadmissible(&mut self, register: VirtualRegisterId) {
        if self.mark_remat_inadmissible_raw(register)
            && self.active_position(register).is_some()
            && let Some(count) = &mut self.remaining_remat_candidates
        {
            *count = count.saturating_sub(1);
        }
    }

    #[inline]
    fn cached_remat_kind(
        &mut self,
        body: &selected_instructions::SelectedFunction,
        register: VirtualRegisterId,
    ) -> Option<RematerializableKind> {
        let register_index = register.0 as usize;
        if let Some(&tag) = self.remat_kind_by_reg.get(register_index)
            && tag != REMAT_UNCACHED
        {
            return match tag {
                REMAT_CHEAP_IMMEDIATE => Some(RematerializableKind::CheapImmediate),
                REMAT_IMMEDIATE => Some(RematerializableKind::Immediate),
                REMAT_CHEAP_FRAME_ADDRESS => Some(RematerializableKind::CheapFrameAddress),
                REMAT_FRAME_ADDRESS => Some(RematerializableKind::FrameAddress),
                _ => None,
            };
        }
        let kind = rematerializable_kind(body, self.architecture, register);
        if register_index >= self.remat_kind_by_reg.len() {
            self.remat_kind_by_reg
                .resize(register_index + 1, REMAT_UNCACHED);
        }
        self.remat_kind_by_reg[register_index] = match kind {
            Some(RematerializableKind::CheapImmediate) => REMAT_CHEAP_IMMEDIATE,
            Some(RematerializableKind::Immediate) => REMAT_IMMEDIATE,
            Some(RematerializableKind::CheapFrameAddress) => REMAT_CHEAP_FRAME_ADDRESS,
            Some(RematerializableKind::FrameAddress) => REMAT_FRAME_ADDRESS,
            None => REMAT_NONE,
        };
        kind
    }

    pub(super) fn extend(&mut self, iter: impl IntoIterator<Item = (usize, VirtualRegisterId)>) {
        self.remaining_split_candidates = None;
        self.remaining_remat_candidates = None;
        for (func, reg) in iter {
            let position = self.entries.len() as u32;
            self.entries.push((func, reg));
            let reg_idx = reg.0 as usize;
            if reg_idx >= self.pos_by_reg.len() {
                self.pos_by_reg.resize(reg_idx + 1, u32::MAX);
            }
            self.pos_by_reg[reg_idx] = position;
        }
    }

    pub(super) fn extend_with_function(
        &mut self,
        body: &selected_instructions::SelectedFunction,
        iter: impl IntoIterator<Item = (usize, VirtualRegisterId)>,
    ) {
        for (func, reg) in iter {
            let position = self.entries.len() as u32;
            self.entries.push((func, reg));
            let reg_idx = reg.0 as usize;
            if reg_idx >= self.pos_by_reg.len() {
                self.pos_by_reg.resize(reg_idx + 1, u32::MAX);
            }
            self.pos_by_reg[reg_idx] = position;
            if self.remaining_split_candidates.is_some() {
                if body.blocks.has_fixed_definition(reg) {
                    if let Some(count) = &mut self.remaining_split_candidates {
                        *count += 1;
                    }
                } else {
                    self.mark_split_inadmissible_raw(reg);
                }
            }
            if self.remaining_remat_candidates.is_some() {
                if reg_idx >= self.remat_kind_by_reg.len() {
                    self.remat_kind_by_reg.resize(reg_idx + 1, REMAT_UNCACHED);
                }
                match rematerializable_kind(body, self.architecture, reg) {
                    Some(RematerializableKind::CheapImmediate) => {
                        self.remat_kind_by_reg[reg_idx] = REMAT_CHEAP_IMMEDIATE;
                        if let Some(count) = &mut self.remaining_remat_candidates {
                            *count += 1;
                        }
                    }
                    Some(RematerializableKind::Immediate) => {
                        self.remat_kind_by_reg[reg_idx] = REMAT_IMMEDIATE;
                        if let Some(count) = &mut self.remaining_remat_candidates {
                            *count += 1;
                        }
                    }
                    Some(RematerializableKind::CheapFrameAddress) => {
                        self.remat_kind_by_reg[reg_idx] = REMAT_CHEAP_FRAME_ADDRESS;
                        if let Some(count) = &mut self.remaining_remat_candidates {
                            *count += 1;
                        }
                    }
                    Some(RematerializableKind::FrameAddress) => {
                        self.remat_kind_by_reg[reg_idx] = REMAT_FRAME_ADDRESS;
                        if let Some(count) = &mut self.remaining_remat_candidates {
                            *count += 1;
                        }
                    }
                    None => {
                        self.remat_kind_by_reg[reg_idx] = REMAT_NONE;
                        self.mark_remat_inadmissible_raw(reg);
                    }
                }
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "allocation-research", derive(Debug))]
struct SpillCandidateRank {
    #[cfg(feature = "allocation-research")]
    retain: bool,
    extra_occurrences: u32, // `occurrences.saturating_sub(2)`: proxy for reload sites beyond a single def+use.
    indirect: bool, // True when the candidate only shares a component with a neighbor, not direct interference.
    zero_relief: bool, // True for single-step def->use temps whose spill cannot reduce register pressure.
    has_outside_views: bool, // True when the candidate has legal physical units outside `failed_unit_mask` (e.g. caller-saved temps vs a call-crossing callee-saved shortage).
    next_use: Option<(u32, u64)>,
    weighted_uses: u64,
    static_accesses: u32,
    live_points: u64,
    not_member: bool,
    direct_relief: usize,
    register: VirtualRegisterId,
}

impl Ord for SpillCandidateRank {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        // Capping the span denominator at one local pressure window (`64` live
        // points) protects short intra-block temporaries via high use density
        // (`weighted_uses / live_points`) without letting function-wide hot values
        // (`tbl`, `out`) look artificially cheap just because their total span
        // spans hundreds of blocks.
        const MAX_RELIEF_SPAN: u64 = 64;
        // 1. Direct pressure on the failed domain precedes indirect peers.
        // 2. Multi-step live ranges precede zero-relief single-step temps
        //    (adjacent def -> use whose spill cannot break interference and
        //    adds an immediate store-to-load-forwarding stall).
        // 3. After any local next-use preference, compare weighted access
        //    costs per live point using exact u128 cross-multiplication.
        // 4. Tie-break: unplaced domain members, higher direct relief, longer
        //    live range, deterministic VirtualRegisterId.
        let self_span = self.live_points.clamp(1, MAX_RELIEF_SPAN);
        let other_span = other.live_points.clamp(1, MAX_RELIEF_SPAN);
        let relief = self
            .indirect
            .cmp(&other.indirect)
            .then_with(|| self.zero_relief.cmp(&other.zero_relief))
            .then_with(|| self.has_outside_views.cmp(&other.has_outside_views));
        #[cfg(feature = "allocation-research")]
        let relief = relief.then_with(|| self.retain.cmp(&other.retain));
        relief
            .then_with(|| other.next_use.cmp(&self.next_use))
            .then_with(|| {
                let lhs = u128::from(self.weighted_uses) * u128::from(other_span);
                let rhs = u128::from(other.weighted_uses) * u128::from(self_span);
                lhs.cmp(&rhs)
            })
            // A spill rewrites the whole range. For x86-64, use static
            // density only to break loop-density ties so post-loop uses
            // cannot outweigh a store and reload on every iteration.
            .then_with(|| {
                let lhs = u64::from(self.static_accesses) * other_span;
                let rhs = u64::from(other.static_accesses) * self_span;
                lhs.cmp(&rhs)
            })
            .then_with(|| self.extra_occurrences.cmp(&other.extra_occurrences))
            .then_with(|| self.not_member.cmp(&other.not_member))
            .then_with(|| other.direct_relief.cmp(&self.direct_relief))
            .then_with(|| other.live_points.cmp(&self.live_points))
            .then_with(|| self.register.cmp(&other.register))
    }
}

#[cfg(all(test, feature = "allocation-research"))]
#[test]
fn retention_preserves_direct_pressure_and_positive_relief_priority() {
    let ordinary = SpillCandidateRank {
        retain: false,
        extra_occurrences: 1,
        indirect: false,
        zero_relief: false,
        has_outside_views: false,
        next_use: None,
        weighted_uses: 0,
        static_accesses: 0,
        live_points: 16,
        not_member: false,
        direct_relief: 1,
        register: VirtualRegisterId(1),
    };
    let partial_sum = SpillCandidateRank {
        extra_occurrences: 0,
        register: VirtualRegisterId(2),
        ..ordinary
    };
    assert!(partial_sum < ordinary);
    let protected = SpillCandidateRank {
        retain: true,
        ..partial_sum
    };
    assert!(ordinary < protected);
    assert!(
        protected
            < SpillCandidateRank {
                indirect: true,
                ..ordinary
            }
    );
    assert!(
        protected
            < SpillCandidateRank {
                zero_relief: true,
                ..ordinary
            }
    );
}

impl PartialOrd for SpillCandidateRank {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

#[cfg(test)]
pub(super) fn select_roster_candidate(
    failure: &crate::allocation::RegisterHomeError,
    roster: &FunctionRoster,
    domain: Option<&FailedDomain<'_>>,
) -> Option<(usize, VirtualRegisterId)> {
    select_spill(failure, roster, domain).map(|(function, register, _)| (function, register))
}

pub(super) fn select_spill(
    failure: &crate::allocation::RegisterHomeError,
    roster: &FunctionRoster,
    domain: Option<&FailedDomain<'_>>,
) -> Option<(
    usize,
    VirtualRegisterId,
    Option<selected_instructions::SelectedBlockId>,
)> {
    let failed = match failure {
        crate::allocation::RegisterHomeError::NoCompatibleHome { register, .. } => {
            VirtualRegisterId(*register)
        }
        crate::allocation::RegisterHomeError::NoCommonCandidate { function, register }
        | crate::allocation::RegisterHomeError::UnresolvedEntryTransitions {
            function,
            register,
            ..
        } => {
            if *function != roster.function {
                return None;
            }
            let position = roster.active_position(VirtualRegisterId(*register))?;
            let (function, register) = roster.entries[position as usize];
            return Some((function, register, None));
        }
        crate::allocation::RegisterHomeError::RootMismatch
        | crate::allocation::RegisterHomeError::FunctionMismatch { .. }
        | crate::allocation::RegisterHomeError::VirtualRegisterMismatch { .. }
        | crate::allocation::RegisterHomeError::NoLivePoints { .. }
        | crate::allocation::RegisterHomeError::IntervalOverflow { .. }
        | crate::allocation::RegisterHomeError::UnknownOrIncompatibleView { .. }
        | crate::allocation::RegisterHomeError::UnsupportedTiedTopology { .. }
        | crate::allocation::RegisterHomeError::UnsupportedEdgeTransfer { .. }
        | crate::allocation::RegisterHomeError::TiedRegistersInterfere { .. }
        | crate::allocation::RegisterHomeError::NoCommonTiedComponent { .. } => return None,
    };
    let domain = domain?;
    if domain.function() != roster.function {
        return None;
    }
    let rank_by_density = roster.architecture == target::Architecture::X86_64;
    let site = domain.index.and_then(|index| {
        let topology = &index.topology;
        if topology.depths.is_empty() {
            return None;
        }
        super::next_use::PressureSite::at_definition(
            domain.ranges,
            topology,
            super::next_use::range_for(domain.ranges, failed)?,
        )
    });
    #[cfg(feature = "allocation-research")]
    let price_reloads = std::env::var_os("OMEGA_RESEARCH_IGNORE_RELOADS").is_none();
    #[cfg(not(feature = "allocation-research"))]
    let price_reloads = true;
    #[cfg(feature = "allocation-research")]
    let priorities = if roster.priorities.is_empty() {
        super::trace::priorities()
    } else {
        roster.priorities.clone()
    };
    #[cfg(not(feature = "allocation-research"))]
    let priorities = &roster.priorities;
    let mut preferred = None;
    let mut ordinary = None;
    let mut best: Option<(SpillCandidateRank, VirtualRegisterId)> = None;
    domain.visit_overlapping_registers_with_direct_relief(|reg, direct_relief| {
        if roster.active_position(reg).is_some() {
            let is_member = domain.members.binary_search(&reg).is_ok();
            let live_points = domain.live_points_of(reg);
            let occurrences = domain.occurrence_count_of(reg);
            let loop_uses = domain.loop_uses_of(reg);
            let key = SpillCandidateRank {
                #[cfg(feature = "allocation-research")]
                retain: roster.retention.protects(reg, live_points),
                extra_occurrences: if price_reloads {
                    occurrences.saturating_sub(2)
                } else {
                    0
                },
                indirect: direct_relief == 0,
                zero_relief: domain.is_zero_relief(reg),
                has_outside_views: domain.has_outside_views(reg),
                // Prefer values only needed after loop exits. Within the
                // same loop, the x86-64 spill rewrites the entire range:
                // a distant next use can still mean many reloads per trip.
                next_use: site.as_ref().and_then(|site| {
                    let range = super::next_use::range_for(domain.ranges, reg)?;
                    let (exits, steps) = site.distance(range)?;
                    Some((exits, if rank_by_density { 0 } else { steps }))
                }),
                weighted_uses: loop_uses,
                static_accesses: if rank_by_density {
                    occurrences.max(2)
                } else {
                    0
                },
                live_points,
                not_member: !is_member,
                direct_relief,
                register: reg,
            };
            #[cfg(feature = "allocation-research")]
            {
                super::trace::event(format_args!(
                    "candidate {key:?} split_excluded={} remat_kind={:?} remat_excluded={}",
                    roster.is_split_inadmissible(reg),
                    roster.remat_kind_by_reg.get(reg.0 as usize),
                    roster.is_remat_inadmissible(reg)
                ));
            }
            consider(priorities.as_slice(), &mut preferred, reg);
            let neutral = SpillCandidateRank {
                next_use: None,
                ..key
            };
            if ordinary.is_none_or(|(previous, _)| neutral < previous) {
                ordinary = Some((neutral, key.next_use));
            }
            if best.is_none_or(|(best_key, _)| key < best_key) {
                best = Some((key, reg));
            }
        }
    });
    // A nonresident victim relieves a different portion of the failed range.
    // Only compare distances when the ordinary victim competes at this site.
    let selected = match ordinary {
        Some((rank, None)) => Some(rank.register),
        _ => best.map(|(_, register)| register),
    }?;
    let selected = {
        let chosen = preferred.map_or(selected, |index| priorities[index]);
        #[cfg(feature = "allocation-research")]
        super::trace::event(format_args!(
            "choice default={} chosen={}",
            selected.0, chosen.0
        ));
        chosen
    };
    let pressure_block = site
        .filter(|_| rank_by_density)
        .map(|site| site.block.block);
    Some((roster.function, selected, pressure_block))
}

type ColdHeadroomKey = (
    std::cmp::Reverse<usize>,
    std::cmp::Reverse<usize>,
    std::cmp::Reverse<u64>,
    VirtualRegisterId,
);

fn insert_cold_headroom_candidate(
    top: &mut Vec<(ColdHeadroomKey, VirtualRegisterId)>,
    limit: usize,
    key: ColdHeadroomKey,
    register: VirtualRegisterId,
) {
    if limit == 0 {
        return;
    }
    if top.len() == limit && key >= top[limit - 1].0 {
        return;
    }
    let insert_pos = top.partition_point(|&(existing_key, _)| existing_key < key);
    if top.len() < limit {
        top.insert(insert_pos, (key, register));
    } else if insert_pos < limit {
        top.pop();
        top.insert(insert_pos, (key, register));
    }
}

/// Selects up to `limit` cold (`loop_uses == 0`), active, non-zero-relief
/// registers directly interfering with a heavily saturated failed domain so a
/// single spill batch can reserve reload scratch headroom without triggering
/// extra full reanalysis rounds.
pub(super) fn select_cold_headroom_candidates(
    domain: &FailedDomain<'_>,
    roster: &FunctionRoster,
    limit: usize,
) -> Vec<(usize, VirtualRegisterId)> {
    if domain.function() != roster.function || limit == 0 {
        return Vec::new();
    }
    let mut top: Vec<(ColdHeadroomKey, VirtualRegisterId)> = Vec::new();
    for &(reg, direct_relief) in &domain.direct_pressure {
        if direct_relief == 0
            || roster.active_position(reg).is_none()
            || domain.is_zero_relief(reg)
            || domain.has_outside_views(reg)
            || domain.loop_uses_of(reg) != 0
        {
            continue;
        }
        let key = (
            std::cmp::Reverse(domain.neighbor_degree(reg)),
            std::cmp::Reverse(direct_relief),
            std::cmp::Reverse(domain.live_points_of(reg)),
            reg,
        );
        if top.is_empty() {
            top.reserve(limit.min(domain.direct_pressure.len()));
        }
        insert_cold_headroom_candidate(&mut top, limit, key, reg);
    }
    top.into_iter()
        .map(|(_, reg)| (roster.function, reg))
        .collect()
}

/// The dominance of `function` in `selected`. One recovery step builds it
/// on first use and shares it with every split, rematerialization and spill
/// it tries on that program.
pub(super) fn step_dominance<'step>(
    built: &'step mut Option<BlockDominance>,
    selected: &impl ValidatedSelectedAnalysis,
    function: usize,
) -> Result<&'step BlockDominance, RuntimeSpillAllocationError> {
    let mismatch = || RuntimeSpillAllocationError::Rewrite(RuntimeSpillError::SourceMismatch);
    if built
        .as_ref()
        .is_none_or(|dominance| dominance.function() != function)
    {
        let body = selected
            .selected_plan()
            .functions
            .get(function)
            .ok_or_else(mismatch)?;
        *built = Some(
            BlockDominance::of_function(function, body)
                .map_err(RuntimeSpillAllocationError::Rewrite)?,
        );
    }
    built.as_ref().ok_or_else(mismatch)
}

pub(super) fn admissible_split_indexed(
    domain: Option<&FailedDomain<'_>>,
    scope: RewriteScope,
    roster: &mut FunctionRoster,
    selected: &impl ValidatedSelectedAnalysis,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
    dominance: &mut Option<BlockDominance>,
) -> Result<Option<((usize, VirtualRegisterId), ValidatedRuntimeSplit)>, RuntimeSpillAllocationError>
{
    let Some(domain) = domain else {
        return Ok(None);
    };
    if domain.function() != roster.function || roster.remaining_split_candidates == Some(0) {
        return Ok(None);
    }
    let plan = selected.selected_plan();
    let can_prefilter = roster.remaining_split_candidates.is_none()
        && plan.target == environment.target()
        && environment
            .constraint(environment.selected_keys_ref().copy_i64)
            .is_some();
    let function_body = if can_prefilter {
        plan.functions.get(domain.function())
    } else {
        None
    };
    let mut ordered: Vec<(
        (bool, std::cmp::Reverse<usize>, u32),
        (usize, VirtualRegisterId),
    )> = Vec::new();
    domain.visit_rewrite_candidates(scope, |reg, direct_relief| {
        let Some(position) = roster.active_position(reg) else {
            return;
        };
        if roster.is_split_inadmissible(reg) {
            return;
        }
        if let Some(body) = function_body
            && !body.blocks.has_fixed_definition(reg)
        {
            roster.mark_split_inadmissible(reg);
            return;
        }
        ordered.push((
            (
                domain.has_outside_views(reg),
                std::cmp::Reverse(direct_relief),
                position,
            ),
            (roster.function, reg),
        ));
    });
    if ordered.is_empty() {
        return Ok(None);
    }
    ordered.sort_unstable_by_key(|&(key, _)| key);
    for (_, (function, register)) in ordered {
        match split_selected_runtime_value(
            selected,
            function,
            register,
            environment,
            budget,
            step_dominance(dominance, selected, function)?,
        ) {
            Ok(split) => return Ok(Some(((function, register), split))),
            Err(error) if error.is_inadmissible() => {
                #[cfg(feature = "allocation-research")]
                super::trace::event(format_args!("split rejected={} {error:?}", register.0));
                roster.mark_split_inadmissible(register);
            }
            Err(error) => return Err(RuntimeSpillAllocationError::Split(error)),
        }
    }
    Ok(None)
}

pub(super) enum RematChoice {
    Queued((usize, VirtualRegisterId)),
    Applied(
        (usize, VirtualRegisterId),
        ValidatedRuntimeRematerialization,
    ),
}

pub(super) fn admissible_rematerialization_batched(
    domain: Option<&FailedDomain<'_>>,
    scope: RewriteScope,
    roster: &mut FunctionRoster,
    selected: &impl ValidatedSelectedAnalysis,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
    dominance: &mut Option<BlockDominance>,
    pending_remats: &mut crate::allocation::rewrites::runtime_rematerialization::rewrite::PendingRematBatch,
    allow_queue: bool,
) -> Result<Option<RematChoice>, RuntimeSpillAllocationError> {
    let candidates = ranked_rematerializations(domain, scope, roster, selected, environment);
    if candidates.is_empty() {
        return Ok(None);
    }
    let cand_len = candidates.len();
    let admit_context = if cand_len >= 2 {
        let function_index = candidates[0].1.0;
        let plan = selected.selected_plan();
        plan.functions.get(function_index).and_then(|function| {
            crate::allocation::rewrites::runtime_rematerialization::admission::BatchAdmitContext::build(
                plan, function, budget,
            )
        })
    } else {
        None
    };
    for (_, (function, register)) in candidates {
        let step_dom = step_dominance(dominance, selected, function)?;
        let can_queue = allow_queue
            && (pending_remats.is_empty() || pending_remats.function() == Some(function));
        if can_queue {
            match crate::allocation::rewrites::runtime_rematerialization::admission::admit_with_context(
                selected,
                function,
                register,
                environment,
                budget,
                step_dom,
                pending_remats.added_uses(),
                admit_context.as_ref(),
            ) {
                Ok(admitted) if admitted.can_batch_zero_input() => {
                    pending_remats.push(function, admitted.into_owned_template());
                    return Ok(Some(RematChoice::Queued((function, register))));
                }
                Ok(_) => {
                    if let Ok(remat) = crate::allocation::rewrites::runtime_rematerialization::rewrite::rematerialize_selected_runtime_value_with_context(
                        selected,
                        function,
                        register,
                        environment,
                        budget,
                        step_dom,
                        admit_context.as_ref(),
                    ) {
                        return Ok(Some(RematChoice::Applied((function, register), remat)));
                    }
                    roster.mark_remat_inadmissible(register);
                }
                Err(_) => {
                    roster.mark_remat_inadmissible(register);
                }
            }
        } else {
            match crate::allocation::rewrites::runtime_rematerialization::rewrite::rematerialize_selected_runtime_value_with_context(
                selected,
                function,
                register,
                environment,
                budget,
                step_dom,
                admit_context.as_ref(),
            ) {
                Ok(remat) => return Ok(Some(RematChoice::Applied((function, register), remat))),
                Err(_) => roster.mark_remat_inadmissible(register),
            }
        }
    }
    Ok(None)
}

pub(super) fn admissible_rematerialization_indexed(
    domain: Option<&FailedDomain<'_>>,
    scope: RewriteScope,
    roster: &mut FunctionRoster,
    selected: &impl ValidatedSelectedAnalysis,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
    dominance: &mut Option<BlockDominance>,
) -> Result<
    Option<(
        (usize, VirtualRegisterId),
        ValidatedRuntimeRematerialization,
    )>,
    RuntimeSpillAllocationError,
> {
    let mut unused =
        crate::allocation::rewrites::runtime_rematerialization::rewrite::PendingRematBatch::default(
        );
    let Some(choice) = admissible_rematerialization_batched(
        domain,
        scope,
        roster,
        selected,
        environment,
        budget,
        dominance,
        &mut unused,
        false,
    )?
    else {
        return Ok(None);
    };
    match choice {
        RematChoice::Applied(candidate, remat) => Ok(Some((candidate, remat))),
        RematChoice::Queued(_) => unreachable!("allow_queue is false"),
    }
}

pub(super) fn may_split(
    domain: &FailedDomain<'_>,
    scope: RewriteScope,
    roster: &FunctionRoster,
) -> bool {
    if roster.remaining_split_candidates == Some(0) {
        return false;
    }
    let mut possible = false;
    domain.visit_rewrite_candidates(scope, |register, _| {
        possible |=
            roster.active_position(register).is_some() && !roster.is_split_inadmissible(register);
    });
    possible
}

type RematerializationRank = (
    std::cmp::Reverse<usize>,
    u8,
    u64,
    u32,
    std::cmp::Reverse<u64>,
    VirtualRegisterId,
);

pub(super) fn ranked_rematerializations(
    domain: Option<&FailedDomain<'_>>,
    scope: RewriteScope,
    roster: &mut FunctionRoster,
    selected: &impl ValidatedSelectedAnalysis,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
) -> Vec<(RematerializationRank, (usize, VirtualRegisterId))> {
    // A single x86 MOV (including movabs) or LEA needs no spill store
    // and costs one instruction per use. Give these priority over memory
    // traffic even above the normal frequency caps. Keep the caps for
    // multi-instruction recipes, loads and other targets.
    const MAX_PREEMPTIVE_CHEAP_IMM_OCCURRENCES: u32 = 16;
    const MAX_PREEMPTIVE_IMM_OCCURRENCES: u32 = 4;
    const MAX_PREEMPTIVE_CHEAP_FRAME_ADDR_OCCURRENCES: u32 = 8;
    const MAX_PREEMPTIVE_FRAME_ADDR_OCCURRENCES: u32 = 3;

    let Some(domain) = domain else {
        return Vec::new();
    };
    if domain.function() != roster.function || roster.remaining_remat_candidates == Some(0) {
        return Vec::new();
    }
    let Some(body) = selected.selected_plan().functions.get(domain.function()) else {
        return Vec::new();
    };
    let mut ordered = Vec::new();
    let x86_gpr = (roster.architecture == target::Architecture::X86_64)
        .then(|| environment.constraint(environment.selected_keys_ref().materialize_i64))
        .flatten()
        .and_then(|row| row.operands.first())
        .map(|operand| operand.class);
    // In a large acyclic batch, rematerializing a neighbor can discard many
    // pending failures without freeing a home across the failed range. It
    // also ends the current spill batch. Let the first pass rematerialize
    // failed members and rank spills normally. Keep the wider search for
    // loops (where a cheap copy can save a hot spill) and for the retry.
    let large_acyclic_batch = domain.index.is_some_and(|index| {
        index.pressure_count > super::BATCH_THRESHOLD && index.topology.depths.is_empty()
    });
    let search_scope = if x86_gpr.is_some() && !large_acyclic_batch {
        RewriteScope::InterferingDomains
    } else {
        scope
    };
    domain.visit_rewrite_candidates(search_scope, |reg, direct_relief| {
        if direct_relief == 0
            || roster.active_position(reg).is_none()
            || roster.is_remat_inadmissible(reg)
            || domain.is_zero_relief(reg)
            || domain.has_outside_views(reg)
        {
            return;
        }
        let Some(kind) = roster.cached_remat_kind(body, reg) else {
            roster.mark_remat_inadmissible(reg);
            return;
        };
        let occs = domain.occurrence_count_of(reg);
        let max_occs = match kind {
            RematerializableKind::CheapImmediate => MAX_PREEMPTIVE_CHEAP_IMM_OCCURRENCES,
            RematerializableKind::Immediate => MAX_PREEMPTIVE_IMM_OCCURRENCES,
            RematerializableKind::CheapFrameAddress => MAX_PREEMPTIVE_CHEAP_FRAME_ADDR_OCCURRENCES,
            RematerializableKind::FrameAddress => MAX_PREEMPTIVE_FRAME_ADDR_OCCURRENCES,
        };
        let single_instruction = matches!(
            kind,
            RematerializableKind::CheapImmediate | RematerializableKind::CheapFrameAddress
        ) && body
            .virtual_register(reg)
            .is_some_and(|value| Some(value.class) == x86_gpr);
        if !single_instruction
            && (occs > max_occs
                || (matches!(scope, RewriteScope::FailedDomain)
                    && domain.members.binary_search(&reg).is_err()))
        {
            return;
        }
        ordered.push((
            (
                std::cmp::Reverse(direct_relief),
                if single_instruction { 0 } else { kind.rank() },
                match domain.index {
                    Some(index) if single_instruction => {
                        index.rematerialization_loop_cost(domain.ranges, body, reg)
                    }
                    _ => domain.loop_uses_of(reg),
                },
                occs.saturating_sub(1),
                std::cmp::Reverse(domain.live_points_of(reg)),
                reg,
            ),
            (roster.function, reg),
        ));
    });
    ordered.sort_unstable_by_key(|&(key, _)| key);
    ordered
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RematerializableKind {
    CheapImmediate,
    Immediate,
    CheapFrameAddress,
    FrameAddress,
}

impl RematerializableKind {
    #[inline]
    fn rank(self) -> u8 {
        match self {
            Self::CheapImmediate => 0,
            Self::Immediate => 1,
            Self::CheapFrameAddress => 2,
            Self::FrameAddress => 3,
        }
    }
}

/// Returns whether `value` materializes in a single `movz`/`movn` instruction
/// (at most one non-zero or non-`0xFFFF` 16-bit halfword).
#[inline]
fn is_single_halfword_immediate(value: u64) -> bool {
    let mut non_zero = 0u8;
    let mut non_ones = 0u8;
    for shift in [0u32, 16, 32, 48] {
        let half = ((value >> shift) & 0xFFFF) as u16;
        if half != 0 {
            non_zero += 1;
        }
        if half != 0xFFFF {
            non_ones += 1;
        }
    }
    non_zero <= 1 || non_ones <= 1
}

/// The caller offers only active candidates with measured overlap. Keep the
/// earliest listed one regardless of the allocator's traversal order.
pub(super) fn consider(
    priorities: &[VirtualRegisterId],
    preferred: &mut Option<usize>,
    candidate: VirtualRegisterId,
) {
    if let Some(index) = priorities.iter().position(|&choice| choice == candidate) {
        *preferred = Some(preferred.map_or(index, |previous| previous.min(index)));
    }
}

pub(super) fn cheap_frame(
    body: &selected_instructions::SelectedFunction,
    architecture: target::Architecture,
    register: VirtualRegisterId,
) -> bool {
    matches!(
        rematerializable_kind(body, architecture, register),
        Some(RematerializableKind::CheapFrameAddress)
    )
}

fn rematerializable_kind(
    body: &selected_instructions::SelectedFunction,
    architecture: target::Architecture,
    register: VirtualRegisterId,
) -> Option<RematerializableKind> {
    rematerializable_kind_indexed(body, architecture, register, None)
}

fn rematerializable_kind_indexed(
    body: &selected_instructions::SelectedFunction,
    architecture: target::Architecture,
    register: VirtualRegisterId,
    inst_locs: Option<&[(u32, u32)]>,
) -> Option<RematerializableKind> {
    let vreg = body.virtual_register(register)?;
    if vreg.entry_fixed_view.is_some() {
        return None;
    }
    let definition = match vreg.origin {
        selected_instructions::VirtualRegisterOrigin::InstructionResult { instruction, .. }
        | selected_instructions::VirtualRegisterOrigin::InstructionScratch {
            instruction, ..
        }
        | selected_instructions::VirtualRegisterOrigin::AbiTransport { instruction, .. } => {
            instruction
        }
        selected_instructions::VirtualRegisterOrigin::ActivationOwner
        | selected_instructions::VirtualRegisterOrigin::StructuralObservation { .. }
        | selected_instructions::VirtualRegisterOrigin::ScalarAbiAddress { .. }
        | selected_instructions::VirtualRegisterOrigin::SpillAddress { .. }
        | selected_instructions::VirtualRegisterOrigin::StructuralParameter { .. }
        | selected_instructions::VirtualRegisterOrigin::EntryParameter { .. }
        | selected_instructions::VirtualRegisterOrigin::BlockParameter { .. } => return None,
    };
    let (block_index, inst_index) = if let Some(locs) = inst_locs {
        let &(block_position, instruction_position) = locs.get(definition.0 as usize)?;
        if block_position == u32::MAX {
            return None;
        }
        (block_position as usize, instruction_position as usize)
    } else {
        let block_position = body.blocks.instruction_block(definition)?;
        let instruction_position = body
            .blocks
            .instruction_index_in_block(block_position, definition)?;
        (block_position, instruction_position)
    };
    let defined = body.blocks[block_index].instructions.get(inst_index)?;
    use selected_instructions::{RematerializationClass as Class, SelectedInstructionKind as Kind};
    match defined.kind.rematerialization_class() {
        Class::None
            if crate::allocation::rewrites::runtime_rematerialization::single_lea_offset(
                architecture,
                defined.kind,
            ) =>
        {
            Some(RematerializableKind::CheapFrameAddress)
        }
        Class::PackedMaterializeZero
        | Class::PackedMaterializeZero256
        | Class::PackedMaterializeZero512 => Some(RematerializableKind::CheapImmediate),
        Class::MaterializeI64 => {
            let Kind::MaterializeI64 { value } = defined.kind else {
                return None;
            };
            let bits = match value {
                semantic_vocabulary::IntegerValue::Signed(signed_value) => {
                    signed_value as i64 as u64
                }
                semantic_vocabulary::IntegerValue::Unsigned(unsigned_value) => {
                    unsigned_value as u64
                }
            };
            let cheap = match architecture {
                target::Architecture::X86_64 => true,
                target::Architecture::Aarch64 => is_single_halfword_immediate(bits),
                target::Architecture::Alpha
                | target::Architecture::Riscv64
                | target::Architecture::Wasm32
                | target::Architecture::Wasm64 => false,
            };
            if cheap {
                Some(RematerializableKind::CheapImmediate)
            } else {
                Some(RematerializableKind::Immediate)
            }
        }
        Class::LocalFrameAddress => {
            let Kind::FrameAddress {
                slot: selected_instructions::FrameStorageSlotId::Local(slot),
                ..
            } = defined.kind
            else {
                return None;
            };
            if architecture == target::Architecture::X86_64
                && body
                    .contracts
                    .local_storage_slots
                    .iter()
                    .find(|entry| entry.id == slot)
                    .is_some_and(|entry| entry.alignment <= 16)
            {
                Some(RematerializableKind::CheapFrameAddress)
            } else {
                Some(RematerializableKind::FrameAddress)
            }
        }
        Class::IncomingFrameAddress | Class::ByteLiteralImageAddress => {
            if architecture == target::Architecture::X86_64 {
                Some(RematerializableKind::CheapFrameAddress)
            } else {
                Some(RematerializableKind::FrameAddress)
            }
        }
        Class::PackedBroadcastGpr | Class::ReadOnlyPackedLoad => (architecture
            == target::Architecture::X86_64
            && defined.operands.len() == 2
            && defined.operands[0].fixed_view.is_none())
        .then_some(RematerializableKind::FrameAddress),
        Class::IncomingFrameLoad => Some(RematerializableKind::FrameAddress),
        Class::None | Class::MaterializeScalarFloatImmediate => None,
    }
}

#[cfg(test)]
mod tests {
    use super::{
        ColdHeadroomKey, VirtualRegisterId, insert_cold_headroom_candidate,
        is_single_halfword_immediate,
    };
    use std::cmp::Reverse;

    #[test]
    fn single_halfword_immediates_match_single_insn_constants() {
        assert!(is_single_halfword_immediate(0));
        assert!(is_single_halfword_immediate(1));
        assert!(is_single_halfword_immediate(1u64 << 26));
        assert!(is_single_halfword_immediate(1u64 << 30));
        assert!(is_single_halfword_immediate(u64::MAX));
        assert!(is_single_halfword_immediate(!(0x1234u64 << 16)));
        assert!(!is_single_halfword_immediate(0x0001_0001));
        assert!(!is_single_halfword_immediate(0x1234_5678_9ABC_DEF0));
    }

    #[test]
    fn bounded_cold_headroom_insertion_retains_best_ranked_subset() {
        let mut top: Vec<(ColdHeadroomKey, VirtualRegisterId)> = Vec::new();
        let candidates = [
            (
                (Reverse(10), Reverse(2), Reverse(20), VirtualRegisterId(0)),
                VirtualRegisterId(0),
            ),
            (
                (Reverse(15), Reverse(3), Reverse(30), VirtualRegisterId(1)),
                VirtualRegisterId(1),
            ),
            (
                (Reverse(15), Reverse(1), Reverse(80), VirtualRegisterId(3)),
                VirtualRegisterId(3),
            ),
            (
                (Reverse(15), Reverse(3), Reverse(40), VirtualRegisterId(2)),
                VirtualRegisterId(2),
            ),
        ];
        for (key, reg) in candidates {
            insert_cold_headroom_candidate(&mut top, 2, key, reg);
        }
        let picked: Vec<VirtualRegisterId> = top.into_iter().map(|(_, reg)| reg).collect();
        assert_eq!(picked, vec![VirtualRegisterId(2), VirtualRegisterId(1)]);

        let mut empty = Vec::new();
        insert_cold_headroom_candidate(&mut empty, 0, candidates[0].0, candidates[0].1);
        assert!(empty.is_empty());
    }
}
