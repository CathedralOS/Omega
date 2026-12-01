//! Failed-domain pressure analysis, candidate roster ranking, and split admissibility.

use super::*;

pub(crate) struct FailedDomain<'ranges> {
    function: usize,
    ranges: &'ranges FunctionLiveRanges,
    index: Option<&'ranges BatchFunctionIndex>,
    pub(super) members: Vec<VirtualRegisterId>,
    components: Option<crate::allocation::assignment::same_home::SameHomeComponents>,
    loop_uses: Option<Vec<u64>>,
    pressure: Vec<(VirtualRegisterId, usize)>,
    direct_pressure: Vec<(VirtualRegisterId, usize)>,
    pub(super) intrinsic: bool,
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
        batch_indices: &'ranges std::collections::BTreeMap<usize, BatchFunctionIndex>,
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
            _ => return None,
        };
        let function_ranges = range_functions.get(function)?;
        let mut domain = if let Some(index) = batch_indices.get(&function) {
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
        if let [member] = members.as_slice() {
            let neighbors = index.register_neighbors(*member);
            let split = neighbors.partition_point(|&r| r < *member);
            let mut direct_pressure = Vec::with_capacity(neighbors.len() + 1);
            for &r in &neighbors[..split] {
                direct_pressure.push((r, 1));
            }
            direct_pressure.push((*member, 1));
            for &r in &neighbors[split..] {
                direct_pressure.push((r, 1));
            }
            let pressure = if neighbors
                .iter()
                .all(|&other| index.components.leader(other) == other)
            {
                neighbors.iter().map(|&r| (r, 1)).collect()
            } else {
                let mut covered: Vec<VirtualRegisterId> = neighbors
                    .iter()
                    .map(|&other| index.components.leader(other))
                    .collect();
                covered.sort_unstable();
                covered.dedup();
                covered.into_iter().map(|c| (c, 1)).collect()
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
                intrinsic: false,
            };
        }
        let mut covered = Vec::new();
        let mut direct_covered = Vec::new();
        for &member in &members {
            direct_covered.push((member, member));
            for &other in index.register_neighbors(member) {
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
        Self {
            function,
            ranges,
            index: Some(index),
            members,
            components: None,
            loop_uses: None,
            pressure,
            direct_pressure,
            intrinsic: false,
        }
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
        let max_reg_id = ranges
            .virtual_registers
            .iter()
            .map(|r| r.virtual_register.0 as usize)
            .chain(
                ranges
                    .interference
                    .iter()
                    .flat_map(|p| [p.lower.0 as usize, p.higher.0 as usize]),
            )
            .chain(
                ranges
                    .edge_transfers
                    .iter()
                    .flat_map(|t| [t.argument.0 as usize, t.parameter.0 as usize]),
            )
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
                    _ => false,
                });
            };
            return;
        }
        let interferes_with_failed = |leader: VirtualRegisterId| -> bool {
            !self.intrinsic
                && self
                    .pressure
                    .binary_search_by_key(&leader, |&(c, _)| c)
                    .is_ok()
        };
        if let Some(index) = self.index {
            if !components.has_multiple_members(component) {
                let neighbors = index.register_neighbors(component);
                if neighbors
                    .iter()
                    .all(|&other| components.leader(other) == other)
                {
                    pending.retain(|failure| match failure {
                        crate::allocation::RegisterHomeError::NoCompatibleHome {
                            function,
                            register,
                        } => {
                            if *function != self.function {
                                return false;
                            }
                            let reg = VirtualRegisterId(*register);
                            if self.members.binary_search(&reg).is_ok() {
                                return false;
                            }
                            let leader = components.leader(reg);
                            leader != component
                                && (neighbors.binary_search(&leader).is_err()
                                    || interferes_with_failed(leader))
                        }
                        _ => false,
                    });
                    return;
                }
            }
            let mut relieved = vec![component];
            for member in components.members(component) {
                for &other in index.register_neighbors(member) {
                    relieved.push(components.leader(other));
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
                        && (relieved.binary_search(&leader).is_err()
                            || interferes_with_failed(leader))
                }
                _ => false,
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
            _ => false,
        });
    }

    pub(crate) fn function(&self) -> usize {
        self.function
    }

    #[cfg(test)]
    fn direct_relief(&self, register: VirtualRegisterId) -> usize {
        self.direct_pressure
            .binary_search_by_key(&register, |&(reg, _)| reg)
            .map_or(0, |pos| self.direct_pressure[pos].1)
    }

    fn visit_overlapping_registers_with_direct_relief(
        &self,
        mut f: impl FnMut(VirtualRegisterId, usize),
    ) {
        for &(reg, count) in &self.direct_pressure {
            f(reg, count);
        }
        if !self.intrinsic {
            let components = self.components();
            for &(component, _) in &self.pressure {
                if components.has_multiple_members(component) {
                    components.visit_members(component, |member| {
                        if self
                            .direct_pressure
                            .binary_search_by_key(&member, |&(r, _)| r)
                            .is_err()
                        {
                            f(member, 0);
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
                    range
                        .fragments
                        .iter()
                        .map(|fragment| u64::from(fragment.end.0 - fragment.start.0))
                        .sum()
                })
        }
    }

    #[inline]
    fn loop_uses_of(&self, register: VirtualRegisterId) -> u64 {
        let table = if let Some(index) = self.index {
            &index.loop_uses
        } else if let Some(loop_uses) = &self.loop_uses {
            loop_uses
        } else {
            return 0;
        };
        table.get(register.0 as usize).copied().unwrap_or(0)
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
        _ => return None,
    };
    roster
        .iter()
        .enumerate()
        .filter(|(_, candidate)| overlaps(candidate))
        .map(|(position, candidate)| (position, relief(candidate)))
        .min_by_key(|(position, relief)| (std::cmp::Reverse(*relief), *position))
        .map(|(position, _)| position)
}

pub(super) struct FunctionRoster {
    function: usize,
    entries: Vec<(usize, VirtualRegisterId)>,
    pos_by_reg: Vec<u32>,
    split_inadmissible_bits: Vec<u64>,
}

impl FunctionRoster {
    pub(super) fn new(function: usize, entries: Vec<(usize, VirtualRegisterId)>) -> Self {
        let max_reg = entries
            .iter()
            .map(|&(_, reg)| reg.0 as usize)
            .max()
            .unwrap_or(0);
        let mut pos_by_reg = vec![u32::MAX; max_reg + 1];
        for (idx, &(_, reg)) in entries.iter().enumerate() {
            pos_by_reg[reg.0 as usize] = idx as u32;
        }
        Self {
            function,
            entries,
            pos_by_reg,
            split_inadmissible_bits: Vec::new(),
        }
    }

    #[inline]
    fn active_position(&self, register: VirtualRegisterId) -> Option<u32> {
        self.pos_by_reg
            .get(register.0 as usize)
            .copied()
            .filter(|&pos| pos != u32::MAX)
    }

    #[inline]
    pub(super) fn remove_register(&mut self, register: VirtualRegisterId) {
        if let Some(slot) = self.pos_by_reg.get_mut(register.0 as usize) {
            *slot = u32::MAX;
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
    fn mark_split_inadmissible(&mut self, register: VirtualRegisterId) {
        let word = (register.0 as usize) >> 6;
        if word >= self.split_inadmissible_bits.len() {
            self.split_inadmissible_bits.resize(word + 1, 0);
        }
        self.split_inadmissible_bits[word] |= 1u64 << (register.0 & 63);
    }

    pub(super) fn extend(&mut self, iter: impl IntoIterator<Item = (usize, VirtualRegisterId)>) {
        for (func, reg) in iter {
            let pos = self.entries.len() as u32;
            self.entries.push((func, reg));
            let reg_idx = reg.0 as usize;
            if reg_idx >= self.pos_by_reg.len() {
                self.pos_by_reg.resize(reg_idx + 1, u32::MAX);
            }
            self.pos_by_reg[reg_idx] = pos;
        }
    }
}

pub(super) fn select_roster_candidate(
    failure: &crate::allocation::RegisterHomeError,
    roster: &FunctionRoster,
    domain: Option<&FailedDomain<'_>>,
) -> Option<(usize, VirtualRegisterId)> {
    match failure {
        crate::allocation::RegisterHomeError::NoCompatibleHome { .. } => {}
        crate::allocation::RegisterHomeError::NoCommonCandidate { function, register }
        | crate::allocation::RegisterHomeError::UnresolvedEntryTransitions {
            function,
            register,
            ..
        } => {
            if *function != roster.function {
                return None;
            }
            let pos = roster.active_position(VirtualRegisterId(*register))?;
            return Some(roster.entries[pos as usize]);
        }
        _ => return None,
    };
    let domain = domain?;
    if domain.function() != roster.function {
        return None;
    }
    // Prefer candidates that directly relieve the failed domain and minimize
    // loop-weighted uses (especially 0-use cold/outer values) so hot loop
    // accumulators stay in registers. Among equal loop-use counts, unplaced
    // component members precede neighbors, then higher direct relief, then
    // longer live ranges, with deterministic VirtualRegisterId tie-breaking.
    let mut best: Option<(
        (
            bool,
            u64,
            bool,
            std::cmp::Reverse<usize>,
            std::cmp::Reverse<u64>,
            VirtualRegisterId,
        ),
        VirtualRegisterId,
    )> = None;
    domain.visit_overlapping_registers_with_direct_relief(|reg, direct_relief| {
        if roster.active_position(reg).is_some() {
            let is_member = domain.members.binary_search(&reg).is_ok();
            let key = (
                direct_relief == 0,
                domain.loop_uses_of(reg),
                !is_member,
                std::cmp::Reverse(direct_relief),
                std::cmp::Reverse(domain.live_points_of(reg)),
                reg,
            );
            if best.is_none_or(|(best_key, _)| key < best_key) {
                best = Some((key, reg));
            }
        }
    });
    best.map(|(_, reg)| (roster.function, reg))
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

#[allow(clippy::too_many_arguments)]
pub(super) fn admissible_split_indexed(
    domain: Option<&FailedDomain<'_>>,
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
    if domain.function() != roster.function {
        return Ok(None);
    }
    let plan = selected.selected_plan();
    let can_prefilter = plan.target == environment.target()
        && environment
            .constraint(environment.selected_keys().copy_i64)
            .is_some();
    let function_body = if can_prefilter {
        plan.functions.get(domain.function())
    } else {
        None
    };
    let mut ordered: Vec<((std::cmp::Reverse<usize>, u32), (usize, VirtualRegisterId))> =
        Vec::new();
    domain.visit_overlapping_registers_with_direct_relief(|reg, direct_relief| {
        let Some(pos) = roster.active_position(reg) else {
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
            (std::cmp::Reverse(direct_relief), pos),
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
                roster.mark_split_inadmissible(register);
            }
            Err(error) => return Err(RuntimeSpillAllocationError::Split(error)),
        }
    }
    Ok(None)
}
