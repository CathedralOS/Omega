use super::{
    RuntimeSpillAllocation, RuntimeSpillAllocationError, RuntimeSpillFacts,
    RuntimeSpillManifestBase, RuntimeSpillSource, RuntimeSpillStep, RuntimeSpillStepRewrite,
};
use crate::allocation::assignment::home_assignment::compute::FunctionHomeReuse;
use crate::allocation::{
    BlockDominance, RuntimeSpillError, RuntimeSpillSpanPolicy, StagedOptimizedSelectedReanalysis,
    materialize_selected_fixed_occurrences, rematerialize_selected_runtime_value,
    spill_selected_runtime_value, spill_selected_runtime_value_with_crossing_status,
    split_selected_runtime_value,
};
use crate::allocation::{ValidatedRuntimeSpill, ValidatedRuntimeSplit, ValidatedSelectedAnalysis};
use optimization_core::OptimizationWorkBudget;
use register_homes::PostAllocationSelectedTransformation;
use selected_instruction_analyses::SelectedProgramView;
use selected_instruction_analyses::{
    RecoveryReanalysisError, SelectedProgramRef, StagedOptimizedAllocationLegality,
    UnsealedRecoveryFacts, ValidatedAllocationLegality, ValidatedAllocatorAvailability,
    ValidatedLiveRanges,
};
use selected_instructions::{
    FunctionLiveRanges, SelectedInstructionPlan, VirtualRegisterId, VirtualRegisterOrigin,
};

pub(crate) fn assign_source_reusing(
    source: &StagedOptimizedAllocationLegality,
    reuse: &mut FunctionHomeReuse,
) -> Result<crate::allocation::AssignedRegisterHomes, crate::allocation::RegisterHomeError> {
    assign_reusing(
        source.register_environment(),
        source.ranges(),
        source.legality(),
        Some(reuse),
    )
}

fn assign_reusing(
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    ranges: &ValidatedLiveRanges,
    legality: &ValidatedAllocationLegality,
    reuse: Option<&mut FunctionHomeReuse>,
) -> Result<crate::allocation::AssignedRegisterHomes, crate::allocation::RegisterHomeError> {
    crate::allocation::assignment::home_assignment::assign_register_homes_reusing(
        legality,
        ranges,
        environment,
        reuse,
    )
}

fn reanalyze_unsealed(
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    availability: &ValidatedAllocatorAvailability,
    previous: &impl ValidatedSelectedAnalysis,
    current_facts: &UnsealedRecoveryFacts,
    selected: &impl ValidatedSelectedAnalysis,
) -> Result<UnsealedRecoveryFacts, RuntimeSpillAllocationError> {
    current_facts
        .reanalyze_changed_functions(
            previous,
            selected,
            availability,
            environment.physical(),
            environment.reservations(),
        )
        .map_err(|error| match error {
            RecoveryReanalysisError::Liveness(error) => {
                RuntimeSpillAllocationError::Liveness(error)
            }
            RecoveryReanalysisError::Ranges(error) => RuntimeSpillAllocationError::Ranges(error),
            RecoveryReanalysisError::Legality(error) => {
                RuntimeSpillAllocationError::Legality(error)
            }
        })
}

#[allow(clippy::too_many_arguments)]
fn seal_recovery_facts(
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    availability: &ValidatedAllocatorAvailability,
    anchor_selected: &impl ValidatedSelectedAnalysis,
    anchor_ranges: &ValidatedLiveRanges,
    anchor_legality: &ValidatedAllocationLegality,
    unsealed: UnsealedRecoveryFacts,
    selected: &impl ValidatedSelectedAnalysis,
) -> Result<RuntimeSpillFacts, RuntimeSpillAllocationError> {
    let (liveness, ranges, legality) = unsealed
        .seal(
            anchor_selected,
            anchor_ranges,
            anchor_legality,
            selected,
            availability,
            environment.identity(),
        )
        .map_err(RuntimeSpillAllocationError::Legality)?;
    Ok(RuntimeSpillFacts {
        liveness,
        ranges,
        legality,
    })
}

struct SpillPressureProbe {
    rewrite: ValidatedRuntimeSpill,
    facts: UnsealedRecoveryFacts,
    failure: crate::allocation::RegisterHomeError,
}

impl SpillPressureProbe {
    fn reuse_for(
        self,
        bounded: &ValidatedRuntimeSpill,
    ) -> Option<(UnsealedRecoveryFacts, crate::allocation::RegisterHomeError)> {
        (self.rewrite.receipt() == bounded.receipt()
            && self.rewrite.transformed() == bounded.transformed())
        .then_some((self.facts, self.failure))
    }
}

pub(crate) fn candidates(
    plan: &SelectedInstructionPlan,
    function: usize,
) -> Vec<(usize, VirtualRegisterId)> {
    plan.functions
        .get(function)
        .into_iter()
        .flat_map(|body| {
            body.virtual_registers
                .iter()
                .filter(|register| is_recovery_candidate(body, register))
                .map(move |register| (function, register.id))
        })
        .collect()
}

/// Whether a spill, split or rematerialization might relieve pressure by
/// rewriting `register`. Selection scratch qualifies in two shapes: a
/// 128-bit packed vector, which spills to a 16-byte slot, and a
/// `FrameAddress` result, which rematerializes before each use.
fn is_recovery_candidate(
    body: &selected_instructions::SelectedFunction,
    register: &selected_instructions::VirtualRegister,
) -> bool {
    match register.origin {
        VirtualRegisterOrigin::InstructionResult { .. }
        | VirtualRegisterOrigin::BlockParameter { .. }
        | VirtualRegisterOrigin::StructuralObservation { .. }
        | VirtualRegisterOrigin::AbiTransport { .. } => true,
        VirtualRegisterOrigin::InstructionScratch { instruction, .. } => {
            register
                .scalar_type
                .as_integer()
                .is_some_and(|integer| integer.bits() == Some(128))
                || body
                    .blocks
                    .instruction_block(instruction)
                    .and_then(|block| {
                        let index = body.blocks.instruction_index_in_block(block, instruction)?;
                        body.blocks[block].instructions.get(index)
                    })
                    .is_some_and(|definition| {
                        matches!(
                            definition.kind,
                            selected_instructions::SelectedInstructionKind::FrameAddress { .. }
                        )
                    })
                || body.is_entry_register(register)
        }
        _ => body.is_entry_register(register),
    }
}

pub(crate) fn transformations(
    prefix: &[PostAllocationSelectedTransformation],
    recorded: &[PostAllocationSelectedTransformation],
) -> Vec<PostAllocationSelectedTransformation> {
    prefix.iter().chain(recorded).cloned().collect()
}

pub(crate) struct BatchFunctionIndex {
    components: crate::allocation::assignment::same_home::SameHomeComponents,
    neighbor_offsets: Vec<u32>,
    neighbor_targets: Vec<VirtualRegisterId>,
    live_points: Vec<u64>,
}

impl BatchFunctionIndex {
    pub(crate) fn new(ranges: &FunctionLiveRanges) -> Self {
        let components =
            crate::allocation::assignment::same_home::SameHomeComponents::from_ranges(ranges);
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
            .max()
            .unwrap_or(0);
        let mut counts = vec![0u32; max_reg_id + 1];
        for pair in &ranges.interference {
            counts[pair.lower.0 as usize] += 1;
            counts[pair.higher.0 as usize] += 1;
        }
        let mut neighbor_offsets = vec![0u32; max_reg_id + 2];
        for i in 0..=max_reg_id {
            neighbor_offsets[i + 1] = neighbor_offsets[i] + counts[i];
        }
        let mut cursors = neighbor_offsets.clone();
        let mut neighbor_targets =
            vec![VirtualRegisterId(0); neighbor_offsets[max_reg_id + 1] as usize];
        for pair in &ranges.interference {
            let l_idx = pair.lower.0 as usize;
            let h_idx = pair.higher.0 as usize;
            let lc = &mut cursors[l_idx];
            neighbor_targets[*lc as usize] = pair.higher;
            *lc += 1;
            let hc = &mut cursors[h_idx];
            neighbor_targets[*hc as usize] = pair.lower;
            *hc += 1;
        }
        for reg_idx in 0..=max_reg_id {
            let start = neighbor_offsets[reg_idx] as usize;
            let end = neighbor_offsets[reg_idx + 1] as usize;
            let slice = &mut neighbor_targets[start..end];
            if slice.len() > 1 && slice.windows(2).any(|w| w[0] > w[1]) {
                slice.sort_unstable();
            }
        }
        let mut live_points = vec![0u64; max_reg_id + 1];
        for range in &ranges.virtual_registers {
            let points: u64 = range
                .fragments
                .iter()
                .map(|fragment| u64::from(fragment.end.0 - fragment.start.0))
                .sum();
            live_points[range.virtual_register.0 as usize] = points;
        }
        Self {
            components,
            neighbor_offsets,
            neighbor_targets,
            live_points,
        }
    }

    #[inline]
    fn register_neighbors(&self, register: VirtualRegisterId) -> &[VirtualRegisterId] {
        let idx = register.0 as usize;
        if idx + 1 >= self.neighbor_offsets.len() {
            return &[];
        }
        let start = self.neighbor_offsets[idx] as usize;
        let end = self.neighbor_offsets[idx + 1] as usize;
        &self.neighbor_targets[start..end]
    }
}

pub(crate) struct FailedDomain<'ranges> {
    function: usize,
    ranges: &'ranges FunctionLiveRanges,
    index: Option<&'ranges BatchFunctionIndex>,
    members: Vec<VirtualRegisterId>,
    components: Option<crate::allocation::assignment::same_home::SameHomeComponents>,
    pressure: Vec<(VirtualRegisterId, usize)>,
    direct_pressure: Vec<(VirtualRegisterId, usize)>,
    intrinsic: bool,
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
        Self {
            function,
            ranges,
            index: None,
            members,
            components: Some(components),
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

    fn retain_unrelieved(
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
                            let leader = components.leader(VirtualRegisterId(*register));
                            leader != component && neighbors.binary_search(&leader).is_err()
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
                    *function == self.function
                        && relieved
                            .binary_search(&components.leader(VirtualRegisterId(*register)))
                            .is_err()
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
                *function == self.function
                    && relieved
                        .binary_search(&components.leader(VirtualRegisterId(*register)))
                        .is_err()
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

    #[cfg(test)]
    fn spill_priority(&self, function: usize, register: VirtualRegisterId) -> (usize, u64) {
        (
            if function == self.function {
                self.direct_relief(register)
            } else {
                0
            },
            self.live_points_of(register),
        )
    }
}

fn region_counts(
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
fn candidate_position<Priority: Ord + Copy>(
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

struct FunctionRoster {
    function: usize,
    entries: Vec<(usize, VirtualRegisterId)>,
    pos_by_reg: Vec<u32>,
    split_inadmissible_bits: Vec<u64>,
}

impl FunctionRoster {
    fn new(function: usize, entries: Vec<(usize, VirtualRegisterId)>) -> Self {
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
    fn remove_register(&mut self, register: VirtualRegisterId) {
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

    fn extend(&mut self, iter: impl IntoIterator<Item = (usize, VirtualRegisterId)>) {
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

fn select_roster_candidate(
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
    if let Some(&register) = domain
        .members
        .iter()
        .find(|&&register| roster.active_position(register).is_some())
    {
        return Some((roster.function, register));
    }
    let mut best: Option<((std::cmp::Reverse<(usize, u64)>, u32), VirtualRegisterId)> = None;
    domain.visit_overlapping_registers_with_direct_relief(|reg, direct_relief| {
        if let Some(pos) = roster.active_position(reg) {
            let key = (
                std::cmp::Reverse((direct_relief, domain.live_points_of(reg))),
                pos,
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
fn step_dominance<'step>(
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
fn admissible_split_indexed(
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

pub(crate) fn recover_with_reuse(
    source: StagedOptimizedAllocationLegality,
    home_reuse: FunctionHomeReuse,
) -> Result<RuntimeSpillAllocation, RuntimeSpillAllocationError> {
    recover_over(RuntimeSpillSource::Legality(source), home_reuse)
}

pub(crate) fn recover_after_fixed_view_copies(
    reanalysis: StagedOptimizedSelectedReanalysis,
) -> Result<RuntimeSpillAllocation, RuntimeSpillAllocationError> {
    recover_over(
        RuntimeSpillSource::FixedViewCopies(reanalysis),
        FunctionHomeReuse::default(),
    )
}

pub(crate) fn recover_after_declined_fixed_view_probe(
    legality: StagedOptimizedAllocationLegality,
) -> Result<RuntimeSpillAllocation, RuntimeSpillAllocationError> {
    recover_over(
        RuntimeSpillSource::DeclinedFixedView(legality),
        FunctionHomeReuse::default(),
    )
}

pub(crate) fn recover_after_active_resident_rematerialization(
    pressure: crate::allocation::StagedOptimizedActiveResidentRematerializationPressure,
) -> Result<RuntimeSpillAllocation, RuntimeSpillAllocationError> {
    recover_over(
        RuntimeSpillSource::ActiveResidentRematerialization(pressure),
        FunctionHomeReuse::default(),
    )
}

fn project_recovery_manifest(
    base: &RuntimeSpillManifestBase,
    recorded: &[PostAllocationSelectedTransformation],
    ranges: &ValidatedLiveRanges,
    legality: &ValidatedAllocationLegality,
    homes: &crate::allocation::AssignedRegisterHomes,
) -> Result<
    crate::allocation::ValidatedPostAllocationOptimizationManifest,
    RuntimeSpillAllocationError,
> {
    crate::allocation::assignment::post_allocation_manifest::project_post_allocation_optimization_manifest(
        base.upstream,
        &base.history,
        &transformations(&base.prefix, recorded),
        ranges,
        legality,
        homes,
    )
    .map_err(RuntimeSpillAllocationError::Manifest)
}

fn publish_recovery(
    source: RuntimeSpillSource,
    rewrite: RuntimeSpillStepRewrite,
    facts: UnsealedRecoveryFacts,
    home_reuse: &mut FunctionHomeReuse,
    recorded: &[PostAllocationSelectedTransformation],
) -> Result<RuntimeSpillAllocation, RuntimeSpillAllocationError> {
    let resolved = source.resolve();
    let environment = resolved.legality_stage.register_environment();
    let availability = resolved.legality_stage.allocator_availability();
    let facts = seal_recovery_facts(
        environment,
        availability,
        &resolved.base,
        resolved.ranges,
        resolved.legality,
        facts,
        &rewrite.selected(),
    )?;
    let homes = assign_reusing(
        environment,
        &facts.ranges,
        &facts.legality,
        Some(home_reuse),
    )
    .map_err(RuntimeSpillAllocationError::Homes)?;
    let manifest = project_recovery_manifest(
        &resolved.manifest,
        recorded,
        &facts.ranges,
        &facts.legality,
        &homes,
    )?;
    Ok(RuntimeSpillAllocation {
        source,
        last: RuntimeSpillStep { rewrite },
        facts,
        homes,
        manifest,
    })
}

fn remap_home_error_function(
    error: crate::allocation::RegisterHomeError,
    function: usize,
) -> crate::allocation::RegisterHomeError {
    use crate::allocation::RegisterHomeError;
    match error {
        RegisterHomeError::RootMismatch => RegisterHomeError::RootMismatch,
        RegisterHomeError::FunctionMismatch { .. } => {
            RegisterHomeError::FunctionMismatch { function }
        }
        RegisterHomeError::VirtualRegisterMismatch { register, .. } => {
            RegisterHomeError::VirtualRegisterMismatch { function, register }
        }
        RegisterHomeError::UnresolvedEntryTransitions {
            register, count, ..
        } => RegisterHomeError::UnresolvedEntryTransitions {
            function,
            register,
            count,
        },
        RegisterHomeError::NoLivePoints { register, .. } => {
            RegisterHomeError::NoLivePoints { function, register }
        }
        RegisterHomeError::IntervalOverflow { register, .. } => {
            RegisterHomeError::IntervalOverflow { function, register }
        }
        RegisterHomeError::NoCommonCandidate { register, .. } => {
            RegisterHomeError::NoCommonCandidate { function, register }
        }
        RegisterHomeError::UnknownOrIncompatibleView { register, view, .. } => {
            RegisterHomeError::UnknownOrIncompatibleView {
                function,
                register,
                view,
            }
        }
        RegisterHomeError::NoCompatibleHome { register, .. } => {
            RegisterHomeError::NoCompatibleHome { function, register }
        }
        RegisterHomeError::UnsupportedTiedTopology { instruction, .. } => {
            RegisterHomeError::UnsupportedTiedTopology {
                function,
                instruction,
            }
        }
        RegisterHomeError::UnsupportedEdgeTransfer { edge, .. } => {
            RegisterHomeError::UnsupportedEdgeTransfer { function, edge }
        }
        RegisterHomeError::TiedRegistersInterfere { lower, higher, .. } => {
            RegisterHomeError::TiedRegistersInterfere {
                function,
                lower,
                higher,
            }
        }
        RegisterHomeError::NoCommonTiedComponent {
            leader,
            member_count,
            ..
        } => RegisterHomeError::NoCommonTiedComponent {
            function,
            leader,
            member_count,
        },
    }
}

struct SingleFunctionRecovered {
    func_idx: usize,
    function: std::sync::Arc<selected_instructions::SelectedFunction>,
    liveness: std::sync::Arc<selected_instructions::FunctionLiveness>,
    materialized: bool,
    ranges: std::sync::Arc<selected_instructions::FunctionLiveRanges>,
    legality: std::sync::Arc<register_homes::FunctionAllocationLegality>,
    homes: crate::allocation::FunctionRegisterHomes,
    recorded: Vec<PostAllocationSelectedTransformation>,
}

#[allow(clippy::too_many_arguments)]
fn recover_single_function(
    func_idx: usize,
    initial_program: selected_instructions::SelectedProgram,
    initial_facts: UnsealedRecoveryFacts,
    initial_failure: crate::allocation::RegisterHomeError,
    mut pending_pressure: Vec<crate::allocation::RegisterHomeError>,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    availability: &ValidatedAllocatorAvailability,
    budget: OptimizationWorkBudget,
) -> Result<SingleFunctionRecovered, RuntimeSpillAllocationError> {
    let mut home_reuse = FunctionHomeReuse::default();
    let mut recorded = Vec::new();
    let mut failure = initial_failure;
    let mut current = RuntimeSpillStepRewrite::Merged(initial_program);
    let mut analysis_source = current.clone();
    let mut current_facts = initial_facts;
    let mut batch_indices: std::collections::BTreeMap<usize, BatchFunctionIndex> =
        std::collections::BTreeMap::new();
    let mut rosters: std::collections::BTreeMap<usize, FunctionRoster> =
        std::collections::BTreeMap::new();
    let finish = |rewrite: RuntimeSpillStepRewrite,
                  unsealed: UnsealedRecoveryFacts,
                  home_reuse: &mut FunctionHomeReuse,
                  recorded: Vec<PostAllocationSelectedTransformation>|
     -> Result<SingleFunctionRecovered, RuntimeSpillAllocationError> {
        let function = rewrite
            .transformed()
            .functions
            .shared_at(0)
            .expect("single-function recovery plan holds one function");
        let (liveness, materialized, ranges, legality) = unsealed.into_single_function();
        let homes = match home_reuse.take_cached(0) {
            Some(homes) => homes,
            None => crate::allocation::assignment::home_assignment::compute::compute_function(
                0,
                &legality,
                &ranges,
                environment.physical(),
                None,
            )
            .map_err(|err| {
                RuntimeSpillAllocationError::Homes(remap_home_error_function(err, func_idx))
            })?,
        };
        Ok(SingleFunctionRecovered {
            func_idx,
            function,
            liveness,
            materialized,
            ranges,
            legality,
            homes,
            recorded,
        })
    };
    loop {
        let selected = current.selected();
        let failure_function = match &failure {
            crate::allocation::RegisterHomeError::NoCompatibleHome { function, .. }
            | crate::allocation::RegisterHomeError::NoCommonCandidate { function, .. }
            | crate::allocation::RegisterHomeError::UnresolvedEntryTransitions {
                function, ..
            } => Some(*function),
            _ => None,
        };
        if let Some(f) = failure_function
            && !batch_indices.contains_key(&f)
            && let Some(func_ranges) = current_facts.range_functions().get(f)
        {
            batch_indices.insert(f, BatchFunctionIndex::new(func_ranges));
        }
        let domain =
            FailedDomain::of_indexed(&failure, current_facts.range_functions(), &batch_indices);
        let Some(pressured) = domain.as_ref().map(FailedDomain::function).or({
            if let crate::allocation::RegisterHomeError::NoCommonCandidate { function, .. } =
                &failure
            {
                Some(*function)
            } else {
                None
            }
        }) else {
            break;
        };
        let old_vreg_len = selected
            .plan()
            .functions
            .get(pressured)
            .map_or(0, |body| body.virtual_registers.len());
        let roster: &mut FunctionRoster = rosters.entry(pressured).or_insert_with(|| {
            FunctionRoster::new(pressured, candidates(selected.plan(), pressured))
        });
        let mut dominance = None;
        let split = admissible_split_indexed(
            domain.as_ref(),
            roster,
            &selected,
            environment,
            budget,
            &mut dominance,
        )?;
        let before_use = if split.is_none() {
            if let crate::allocation::RegisterHomeError::NoCommonCandidate { function, register } =
                &failure
            {
                match ValidatedRuntimeSplit::before_fixed_use(
                    &selected,
                    *function,
                    VirtualRegisterId(*register),
                    environment,
                    budget,
                ) {
                    Ok(split) => Some(split),
                    Err(error) if error.is_inadmissible() => None,
                    Err(error) => return Err(RuntimeSpillAllocationError::Split(error)),
                }
            } else {
                None
            }
        } else {
            None
        };
        let mut failed_crossing = None;
        let rewritten_candidate;
        let rewrite = if let Some(split) = before_use {
            rewritten_candidate = if let crate::allocation::RegisterHomeError::NoCommonCandidate {
                function,
                register,
            } = failure
            {
                (function, VirtualRegisterId(register))
            } else {
                unreachable!("before-use split belongs to an intrinsic failure")
            };
            RuntimeSpillStepRewrite::Split(split)
        } else if let Some((candidate, split)) = split {
            rewritten_candidate = candidate;
            roster.remove_register(candidate.1);
            if let Some(body) = split.transformed().functions.get(pressured)
                && let Some(appended) = body.virtual_registers.get(old_vreg_len..)
            {
                roster.extend(
                    appended
                        .iter()
                        .filter(|register| is_recovery_candidate(body, register))
                        .map(|register| (pressured, register.id)),
                );
            }
            RuntimeSpillStepRewrite::Split(split)
        } else {
            let Some((function, register)) =
                select_roster_candidate(&failure, roster, domain.as_ref())
            else {
                if *selected.selected_plan() != *analysis_source.selected().selected_plan() {
                    drop(domain);
                    batch_indices.clear();
                    let unsealed = reanalyze_unsealed(
                        environment,
                        availability,
                        &analysis_source.selected(),
                        &current_facts,
                        &selected,
                    )?;
                    match home_reuse.probe_all(
                        environment.identity(),
                        unsealed.legality_functions(),
                        unsealed.range_functions(),
                        environment.physical(),
                    ) {
                        Ok(()) => {
                            return finish(current, unsealed, &mut home_reuse, recorded);
                        }
                        Err(error) if error.admits_runtime_recovery() => {
                            failure = error;
                            current_facts = unsealed;
                            analysis_source = current.clone();
                            pending_pressure = home_reuse.take_pressure();
                            pending_pressure.reverse();
                            pending_pressure.pop();
                            continue;
                        }
                        Err(error) => {
                            return Err(RuntimeSpillAllocationError::Homes(
                                remap_home_error_function(error, func_idx),
                            ));
                        }
                    }
                }
                break;
            };
            roster.remove_register(register);
            rewritten_candidate = (function, register);
            let dominance = step_dominance(&mut dominance, &selected, function)?;

            match rematerialize_selected_runtime_value(
                &selected,
                function,
                register,
                environment,
                budget,
                dominance,
            ) {
                Ok(rewrite) => RuntimeSpillStepRewrite::Rematerialization(rewrite),
                Err(_) => {
                    let mut bounded_already = None;
                    if pending_pressure.is_empty() {
                        match spill_selected_runtime_value_with_crossing_status(
                            &selected,
                            function,
                            register,
                            environment,
                            budget,
                            RuntimeSpillSpanPolicy::UnitWriteCrossing,
                            dominance,
                        ) {
                            Ok((crossing, false)) => {
                                bounded_already = Some(crossing);
                            }
                            Ok((crossing, true)) => {
                                let probe = reanalyze_unsealed(
                                    environment,
                                    availability,
                                    &analysis_source.selected(),
                                    &current_facts,
                                    &SelectedProgramRef::new(&crossing),
                                )?;
                                match home_reuse.probe_all(
                                    environment.identity(),
                                    probe.legality_functions(),
                                    probe.range_functions(),
                                    environment.physical(),
                                ) {
                                    Ok(()) => {
                                        let rewrite = RuntimeSpillStepRewrite::Spill(crossing);
                                        recorded.push(rewrite.transformation());
                                        return finish(rewrite, probe, &mut home_reuse, recorded);
                                    }
                                    Err(error) if error.admits_runtime_recovery() => {
                                        failed_crossing = Some(SpillPressureProbe {
                                            rewrite: crossing,
                                            facts: probe,
                                            failure: error,
                                        });
                                    }
                                    Err(error) => {
                                        return Err(RuntimeSpillAllocationError::Homes(
                                            remap_home_error_function(error, func_idx),
                                        ));
                                    }
                                }
                            }
                            Err(_) => {}
                        }
                    }
                    if let Some(rewrite) = bounded_already {
                        RuntimeSpillStepRewrite::Spill(rewrite)
                    } else {
                        match spill_selected_runtime_value(
                            &selected,
                            function,
                            register,
                            environment,
                            budget,
                            dominance,
                        ) {
                            Ok(rewrite) => RuntimeSpillStepRewrite::Spill(rewrite),
                            Err(error) if inadmissible(&error) => continue,
                            Err(error) => {
                                return Err(RuntimeSpillAllocationError::Rewrite(error));
                            }
                        }
                    }
                }
            }
        };
        if let Some(domain) = &domain {
            domain.retain_unrelieved(rewritten_candidate.1, &mut pending_pressure);
        } else {
            pending_pressure.clear();
        }
        if let Some(next_failure) = pending_pressure.pop() {
            recorded.push(rewrite.transformation());
            current = rewrite;
            failure = next_failure;
            continue;
        }
        drop(domain);
        batch_indices.clear();
        let reused_pressure = match &rewrite {
            RuntimeSpillStepRewrite::Spill(bounded) => {
                failed_crossing.and_then(|probe| probe.reuse_for(bounded))
            }
            _ => None,
        };
        let (unsealed, probe_result) = if let Some((unsealed, pressure)) = reused_pressure {
            (unsealed, Err(pressure))
        } else {
            let unsealed = reanalyze_unsealed(
                environment,
                availability,
                &analysis_source.selected(),
                &current_facts,
                &rewrite.selected(),
            )?;
            let probe_result = home_reuse.probe_all(
                environment.identity(),
                unsealed.legality_functions(),
                unsealed.range_functions(),
                environment.physical(),
            );
            (unsealed, probe_result)
        };
        recorded.push(rewrite.transformation());
        match probe_result {
            Ok(()) => {
                return finish(rewrite, unsealed, &mut home_reuse, recorded);
            }
            Err(error) if error.admits_runtime_recovery() => {
                failure = error;
                current_facts = unsealed;
                current = rewrite;
                analysis_source = current.clone();
                pending_pressure = home_reuse.take_pressure();
                pending_pressure.reverse();
                pending_pressure.pop();
            }
            Err(error) => {
                return Err(RuntimeSpillAllocationError::Homes(
                    remap_home_error_function(error, func_idx),
                ));
            }
        }
    }
    Err(RuntimeSpillAllocationError::Homes(
        remap_home_error_function(failure, func_idx),
    ))
}

fn recover_over(
    source: RuntimeSpillSource,
    mut home_reuse: FunctionHomeReuse,
) -> Result<RuntimeSpillAllocation, RuntimeSpillAllocationError> {
    let resolved = source.resolve();
    let environment = resolved.legality_stage.register_environment();
    let availability = resolved.legality_stage.allocator_availability();
    let budget = resolved.legality_stage.budget_per_pass();
    let rewrite = materialize_selected_fixed_occurrences(&resolved.base, environment, budget)
        .map(RuntimeSpillStepRewrite::FixedOccurrences)
        .map_err(RuntimeSpillAllocationError::FixedOccurrences)?;
    let initial_facts = {
        let base_facts = UnsealedRecoveryFacts::from_validated(
            resolved.liveness,
            resolved.ranges,
            resolved.legality,
        );
        reanalyze_unsealed(
            environment,
            availability,
            &resolved.base,
            &base_facts,
            &rewrite.selected(),
        )
    }?;
    let mut recorded = vec![rewrite.transformation()];
    let count = initial_facts.legality_functions().len();
    if count >= 2 {
        let legality_functions = initial_facts.legality_functions();
        let range_functions = initial_facts.range_functions();
        if legality_functions.len() != range_functions.len() {
            return Err(RuntimeSpillAllocationError::Homes(
                crate::allocation::RegisterHomeError::RootMismatch,
            ));
        }
        let physical = environment.physical();
        let check_one = |index: usize| {
            let legality = &legality_functions[index];
            let ranges = &range_functions[index];
            if legality.machine != ranges.machine {
                return (
                    index,
                    Err(crate::allocation::RegisterHomeError::FunctionMismatch { function: index }),
                    Vec::new(),
                );
            }
            let mut local_pressure = Vec::new();
            let res = crate::allocation::assignment::home_assignment::compute::compute_function(
                0,
                legality,
                ranges,
                physical,
                Some(&mut local_pressure),
            );
            (index, res, local_pressure)
        };
        let initial_results: Vec<_> = if worker_budget::current_workers() > 1 {
            use rayon::prelude::*;
            let mut jobs: Vec<(usize, usize)> = range_functions
                .iter()
                .enumerate()
                .map(|(idx, r)| (idx, r.virtual_registers.len()))
                .collect();
            jobs.sort_unstable_by(|&(a_idx, a_len), &(b_idx, b_len)| {
                (b_len, a_idx).cmp(&(a_len, b_idx))
            });
            let mut done: Vec<_> = jobs
                .into_par_iter()
                .with_max_len(1)
                .map(|(idx, _)| check_one(idx))
                .collect();
            done.sort_unstable_by_key(|(idx, _, _)| *idx);
            done
        } else {
            (0..count).map(check_one).collect()
        };
        let env_id = environment.identity();
        let mut failing = Vec::new();
        for (index, res, mut local_pressure) in initial_results {
            match res {
                Ok(homes) => {
                    home_reuse.insert_cached(
                        env_id,
                        index,
                        std::sync::Arc::clone(&legality_functions[index]),
                        std::sync::Arc::clone(&range_functions[index]),
                        homes,
                    );
                }
                Err(err) if err.admits_runtime_recovery() => {
                    local_pressure.reverse();
                    local_pressure.pop();
                    failing.push((index, err, local_pressure));
                }
                Err(err) => {
                    return Err(RuntimeSpillAllocationError::Homes(
                        remap_home_error_function(err, index),
                    ));
                }
            }
        }
        if failing.is_empty() {
            return publish_recovery(source, rewrite, initial_facts, &mut home_reuse, &recorded);
        }
        let base_selected = rewrite.selected();
        let base_plan = base_selected.selected_plan();
        let opt_unit = base_selected.optimization_unit_identity();
        let work_sched = base_selected.work_schedule_identity();
        let build_job = |(func_idx, err, pending): (
            usize,
            crate::allocation::RegisterHomeError,
            Vec<crate::allocation::RegisterHomeError>,
        )| {
            let func_arc = base_plan
                .functions
                .shared_at(func_idx)
                .expect("failing function index in bounds");
            let single_plan = std::sync::Arc::new(SelectedInstructionPlan {
                contracts: std::sync::Arc::clone(&base_plan.contracts),
                psi: base_plan.psi,
                work_schedule: base_plan.work_schedule,
                target: base_plan.target,
                entry: base_plan.entry,
                functions: selected_instructions::SelectedFunctions::from_single_shared(func_arc),
            });
            let single_facts =
                initial_facts.single_function(std::sync::Arc::clone(&single_plan), func_idx);
            let single_program = selected_instructions::SelectedProgram {
                plan: single_plan,
                optimization_unit: opt_unit,
                work_schedule: work_sched,
            };
            (func_idx, single_program, single_facts, err, pending)
        };
        let mut recovered: Vec<(
            usize,
            Result<SingleFunctionRecovered, RuntimeSpillAllocationError>,
        )> = if worker_budget::current_workers() > 1 && failing.len() >= 2 {
            use rayon::prelude::*;
            failing.sort_unstable_by(|a, b| {
                let a_len = range_functions[a.0].virtual_registers.len();
                let b_len = range_functions[b.0].virtual_registers.len();
                (b_len, a.0).cmp(&(a_len, b.0))
            });
            let jobs: Vec<_> = failing.into_iter().map(build_job).collect();
            jobs.into_par_iter()
                .with_max_len(1)
                .map(|(func_idx, prog, facts, err, pending)| {
                    (
                        func_idx,
                        recover_single_function(
                            func_idx,
                            prog,
                            facts,
                            err,
                            pending,
                            environment,
                            availability,
                            budget,
                        ),
                    )
                })
                .collect()
        } else {
            failing
                .into_iter()
                .map(build_job)
                .map(|(func_idx, prog, facts, err, pending)| {
                    (
                        func_idx,
                        recover_single_function(
                            func_idx,
                            prog,
                            facts,
                            err,
                            pending,
                            environment,
                            availability,
                            budget,
                        ),
                    )
                })
                .collect()
        };
        recovered.sort_unstable_by_key(|(func_idx, _)| *func_idx);
        let mut merged_plan = base_plan.clone();
        let mut fact_updates = Vec::with_capacity(recovered.len());
        for (_, item) in recovered {
            let item = item?;
            merged_plan
                .functions
                .replace_shared(item.func_idx, item.function);
            home_reuse.insert_cached(
                env_id,
                item.func_idx,
                std::sync::Arc::clone(&item.legality),
                std::sync::Arc::clone(&item.ranges),
                item.homes,
            );
            recorded.extend(item.recorded);
            fact_updates.push((
                item.func_idx,
                item.liveness,
                item.materialized,
                item.ranges,
                item.legality,
            ));
        }
        let merged_plan_arc = std::sync::Arc::new(merged_plan);
        let merged_facts =
            initial_facts.replace_functions(std::sync::Arc::clone(&merged_plan_arc), fact_updates);
        let merged_program = selected_instructions::SelectedProgram {
            plan: merged_plan_arc,
            optimization_unit: opt_unit,
            work_schedule: work_sched,
        };
        return publish_recovery(
            source,
            RuntimeSpillStepRewrite::Merged(merged_program),
            merged_facts,
            &mut home_reuse,
            &recorded,
        );
    }
    let mut failure = match home_reuse.probe_all(
        environment.identity(),
        initial_facts.legality_functions(),
        initial_facts.range_functions(),
        environment.physical(),
    ) {
        Ok(()) => {
            return publish_recovery(source, rewrite, initial_facts, &mut home_reuse, &recorded);
        }
        Err(error) if error.admits_runtime_recovery() => error,
        Err(error) => return Err(RuntimeSpillAllocationError::Homes(error)),
    };
    let mut current = rewrite;
    let mut analysis_source = current.clone();
    let mut pending_pressure = home_reuse.take_pressure();
    pending_pressure.reverse();
    pending_pressure.pop();
    let mut current_facts = initial_facts;
    let mut batch_indices: std::collections::BTreeMap<usize, BatchFunctionIndex> =
        std::collections::BTreeMap::new();
    let mut rosters: std::collections::BTreeMap<usize, FunctionRoster> =
        std::collections::BTreeMap::new();
    loop {
        let selected = current.selected();
        let failure_function = match &failure {
            crate::allocation::RegisterHomeError::NoCompatibleHome { function, .. }
            | crate::allocation::RegisterHomeError::NoCommonCandidate { function, .. }
            | crate::allocation::RegisterHomeError::UnresolvedEntryTransitions {
                function, ..
            } => Some(*function),
            _ => None,
        };
        if let Some(func_idx) = failure_function
            && !batch_indices.contains_key(&func_idx)
            && let Some(func_ranges) = current_facts.range_functions().get(func_idx)
        {
            batch_indices.insert(func_idx, BatchFunctionIndex::new(func_ranges));
        }
        let domain =
            FailedDomain::of_indexed(&failure, current_facts.range_functions(), &batch_indices);
        let Some(pressured) = domain.as_ref().map(FailedDomain::function).or({
            if let crate::allocation::RegisterHomeError::NoCommonCandidate { function, .. } =
                &failure
            {
                Some(*function)
            } else {
                None
            }
        }) else {
            break;
        };
        let old_vreg_len = selected
            .plan()
            .functions
            .get(pressured)
            .map_or(0, |body| body.virtual_registers.len());
        let roster: &mut FunctionRoster = rosters.entry(pressured).or_insert_with(|| {
            FunctionRoster::new(pressured, candidates(selected.plan(), pressured))
        });
        let mut dominance = None;
        let split = admissible_split_indexed(
            domain.as_ref(),
            roster,
            &selected,
            environment,
            budget,
            &mut dominance,
        )?;
        let before_use = if split.is_none() {
            if let crate::allocation::RegisterHomeError::NoCommonCandidate { function, register } =
                &failure
            {
                match ValidatedRuntimeSplit::before_fixed_use(
                    &selected,
                    *function,
                    VirtualRegisterId(*register),
                    environment,
                    budget,
                ) {
                    Ok(split) => Some(split),
                    Err(error) if error.is_inadmissible() => None,
                    Err(error) => return Err(RuntimeSpillAllocationError::Split(error)),
                }
            } else {
                None
            }
        } else {
            None
        };
        let mut failed_crossing = None;
        let rewritten_candidate;
        let rewrite = if let Some(split) = before_use {
            rewritten_candidate = if let crate::allocation::RegisterHomeError::NoCommonCandidate {
                function,
                register,
            } = failure
            {
                (function, VirtualRegisterId(register))
            } else {
                unreachable!("before-use split belongs to an intrinsic failure")
            };
            RuntimeSpillStepRewrite::Split(split)
        } else if let Some((candidate, split)) = split {
            rewritten_candidate = candidate;
            roster.remove_register(candidate.1);
            if let Some(body) = split.transformed().functions.get(pressured)
                && let Some(appended) = body.virtual_registers.get(old_vreg_len..)
            {
                roster.extend(
                    appended
                        .iter()
                        .filter(|register| is_recovery_candidate(body, register))
                        .map(|register| (pressured, register.id)),
                );
            }
            RuntimeSpillStepRewrite::Split(split)
        } else {
            let Some((function, register)) =
                select_roster_candidate(&failure, roster, domain.as_ref())
            else {
                if *selected.selected_plan() != *analysis_source.selected().selected_plan() {
                    drop(domain);
                    batch_indices.clear();
                    let unsealed = reanalyze_unsealed(
                        environment,
                        availability,
                        &analysis_source.selected(),
                        &current_facts,
                        &selected,
                    )?;
                    match home_reuse.probe_all(
                        environment.identity(),
                        unsealed.legality_functions(),
                        unsealed.range_functions(),
                        environment.physical(),
                    ) {
                        Ok(()) => {
                            return publish_recovery(
                                source,
                                current,
                                unsealed,
                                &mut home_reuse,
                                &recorded,
                            );
                        }
                        Err(error) if error.admits_runtime_recovery() => {
                            failure = error;
                            current_facts = unsealed;
                            analysis_source = current.clone();
                            pending_pressure = home_reuse.take_pressure();
                            pending_pressure.reverse();
                            pending_pressure.pop();
                            continue;
                        }
                        Err(error) => {
                            return Err(RuntimeSpillAllocationError::Homes(error));
                        }
                    }
                }
                break;
            };
            roster.remove_register(register);
            rewritten_candidate = (function, register);
            let dominance = step_dominance(&mut dominance, &selected, function)?;

            match rematerialize_selected_runtime_value(
                &selected,
                function,
                register,
                environment,
                budget,
                dominance,
            ) {
                Ok(rewrite) => RuntimeSpillStepRewrite::Rematerialization(rewrite),
                Err(_) => {
                    let mut bounded_already = None;
                    if pending_pressure.is_empty() {
                        match spill_selected_runtime_value_with_crossing_status(
                            &selected,
                            function,
                            register,
                            environment,
                            budget,
                            RuntimeSpillSpanPolicy::UnitWriteCrossing,
                            dominance,
                        ) {
                            Ok((crossing, false)) => {
                                bounded_already = Some(crossing);
                            }
                            Ok((crossing, true)) => {
                                let probe = reanalyze_unsealed(
                                    environment,
                                    availability,
                                    &analysis_source.selected(),
                                    &current_facts,
                                    &SelectedProgramRef::new(&crossing),
                                )?;
                                match home_reuse.probe_all(
                                    environment.identity(),
                                    probe.legality_functions(),
                                    probe.range_functions(),
                                    environment.physical(),
                                ) {
                                    Ok(()) => {
                                        let rewrite = RuntimeSpillStepRewrite::Spill(crossing);
                                        recorded.push(rewrite.transformation());
                                        return publish_recovery(
                                            source,
                                            rewrite,
                                            probe,
                                            &mut home_reuse,
                                            &recorded,
                                        );
                                    }
                                    Err(error) if error.admits_runtime_recovery() => {
                                        failed_crossing = Some(SpillPressureProbe {
                                            rewrite: crossing,
                                            facts: probe,
                                            failure: error,
                                        });
                                    }
                                    Err(error) => {
                                        return Err(RuntimeSpillAllocationError::Homes(error));
                                    }
                                }
                            }
                            Err(_) => {}
                        }
                    }
                    if let Some(rewrite) = bounded_already {
                        RuntimeSpillStepRewrite::Spill(rewrite)
                    } else {
                        match spill_selected_runtime_value(
                            &selected,
                            function,
                            register,
                            environment,
                            budget,
                            dominance,
                        ) {
                            Ok(rewrite) => RuntimeSpillStepRewrite::Spill(rewrite),
                            Err(error) if inadmissible(&error) => continue,
                            Err(error) => {
                                return Err(RuntimeSpillAllocationError::Rewrite(error));
                            }
                        }
                    }
                }
            }
        };
        if let Some(domain) = &domain {
            domain.retain_unrelieved(rewritten_candidate.1, &mut pending_pressure);
        } else {
            pending_pressure.clear();
        }
        if let Some(next_failure) = pending_pressure.pop() {
            recorded.push(rewrite.transformation());
            current = rewrite;
            failure = next_failure;
            continue;
        }
        drop(domain);
        batch_indices.clear();
        let reused_pressure = match &rewrite {
            RuntimeSpillStepRewrite::Spill(bounded) => {
                failed_crossing.and_then(|probe| probe.reuse_for(bounded))
            }
            _ => None,
        };
        let (unsealed, probe_result) = if let Some((unsealed, pressure)) = reused_pressure {
            (unsealed, Err(pressure))
        } else {
            let unsealed = reanalyze_unsealed(
                environment,
                availability,
                &analysis_source.selected(),
                &current_facts,
                &rewrite.selected(),
            )?;
            let probe_result = home_reuse.probe_all(
                environment.identity(),
                unsealed.legality_functions(),
                unsealed.range_functions(),
                environment.physical(),
            );
            (unsealed, probe_result)
        };
        recorded.push(rewrite.transformation());
        match probe_result {
            Ok(()) => {
                return publish_recovery(source, rewrite, unsealed, &mut home_reuse, &recorded);
            }
            Err(error) if error.admits_runtime_recovery() => {
                failure = error;
                current_facts = unsealed;
                current = rewrite;
                analysis_source = current.clone();
                pending_pressure = home_reuse.take_pressure();
                pending_pressure.reverse();
                pending_pressure.pop();
            }
            Err(error) => return Err(RuntimeSpillAllocationError::Homes(error)),
        }
    }
    Err(RuntimeSpillAllocationError::Homes(failure))
}

fn inadmissible(error: &RuntimeSpillError) -> bool {
    matches!(
        error,
        RuntimeSpillError::UnsupportedValue
            | RuntimeSpillError::UnsupportedUse
            | RuntimeSpillError::UnsupportedControlFlow
    )
}

#[cfg(test)]
pub(crate) mod candidate_tests;
