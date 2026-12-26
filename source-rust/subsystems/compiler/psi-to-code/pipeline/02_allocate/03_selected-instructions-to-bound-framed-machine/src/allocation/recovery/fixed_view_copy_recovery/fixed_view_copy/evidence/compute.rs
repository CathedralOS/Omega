// Cross-checks precolored split requirements against segment home assignments in lockstep to produce the canonical sorted `FixedViewBoundaryEvidence` list.

use optimization_core::OptimizationWorkUsage;

use crate::allocation::{
    FixedViewCopyError, ValidatedAllocationLegality, ValidatedFixedPrecoloredSegmentHomes,
    ValidatedFixedPrecoloredSplitRequirements, ValidatedLiveRanges,
};
use register_homes::{
    FixedPrecoloredSegmentHomePolicy, FixedPrecoloredSourceSegmentHome,
    FixedPrecoloredSourceSegmentOpening, FixedPrecoloredSplitRequirementPolicy,
    FunctionFixedPrecoloredSegmentHomes, FunctionFixedPrecoloredSplitRequirements,
};

use super::{AuthenticatedFixedViewBoundary, FixedViewBoundaryEvidence};

pub(crate) fn derive(
    ranges: &ValidatedLiveRanges,
    legality: &ValidatedAllocationLegality,
    requirements: &ValidatedFixedPrecoloredSplitRequirements,
    homes: &ValidatedFixedPrecoloredSegmentHomes,
) -> Result<FixedViewBoundaryEvidence, FixedViewCopyError> {
    validate_roots(ranges, legality, requirements, homes)?;
    let mut work = Work::new();
    let mut boundaries = derive_roster(
        requirements.plan().functions.as_slice(),
        homes.plan().functions.as_slice(),
        &mut work,
    )?;
    boundaries.sort_unstable_by_key(boundary_key);
    Ok(FixedViewBoundaryEvidence {
        boundaries,
        usage: work.finish()?,
    })
}

fn validate_roots(
    ranges: &ValidatedLiveRanges,
    legality: &ValidatedAllocationLegality,
    requirements: &ValidatedFixedPrecoloredSplitRequirements,
    homes: &ValidatedFixedPrecoloredSegmentHomes,
) -> Result<(), FixedViewCopyError> {
    let split = requirements.plan();
    let assigned = homes.plan();
    if split.selected != ranges.plan().selected
        || legality.plan().selected != ranges.plan().selected
        || split.policy != FixedPrecoloredSplitRequirementPolicy::FixedUseBoundaryRequirementsV1
        || assigned.selected != ranges.plan().selected
        || assigned.register_environment != legality.receipt().register_environment()
        || assigned.allocator_availability != legality.receipt().allocator_availability()
        || assigned.optimization_unit != ranges.receipt().optimization_unit()
        || assigned.work_schedule != ranges.receipt().work_schedule()
        || assigned.target != ranges.plan().target
        || assigned.policy
            != FixedPrecoloredSegmentHomePolicy::MostConstrainedLowestCompatibleViewV1
    {
        return Err(FixedViewCopyError::SegmentEvidenceMismatch);
    }
    Ok(())
}

// Linear scan stays faster and allocation-free for small functions; once a
// virtual register spans more than 16 blocks we promote to a power-of-two
// open-addressed index table keyed by a SplitMix64 block-ID hash.
const CLOSING_HOME_INLINE_LIMIT: usize = 16;

#[inline]
fn hash_block_id(block: selected_instructions::SelectedBlockId) -> u64 {
    let mut mixed = u64::from(block.0);
    mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    mixed ^ (mixed >> 31)
}

const CLOSING_HOME_EMPTY_SLOT: u32 = u32::MAX;

#[derive(Default)]
struct BlockClosingHomeTable {
    entries: Vec<(
        selected_instructions::SelectedBlockId,
        FixedPrecoloredSourceSegmentHome,
    )>,
    slots: Option<std::sync::Arc<[u32]>>, // Open-addressed indices into `entries` (sentinel `CLOSING_HOME_EMPTY_SLOT`); `None` while `entries.len() <= 16`.
}

impl BlockClosingHomeTable {
    fn clear(&mut self) {
        self.entries.clear();
        if let Some(slots) = self.slots.as_mut().and_then(std::sync::Arc::get_mut) {
            slots.fill(CLOSING_HOME_EMPTY_SLOT);
        }
    }

    fn find_index(&self, block: selected_instructions::SelectedBlockId) -> Option<usize> {
        let Some(slots) = self.slots.as_deref() else {
            return self
                .entries
                .iter()
                .position(|&(existing, _)| existing == block);
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (hash_block_id(block) as usize) & slot_mask;
        loop {
            let slot_value = slots[slot_position];
            if slot_value == CLOSING_HOME_EMPTY_SLOT {
                return None;
            }
            let entry_index = slot_value as usize;
            if self.entries[entry_index].0 == block {
                return Some(entry_index);
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn get(
        &self,
        block: selected_instructions::SelectedBlockId,
    ) -> Option<FixedPrecoloredSourceSegmentHome> {
        let entry_index = self.find_index(block)?;
        Some(self.entries[entry_index].1)
    }

    fn upsert(
        &mut self,
        block: selected_instructions::SelectedBlockId,
        home: FixedPrecoloredSourceSegmentHome,
    ) {
        if let Some(entry_index) = self.find_index(block) {
            self.entries[entry_index].1 = home;
            return;
        }
        let entry_index = self.entries.len();
        self.entries.push((block, home));
        if self.slots.is_some() {
            if self.entries.len() * 2 > self.slots.as_ref().map_or(0, |slots| slots.len()) {
                self.rehash();
            } else {
                self.place_slot(entry_index);
            }
        } else if self.entries.len() > CLOSING_HOME_INLINE_LIMIT {
            self.rehash();
        }
    }

    fn rehash(&mut self) {
        let slot_count = (self.entries.len() * 2).next_power_of_two().max(32);
        let mut slots = vec![CLOSING_HOME_EMPTY_SLOT; slot_count];
        let slot_mask = slot_count - 1;
        for (entry_index, &(entry_block, _)) in self.entries.iter().enumerate() {
            let compact_index =
                u32::try_from(entry_index).expect("block closing home count fits in u32");
            debug_assert_ne!(compact_index, CLOSING_HOME_EMPTY_SLOT);
            let mut slot_position = (hash_block_id(entry_block) as usize) & slot_mask;
            while slots[slot_position] != CLOSING_HOME_EMPTY_SLOT {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = compact_index;
        }
        self.slots = Some(std::sync::Arc::from(slots));
    }

    fn place_slot(&mut self, entry_index: usize) {
        let block_hash = hash_block_id(self.entries[entry_index].0);
        let compact_index =
            u32::try_from(entry_index).expect("block closing home count fits in u32");
        debug_assert_ne!(compact_index, CLOSING_HOME_EMPTY_SLOT);
        let Some(slots) = self.slots.as_mut().and_then(std::sync::Arc::get_mut) else {
            return;
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (block_hash as usize) & slot_mask;
        while slots[slot_position] != CLOSING_HOME_EMPTY_SLOT {
            slot_position = (slot_position + 1) & slot_mask;
        }
        slots[slot_position] = compact_index;
    }
}

// Walk `requirements` and `homes` in lockstep per function, recording each
// block's closing segment home in `closing` so incoming-edge openings and
// incompatible fixed-use boundaries can be authenticated against their
// predecessor's closing domain and view.
fn derive_roster(
    requirements: &[FunctionFixedPrecoloredSplitRequirements],
    homes: &[FunctionFixedPrecoloredSegmentHomes],
    work: &mut Work,
) -> Result<Vec<AuthenticatedFixedViewBoundary>, FixedViewCopyError> {
    if requirements.len() != homes.len() {
        return Err(FixedViewCopyError::SegmentEvidenceMismatch);
    }
    let mut boundaries = Vec::new();
    let mut closing = BlockClosingHomeTable::default();
    for (function, (requirements, homes)) in requirements.iter().zip(homes).enumerate() {
        bump(&mut work.functions)?;
        if requirements.machine != homes.machine {
            return Err(FixedViewCopyError::SegmentEvidenceMismatch);
        }
        let mut assignment_index = 0;
        for register in &requirements.registers {
            bump(&mut work.registers)?;
            closing.clear();
            for fragment in &register.fragments {
                bump(&mut work.fragments)?;
                let mut previous = None;
                for segment in &fragment.segments {
                    bump(&mut work.segments)?;
                    let assignment = homes
                        .assignments
                        .get(assignment_index)
                        .ok_or(FixedViewCopyError::SegmentEvidenceMismatch)?;
                    assignment_index += 1;
                    bump(&mut work.homes)?;
                    validate_assignment(
                        register.virtual_register,
                        register.class,
                        segment,
                        assignment,
                    )?;
                    match segment.opening {
                        FixedPrecoloredSourceSegmentOpening::SourceRangeStartV1 => {
                            if previous.is_some() {
                                return Err(FixedViewCopyError::SegmentEvidenceMismatch);
                            }
                        }
                        FixedPrecoloredSourceSegmentOpening::IncomingSourceEdgeV1 { connector } => {
                            let source = closing
                                .get(connector.source)
                                .ok_or(FixedViewCopyError::SegmentEvidenceMismatch)?;
                            if connector.target != fragment.block
                                || source.allocation_domain != assignment.allocation_domain
                                || source.view != assignment.view
                            {
                                return Err(FixedViewCopyError::SegmentEvidenceMismatch);
                            }
                        }
                        FixedPrecoloredSourceSegmentOpening::IncompatibleFixedUseDomainBoundaryV1 {
                            incoming,
                            site,
                            destination_view,
                        } => {
                            let source = match incoming {
                                Some(connector) => {
                                    if connector.target != fragment.block {
                                        return Err(FixedViewCopyError::SegmentEvidenceMismatch);
                                    }
                                    closing.get(connector.source)
                                }
                                None => previous,
                            }
                            .ok_or(FixedViewCopyError::SegmentEvidenceMismatch)?;
                            if assignment.view != destination_view
                                || source.allocation_domain == assignment.allocation_domain
                            {
                                return Err(FixedViewCopyError::SegmentEvidenceMismatch);
                            }
                            bump(&mut work.boundaries)?;
                            boundaries.push(AuthenticatedFixedViewBoundary {
                                function,
                                machine: requirements.machine,
                                virtual_register: register.virtual_register,
                                class: register.class,
                                source_segment: source.source_segment,
                                source_domain: source.allocation_domain,
                                from_view: source.view,
                                destination_segment: assignment.source_segment,
                                destination_domain: assignment.allocation_domain,
                                site,
                                block: fragment.block,
                                to_view: assignment.view,
                                incoming,
                            });
                        }
                    }
                    previous = Some(*assignment);
                }
                let last = previous.ok_or(FixedViewCopyError::SegmentEvidenceMismatch)?;
                closing.upsert(fragment.block, last);
            }
        }
        if assignment_index != homes.assignments.len() {
            return Err(FixedViewCopyError::SegmentEvidenceMismatch);
        }
    }
    Ok(boundaries)
}

fn validate_assignment(
    register: selected_instructions::VirtualRegisterId,
    class: register_model::RegisterClassId,
    segment: &register_homes::FixedPrecoloredSourceSegment,
    assignment: &FixedPrecoloredSourceSegmentHome,
) -> Result<(), FixedViewCopyError> {
    if assignment.virtual_register != register
        || assignment.class != class
        || assignment.source_segment != segment.id
        || segment.candidates.binary_search(&assignment.view).is_err()
    {
        return Err(FixedViewCopyError::SegmentEvidenceMismatch);
    }
    Ok(())
}

fn boundary_key(boundary: &AuthenticatedFixedViewBoundary) -> (usize, u32, u32, u32) {
    (
        boundary.function,
        boundary.virtual_register.0,
        boundary.block.0,
        boundary.destination_segment.0,
    )
}

struct Work {
    functions: u64,
    registers: u64,
    fragments: u64,
    segments: u64,
    homes: u64,
    boundaries: u64,
}

impl Work {
    const fn new() -> Self {
        Self {
            functions: 0,
            registers: 0,
            fragments: 0,
            segments: 0,
            homes: 0,
            boundaries: 0,
        }
    }
    fn finish(self) -> Result<OptimizationWorkUsage, FixedViewCopyError> {
        Ok(OptimizationWorkUsage {
            rule_evaluations: add(add(1, self.functions)?, self.boundaries)?,
            candidates: self.boundaries,
            validation_steps: add(
                add(
                    add(
                        add(
                            add(add(1, self.functions)?, self.registers)?,
                            self.fragments,
                        )?,
                        self.segments,
                    )?,
                    self.homes,
                )?,
                self.boundaries,
            )?,
            commits: self.boundaries,
            iterations: add(
                add(add(add(1, self.functions)?, self.registers)?, self.segments)?,
                self.boundaries,
            )?,
        })
    }
}

fn bump(value: &mut u64) -> Result<(), FixedViewCopyError> {
    *value = value
        .checked_add(1)
        .ok_or(FixedViewCopyError::WorkOverflow)?;
    Ok(())
}

use super::super::work::add;

#[cfg(test)]
mod tests {
    use super::*;
    use register_homes::{FixedPrecoloredHomeDomainId, FixedPrecoloredSourceSegmentId};
    use register_model::{RegisterClassId, RegisterViewId};
    use selected_instructions::{SelectedBlockId, VirtualRegisterId};

    fn home_for(step: u32) -> FixedPrecoloredSourceSegmentHome {
        FixedPrecoloredSourceSegmentHome {
            virtual_register: VirtualRegisterId(1),
            class: RegisterClassId(0),
            source_segment: FixedPrecoloredSourceSegmentId(step),
            allocation_domain: FixedPrecoloredHomeDomainId(step),
            view: RegisterViewId(step as u16),
        }
    }

    #[test]
    fn block_closing_home_table_rehashes_overwrites_and_clears() {
        let mut table = BlockClosingHomeTable::default();
        for step in (1u32..=36).rev() {
            let block = SelectedBlockId(step * 7);
            table.upsert(block, home_for(step));
            table.upsert(block, home_for(step + 100));
        }
        assert!(table.slots.is_some());
        for step in 1u32..=36 {
            assert_eq!(
                table
                    .get(SelectedBlockId(step * 7))
                    .map(|home| home.allocation_domain.0),
                Some(step + 100)
            );
        }
        assert_eq!(table.get(SelectedBlockId(9999)), None);
        table.clear();
        assert_eq!(table.get(SelectedBlockId(7)), None);
        table.upsert(SelectedBlockId(7), home_for(42));
        assert_eq!(
            table
                .get(SelectedBlockId(7))
                .map(|home| home.allocation_domain.0),
            Some(42)
        );
    }
}
