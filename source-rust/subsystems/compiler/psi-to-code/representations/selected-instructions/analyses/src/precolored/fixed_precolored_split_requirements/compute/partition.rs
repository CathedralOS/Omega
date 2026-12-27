// Partitions each virtual register's tree-ordered fragments into contiguous
// source segments with non-empty candidate domains and authenticated fixed-use cuts.

use register_model::RegisterViewId;

use crate::FixedPrecoloredSplitRequirementError;
use register_homes::{
    FixedPrecoloredInterval, FixedPrecoloredRegisterSplitRequirements,
    FixedPrecoloredSourceFragmentRequirements, FixedPrecoloredSourceSegment,
    FixedPrecoloredSourceSegmentId, FixedPrecoloredSourceSegmentOpening, VirtualLegalitySpan,
    VirtualRegisterAllocationLegality,
};
use selected_instructions::{LiveRangeFragment, LiveRangePoint, SelectedBlockId, VirtualLiveRange};

use super::{cuts::CutIndex, topology};
use crate::work_accounting::{Work, WorkDefect, count};

#[inline]
fn hash_block_id(block: SelectedBlockId) -> u64 {
    std::hash::BuildHasher::hash_one(&arena::BuildIndexHasher, block.0)
}

struct BlockClosingTable {
    entries: arena::InlineProbeTable<(SelectedBlockId, u32, u32)>, // Dense `(block, views_start, views_end)` index into `views`.
    views: Vec<RegisterViewId>, // Flattened closing candidate-view slices for admitted blocks.
}

impl BlockClosingTable {
    fn with_capacity(capacity: usize) -> Self {
        Self {
            entries: arena::InlineProbeTable::with_capacity(capacity),
            views: Vec::new(),
        }
    }

    fn get(&self, block: SelectedBlockId) -> Option<&[RegisterViewId]> {
        let hash = hash_block_id(block);
        let &(_, start, end) = self
            .entries
            .get(hash, |&(existing, _, _)| existing == block)?;
        Some(&self.views[start as usize..end as usize])
    }

    fn insert(&mut self, block: SelectedBlockId, closing: &[RegisterViewId]) {
        let start = u32::try_from(self.views.len()).expect("block closing view offset fits u32");
        self.views.extend_from_slice(closing);
        let end = u32::try_from(self.views.len()).expect("block closing view offset fits u32");
        let hash = hash_block_id(block);
        let _ = self.entries.upsert(
            hash,
            |&(existing, _, _)| existing == block,
            |entry| {
                entry.1 = start;
                entry.2 = end;
            },
            || (block, start, end),
        );
    }
}

pub(super) fn register(
    function: usize,
    ranges: &selected_instructions::FunctionLiveRanges,
    range: &VirtualLiveRange,
    legality_fn: &register_homes::FunctionAllocationLegality,
    legality: &VirtualRegisterAllocationLegality,
    fixed: &[FixedPrecoloredInterval],
    tied: bool,
    work: &mut Work,
) -> Result<FixedPrecoloredRegisterSplitRequirements, FixedPrecoloredSplitRequirementError> {
    work.rule_evaluations(1)?;
    work.validation_steps(1)?;
    work.validation_steps(count(fixed.len())?)?;
    work.validation_steps(count(range.edge_connectors.len())?)?;
    work.validation_steps(count(legality.entry_transitions.len())?)?;
    work.iterations(1)?;
    let register = range.virtual_register.0;
    if range.virtual_register != legality.virtual_register || range.class != legality.class {
        return Err(FixedPrecoloredSplitRequirementError::RegisterMismatch { function, register });
    }
    if tied {
        return Err(
            FixedPrecoloredSplitRequirementError::UnsupportedTiedRegister { function, register },
        );
    }

    let inputs = topology::tree(function, ranges, range, legality_fn, legality)?;
    let cuts = CutIndex::new(fixed, &legality.entry_transitions);
    let mut next_segment_id = 0u32;
    let mut fragments = Vec::with_capacity(inputs.len());
    let mut closing_by_block = BlockClosingTable::with_capacity(inputs.len());
    for input in &inputs {
        let first_domain = point_domain(function, register, legality_fn, input.spans.first())?;
        let (initial, opening) = match input.incoming {
            None => (
                first_domain,
                FixedPrecoloredSourceSegmentOpening::SourceRangeStartV1,
            ),
            Some(connector) => {
                let parent = closing_by_block
                    .get(connector.source)
                    .expect("tree topology admitted the connector source fragment");
                let compatible = parent
                    .iter()
                    .copied()
                    .filter(|candidate| first_domain.binary_search(candidate).is_ok())
                    .collect::<Vec<_>>();
                if compatible.is_empty() {
                    let first = input.spans.first().expect("point domain established");
                    let (site, destination_view) =
                        cuts.boundary(function, register, legality_fn, first)?;
                    cuts.require_transition(function, register, parent, site, destination_view)?;
                    work.commits(1)?;
                    (
                        first_domain,
                        FixedPrecoloredSourceSegmentOpening::IncompatibleFixedUseDomainBoundaryV1 {
                            incoming: Some(connector),
                            site,
                            destination_view,
                        },
                    )
                } else {
                    (
                        compatible,
                        FixedPrecoloredSourceSegmentOpening::IncomingSourceEdgeV1 { connector },
                    )
                }
            }
        };
        let (derived, closing) = fragment(
            function,
            register,
            input.fragment,
            legality_fn,
            input.spans,
            initial,
            opening,
            &cuts,
            &mut next_segment_id,
            work,
        )?;
        closing_by_block.insert(input.fragment.block, &closing);
        fragments.push(derived);
    }
    Ok(FixedPrecoloredRegisterSplitRequirements {
        virtual_register: range.virtual_register,
        class: range.class,
        fragments,
    })
}

fn fragment(
    function: usize,
    register: u32,
    source: &LiveRangeFragment,
    legality_fn: &register_homes::FunctionAllocationLegality,
    spans: &[VirtualLegalitySpan],
    mut shared: Vec<RegisterViewId>,
    mut opening: FixedPrecoloredSourceSegmentOpening,
    cuts: &CutIndex<'_>,
    next_segment_id: &mut u32,
    work: &mut Work,
) -> Result<
    (
        FixedPrecoloredSourceFragmentRequirements,
        Vec<RegisterViewId>,
    ),
    FixedPrecoloredSplitRequirementError,
> {
    let mut segment_start = source.start;
    let mut segments = Vec::new();
    for point in spans {
        let point_cands = legality_fn.span_candidates(point);
        let points = u64::from(point.end.0 - point.start.0);
        let candidates = count(point_cands.len())?
            .checked_mul(points)
            .ok_or(WorkDefect::Overflow)?;
        work.candidates(points)?;
        work.validation_steps(points)?;
        work.validation_steps(candidates)?;
        work.iterations(points)?;
        if point.start == source.start {
            continue;
        }
        if shared
            .iter()
            .any(|candidate| point_cands.binary_search(candidate).is_ok())
        {
            shared.retain(|candidate| point_cands.binary_search(candidate).is_ok());
            continue;
        }
        let (site, destination_view) = cuts.boundary(function, register, legality_fn, point)?;
        let prior = std::mem::replace(&mut shared, point_cands.to_vec());
        push_segment(
            function,
            register,
            &mut segments,
            next_segment_id,
            segment_start,
            point.start,
            prior,
            opening,
            work,
        )?;
        work.commits(1)?;
        segment_start = point.start;
        opening = FixedPrecoloredSourceSegmentOpening::IncompatibleFixedUseDomainBoundaryV1 {
            incoming: None,
            site,
            destination_view,
        };
    }
    push_segment(
        function,
        register,
        &mut segments,
        next_segment_id,
        segment_start,
        source.end,
        shared.clone(),
        opening,
        work,
    )?;
    Ok((
        FixedPrecoloredSourceFragmentRequirements {
            block: source.block,
            source_start: source.start,
            source_end: source.end,
            segments,
        },
        shared,
    ))
}

fn point_domain(
    function: usize,
    register: u32,
    legality_fn: &register_homes::FunctionAllocationLegality,
    point: Option<&VirtualLegalitySpan>,
) -> Result<Vec<RegisterViewId>, FixedPrecoloredSplitRequirementError> {
    let point = point.ok_or(
        FixedPrecoloredSplitRequirementError::MissingSourceFragment { function, register },
    )?;
    let mut views = legality_fn.span_candidates(point).to_vec();
    if views.windows(2).any(|pair| pair[0] >= pair[1]) {
        views.sort_unstable();
        views.dedup();
    }
    Ok(views)
}

fn push_segment(
    function: usize,
    register: u32,
    segments: &mut Vec<FixedPrecoloredSourceSegment>,
    next_segment_id: &mut u32,
    start: LiveRangePoint,
    end: LiveRangePoint,
    candidates: Vec<RegisterViewId>,
    opening: FixedPrecoloredSourceSegmentOpening,
    work: &mut Work,
) -> Result<(), FixedPrecoloredSplitRequirementError> {
    if start >= end || candidates.is_empty() {
        return Err(
            FixedPrecoloredSplitRequirementError::NonCanonicalPointDomain {
                function,
                register,
                point: start.0,
            },
        );
    }
    let id = *next_segment_id;
    *next_segment_id = next_segment_id.checked_add(1).ok_or(
        FixedPrecoloredSplitRequirementError::SegmentIdentityOverflow { function, register },
    )?;
    segments.push(FixedPrecoloredSourceSegment {
        id: FixedPrecoloredSourceSegmentId(id),
        start,
        end,
        candidates,
        opening,
    });
    work.commits(1)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn block_closing_table_rehashes_overwrites_and_misses() {
        let mut table = BlockClosingTable::with_capacity(4);
        for step in (1u16..=36).rev() {
            let block = SelectedBlockId(u32::from(step) * 7);
            table.insert(block, &[RegisterViewId(step)]);
            table.insert(block, &[RegisterViewId(step + 100)]);
        }
        assert!(table.entries.is_promoted());
        for step in 1u16..=36 {
            assert_eq!(
                table.get(SelectedBlockId(u32::from(step) * 7)),
                Some(&[RegisterViewId(step + 100)][..])
            );
        }
        assert_eq!(table.get(SelectedBlockId(9999)), None);
    }
}
