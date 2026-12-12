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

#[allow(clippy::too_many_arguments)]
pub(super) fn register(
    function: usize,
    range: &VirtualLiveRange,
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

    let inputs = topology::tree(function, range, legality)?;
    let cuts = CutIndex::new(fixed, &legality.entry_transitions);
    let mut next_segment_id = 0u32;
    let mut fragments = Vec::with_capacity(inputs.len());
    let mut closing_by_block =
        Vec::<(SelectedBlockId, Vec<RegisterViewId>)>::with_capacity(inputs.len());
    for input in &inputs {
        let first_domain = point_domain(function, register, input.spans.first())?;
        let (initial, opening) = match input.incoming {
            None => (
                first_domain,
                FixedPrecoloredSourceSegmentOpening::SourceRangeStartV1,
            ),
            Some(connector) => {
                let parent_pos = closing_by_block
                    .binary_search_by_key(&connector.source, |&(block, _)| block)
                    .expect("tree topology admitted the connector source fragment");
                let parent = &closing_by_block[parent_pos].1;
                let compatible = parent
                    .iter()
                    .copied()
                    .filter(|candidate| first_domain.binary_search(candidate).is_ok())
                    .collect::<Vec<_>>();
                if compatible.is_empty() {
                    let first = input.spans.first().expect("point domain established");
                    let (site, destination_view) = cuts.boundary(function, register, first)?;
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
            input.spans,
            initial,
            opening,
            &cuts,
            &mut next_segment_id,
            work,
        )?;
        if let Some(last_entry) = closing_by_block.last_mut() {
            match last_entry.0.cmp(&input.fragment.block) {
                std::cmp::Ordering::Less => closing_by_block.push((input.fragment.block, closing)),
                std::cmp::Ordering::Equal => last_entry.1 = closing,
                std::cmp::Ordering::Greater => {
                    match closing_by_block
                        .binary_search_by_key(&input.fragment.block, |&(block, _)| block)
                    {
                        Ok(pos) => closing_by_block[pos].1 = closing,
                        Err(pos) => closing_by_block.insert(pos, (input.fragment.block, closing)),
                    }
                }
            }
        } else {
            closing_by_block.push((input.fragment.block, closing));
        }
        fragments.push(derived);
    }
    Ok(FixedPrecoloredRegisterSplitRequirements {
        virtual_register: range.virtual_register,
        class: range.class,
        fragments,
    })
}

#[allow(clippy::too_many_arguments)]
fn fragment(
    function: usize,
    register: u32,
    source: &LiveRangeFragment,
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
        let points = u64::from(point.end.0 - point.start.0);
        let candidates = count(point.candidates.len())?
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
            .any(|candidate| point.candidates.binary_search(candidate).is_ok())
        {
            shared.retain(|candidate| point.candidates.binary_search(candidate).is_ok());
            continue;
        }
        let (site, destination_view) = cuts.boundary(function, register, point)?;
        let prior = std::mem::replace(&mut shared, point.candidates.to_vec());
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
    point: Option<&VirtualLegalitySpan>,
) -> Result<Vec<RegisterViewId>, FixedPrecoloredSplitRequirementError> {
    let point = point.ok_or(
        FixedPrecoloredSplitRequirementError::MissingSourceFragment { function, register },
    )?;
    let mut views = point.candidates.to_vec();
    if views.windows(2).any(|pair| pair[0] >= pair[1]) {
        views.sort_unstable();
        views.dedup();
    }
    Ok(views)
}

#[allow(clippy::too_many_arguments)]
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
