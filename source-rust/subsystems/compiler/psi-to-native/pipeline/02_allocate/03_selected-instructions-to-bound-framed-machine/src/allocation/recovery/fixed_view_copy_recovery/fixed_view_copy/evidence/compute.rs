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

fn lookup_closing(
    closing: &[(
        selected_instructions::SelectedBlockId,
        FixedPrecoloredSourceSegmentHome,
    )],
    block: selected_instructions::SelectedBlockId,
) -> Option<FixedPrecoloredSourceSegmentHome> {
    let direct = block.0 as usize;
    if let Some(&(candidate, home)) = closing.get(direct)
        && candidate == block
    {
        return Some(home);
    }
    closing
        .binary_search_by_key(&block, |&(b, _)| b)
        .ok()
        .map(|index| closing[index].1)
}

fn upsert_closing(
    closing: &mut Vec<(
        selected_instructions::SelectedBlockId,
        FixedPrecoloredSourceSegmentHome,
    )>,
    block: selected_instructions::SelectedBlockId,
    home: FixedPrecoloredSourceSegmentHome,
) {
    if closing.last().is_none_or(|&(last, _)| last < block) {
        closing.push((block, home));
        return;
    }
    match closing.binary_search_by_key(&block, |&(b, _)| b) {
        Ok(index) => closing[index].1 = home,
        Err(index) => closing.insert(index, (block, home)),
    }
}

fn derive_roster(
    requirements: &[FunctionFixedPrecoloredSplitRequirements],
    homes: &[FunctionFixedPrecoloredSegmentHomes],
    work: &mut Work,
) -> Result<Vec<AuthenticatedFixedViewBoundary>, FixedViewCopyError> {
    if requirements.len() != homes.len() {
        return Err(FixedViewCopyError::SegmentEvidenceMismatch);
    }
    let mut boundaries = Vec::new();
    let mut closing = Vec::new();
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
                            let source = lookup_closing(&closing, connector.source)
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
                                    lookup_closing(&closing, connector.source)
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
                upsert_closing(&mut closing, fragment.block, last);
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
