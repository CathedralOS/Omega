/*
  Deterministic physical view assignment for fixed/precolored source-segment
  domains (`assign_fixed_precolored_segment_homes`,
  `ValidatedFixedPrecoloredSegmentHomes`).

  Assigns one deterministic physical register view to each authenticated
  source-segment domain while checking interference and conflict boundaries.
*/

#[path = "compute/compute.rs"]
mod compute;
mod domains;
mod error;
use domains::Domain;
use register_model::RegisterOperandAccess;
use selected_instructions::{
    CopyAffinity, FunctionLiveRanges, LiveRangePoint, SelectedBlockId, VirtualLiveRange,
    VirtualRegisterId,
};

use crate::work_accounting::Work;

pub use error::FixedPrecoloredSegmentHomeError;
use register_homes::FixedPrecoloredSegmentHomePolicy;

use register_homes::FixedPrecoloredSegmentHomePlan;
use register_model::{
    PreparedRegisterConstraintCatalog, TargetRegisterEnvironmentConstraintKeys,
    TargetRegisterEnvironmentIdentity, ValidatedPhysicalRegisterModel,
    ValidatedRegisterReservationProfile,
};

#[allow(clippy::too_many_arguments)]
pub fn assign_fixed_precolored_segment_homes(
    ranges: &crate::ValidatedLiveRanges,
    legality: &crate::ValidatedAllocationLegality,
    requirements: &crate::ValidatedFixedPrecoloredSplitRequirements,
    register_environment: TargetRegisterEnvironmentIdentity,
    physical: &ValidatedPhysicalRegisterModel,
    constraints: &PreparedRegisterConstraintCatalog,
    reservations: &ValidatedRegisterReservationProfile,
    selected_keys: &TargetRegisterEnvironmentConstraintKeys,
    policy: FixedPrecoloredSegmentHomePolicy,
    budget: optimization_core::OptimizationWorkBudget,
) -> Result<ValidatedFixedPrecoloredSegmentHomes, FixedPrecoloredSegmentHomeError> {
    let plan = compute::compute(
        ranges,
        legality,
        requirements,
        register_environment,
        physical,
        constraints,
        reservations,
        selected_keys,
        policy,
        budget,
    )?;
    Ok(ValidatedFixedPrecoloredSegmentHomes { plan })
}

validated_plan_carrier!(ValidatedFixedPrecoloredSegmentHomes: FixedPrecoloredSegmentHomePlan);

fn affinity_edges(
    domains: &[Domain],
    ranges: &FunctionLiveRanges,
    work: &mut Work,
) -> Result<Vec<Vec<(usize, usize)>>, FixedPrecoloredSegmentHomeError> {
    if ranges.copy_affinities.is_empty() {
        return Ok(Vec::new());
    }
    let mut members: Vec<(VirtualRegisterId, usize)> = domains
        .iter()
        .enumerate()
        .map(|(index, domain)| (domain.virtual_register, index))
        .collect();
    if members.len() > 1 {
        members.sort_unstable();
    }
    let mut by_register: Vec<(VirtualRegisterId, usize)> = ranges
        .virtual_registers
        .iter()
        .enumerate()
        .map(|(idx, range)| (range.virtual_register, idx))
        .collect();
    if by_register.len() > 1 {
        by_register.sort_unstable_by_key(|&(reg, _)| reg);
    }
    let lookup_range = |reg: VirtualRegisterId| -> Option<&VirtualLiveRange> {
        let end = by_register.partition_point(|&(r, _)| r <= reg);
        end.checked_sub(1)
            .and_then(|pos| by_register.get(pos))
            .filter(|&&(r, _)| r == reg)
            .map(|&(_, idx)| &ranges.virtual_registers[idx])
    };
    let member_slice = |reg: VirtualRegisterId| -> &[(VirtualRegisterId, usize)] {
        let start = members.partition_point(|&(r, _)| r < reg);
        let end = members[start..].partition_point(|&(r, _)| r == reg) + start;
        &members[start..end]
    };
    let mut edges = Vec::new();
    for affinity in &ranges.copy_affinities {
        work.validation_steps(1)?;
        work.iterations(1)?;
        let (Some(source), Some(destination)) = (
            lookup_range(affinity.source),
            lookup_range(affinity.destination),
        ) else {
            continue;
        };
        let (Some(source_point), Some(destination_point)) = (
            occurrence_point(source, affinity, RegisterOperandAccess::Use),
            occurrence_point(destination, affinity, RegisterOperandAccess::Def),
        ) else {
            continue;
        };
        let (Some(source_domain), Some(destination_domain)) = (
            containing_domain(
                member_slice(affinity.source),
                domains,
                affinity.block,
                source_point,
            ),
            containing_domain(
                member_slice(affinity.destination),
                domains,
                affinity.block,
                destination_point,
            ),
        ) else {
            continue;
        };
        if source_domain != destination_domain {
            edges.push((
                source_domain.min(destination_domain),
                source_domain.max(destination_domain),
            ));
        }
    }
    if edges.is_empty() {
        return Ok(Vec::new());
    }
    edges.sort_unstable();
    let mut incident = vec![Vec::new(); domains.len()];
    for &edge in &edges {
        incident[edge.0].push(edge);
        incident[edge.1].push(edge);
    }
    Ok(incident)
}

fn occurrence_point(
    range: &VirtualLiveRange,
    affinity: &CopyAffinity,
    access: RegisterOperandAccess,
) -> Option<LiveRangePoint> {
    range
        .occurrences
        .iter()
        .find(|occurrence| {
            occurrence.instruction == affinity.instruction && occurrence.access == access
        })
        .map(|occurrence| occurrence.point)
}

fn containing_domain(
    members: &[(VirtualRegisterId, usize)],
    domains: &[Domain],
    block: SelectedBlockId,
    point: LiveRangePoint,
) -> Option<usize> {
    members.iter().map(|&(_, index)| index).find(|&index| {
        domains[index]
            .segments
            .iter()
            .any(|segment| segment.block == block && segment.start <= point && point < segment.end)
    })
}
