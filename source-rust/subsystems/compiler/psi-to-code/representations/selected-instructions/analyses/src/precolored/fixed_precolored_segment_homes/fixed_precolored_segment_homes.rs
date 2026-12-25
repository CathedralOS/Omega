// Deterministic physical register-view assignment for fixed/precolored
// source-segment domains (`assign_fixed_precolored_segment_homes`,
// `ValidatedFixedPrecoloredSegmentHomes`). For each function, we:
// 1. Group source segments into allocation `Domain`s (`domains::build`),
//    stitching `IncomingSourceEdgeV1` connectors across blocks by intersecting
//    their sorted candidate sets and opening new domains at range starts and
//    incompatible fixed-use boundaries.
// 2. Index domain interference and physical register-footprint overlaps
//    (`conflicts::build`).
// 3. Assign one physical `RegisterViewId` per domain (`placement::assign`) in
//    most-constrained-first order, using lookahead forced-assignment
//    propagation and clique-bound checks to avoid stranding neighbors, and
//    breaking ties by copy-affinity coalescing (`AffinityAdjacency`).
//
// This module only chooses physical views for already-partitioned segment
// domains and fails closed with `SegmentPressure` when no viable view remains.
// It does not split ranges, insert copies, or spill values.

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

// Compressed sparse row (CSR) adjacency list of copy-affinity edges between
// domains. Each undirected `(lower, upper)` edge is stored under both endpoints.
#[derive(Default)]
pub(super) struct AffinityAdjacency {
    offsets: Vec<usize>, // Empty when no edges exist; otherwise `domains.len() + 1` CSR offsets.
    edges: Vec<(usize, usize)>, // Undirected `(lower_domain, upper_domain)` pairs indexed by `offsets`.
}

impl AffinityAdjacency {
    #[inline]
    pub(super) fn incident(&self, domain_index: usize) -> &[(usize, usize)] {
        if domain_index + 1 >= self.offsets.len() {
            return &[];
        }
        &self.edges[self.offsets[domain_index]..self.offsets[domain_index + 1]]
    }
}

fn affinity_edges(
    domains: &[Domain],
    ranges: &FunctionLiveRanges,
    work: &mut Work,
) -> Result<AffinityAdjacency, FixedPrecoloredSegmentHomeError> {
    if ranges.copy_affinities.is_empty() {
        return Ok(AffinityAdjacency::default());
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
        .map(|(range_index, range)| (range.virtual_register, range_index))
        .collect();
    if by_register.len() > 1 {
        by_register.sort_unstable_by_key(|&(reg, _)| reg);
    }
    let lookup_range = |reg: VirtualRegisterId| -> Option<&VirtualLiveRange> {
        let end = by_register.partition_point(|&(entry_reg, _)| entry_reg <= reg);
        end.checked_sub(1)
            .and_then(|entry_position| by_register.get(entry_position))
            .filter(|&&(entry_reg, _)| entry_reg == reg)
            .map(|&(_, range_index)| &ranges.virtual_registers[range_index])
    };
    let member_slice = |reg: VirtualRegisterId| -> &[(VirtualRegisterId, usize)] {
        let start = members.partition_point(|&(entry_reg, _)| entry_reg < reg);
        let end = members[start..].partition_point(|&(entry_reg, _)| entry_reg == reg) + start;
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
            occurrence_point(ranges, source, affinity, RegisterOperandAccess::Use),
            occurrence_point(ranges, destination, affinity, RegisterOperandAccess::Def),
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
        return Ok(AffinityAdjacency::default());
    }
    if edges.len() > 1 && !edges.is_sorted() {
        edges.sort_unstable();
    }
    let domain_count = domains.len();
    let mut degree_counts = vec![0usize; domain_count];
    for &(lower, upper) in &edges {
        degree_counts[lower] += 1;
        degree_counts[upper] += 1;
    }
    let mut offsets = Vec::with_capacity(domain_count + 1);
    let mut total_incident = 0usize;
    offsets.push(0);
    for &count in &degree_counts {
        total_incident += count;
        offsets.push(total_incident);
    }
    let mut flat_edges = vec![(0usize, 0usize); total_incident];
    degree_counts.copy_from_slice(&offsets[..domain_count]);
    for &edge in &edges {
        let lower_cursor = degree_counts[edge.0];
        flat_edges[lower_cursor] = edge;
        degree_counts[edge.0] = lower_cursor + 1;
        let upper_cursor = degree_counts[edge.1];
        flat_edges[upper_cursor] = edge;
        degree_counts[edge.1] = upper_cursor + 1;
    }
    Ok(AffinityAdjacency {
        offsets,
        edges: flat_edges,
    })
}

fn occurrence_point(
    ranges: &FunctionLiveRanges,
    range: &VirtualLiveRange,
    affinity: &CopyAffinity,
    access: RegisterOperandAccess,
) -> Option<LiveRangePoint> {
    ranges
        .occurrences(range)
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
