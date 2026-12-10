use super::super::affinity_edges;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};

use register_model::RegisterViewId;

use crate::FixedPrecoloredSegmentHomeError;
use register_homes::{
    FixedPrecoloredHomeDomainId, FixedPrecoloredSourceSegmentHome,
    FunctionFixedPrecoloredSegmentHomes,
};
use selected_instructions::FunctionLiveRanges;

use super::super::domains::Domain;
use super::conflicts::Conflicts;
use crate::work_accounting::Work;

pub(super) fn assign(
    function: usize,
    machine: semantic_vocabulary::MachineId,
    domains: &[Domain],
    conflicts: &Conflicts,
    ranges: &FunctionLiveRanges,
    work: &mut Work,
) -> Result<FunctionFixedPrecoloredSegmentHomes, FixedPrecoloredSegmentHomeError> {
    let partners = affinity_edges(domains, ranges, work)?;
    let mut unassigned = (0..domains.len()).collect::<Vec<_>>();
    let mut assigned = vec![None::<RegisterViewId>; domains.len()];
    let mut viables = domains
        .iter()
        .map(|domain| Some(domain.candidates.clone()))
        .collect::<Vec<_>>();
    while !unassigned.is_empty() {
        let (position, domain_index) = select(&unassigned, &viables, domains, conflicts);
        unassigned.remove(position);
        let viable = viables[domain_index]
            .as_ref()
            .expect("unassigned domain has viables")
            .clone();
        let view = preferred_view(
            domain_index,
            &viable,
            &viables,
            &unassigned,
            &assigned,
            domains,
            conflicts,
            &partners,
            work,
        )?
        .ok_or_else(|| {
            let domain = &domains[domain_index];
            FixedPrecoloredSegmentHomeError::SegmentPressure {
                function,
                register: domain.virtual_register.0,
                segment: domain.first_segment().0,
            }
        })?;
        assigned[domain_index] = Some(view);
        viables[domain_index] = None;
        for &(neighbor, conflicting_view) in conflicts.conflicting(domains[domain_index].id, view) {
            work.candidates(1)?;
            work.validation_steps(1)?;
            work.iterations(1)?;
            let neighbor_idx = neighbor.0 as usize;
            let Some(keeps) = viables
                .get_mut(neighbor_idx)
                .filter(|_| domains.get(neighbor_idx).is_some_and(|d| d.id == neighbor))
                .and_then(Option::as_mut)
            else {
                continue;
            };
            if let Some(position) = keeps
                .iter()
                .position(|&candidate| candidate == conflicting_view)
            {
                keeps.remove(position);
            }
        }
    }
    let mut assignments = domains
        .iter()
        .enumerate()
        .flat_map(|(domain_index, domain)| {
            let view = assigned[domain_index].expect("all domains assigned");
            domain
                .segments
                .iter()
                .map(move |segment| FixedPrecoloredSourceSegmentHome {
                    virtual_register: domain.virtual_register,
                    class: domain.class,
                    source_segment: segment.id,
                    allocation_domain: domain.id,
                    view,
                })
        })
        .collect::<Vec<_>>();
    if assignments.len() > 1 {
        assignments
            .sort_by_key(|assignment| (assignment.virtual_register, assignment.source_segment));
    }
    Ok(FunctionFixedPrecoloredSegmentHomes {
        machine,
        assignments,
    })
}

fn select(
    unassigned: &[usize],
    viables: &[Option<Vec<RegisterViewId>>],
    domains: &[Domain],
    conflicts: &Conflicts,
) -> (usize, usize) {
    let mut selected = None::<(
        usize,
        usize,
        (
            usize,
            Reverse<usize>,
            selected_instructions::LiveRangePoint,
            selected_instructions::VirtualRegisterId,
            register_homes::FixedPrecoloredSourceSegmentId,
        ),
    )>;
    for (position, &domain_index) in unassigned.iter().enumerate() {
        let domain = &domains[domain_index];
        let degree = unassigned
            .iter()
            .copied()
            .filter(|&other| {
                other != domain_index && conflicts.domains(domain.id, domains[other].id)
            })
            .count();
        let viable_len = viables[domain_index]
            .as_ref()
            .expect("unassigned domain has viables")
            .len();
        let key = (
            viable_len,
            Reverse(degree),
            domain.first_point(),
            domain.virtual_register,
            domain.first_segment(),
        );
        if selected
            .as_ref()
            .is_none_or(|(_, _, best_key)| key < *best_key)
        {
            selected = Some((position, domain_index, key));
        }
    }
    selected
        .map(|(position, domain_index, _)| (position, domain_index))
        .expect("nonempty unassigned domain roster")
}

#[allow(clippy::too_many_arguments)]
fn preferred_view(
    domain_index: usize,
    viable: &[RegisterViewId],
    viables: &[Option<Vec<RegisterViewId>>],
    unassigned: &[usize],
    assigned: &[Option<RegisterViewId>],
    domains: &[Domain],
    conflicts: &Conflicts,
    incident: &BTreeMap<usize, Vec<(usize, usize)>>,
    work: &mut Work,
) -> Result<Option<RegisterViewId>, FixedPrecoloredSegmentHomeError> {
    let residual = if viable.len() > 1 {
        residual_base(domain_index, unassigned, viables, domains, conflicts, work)?
    } else {
        None
    };
    let mut keeping = Vec::with_capacity(viable.len());
    if let Some(residual) = &residual {
        for &view in viable {
            if !strands_neighbor(domain_index, view, residual, domains, conflicts, work)? {
                keeping.push(view);
            }
        }
    }
    let pool: &[RegisterViewId] = if keeping.is_empty() {
        viable
    } else {
        keeping.as_slice()
    };
    let outlooks = partner_outlooks(
        domain_index,
        viables,
        assigned,
        incident,
        domains,
        conflicts,
        work,
    )?;
    let partner_views = assigned_partner_views(
        domain_index,
        unassigned,
        assigned,
        incident,
        domains,
        conflicts,
        work,
    )?;
    let mut leading = None::<(usize, usize, Reverse<usize>, RegisterViewId)>;
    for &view in pool {
        let mut guaranteed = 0usize;
        let mut votes = 0usize;
        for &(lower, upper) in incident.get(&domain_index).map_or(&[][..], Vec::as_slice) {
            work.validation_steps(1)?;
            work.iterations(1)?;
            let partner = if lower == domain_index { upper } else { lower };
            if assigned.get(partner).copied().flatten() == Some(view) {
                guaranteed += 1;
            } else if let Some(outlook) = outlooks.get(&partner)
                && viables
                    .get(partner)
                    .and_then(Option::as_ref)
                    .is_some_and(|viable| viable.binary_search(&view).is_ok())
            {
                let drawn = outlook.assigned.get(&view).copied().unwrap_or(0) + outlook.pending;
                if drawn > outlook.peak
                    || (drawn == outlook.peak && outlook.peak_view.is_some_and(|peak| view < peak))
                {
                    votes += 1;
                }
            }
        }
        let stolen = stolen_coalesces(
            domain_index,
            view,
            unassigned,
            viables,
            &partner_views,
            domains,
            conflicts,
            work,
        )?;
        let rank = (guaranteed, votes, Reverse(stolen));
        if leading.is_none_or(|(best_guaranteed, best_votes, best_stolen, _)| {
            rank > (best_guaranteed, best_votes, best_stolen)
        }) {
            leading = Some((guaranteed, votes, Reverse(stolen), view));
        }
    }
    Ok(leading
        .map(|(_, _, _, view)| view)
        .or_else(|| pool.first().copied()))
}

fn assigned_partner_views(
    domain_index: usize,
    unassigned: &[usize],
    assigned: &[Option<RegisterViewId>],
    incident: &BTreeMap<usize, Vec<(usize, usize)>>,
    domains: &[Domain],
    conflicts: &Conflicts,
    work: &mut Work,
) -> Result<BTreeMap<usize, BTreeMap<RegisterViewId, usize>>, FixedPrecoloredSegmentHomeError> {
    let mut views = BTreeMap::<usize, BTreeMap<RegisterViewId, usize>>::new();
    for &member in unassigned {
        if member == domain_index
            || !conflicts.domains(domains[member].id, domains[domain_index].id)
        {
            continue;
        }
        for &(lower, upper) in incident.get(&member).map_or(&[][..], Vec::as_slice) {
            work.validation_steps(1)?;
            work.iterations(1)?;
            let other = if lower == member { upper } else { lower };
            if let Some(home) = assigned.get(other).copied().flatten() {
                *views.entry(member).or_default().entry(home).or_default() += 1;
            }
        }
    }
    Ok(views)
}

#[allow(clippy::too_many_arguments)]
fn stolen_coalesces(
    domain_index: usize,
    view: RegisterViewId,
    unassigned: &[usize],
    viables: &[Option<Vec<RegisterViewId>>],
    partner_views: &BTreeMap<usize, BTreeMap<RegisterViewId, usize>>,
    domains: &[Domain],
    conflicts: &Conflicts,
    work: &mut Work,
) -> Result<usize, FixedPrecoloredSegmentHomeError> {
    let mut stolen = 0;
    for &neighbor in unassigned {
        if neighbor == domain_index
            || !conflicts.domains(domains[neighbor].id, domains[domain_index].id)
            || viables
                .get(neighbor)
                .and_then(Option::as_ref)
                .is_none_or(|viable| viable.binary_search(&view).is_err())
        {
            continue;
        }
        work.candidates(1)?;
        work.validation_steps(1)?;
        work.iterations(1)?;
        if !conflicts.views(domains[neighbor].id, view, domains[domain_index].id, view) {
            continue;
        }
        stolen += partner_views
            .get(&neighbor)
            .and_then(|views| views.get(&view))
            .copied()
            .unwrap_or(0);
    }
    Ok(stolen)
}

#[derive(Default)]
struct PartnerOutlook {
    pending: usize,
    assigned: BTreeMap<RegisterViewId, usize>,
    peak: usize,
    peak_view: Option<RegisterViewId>,
}

#[allow(clippy::too_many_arguments)]
fn partner_outlooks(
    domain_index: usize,
    viables: &[Option<Vec<RegisterViewId>>],
    assigned: &[Option<RegisterViewId>],
    incident: &BTreeMap<usize, Vec<(usize, usize)>>,
    domains: &[Domain],
    conflicts: &Conflicts,
    work: &mut Work,
) -> Result<BTreeMap<usize, PartnerOutlook>, FixedPrecoloredSegmentHomeError> {
    let mut outlooks = BTreeMap::<usize, PartnerOutlook>::new();
    for &(lower, upper) in incident.get(&domain_index).map_or(&[][..], Vec::as_slice) {
        work.validation_steps(1)?;
        work.iterations(1)?;
        let partner = if lower == domain_index { upper } else { lower };
        if partner != domain_index
            && assigned.get(partner).copied().flatten().is_none()
            && !conflicts.domains(domains[partner].id, domains[domain_index].id)
        {
            outlooks.entry(partner).or_default().pending += 1;
        }
    }
    for (&member, outlook) in &mut outlooks {
        for &(lower, upper) in incident.get(&member).map_or(&[][..], Vec::as_slice) {
            work.validation_steps(1)?;
            work.iterations(1)?;
            let other = if lower == member { upper } else { lower };
            if let Some(home) = assigned.get(other).copied().flatten() {
                *outlook.assigned.entry(home).or_default() += 1;
            }
        }
    }
    for (&partner_domain, outlook) in &mut outlooks {
        let Some(viable) = viables.get(partner_domain).and_then(Option::as_ref) else {
            continue;
        };
        for &view in viable {
            let count = outlook.assigned.get(&view).copied().unwrap_or(0);
            if outlook.peak_view.is_none() || count > outlook.peak {
                outlook.peak = count;
                outlook.peak_view = Some(view);
            }
        }
    }
    Ok(outlooks)
}

fn residual_base(
    domain_index: usize,
    unassigned: &[usize],
    viables: &[Option<Vec<RegisterViewId>>],
    domains: &[Domain],
    conflicts: &Conflicts,
    work: &mut Work,
) -> Result<
    Option<BTreeMap<FixedPrecoloredHomeDomainId, Vec<RegisterViewId>>>,
    FixedPrecoloredSegmentHomeError,
> {
    let mut retained = BTreeMap::<FixedPrecoloredHomeDomainId, Vec<RegisterViewId>>::new();
    for &neighbor in unassigned {
        if neighbor == domain_index {
            continue;
        }
        let Some(neighbor_viable) = viables.get(neighbor).and_then(Option::as_ref) else {
            continue;
        };
        if !neighbor_viable.is_empty() {
            retained.insert(domains[neighbor].id, neighbor_viable.clone());
        }
    }
    let mut forced = Vec::new();
    let mut queued = BTreeSet::new();
    for (&neighbor, keeps) in &retained {
        if keeps.len() == 1 && queued.insert(neighbor) {
            forced.push((neighbor, keeps[0]));
        }
    }
    if propagate_forced(&mut retained, forced, queued, conflicts, work)?
        || clique_bound_violated(&retained, conflicts)
    {
        return Ok(None);
    }
    Ok(Some(retained))
}

fn strands_neighbor(
    domain_index: usize,
    view: RegisterViewId,
    residual: &BTreeMap<FixedPrecoloredHomeDomainId, Vec<RegisterViewId>>,
    domains: &[Domain],
    conflicts: &Conflicts,
    work: &mut Work,
) -> Result<bool, FixedPrecoloredSegmentHomeError> {
    let mut retained = residual.clone();
    let home = (domains[domain_index].id, view);
    Ok(propagate_forced(
        &mut retained,
        vec![home],
        BTreeSet::from([home.0]),
        conflicts,
        work,
    )? || clique_bound_violated(&retained, conflicts))
}

fn propagate_forced(
    retained: &mut BTreeMap<FixedPrecoloredHomeDomainId, Vec<RegisterViewId>>,
    mut forced: Vec<(FixedPrecoloredHomeDomainId, RegisterViewId)>,
    mut queued: BTreeSet<FixedPrecoloredHomeDomainId>,
    conflicts: &Conflicts,
    work: &mut Work,
) -> Result<bool, FixedPrecoloredSegmentHomeError> {
    let mut cursor = 0;
    while cursor < forced.len() {
        let (member, home) = forced[cursor];
        cursor += 1;
        work.validation_steps(1)?;
        work.iterations(1)?;
        for &(neighbor, conflicting_view) in conflicts.conflicting(member, home) {
            work.candidates(1)?;
            work.validation_steps(1)?;
            work.iterations(1)?;
            let Some(keeps) = retained.get_mut(&neighbor) else {
                continue;
            };
            if let Some(position) = keeps
                .iter()
                .position(|&candidate| candidate == conflicting_view)
            {
                keeps.remove(position);
            }
            match keeps.len() {
                0 => return Ok(true),
                1 if queued.insert(neighbor) => forced.push((neighbor, keeps[0])),
                _ => {}
            }
        }
    }
    Ok(false)
}

fn clique_bound_violated(
    retained: &BTreeMap<FixedPrecoloredHomeDomainId, Vec<RegisterViewId>>,
    conflicts: &Conflicts,
) -> bool {
    for (&base, pool) in retained {
        if pool.len() < 2 {
            continue;
        }
        let mut clique = vec![base];
        for (&neighbor, keeps) in retained {
            if neighbor == base || keeps.len() > pool.len() {
                continue;
            }
            if !keeps
                .iter()
                .all(|candidate| pool.binary_search(candidate).is_ok())
            {
                continue;
            }
            if clique
                .iter()
                .all(|&member| conflicts.domains(member, neighbor))
            {
                clique.push(neighbor);
                if clique.len() > pool.len() {
                    return true;
                }
            }
        }
    }
    false
}
