// Implements the deterministic most-constrained-first segment-home solver with
// lookahead forced-assignment propagation, clique-bound pruning, and
// copy-affinity tie-breaking.

use super::super::{AffinityAdjacency, affinity_edges};
use std::cmp::Reverse;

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
            let neighbor_index = neighbor.0 as usize;
            let Some(keeps) = viables
                .get_mut(neighbor_index)
                .filter(|_| {
                    domains
                        .get(neighbor_index)
                        .is_some_and(|domain| domain.id == neighbor)
                })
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
        // Most-constrained-first tie-break key: fewest viable views, highest
        // unassigned conflict degree, earliest live point, lowest register and
        // segment ID so domain selection order is completely deterministic.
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

#[inline]
fn incident_edges(incident: &AffinityAdjacency, domain_index: usize) -> &[(usize, usize)] {
    incident.incident(domain_index)
}

#[inline]
fn compact_view_counts(counts: &mut Vec<(RegisterViewId, usize)>) {
    if counts.len() <= 1 {
        return;
    }
    let mut needs_sort = false;
    let mut needs_merge = false;
    for pair in counts.windows(2) {
        match pair[0].0.cmp(&pair[1].0) {
            std::cmp::Ordering::Less => {}
            std::cmp::Ordering::Equal => needs_merge = true,
            std::cmp::Ordering::Greater => {
                needs_sort = true;
                needs_merge = true;
                break;
            }
        }
    }
    if needs_sort {
        counts.sort_unstable_by_key(|&(view, _)| view);
    }
    if needs_merge {
        let mut write_index = 0usize;
        for read_index in 0..counts.len() {
            let (view, count) = counts[read_index];
            if write_index > 0 && counts[write_index - 1].0 == view {
                counts[write_index - 1].1 += count;
            } else {
                counts[write_index] = (view, count);
                write_index += 1;
            }
        }
        counts.truncate(write_index);
    }
}

#[inline]
fn view_count_get(counts: &[(RegisterViewId, usize)], view: RegisterViewId) -> usize {
    counts
        .binary_search_by_key(&view, |&(existing_view, _)| existing_view)
        .map_or(0, |view_index| counts[view_index].1)
}

fn preferred_view(
    domain_index: usize,
    viable: &[RegisterViewId],
    viables: &[Option<Vec<RegisterViewId>>],
    unassigned: &[usize],
    assigned: &[Option<RegisterViewId>],
    domains: &[Domain],
    conflicts: &Conflicts,
    incident: &AffinityAdjacency,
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
    // If every viable view would strand a neighbor, fall back to `viable`
    // rather than failing here so the current domain still makes a
    // deterministic choice and real pressure surfaces on the stranded domain.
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
        for &(lower, upper) in incident_edges(incident, domain_index) {
            work.validation_steps(1)?;
            work.iterations(1)?;
            let partner = if lower == domain_index { upper } else { lower };
            if assigned.get(partner).copied().flatten() == Some(view) {
                guaranteed += 1;
            } else if let Ok(outlook_position) =
                outlooks.binary_search_by_key(&partner, |&(id, _)| id)
                && viables
                    .get(partner)
                    .and_then(Option::as_ref)
                    .is_some_and(|viable| viable.binary_search(&view).is_ok())
            {
                let outlook = &outlooks[outlook_position].1;
                let drawn = view_count_get(&outlook.assigned, view) + outlook.pending;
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

struct AssignedPartnerViews {
    members: Vec<(usize, u32, u32)>, // Sorted CSR index `(unassigned_domain, start, end)` into `counts`.
    counts: Vec<(RegisterViewId, usize)>, // Compacted `(view, assigned_partner_count)` slices sorted by view.
}

impl AssignedPartnerViews {
    fn get(&self, member: usize) -> Option<&[(RegisterViewId, usize)]> {
        let member_position = self
            .members
            .binary_search_by_key(&member, |&(candidate, _, _)| candidate)
            .ok()?;
        let (_, start, end) = self.members[member_position];
        Some(&self.counts[start as usize..end as usize])
    }
}

fn assigned_partner_views(
    domain_index: usize,
    unassigned: &[usize],
    assigned: &[Option<RegisterViewId>],
    incident: &AffinityAdjacency,
    domains: &[Domain],
    conflicts: &Conflicts,
    work: &mut Work,
) -> Result<AssignedPartnerViews, FixedPrecoloredSegmentHomeError> {
    let mut members: Vec<(usize, u32, u32)> = Vec::new();
    let mut flat_counts: Vec<(RegisterViewId, usize)> = Vec::new();
    let mut scratch_counts: Vec<(RegisterViewId, usize)> = Vec::new();
    for &member in unassigned {
        if member == domain_index
            || !conflicts.domains(domains[member].id, domains[domain_index].id)
        {
            continue;
        }
        scratch_counts.clear();
        for &(lower, upper) in incident_edges(incident, member) {
            work.validation_steps(1)?;
            work.iterations(1)?;
            let other = if lower == member { upper } else { lower };
            if let Some(home) = assigned.get(other).copied().flatten() {
                scratch_counts.push((home, 1));
            }
        }
        if !scratch_counts.is_empty() {
            compact_view_counts(&mut scratch_counts);
            let start =
                u32::try_from(flat_counts.len()).expect("assigned partner view count fits in u32");
            flat_counts.append(&mut scratch_counts);
            let end =
                u32::try_from(flat_counts.len()).expect("assigned partner view count fits in u32");
            members.push((member, start, end));
        }
    }
    if !members.is_sorted_by_key(|&(member, _, _)| member) {
        members.sort_unstable_by_key(|&(member, _, _)| member);
    }
    Ok(AssignedPartnerViews {
        members,
        counts: flat_counts,
    })
}

fn stolen_coalesces(
    domain_index: usize,
    view: RegisterViewId,
    unassigned: &[usize],
    viables: &[Option<Vec<RegisterViewId>>],
    partner_views: &AssignedPartnerViews,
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
        if let Some(counts) = partner_views.get(neighbor) {
            stolen += view_count_get(counts, view);
        }
    }
    Ok(stolen)
}

#[derive(Default)]
struct PartnerOutlook {
    pending: usize, // Number of copy-affinity edges between the current domain and this unassigned partner.
    assigned: Vec<(RegisterViewId, usize)>, // Sorted counts of views already chosen by this partner's assigned neighbors.
    peak: usize, // Highest assigned-neighbor count among this partner's viable views.
    peak_view: Option<RegisterViewId>, // Lowest `RegisterViewId` achieving `peak`, used for deterministic tie-breaking.
}

fn partner_outlooks(
    domain_index: usize,
    viables: &[Option<Vec<RegisterViewId>>],
    assigned: &[Option<RegisterViewId>],
    incident: &AffinityAdjacency,
    domains: &[Domain],
    conflicts: &Conflicts,
    work: &mut Work,
) -> Result<Vec<(usize, PartnerOutlook)>, FixedPrecoloredSegmentHomeError> {
    let mut outlooks: Vec<(usize, PartnerOutlook)> = Vec::new();
    for &(lower, upper) in incident_edges(incident, domain_index) {
        work.validation_steps(1)?;
        work.iterations(1)?;
        let partner = if lower == domain_index { upper } else { lower };
        if partner != domain_index
            && assigned.get(partner).copied().flatten().is_none()
            && !conflicts.domains(domains[partner].id, domains[domain_index].id)
        {
            outlooks.push((
                partner,
                PartnerOutlook {
                    pending: 1,
                    ..PartnerOutlook::default()
                },
            ));
        }
    }
    if outlooks.len() > 1 {
        let mut needs_sort = false;
        let mut needs_merge = false;
        for pair in outlooks.windows(2) {
            match pair[0].0.cmp(&pair[1].0) {
                std::cmp::Ordering::Less => {}
                std::cmp::Ordering::Equal => needs_merge = true,
                std::cmp::Ordering::Greater => {
                    needs_sort = true;
                    needs_merge = true;
                    break;
                }
            }
        }
        if needs_sort {
            outlooks.sort_unstable_by_key(|&(partner, _)| partner);
        }
        if needs_merge {
            let mut write_index = 0usize;
            for read_index in 0..outlooks.len() {
                let partner = outlooks[read_index].0;
                if write_index > 0 && outlooks[write_index - 1].0 == partner {
                    outlooks[write_index - 1].1.pending += outlooks[read_index].1.pending;
                } else {
                    if write_index != read_index {
                        outlooks.swap(write_index, read_index);
                    }
                    write_index += 1;
                }
            }
            outlooks.truncate(write_index);
        }
    }
    debug_assert!(outlooks.is_sorted_by_key(|&(member, _)| member));
    for (member, outlook) in &mut outlooks {
        for &(lower, upper) in incident_edges(incident, *member) {
            work.validation_steps(1)?;
            work.iterations(1)?;
            let other = if lower == *member { upper } else { lower };
            if let Some(home) = assigned.get(other).copied().flatten() {
                outlook.assigned.push((home, 1));
            }
        }
        compact_view_counts(&mut outlook.assigned);
    }
    for (partner_domain, outlook) in &mut outlooks {
        let Some(viable) = viables.get(*partner_domain).and_then(Option::as_ref) else {
            continue;
        };
        for &view in viable {
            let count = view_count_get(&outlook.assigned, view);
            if outlook.peak_view.is_none() || count > outlook.peak {
                outlook.peak = count;
                outlook.peak_view = Some(view);
            }
        }
    }
    Ok(outlooks)
}

type RetainedDomains = Vec<(FixedPrecoloredHomeDomainId, Vec<RegisterViewId>)>;

fn residual_base(
    domain_index: usize,
    unassigned: &[usize],
    viables: &[Option<Vec<RegisterViewId>>],
    domains: &[Domain],
    conflicts: &Conflicts,
    work: &mut Work,
) -> Result<Option<RetainedDomains>, FixedPrecoloredSegmentHomeError> {
    let mut retained: RetainedDomains = Vec::with_capacity(unassigned.len());
    for &neighbor in unassigned {
        if neighbor == domain_index {
            continue;
        }
        let Some(neighbor_viable) = viables.get(neighbor).and_then(Option::as_ref) else {
            continue;
        };
        if !neighbor_viable.is_empty() {
            retained.push((domains[neighbor].id, neighbor_viable.clone()));
        }
    }
    if retained.len() > 1 && !retained.is_sorted_by_key(|(id, _)| *id) {
        retained.sort_unstable_by_key(|(id, _)| *id);
    }
    let mut forced = Vec::new();
    let mut queued = QueuedDomainSet::default();
    for (neighbor, keeps) in &retained {
        if keeps.len() == 1 && queued.insert(*neighbor) {
            forced.push((*neighbor, keeps[0]));
        }
    }
    if propagate_forced(&mut retained, forced, queued, conflicts, work)?
        || clique_bound_violated(&retained, conflicts)
    {
        return Ok(None);
    }
    Ok(Some(retained))
}

const QUEUED_INLINE_BITS: usize = 256; // Covers domain IDs `0..256` without heap allocation.

#[derive(Default)]
struct QueuedDomainSet {
    inline_words: [u64; 4], // Inline bitset for domain IDs `< QUEUED_INLINE_BITS`.
    overflow_words: Vec<u64>, // Lazily grown bitset for domain IDs `>= QUEUED_INLINE_BITS`.
}

impl QueuedDomainSet {
    fn with_single(domain_id: FixedPrecoloredHomeDomainId) -> Self {
        let mut set = Self::default();
        set.insert(domain_id);
        set
    }

    #[inline]
    fn insert(&mut self, domain_id: FixedPrecoloredHomeDomainId) -> bool {
        let bit_index = domain_id.0 as usize;
        if bit_index < QUEUED_INLINE_BITS {
            let word_index = bit_index >> 6;
            let bit_mask = 1u64 << (bit_index & 63);
            let prior = self.inline_words[word_index];
            if (prior & bit_mask) != 0 {
                return false;
            }
            self.inline_words[word_index] = prior | bit_mask;
            return true;
        }
        let overflow_bit = bit_index - QUEUED_INLINE_BITS;
        let word_index = overflow_bit >> 6;
        if word_index >= self.overflow_words.len() {
            self.overflow_words.resize(word_index + 1, 0);
        }
        let bit_mask = 1u64 << (overflow_bit & 63);
        let prior = self.overflow_words[word_index];
        if (prior & bit_mask) != 0 {
            return false;
        }
        self.overflow_words[word_index] = prior | bit_mask;
        true
    }
}

fn strands_neighbor(
    domain_index: usize,
    view: RegisterViewId,
    residual: &RetainedDomains,
    domains: &[Domain],
    conflicts: &Conflicts,
    work: &mut Work,
) -> Result<bool, FixedPrecoloredSegmentHomeError> {
    let mut retained = residual.clone();
    let home = (domains[domain_index].id, view);
    Ok(propagate_forced(
        &mut retained,
        vec![home],
        QueuedDomainSet::with_single(home.0),
        conflicts,
        work,
    )? || clique_bound_violated(&retained, conflicts))
}

fn propagate_forced(
    retained: &mut RetainedDomains,
    mut forced: Vec<(FixedPrecoloredHomeDomainId, RegisterViewId)>,
    mut queued: QueuedDomainSet,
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
            let Ok(entry_position) = retained.binary_search_by_key(&neighbor, |(id, _)| *id) else {
                continue;
            };
            let keeps = &mut retained[entry_position].1;
            if let Some(position) = keeps
                .iter()
                .position(|&candidate| candidate == conflicting_view)
            {
                keeps.remove(position);
            }
            match keeps.len() {
                0 => return Ok(true),
                1 if queued.insert(neighbor) => {
                    forced.push((neighbor, keeps[0]));
                }
                _ => {}
            }
        }
    }
    Ok(false)
}

// Pigeonhole feasibility check: if a mutually conflicting clique of unassigned
// domains all draw their viable views from a subset of `base`'s pool and the
// clique outnumbers the pool, no valid coloring exists.
fn clique_bound_violated(retained: &RetainedDomains, conflicts: &Conflicts) -> bool {
    for &(base, ref pool) in retained {
        if pool.len() < 2 {
            continue;
        }
        let mut clique = vec![base];
        for &(neighbor, ref keeps) in retained {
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn queued_domain_set_handles_inline_and_overflow_domains() {
        let mut set = QueuedDomainSet::with_single(FixedPrecoloredHomeDomainId(5));
        assert!(!set.insert(FixedPrecoloredHomeDomainId(5)));
        for id in [0u32, 63, 64, 255, 256, 400] {
            assert!(set.insert(FixedPrecoloredHomeDomainId(id)));
            assert!(!set.insert(FixedPrecoloredHomeDomainId(id)));
        }
        assert!(set.overflow_words.len() >= 3);
    }

    #[test]
    fn compact_view_counts_merges_unsorted_duplicates() {
        let mut counts = vec![
            (RegisterViewId(5), 1),
            (RegisterViewId(1), 1),
            (RegisterViewId(5), 1),
            (RegisterViewId(3), 1),
            (RegisterViewId(1), 1),
            (RegisterViewId(5), 1),
        ];
        compact_view_counts(&mut counts);
        assert_eq!(
            counts,
            vec![
                (RegisterViewId(1), 2),
                (RegisterViewId(3), 1),
                (RegisterViewId(5), 3),
            ]
        );
        assert_eq!(view_count_get(&counts, RegisterViewId(5)), 3);
        assert_eq!(view_count_get(&counts, RegisterViewId(2)), 0);
    }
}
