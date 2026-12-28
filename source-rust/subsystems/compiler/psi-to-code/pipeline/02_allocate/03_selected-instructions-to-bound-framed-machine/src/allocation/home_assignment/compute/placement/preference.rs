// Copy-affinity view preference, partner outlooks, and stranding-avoidance lookahead.

use super::super::prepared_conflicts::PreparedConflicts;
use super::super::preservation_preference::ViewChoice;
use super::{
    PartnerOutlookEntry, PartnerOutlooks, PlacementReadState, PreparedPlacementTables,
    ViableViewPool,
};
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use std::cmp::Reverse;

pub(super) fn preferred_view(
    domain_index: usize,
    viable: &ViableViewPool,
    state: &PlacementReadState<'_>,
    prepared: &PreparedPlacementTables<'_>,
    choice: ViewChoice<'_>,
) -> Option<RegisterViewId> {
    let candidates = viable.views(domain_index);
    if candidates.is_empty() {
        return None;
    }
    if candidates.len() == 1 {
        return Some(candidates[0]);
    }
    let mut keeping = Vec::new();
    let mut any_stranded = false;
    for (idx, &view) in candidates.iter().enumerate() {
        if strands_neighbor(domain_index, view, viable, state.active, prepared.conflicts) {
            if !any_stranded {
                any_stranded = true;
                keeping.reserve(candidates.len() - 1);
                keeping.extend_from_slice(&candidates[..idx]);
            }
        } else if any_stranded {
            keeping.push(view);
        }
    }
    let pool: &[RegisterViewId] = if !any_stranded || keeping.is_empty() {
        candidates
    } else {
        &keeping
    };
    if pool.len() == 1 {
        return Some(pool[0]);
    }
    let domain_affinities = prepared.affinities.get_domain_affinities(domain_index);
    let outlooks = if domain_affinities.is_empty() {
        PartnerOutlooks::default()
    } else {
        partner_outlooks(domain_index, viable, state, prepared)
    };
    let mut stolen_by_pool = Vec::new();
    if prepared.conflicts.has_affinity_neighbor(domain_index) {
        for (neighbor, pair) in prepared
            .conflicts
            .get_affinity_neighbors_with_pair(domain_index)
        {
            if !state.active[neighbor] {
                continue;
            }
            let neighbor_affinities = prepared.affinities.get_domain_affinities(neighbor);
            let rev_pair = pair.reversed();
            let neighbor_views = viable.views(neighbor);
            let mut incoming = prepared.affinities.entry_view(neighbor);
            for affinity in neighbor_affinities {
                if let Some(partner_view) = state
                    .homes
                    .get(affinity.partner.0 as usize)
                    .copied()
                    .flatten()
                {
                    if incoming == Some(partner_view) {
                        incoming = None;
                    }
                    let target_view = if neighbor_views.binary_search(&partner_view).is_ok() {
                        Some(partner_view)
                    } else {
                        matching_cross_class_view(state.physical, partner_view, neighbor_views)
                    };
                    if let Some(neighbor_view) = target_view {
                        for (pool_idx, &candidate_view) in pool.iter().enumerate() {
                            if prepared.conflicts.conflicts_with_pair(
                                rev_pair,
                                neighbor_view,
                                candidate_view,
                            ) {
                                if stolen_by_pool.is_empty() {
                                    stolen_by_pool.resize(pool.len(), 0usize);
                                }
                                stolen_by_pool[pool_idx] += usize::from(affinity.weight);
                            }
                        }
                    }
                }
            }
            // An unrelated temporary can be placed before the loop parameter.
            // Count a lost incoming view once, unless its direct copy already voted.
            if let Some(view) = incoming
                && neighbor_views.binary_search(&view).is_ok()
            {
                for (position, &candidate) in pool.iter().enumerate() {
                    if prepared
                        .conflicts
                        .conflicts_with_pair(rev_pair, view, candidate)
                    {
                        if stolen_by_pool.is_empty() {
                            stolen_by_pool.resize(pool.len(), 0usize);
                        }
                        stolen_by_pool[position] += 1;
                    }
                }
            }
        }
    }
    let mut leading = None::<(
        (usize, bool),
        usize,
        Reverse<usize>,
        i32,
        u32,
        usize,
        usize,
        Reverse<u8>,
        RegisterViewId,
    )>;
    let incoming = prepared.affinities.entry_view(domain_index);
    for (pool_idx, &view) in pool.iter().enumerate() {
        let mut guaranteed = 0usize;
        for affinity in domain_affinities {
            if let Some(partner_view) = state
                .homes
                .get(affinity.partner.0 as usize)
                .copied()
                .flatten()
                && affinity_views_match(state.physical, view, partner_view)
            {
                guaranteed += usize::from(affinity.weight);
            }
        }
        let guaranteed = (guaranteed, incoming == Some(view));
        let mut votes = 0usize;
        for entry in &outlooks.entries {
            let partner_views = viable.views(entry.partner_domain);
            let matched_partner_view = if partner_views.binary_search(&view).is_ok() {
                Some(view)
            } else {
                matching_cross_class_view(state.physical, view, partner_views)
            };
            if let Some(partner_view) = matched_partner_view {
                votes += (outlooks.assigned_count(entry, partner_view) + entry.pending)
                    .saturating_sub(entry.peak);
            }
        }
        let stolen = stolen_by_pool.get(pool_idx).copied().unwrap_or(0);
        let (two_addr_score, two_addr_compat) = prepared.two_address.score_view_slice(
            domain_index,
            view,
            viable,
            state.active,
            state.homes,
            prepared.affinities,
        );
        let (consec_matched, consec_feasible) = prepared.consecutive.score_view_slice(
            domain_index,
            view,
            viable,
            state.homes,
            state.domains,
            state.physical,
        );
        let preservation = Reverse(choice.slice_cost(view));
        let rank = (
            guaranteed,
            votes,
            Reverse(stolen),
            two_addr_score,
            two_addr_compat,
            consec_matched,
            consec_feasible,
            preservation,
        );
        if leading.is_none_or(
            |(
                best_guaranteed,
                best_votes,
                best_stolen,
                best_ta_score,
                best_ta_compat,
                best_cm,
                best_cf,
                best_preservation,
                _,
            )| {
                rank > (
                    best_guaranteed,
                    best_votes,
                    best_stolen,
                    best_ta_score,
                    best_ta_compat,
                    best_cm,
                    best_cf,
                    best_preservation,
                )
            },
        ) {
            leading = Some((
                guaranteed,
                votes,
                Reverse(stolen),
                two_addr_score,
                two_addr_compat,
                consec_matched,
                consec_feasible,
                preservation,
                view,
            ));
        }
    }
    leading
        .map(|(_, _, _, _, _, _, _, _, view)| view)
        .or_else(|| pool.first().copied())
}

impl PartnerOutlooks {
    pub(super) fn assigned_count(
        &self,
        entry: &PartnerOutlookEntry,
        view: RegisterViewId,
    ) -> usize {
        let start = entry.assigned_start as usize;
        let end = start + entry.assigned_len as usize;
        self.assigned[start..end]
            .iter()
            .find_map(|&(candidate_view, count)| (candidate_view == view).then_some(count))
            .unwrap_or(0)
    }

    pub(super) fn increment_assigned(
        &mut self,
        assigned_start: usize,
        view: RegisterViewId,
        weight: usize,
    ) {
        if let Some((_, count)) = self.assigned[assigned_start..]
            .iter_mut()
            .find(|(candidate_view, _)| *candidate_view == view)
        {
            *count += weight;
        } else {
            self.assigned.push((view, weight));
        }
    }
}

/// Two register views match for zero-byte copy/bridge coalescing when they are
/// identical or when they are cross-class subregister/superregister aliases
/// sharing their base register unit (for example AArch64 `dN` and `qN`, where
/// `Float64ToVector128` / `Vector128ToFloat64` elide to 0 bytes at the same
/// physical register index).
#[inline]
pub(super) fn affinity_views_match(
    physical: &ValidatedPhysicalRegisterModel,
    candidate: RegisterViewId,
    partner: RegisterViewId,
) -> bool {
    if candidate == partner {
        return true;
    }
    let views = &physical.model().views;
    let (Some(candidate_view), Some(partner_view)) = (
        views.get(usize::from(candidate.0)),
        views.get(usize::from(partner.0)),
    ) else {
        return false;
    };
    candidate_view.class != partner_view.class
        && !candidate_view.units.is_empty()
        && candidate_view.units.first() == partner_view.units.first()
}

#[inline]
pub(super) fn matching_cross_class_view(
    physical: &ValidatedPhysicalRegisterModel,
    source: RegisterViewId,
    candidates: &[RegisterViewId],
) -> Option<RegisterViewId> {
    candidates
        .iter()
        .copied()
        .find(|&candidate| affinity_views_match(physical, candidate, source))
}

pub(super) fn partner_outlooks(
    domain_index: usize,
    viable: &ViableViewPool,
    state: &PlacementReadState<'_>,
    prepared: &PreparedPlacementTables<'_>,
) -> PartnerOutlooks {
    let mut outlooks = PartnerOutlooks::default();
    for affinity in prepared.affinities.get_domain_affinities(domain_index) {
        let Some(partner_domain) = affinity.partner_domain_index() else {
            continue;
        };
        if partner_domain != domain_index
            && state.active[partner_domain]
            && !prepared.conflicts.constrained(partner_domain, domain_index)
        {
            if let Some(entry) = outlooks
                .entries
                .iter_mut()
                .find(|entry| entry.partner_domain == partner_domain)
            {
                entry.pending += usize::from(affinity.weight);
            } else {
                outlooks.entries.push(PartnerOutlookEntry {
                    partner_domain,
                    pending: usize::from(affinity.weight),
                    peak: 0,
                    assigned_start: 0,
                    assigned_len: 0,
                });
            }
        }
    }
    for entry_index in 0..outlooks.entries.len() {
        let partner_domain = outlooks.entries[entry_index].partner_domain;
        let partner_views = viable.views(partner_domain);
        let assigned_start = outlooks.assigned.len();
        for affinity in prepared.affinities.get_domain_affinities(partner_domain) {
            if let Some(home) = state
                .homes
                .get(affinity.partner.0 as usize)
                .copied()
                .flatten()
            {
                if partner_views.binary_search(&home).is_ok() {
                    outlooks.increment_assigned(assigned_start, home, usize::from(affinity.weight));
                } else if let Some(matched) =
                    matching_cross_class_view(state.physical, home, partner_views)
                {
                    outlooks.increment_assigned(
                        assigned_start,
                        matched,
                        usize::from(affinity.weight),
                    );
                }
            }
        }
        let assigned_len = outlooks.assigned.len() - assigned_start;
        outlooks.entries[entry_index].assigned_start = assigned_start as u32;
        outlooks.entries[entry_index].assigned_len = assigned_len as u32;
        let mut peak = 0usize;
        for &view in partner_views {
            let count = outlooks.assigned_count(&outlooks.entries[entry_index], view);
            if count > peak {
                peak = count;
            }
        }
        outlooks.entries[entry_index].peak = peak;
    }
    outlooks
}

pub(super) fn strands_neighbor(
    domain_index: usize,
    view: RegisterViewId,
    viable: &ViableViewPool,
    active: &[bool],
    conflicts: &PreparedConflicts,
) -> bool {
    let max_conflicts = conflicts.max_physical_conflicts(view);
    if max_conflicts == 0 {
        return false;
    }
    for (neighbor, pair) in conflicts.get_constrained_neighbors_with_pair(domain_index) {
        let neighbor_viable = viable.views(neighbor);
        if !active[neighbor] || neighbor_viable.is_empty() || neighbor_viable.len() > max_conflicts
        {
            continue;
        }
        let rev_pair = pair.reversed();
        let mut retains = false;
        for &candidate in neighbor_viable {
            if !conflicts.conflicts_with_pair(rev_pair, candidate, view) {
                retains = true;
                break;
            }
        }
        if !retains {
            return true;
        }
    }
    false
}
