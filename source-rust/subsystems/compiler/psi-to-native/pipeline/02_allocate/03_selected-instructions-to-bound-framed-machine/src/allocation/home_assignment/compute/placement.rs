use std::cmp::Reverse;
use std::collections::BTreeMap;

use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{ConsecutiveRegisterTuple, LiveRangePoint, VirtualRegisterId};

use super::domain::{AllocationDomain, build_domains};
use super::prepared_affinities::PreparedAffinities;
use super::prepared_conflicts::PreparedConflicts;
use crate::allocation::{FunctionRegisterHomes, RegisterHomeError, VirtualRegisterHome};
use register_homes::FunctionAllocationLegality;
use selected_instructions::FunctionLiveRanges;

pub(crate) fn compute_function(
    function: usize,
    legality: &FunctionAllocationLegality,
    ranges: &FunctionLiveRanges,
    physical: &ValidatedPhysicalRegisterModel,
    mut pressure: Option<&mut Vec<RegisterHomeError>>,
) -> Result<FunctionRegisterHomes, RegisterHomeError> {
    if legality.virtual_registers.len() != ranges.virtual_registers.len() {
        return Err(RegisterHomeError::FunctionMismatch { function });
    }
    let domains = build_domains(function, legality, ranges)?;
    let max_reg_id = legality
        .virtual_registers
        .iter()
        .map(|register| register.virtual_register.0 as usize)
        .max()
        .unwrap_or(0);
    let mut domain_of = vec![u32::MAX; max_reg_id + 1];
    for (domain_index, domain) in domains.iter().enumerate() {
        domain_of[domain.leader_member.virtual_register.0 as usize] = domain_index as u32;
        for &member in &domain.extra_members {
            domain_of[member.virtual_register.0 as usize] = domain_index as u32;
        }
    }
    let affinities = PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
    let consecutive =
        PreparedConsecutiveTuples::new(domains.len(), &domain_of, &ranges.consecutive_tuples);
    let conflicts = PreparedConflicts::new(
        function,
        &domains,
        &domain_of,
        ranges,
        physical,
        &affinities,
    )?;
    if conflicts.uses_bitmasks() {
        return compute_function_bitmask(
            function,
            legality,
            &domains,
            max_reg_id,
            &affinities,
            &consecutive,
            &conflicts,
            physical,
            pressure,
        );
    }
    let mut active = vec![true; domains.len()];
    let mut homes = vec![None::<RegisterViewId>; max_reg_id + 1];
    let mut viable = domains
        .iter()
        .map(AllocationDomain::materialize_candidates)
        .collect::<Vec<_>>();
    let mut degrees = (0..domains.len())
        .map(|domain_index| conflicts.degree(domain_index))
        .collect::<Vec<_>>();
    let initial_keys = (0..domains.len())
        .map(|domain_index| selection_key(domain_index, &viable, &degrees, &domains))
        .collect::<Vec<_>>();
    let mut unassigned = PackedSelectionTree::new(&initial_keys);
    while let Some(domain_index) = unassigned.pop_first() {
        active[domain_index] = false;
        let view = preferred_view(
            domain_index,
            &domains,
            &viable,
            &active,
            &homes,
            &affinities,
            &consecutive,
            &conflicts,
            physical,
        );
        let Some(view) = view else {
            let failure = RegisterHomeError::NoCompatibleHome {
                function,
                register: domains[domain_index].leader().0,
            };
            let Some(pressure) = pressure.as_deref_mut() else {
                return Err(failure);
            };
            pressure.push(failure);
            for remaining in conflicts.get_constrained_neighbors(domain_index) {
                if active[remaining] {
                    degrees[remaining] -= 1;
                    unassigned.set_key(
                        remaining,
                        selection_key(remaining, &viable, &degrees, &domains),
                    );
                }
            }
            continue;
        };
        homes[domains[domain_index].leader_member.virtual_register.0 as usize] = Some(view);
        for &member in &domains[domain_index].extra_members {
            homes[member.virtual_register.0 as usize] = Some(view);
        }
        for (remaining, pair) in conflicts.get_constrained_neighbors_with_pair(domain_index) {
            if !active[remaining] {
                continue;
            }
            degrees[remaining] -= 1;
            let rev_pair = pair.reversed();
            let candidates = &mut viable[remaining];
            let mut retained = 0;
            for position in 0..candidates.len() {
                let candidate = candidates[position];
                if !conflicts.conflicts_with_pair(rev_pair, candidate, view) {
                    candidates[retained] = candidate;
                    retained += 1;
                }
            }
            candidates.truncate(retained);
            unassigned.set_key(
                remaining,
                selection_key(remaining, &viable, &degrees, &domains),
            );
        }
    }
    if let Some(first) = pressure.and_then(|pressure| pressure.first()).cloned() {
        return Err(first);
    }
    Ok(assemble_homes(legality, &homes))
}

fn assemble_homes(
    legality: &FunctionAllocationLegality,
    homes: &[Option<RegisterViewId>],
) -> FunctionRegisterHomes {
    FunctionRegisterHomes {
        machine: legality.machine,
        assignments: legality
            .virtual_registers
            .iter()
            .filter(|register| !register.spans.is_empty())
            .map(|register| VirtualRegisterHome {
                virtual_register: register.virtual_register,
                class: register.class,
                view: homes[register.virtual_register.0 as usize]
                    .expect("active register has assigned home"),
            })
            .collect(),
    }
}

#[allow(clippy::too_many_arguments)]
fn preferred_view(
    domain_index: usize,
    domains: &[AllocationDomain<'_>],
    viable: &[Vec<RegisterViewId>],
    active: &[bool],
    homes: &[Option<RegisterViewId>],
    affinities: &PreparedAffinities,
    consecutive: &PreparedConsecutiveTuples,
    conflicts: &PreparedConflicts,
    physical: &ValidatedPhysicalRegisterModel,
) -> Option<RegisterViewId> {
    let candidates = viable[domain_index].as_slice();
    if candidates.is_empty() {
        return None;
    }
    let mut keeping = Vec::with_capacity(candidates.len());
    for &view in candidates {
        if !strands_neighbor(domain_index, view, viable, active, conflicts) {
            keeping.push(view);
        }
    }
    let pool: &[RegisterViewId] = if keeping.is_empty() {
        candidates
    } else {
        &keeping
    };
    let domain_affinities = affinities.get_domain_affinities(domain_index);
    let outlooks = if domain_affinities.is_empty() {
        BTreeMap::new()
    } else {
        partner_outlooks(domain_index, viable, active, homes, affinities, conflicts)
    };
    let mut stolen_by_pool = vec![0usize; pool.len()];
    for (neighbor, pair) in conflicts.get_affinity_neighbors_with_pair(domain_index) {
        if !active[neighbor] {
            continue;
        }
        let neighbor_affinities = affinities.get_domain_affinities(neighbor);
        let rev_pair = pair.reversed();
        for affinity in neighbor_affinities {
            if let Some(view) = homes.get(affinity.partner.0 as usize).copied().flatten()
                && let Ok(pool_idx) = pool.binary_search(&view)
                && viable[neighbor].binary_search(&view).is_ok()
                && conflicts.conflicts_with_pair(rev_pair, view, view)
            {
                stolen_by_pool[pool_idx] += 1;
            }
        }
    }
    let mut leading = None::<(usize, usize, Reverse<usize>, usize, usize, RegisterViewId)>;
    for (pool_idx, &view) in pool.iter().enumerate() {
        let mut guaranteed = 0usize;
        for affinity in domain_affinities {
            if homes.get(affinity.partner.0 as usize).copied().flatten() == Some(view) {
                guaranteed += 1;
            }
        }
        let mut votes = 0usize;
        for (&partner_domain, outlook) in &outlooks {
            if viable[partner_domain].binary_search(&view).is_ok() {
                votes +=
                    (outlook.assigned_count(view) + outlook.pending).saturating_sub(outlook.peak);
            }
        }
        let stolen = stolen_by_pool[pool_idx];
        let (consec_matched, consec_feasible) =
            consecutive.score_view_slice(domain_index, view, viable, homes, domains, physical);
        let rank = (
            guaranteed,
            votes,
            Reverse(stolen),
            consec_matched,
            consec_feasible,
        );
        if leading.is_none_or(
            |(best_guaranteed, best_votes, best_stolen, best_cm, best_cf, _)| {
                rank > (best_guaranteed, best_votes, best_stolen, best_cm, best_cf)
            },
        ) {
            leading = Some((
                guaranteed,
                votes,
                Reverse(stolen),
                consec_matched,
                consec_feasible,
                view,
            ));
        }
    }
    leading
        .map(|(_, _, _, _, _, view)| view)
        .or_else(|| pool.first().copied())
}

#[derive(Default)]
struct PartnerOutlook {
    pending: usize,
    assigned: Vec<(RegisterViewId, usize)>,
    peak: usize,
}

impl PartnerOutlook {
    fn assigned_count(&self, view: RegisterViewId) -> usize {
        self.assigned
            .iter()
            .find_map(|&(v, count)| (v == view).then_some(count))
            .unwrap_or(0)
    }

    fn increment_assigned(&mut self, view: RegisterViewId) {
        if let Some((_, count)) = self.assigned.iter_mut().find(|(v, _)| *v == view) {
            *count += 1;
        } else {
            self.assigned.push((view, 1));
        }
    }
}

fn partner_outlooks(
    domain_index: usize,
    viable: &[Vec<RegisterViewId>],
    active: &[bool],
    homes: &[Option<RegisterViewId>],
    affinities: &PreparedAffinities,
    conflicts: &PreparedConflicts,
) -> BTreeMap<usize, PartnerOutlook> {
    let mut outlooks = BTreeMap::<usize, PartnerOutlook>::new();
    for affinity in affinities.get_domain_affinities(domain_index) {
        let Some(partner_domain) = affinity.partner_domain else {
            continue;
        };
        if partner_domain != domain_index
            && active[partner_domain]
            && !conflicts.constrained(partner_domain, domain_index)
        {
            outlooks.entry(partner_domain).or_default().pending += 1;
        }
    }
    for (&partner_domain, outlook) in &mut outlooks {
        for affinity in affinities.get_domain_affinities(partner_domain) {
            if let Some(home) = homes.get(affinity.partner.0 as usize).copied().flatten() {
                outlook.increment_assigned(home);
            }
        }
    }
    for (partner_domain, outlook) in &mut outlooks {
        for &view in &viable[*partner_domain] {
            let count = outlook.assigned_count(view);
            if count > outlook.peak {
                outlook.peak = count;
            }
        }
    }
    outlooks
}

fn strands_neighbor(
    domain_index: usize,
    view: RegisterViewId,
    viable: &[Vec<RegisterViewId>],
    active: &[bool],
    conflicts: &PreparedConflicts,
) -> bool {
    let max_conflicts = conflicts.max_physical_conflicts(view);
    if max_conflicts == 0 {
        return false;
    }
    for (neighbor, pair) in conflicts.get_constrained_neighbors_with_pair(domain_index) {
        let neighbor_viable = &viable[neighbor];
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

trait SelectionOrder: Copy + Ord {
    const EMPTY: Self;

    fn domain_index(self) -> usize;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct SelectionKey {
    viable: usize,
    degree: Reverse<usize>,
    first_point: LiveRangePoint,
    leader: VirtualRegisterId,
    domain_index: usize,
}

impl SelectionOrder for SelectionKey {
    const EMPTY: Self = SelectionKey {
        viable: usize::MAX,
        degree: Reverse(0),
        first_point: LiveRangePoint(0),
        leader: VirtualRegisterId(0),
        domain_index: usize::MAX,
    };

    #[inline]
    fn domain_index(self) -> usize {
        self.domain_index
    }
}

fn selection_key(
    domain_index: usize,
    viable: &[Vec<RegisterViewId>],
    degrees: &[usize],
    domains: &[AllocationDomain<'_>],
) -> SelectionKey {
    let domain = &domains[domain_index];
    SelectionKey {
        viable: viable[domain_index].len(),
        degree: Reverse(degrees[domain_index]),
        first_point: domain.first_point,
        leader: domain.leader(),
        domain_index,
    }
}

trait PackedSelectionKey: SelectionOrder {
    fn pack(viable: u32, degree: usize, static_key: Self) -> Self;
}

impl SelectionOrder for u64 {
    const EMPTY: Self = u64::MAX;

    #[inline]
    fn domain_index(self) -> usize {
        (self as u16) as usize
    }
}

impl PackedSelectionKey for u64 {
    #[inline]
    fn pack(viable: u32, degree: usize, static_key: Self) -> Self {
        let inv_degree = !(degree as u16);
        ((viable as u64) << 56) | ((inv_degree as u64) << 40) | static_key
    }
}

impl SelectionOrder for u128 {
    const EMPTY: Self = u128::MAX;

    #[inline]
    fn domain_index(self) -> usize {
        (self as u32 & 0xFF_FFFF) as usize
    }
}

impl PackedSelectionKey for u128 {
    #[inline]
    fn pack(viable: u32, degree: usize, static_key: Self) -> Self {
        let inv_degree = !(degree.min(u32::MAX as usize) as u32);
        ((viable as u128) << 120) | ((inv_degree as u128) << 88) | static_key
    }
}

struct PackedSelectionTree<K: SelectionOrder> {
    base: usize,
    tree: Vec<K>,
}

impl<K: SelectionOrder> PackedSelectionTree<K> {
    fn new(keys: &[K]) -> Self {
        let n = keys.len();
        let base = n.next_power_of_two().max(1);
        let mut tree = vec![K::EMPTY; 2 * base];
        tree[base..base + n].copy_from_slice(keys);
        for idx in (1..base).rev() {
            tree[idx] = tree[2 * idx].min(tree[2 * idx + 1]);
        }
        Self { base, tree }
    }

    #[inline]
    fn set_key(&mut self, domain_index: usize, key: K) {
        let mut idx = self.base + domain_index;
        self.tree[idx] = key;
        idx >>= 1;
        while idx > 0 {
            let winner = self.tree[2 * idx].min(self.tree[2 * idx + 1]);
            if self.tree[idx] == winner {
                break;
            }
            self.tree[idx] = winner;
            idx >>= 1;
        }
    }

    #[inline]
    fn set_key_increased(&mut self, domain_index: usize, key: K) {
        let mut idx = self.base + domain_index;
        let old_key = self.tree[idx];
        self.tree[idx] = key;
        idx >>= 1;
        while idx > 0 {
            if self.tree[idx] != old_key {
                break;
            }
            let winner = self.tree[2 * idx].min(self.tree[2 * idx + 1]);
            if self.tree[idx] == winner {
                break;
            }
            self.tree[idx] = winner;
            idx >>= 1;
        }
    }

    #[inline]
    fn pop_first(&mut self) -> Option<usize> {
        let best = self.tree[1];
        if best == K::EMPTY {
            return None;
        }
        let domain_index = best.domain_index();
        self.set_key(domain_index, K::EMPTY);
        Some(domain_index)
    }
}

#[allow(clippy::too_many_arguments)]
fn compute_function_bitmask(
    function: usize,
    legality: &FunctionAllocationLegality,
    domains: &[AllocationDomain<'_>],
    max_reg_id: usize,
    affinities: &PreparedAffinities,
    consecutive: &PreparedConsecutiveTuples,
    conflicts: &PreparedConflicts,
    physical: &ValidatedPhysicalRegisterModel,
    pressure: Option<&mut Vec<RegisterHomeError>>,
) -> Result<FunctionRegisterHomes, RegisterHomeError> {
    let viable_masks = domains
        .iter()
        .map(|domain| domain.candidates_mask)
        .collect::<Vec<_>>();
    let degrees = (0..domains.len())
        .map(|domain_index| conflicts.degree(domain_index))
        .collect::<Vec<_>>();
    if domains.len() <= u16::MAX as usize
        && domains.windows(2).all(|w| w[0].leader() < w[1].leader())
        && domains.iter().all(|d| d.first_point.0 < (1 << 24))
        && degrees.iter().all(|&degree| degree <= u16::MAX as usize)
    {
        let static_keys = domains
            .iter()
            .enumerate()
            .map(|(domain_index, domain)| {
                ((domain.first_point.0 as u64) << 16) | (domain_index as u64)
            })
            .collect::<Vec<_>>();
        place_packed(
            function,
            legality,
            domains,
            max_reg_id,
            affinities,
            consecutive,
            conflicts,
            physical,
            pressure,
            viable_masks,
            degrees,
            &static_keys,
        )
    } else {
        let static_keys = domains
            .iter()
            .enumerate()
            .map(|(domain_index, domain)| {
                ((domain.first_point.0 as u128) << 56)
                    | ((domain.leader().0 as u128) << 24)
                    | (domain_index as u128)
            })
            .collect::<Vec<_>>();
        place_packed(
            function,
            legality,
            domains,
            max_reg_id,
            affinities,
            consecutive,
            conflicts,
            physical,
            pressure,
            viable_masks,
            degrees,
            &static_keys,
        )
    }
}

#[allow(clippy::too_many_arguments)]
fn place_packed<K: PackedSelectionKey>(
    function: usize,
    legality: &FunctionAllocationLegality,
    domains: &[AllocationDomain<'_>],
    max_reg_id: usize,
    affinities: &PreparedAffinities,
    consecutive: &PreparedConsecutiveTuples,
    conflicts: &PreparedConflicts,
    physical: &ValidatedPhysicalRegisterModel,
    mut pressure: Option<&mut Vec<RegisterHomeError>>,
    mut viable_masks: Vec<u128>,
    mut degrees: Vec<usize>,
    static_keys: &[K],
) -> Result<FunctionRegisterHomes, RegisterHomeError> {
    let mut active = vec![true; domains.len()];
    let mut homes = vec![None::<RegisterViewId>; max_reg_id + 1];
    let mut assigned_partner_mask = if affinities.is_empty() {
        Vec::new()
    } else {
        vec![0u128; domains.len()]
    };
    let mut viable_counts = viable_masks
        .iter()
        .map(|mask| mask.count_ones())
        .collect::<Vec<_>>();
    let mut colorable_remaining = viable_counts.iter().filter(|&&count| count > 0).count();
    let initial_keys = (0..domains.len())
        .map(|domain_index| {
            K::pack(
                viable_counts[domain_index],
                degrees[domain_index],
                static_keys[domain_index],
            )
        })
        .collect::<Vec<_>>();
    let mut unassigned = PackedSelectionTree::<K>::new(&initial_keys);
    while let Some(domain_index) = unassigned.pop_first() {
        active[domain_index] = false;
        let view = preferred_view_mask(
            domain_index,
            domains,
            &viable_masks,
            &active,
            &homes,
            &assigned_partner_mask,
            affinities,
            consecutive,
            conflicts,
            physical,
        );
        let Some(view) = view else {
            let failure = RegisterHomeError::NoCompatibleHome {
                function,
                register: domains[domain_index].leader().0,
            };
            let Some(pressure) = pressure.as_deref_mut() else {
                return Err(failure);
            };
            pressure.push(failure);
            if colorable_remaining > 0 {
                for remaining in conflicts.get_constrained_neighbors(domain_index) {
                    if active[remaining] {
                        let new_deg = degrees[remaining] - 1;
                        degrees[remaining] = new_deg;
                        if viable_counts[remaining] > 0 {
                            unassigned.set_key_increased(
                                remaining,
                                K::pack(viable_counts[remaining], new_deg, static_keys[remaining]),
                            );
                        }
                    }
                }
            }
            continue;
        };
        colorable_remaining -= 1;
        homes[domains[domain_index].leader_member.virtual_register.0 as usize] = Some(view);
        for &member in &domains[domain_index].extra_members {
            homes[member.virtual_register.0 as usize] = Some(view);
        }
        if !assigned_partner_mask.is_empty() {
            let bit = 1u128 << view.0;
            for affinity in affinities.get_domain_affinities(domain_index) {
                if let Some(partner_domain) = affinity.partner_domain {
                    assigned_partner_mask[partner_domain] |= bit;
                }
            }
        }
        let view_conflict_masks = conflicts.conflict_masks_for_view(view);
        for (remaining, rev_mask) in conflicts.get_constrained_neighbors_with_rev_mask(domain_index)
        {
            if !active[remaining] {
                continue;
            }
            let new_deg = degrees[remaining] - 1;
            degrees[remaining] = new_deg;
            let old_mask = viable_masks[remaining];
            let new_mask = old_mask & !view_conflict_masks[rev_mask as usize];
            if new_mask != old_mask {
                viable_masks[remaining] = new_mask;
                let vc = new_mask.count_ones();
                if vc == 0 {
                    colorable_remaining -= 1;
                }
                viable_counts[remaining] = vc;
                unassigned.set_key(remaining, K::pack(vc, new_deg, static_keys[remaining]));
            } else if viable_counts[remaining] > 0 {
                unassigned.set_key_increased(
                    remaining,
                    K::pack(viable_counts[remaining], new_deg, static_keys[remaining]),
                );
            }
        }
    }
    if let Some(first) = pressure.and_then(|pressure| pressure.first()).cloned() {
        return Err(first);
    }
    Ok(assemble_homes(legality, &homes))
}

#[allow(clippy::too_many_arguments)]
fn preferred_view_mask(
    domain_index: usize,
    domains: &[AllocationDomain<'_>],
    viable_masks: &[u128],
    active: &[bool],
    homes: &[Option<RegisterViewId>],
    assigned_partner_mask: &[u128],
    affinities: &PreparedAffinities,
    consecutive: &PreparedConsecutiveTuples,
    conflicts: &PreparedConflicts,
    physical: &ValidatedPhysicalRegisterModel,
) -> Option<RegisterViewId> {
    let candidates_mask = viable_masks[domain_index];
    if candidates_mask == 0 {
        return None;
    }
    if candidates_mask.is_power_of_two() {
        return Some(RegisterViewId(candidates_mask.trailing_zeros() as u16));
    }
    let max_conflicts =
        if conflicts.uniform_physical_conflicts() || conflicts.max_any_physical_conflicts() <= 1 {
            conflicts.max_any_physical_conflicts()
        } else {
            let mut mc = 0usize;
            let mut cm = candidates_mask;
            while cm != 0 {
                let bit = cm.trailing_zeros() as u16;
                cm &= cm - 1;
                mc = mc.max(conflicts.max_physical_conflicts(RegisterViewId(bit)));
            }
            mc
        };
    let mut stranded_mask = 0u128;
    if max_conflicts > 0 && (candidates_mask.count_ones() as usize) <= max_conflicts {
        for (neighbor, pair) in conflicts.get_constrained_neighbors_with_pair(domain_index) {
            if !active[neighbor] {
                continue;
            }
            let n_mask = viable_masks[neighbor];
            let n_len = n_mask.count_ones() as usize;
            if n_len == 0 || n_len > max_conflicts {
                continue;
            }
            let mut all_conflict = candidates_mask & !stranded_mask;
            let mut nm = n_mask;
            while nm != 0 && all_conflict != 0 {
                let w_bit = nm.trailing_zeros() as u16;
                nm &= nm - 1;
                all_conflict &= conflicts.conflict_mask(pair, RegisterViewId(w_bit));
            }
            stranded_mask |= all_conflict;
            if (candidates_mask & !stranded_mask) == 0 {
                break;
            }
        }
    }
    let keeping_mask = candidates_mask & !stranded_mask;
    let pool_mask = if keeping_mask == 0 {
        candidates_mask
    } else {
        keeping_mask
    };
    if (affinities.is_empty() && consecutive.is_empty()) || pool_mask.is_power_of_two() {
        return Some(RegisterViewId(pool_mask.trailing_zeros() as u16));
    }
    let domain_affinities = affinities.get_domain_affinities(domain_index);
    let mut search_mask = pool_mask;
    if !domain_affinities.is_empty() {
        let mut guaranteed_mask = 0u128;
        let mut best_guaranteed_mask = 0u128;
        let mut max_guaranteed = 0usize;
        let mut guaranteed_counts = [0u16; 128];
        let mut has_active_partner = false;
        for affinity in domain_affinities {
            if let Some(view) = homes.get(affinity.partner.0 as usize).copied().flatten() {
                let bit = 1u128 << view.0;
                if (pool_mask & bit) != 0 {
                    let idx = usize::from(view.0);
                    let count = if (guaranteed_mask & bit) == 0 {
                        guaranteed_mask |= bit;
                        1usize
                    } else {
                        usize::from(guaranteed_counts[idx]) + 1
                    };
                    guaranteed_counts[idx] = count as u16;
                    if count > max_guaranteed {
                        max_guaranteed = count;
                        best_guaranteed_mask = bit;
                    } else if count == max_guaranteed {
                        best_guaranteed_mask |= bit;
                    }
                }
            } else if let Some(partner_domain) = affinity.partner_domain
                && partner_domain != domain_index
                && active[partner_domain]
            {
                has_active_partner = true;
            }
        }
        if max_guaranteed > 0 {
            if best_guaranteed_mask.is_power_of_two() {
                return Some(RegisterViewId(best_guaranteed_mask.trailing_zeros() as u16));
            }
            search_mask = best_guaranteed_mask;
        }
        if has_active_partner {
            search_mask = narrow_by_partner_votes_mask(
                domain_index,
                search_mask,
                viable_masks,
                active,
                homes,
                affinities,
                conflicts,
            );
            if search_mask.is_power_of_two() {
                return Some(RegisterViewId(search_mask.trailing_zeros() as u16));
            }
        }
    }
    if !conflicts.has_affinity_neighbor(domain_index) {
        return Some(consecutive.pick_best_from_mask(
            domain_index,
            search_mask,
            viable_masks,
            homes,
            domains,
            physical,
        ));
    }
    let mut stolen_mask = 0u128;
    let mut stolen_by_view = [0u16; 128];
    for (neighbor, pair) in conflicts.get_affinity_neighbors_with_pair(domain_index) {
        if !active[neighbor] {
            continue;
        }
        let n_mask = viable_masks[neighbor];
        let common_mask = assigned_partner_mask[neighbor] & search_mask & n_mask;
        if common_mask == 0 {
            continue;
        }
        let neighbor_affinities = affinities.get_domain_affinities(neighbor);
        let rev_pair = pair.reversed();
        for affinity in neighbor_affinities {
            if let Some(view) = homes.get(affinity.partner.0 as usize).copied().flatten() {
                let bit = 1u128 << view.0;
                if (common_mask & bit) != 0 && (conflicts.conflict_mask(rev_pair, view) & bit) != 0
                {
                    let idx = usize::from(view.0);
                    if (stolen_mask & bit) == 0 {
                        stolen_mask |= bit;
                        stolen_by_view[idx] = 1;
                    } else {
                        stolen_by_view[idx] = stolen_by_view[idx].saturating_add(1);
                    }
                }
            }
        }
    }
    let unstolen = search_mask & !stolen_mask;
    if unstolen != 0 {
        return Some(consecutive.pick_best_from_mask(
            domain_index,
            unstolen,
            viable_masks,
            homes,
            domains,
            physical,
        ));
    }
    let mut best_stolen = u16::MAX;
    let mut best_stolen_mask = 0u128;
    let mut sm = search_mask;
    while sm != 0 {
        let bit = sm.trailing_zeros() as u16;
        sm &= sm - 1;
        let stolen = stolen_by_view[usize::from(bit)];
        if stolen < best_stolen {
            best_stolen = stolen;
            best_stolen_mask = 1u128 << bit;
        } else if stolen == best_stolen {
            best_stolen_mask |= 1u128 << bit;
        }
    }
    Some(consecutive.pick_best_from_mask(
        domain_index,
        best_stolen_mask,
        viable_masks,
        homes,
        domains,
        physical,
    ))
}

struct ConsecutiveTupleDomains {
    count: u8,
    domains: [Option<usize>; 4],
    registers: [VirtualRegisterId; 4],
}

#[derive(Clone, Copy)]
struct DomainConsecutiveRef {
    tuple_index: u32,
    slot: u8,
}

struct PreparedConsecutiveTuples {
    tuples: Vec<ConsecutiveTupleDomains>,
    offsets: Vec<u32>,
    entries: Vec<DomainConsecutiveRef>,
}

impl PreparedConsecutiveTuples {
    fn new(
        domain_count: usize,
        domain_of: &[u32],
        raw_tuples: &[ConsecutiveRegisterTuple],
    ) -> Self {
        if raw_tuples.is_empty() {
            return Self {
                tuples: Vec::new(),
                offsets: Vec::new(),
                entries: Vec::new(),
            };
        }
        let lookup = |id: VirtualRegisterId| -> Option<usize> {
            domain_of
                .get(id.0 as usize)
                .copied()
                .filter(|&d| d != u32::MAX)
                .map(|d| d as usize)
        };
        let mut tuples = Vec::with_capacity(raw_tuples.len());
        let mut counts = vec![0u32; domain_count];
        for t in raw_tuples {
            let count = usize::from(t.count).min(4);
            let mut doms = [None; 4];
            let mut any_valid = false;
            for i in 0..count {
                doms[i] = lookup(t.registers[i]);
                if doms[i].is_some() {
                    any_valid = true;
                }
            }
            if !any_valid {
                continue;
            }
            for &d in &doms[..count] {
                if let Some(d) = d {
                    counts[d] += 1;
                }
            }
            tuples.push(ConsecutiveTupleDomains {
                count: count as u8,
                domains: doms,
                registers: t.registers,
            });
        }
        let mut offsets = vec![0u32; domain_count + 1];
        for i in 0..domain_count {
            offsets[i + 1] = offsets[i] + counts[i];
        }
        let mut cursors = offsets.clone();
        let mut entries = vec![
            DomainConsecutiveRef {
                tuple_index: 0,
                slot: 0,
            };
            offsets[domain_count] as usize
        ];
        for (ti, t) in tuples.iter().enumerate() {
            for (slot, &dom) in t.domains.iter().enumerate().take(usize::from(t.count)) {
                if let Some(d) = dom {
                    let c = &mut cursors[d];
                    entries[*c as usize] = DomainConsecutiveRef {
                        tuple_index: ti as u32,
                        slot: slot as u8,
                    };
                    *c += 1;
                }
            }
        }
        Self {
            tuples,
            offsets,
            entries,
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    fn get(&self, domain: usize) -> &[DomainConsecutiveRef] {
        if self.entries.is_empty() {
            return &[];
        }
        let start = self.offsets[domain] as usize;
        let end = self.offsets[domain + 1] as usize;
        &self.entries[start..end]
    }

    fn pick_best_from_mask(
        &self,
        domain_index: usize,
        mask: u128,
        viable_masks: &[u128],
        homes: &[Option<RegisterViewId>],
        domains: &[AllocationDomain<'_>],
        physical: &ValidatedPhysicalRegisterModel,
    ) -> RegisterViewId {
        let default_view = RegisterViewId(mask.trailing_zeros() as u16);
        let refs = self.get(domain_index);
        if refs.is_empty() || mask.is_power_of_two() {
            return default_view;
        }
        let Some(class_views) = physical
            .model()
            .class(domains[domain_index].leader_member.class)
            .map(|c| c.views.as_slice())
        else {
            return default_view;
        };
        let mut best_view = default_view;
        let mut best_score = (0usize, 0usize);
        let mut sm = mask;
        while sm != 0 {
            let bit = sm.trailing_zeros() as u16;
            sm &= sm - 1;
            let view = RegisterViewId(bit);
            let Some(pos) = class_views.iter().position(|&v| v == view) else {
                continue;
            };
            let mut matched = 0usize;
            let mut feasible = 0usize;
            for r in refs {
                let tuple = &self.tuples[r.tuple_index as usize];
                let my_slot = usize::from(r.slot);
                let mut all_ok = true;
                let mut tuple_matched = 0usize;
                for other_slot in 0..usize::from(tuple.count) {
                    if other_slot == my_slot {
                        continue;
                    }
                    let target_pos = pos as isize + (other_slot as isize - my_slot as isize);
                    let Some(&target_view) = usize::try_from(target_pos)
                        .ok()
                        .and_then(|tp| class_views.get(tp))
                    else {
                        all_ok = false;
                        continue;
                    };
                    let other_reg = tuple.registers[other_slot];
                    if let Some(other_home) = homes.get(other_reg.0 as usize).copied().flatten() {
                        if other_home == target_view {
                            tuple_matched += 1;
                        } else {
                            all_ok = false;
                        }
                    } else if let Some(other_dom) = tuple.domains[other_slot]
                        && (viable_masks[other_dom] & (1u128 << target_view.0)) == 0
                    {
                        all_ok = false;
                    }
                }
                matched += tuple_matched;
                if all_ok {
                    feasible += 1;
                }
            }
            let score = (matched, feasible);
            if score > best_score {
                best_score = score;
                best_view = view;
            }
        }
        best_view
    }

    fn score_view_slice(
        &self,
        domain_index: usize,
        view: RegisterViewId,
        viable: &[Vec<RegisterViewId>],
        homes: &[Option<RegisterViewId>],
        domains: &[AllocationDomain<'_>],
        physical: &ValidatedPhysicalRegisterModel,
    ) -> (usize, usize) {
        let refs = self.get(domain_index);
        if refs.is_empty() {
            return (0, 0);
        }
        let Some(class_views) = physical
            .model()
            .class(domains[domain_index].leader_member.class)
            .map(|c| c.views.as_slice())
        else {
            return (0, 0);
        };
        let Some(pos) = class_views.iter().position(|&v| v == view) else {
            return (0, 0);
        };
        let mut matched = 0usize;
        let mut feasible = 0usize;
        for r in refs {
            let tuple = &self.tuples[r.tuple_index as usize];
            let my_slot = usize::from(r.slot);
            let mut all_ok = true;
            let mut tuple_matched = 0usize;
            for other_slot in 0..usize::from(tuple.count) {
                if other_slot == my_slot {
                    continue;
                }
                let target_pos = pos as isize + (other_slot as isize - my_slot as isize);
                let Some(&target_view) = usize::try_from(target_pos)
                    .ok()
                    .and_then(|tp| class_views.get(tp))
                else {
                    all_ok = false;
                    continue;
                };
                let other_reg = tuple.registers[other_slot];
                if let Some(other_home) = homes.get(other_reg.0 as usize).copied().flatten() {
                    if other_home == target_view {
                        tuple_matched += 1;
                    } else {
                        all_ok = false;
                    }
                } else if let Some(other_dom) = tuple.domains[other_slot]
                    && viable[other_dom].binary_search(&target_view).is_err()
                {
                    all_ok = false;
                }
            }
            matched += tuple_matched;
            if all_ok {
                feasible += 1;
            }
        }
        (matched, feasible)
    }
}

fn narrow_by_partner_votes_mask(
    domain_index: usize,
    search_mask: u128,
    viable_masks: &[u128],
    active: &[bool],
    homes: &[Option<RegisterViewId>],
    affinities: &PreparedAffinities,
    conflicts: &PreparedConflicts,
) -> u128 {
    let domain_affinities = affinities.get_domain_affinities(domain_index);
    let mut partners = Vec::<(usize, usize)>::new();
    for affinity in domain_affinities {
        let Some(partner_domain) = affinity.partner_domain else {
            continue;
        };
        if partner_domain != domain_index
            && active[partner_domain]
            && !conflicts.constrained(partner_domain, domain_index)
        {
            if let Some((_, pending)) = partners.iter_mut().find(|(d, _)| *d == partner_domain) {
                *pending += 1;
            } else {
                partners.push((partner_domain, 1));
            }
        }
    }
    if partners.is_empty() {
        return search_mask;
    }
    let single_partner = partners.len() == 1;
    let mut voted_mask = 0u128;
    let mut best_votes_mask = search_mask;
    let mut max_votes = 0usize;
    let mut vote_counts = [0u16; 128];
    let mut assigned = Vec::<(RegisterViewId, usize)>::new();
    for (partner_domain, pending) in partners {
        let v_mask = viable_masks[partner_domain];
        let candidate_v_mask = v_mask & search_mask;
        if candidate_v_mask == 0 {
            continue;
        }
        assigned.clear();
        for affinity in affinities.get_domain_affinities(partner_domain) {
            if let Some(home) = homes.get(affinity.partner.0 as usize).copied().flatten()
                && (v_mask & (1u128 << home.0)) != 0
            {
                if let Some((_, count)) = assigned.iter_mut().find(|(v, _)| *v == home) {
                    *count += 1;
                } else {
                    assigned.push((home, 1));
                }
            }
        }
        let mut peak = 0usize;
        for &(_, count) in &assigned {
            if count > peak {
                peak = count;
            }
        }
        if single_partner {
            if peak == 0 {
                return candidate_v_mask;
            }
            let mut best_gain = 0usize;
            let mut best_mask = 0u128;
            for &(av, count) in &assigned {
                let bit_mask = 1u128 << av.0;
                if (candidate_v_mask & bit_mask) == 0 {
                    continue;
                }
                let gain = (count + pending).saturating_sub(peak);
                if gain > best_gain {
                    best_gain = gain;
                    best_mask = bit_mask;
                } else if gain == best_gain && gain > 0 {
                    best_mask |= bit_mask;
                }
            }
            if best_gain > 0 {
                return best_mask;
            }
            return if pending > peak {
                candidate_v_mask
            } else {
                search_mask
            };
        }
        let base_gain = pending.saturating_sub(peak);
        let mut assigned_in_candidates = 0u128;
        for &(av, count) in &assigned {
            let bit_mask = 1u128 << av.0;
            if (candidate_v_mask & bit_mask) == 0 {
                continue;
            }
            assigned_in_candidates |= bit_mask;
            let gain = (count + pending).saturating_sub(peak);
            if gain == 0 {
                continue;
            }
            let idx = usize::from(av.0);
            let total = if (voted_mask & bit_mask) == 0 {
                voted_mask |= bit_mask;
                gain
            } else {
                usize::from(vote_counts[idx]) + gain
            };
            vote_counts[idx] = total as u16;
            if total > max_votes {
                max_votes = total;
                best_votes_mask = bit_mask;
            } else if total == max_votes {
                best_votes_mask |= bit_mask;
            }
        }
        if base_gain > 0 {
            let mut pvm = candidate_v_mask & !assigned_in_candidates;
            while pvm != 0 {
                let bit = pvm.trailing_zeros() as u16;
                pvm &= pvm - 1;
                let bit_mask = 1u128 << bit;
                let idx = usize::from(bit);
                let total = if (voted_mask & bit_mask) == 0 {
                    voted_mask |= bit_mask;
                    base_gain
                } else {
                    usize::from(vote_counts[idx]) + base_gain
                };
                vote_counts[idx] = total as u16;
                if total > max_votes {
                    max_votes = total;
                    best_votes_mask = bit_mask;
                } else if total == max_votes {
                    best_votes_mask |= bit_mask;
                }
            }
        }
    }
    best_votes_mask
}

#[cfg(test)]
mod tests {
    use super::*;
    use register_environment::baseline_target_register_environment;
    use register_homes::VirtualRegisterAllocationLegality;
    use selected_instructions::{
        CopyAffinity, FunctionLiveRanges, SelectedBlockId, SelectedInstructionId,
        VirtualInterference, VirtualRegisterId,
    };
    use semantic_vocabulary::MachineId;
    use target::NativeTarget;

    fn copy(id: u32, source: u32, destination: u32) -> CopyAffinity {
        CopyAffinity {
            block: SelectedBlockId(0),
            instruction: SelectedInstructionId(id),
            source: VirtualRegisterId(source),
            destination: VirtualRegisterId(destination),
        }
    }

    fn setup_domains<'a>(
        leg: &'a [VirtualRegisterAllocationLegality],
        masks: &[u128],
    ) -> Vec<AllocationDomain<'a>> {
        leg.iter()
            .zip(masks)
            .map(|(register, &candidates_mask)| AllocationDomain {
                leader_member: register,
                extra_members: Vec::new(),
                first_point: LiveRangePoint(0),
                candidates_mask,
                candidates: Vec::new(),
            })
            .collect()
    }

    #[test]
    fn two_hop_copy_chain_coalesces_into_higher_assigned_target() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let gpr_views: Vec<RegisterViewId> = env
            .physical()
            .model()
            .views
            .iter()
            .filter(|v| v.class == env.physical().model().views[0].class)
            .take(8)
            .map(|v| v.id)
            .collect();
        let low = gpr_views[0];
        let high = gpr_views[5];
        let all_mask = gpr_views.iter().fold(0u128, |m, v| m | (1u128 << v.0));
        let class = env.physical().model().views[0].class;

        // v0 = assigned target (high), v1 = producer (being placed), v2 = active bridge
        // Chain: v1 -> v2 -> v0.
        let leg: Vec<_> = (0..3)
            .map(|id| VirtualRegisterAllocationLegality {
                virtual_register: VirtualRegisterId(id),
                class,
                spans: Vec::new(),
                early_clobber_points: Vec::new(),
                entry_transitions: Vec::new(),
            })
            .collect();
        let masks = [1u128 << high.0, all_mask, all_mask];
        let domains = setup_domains(&leg, &masks);
        let domain_of = [0u32, 1, 2];
        let ranges = FunctionLiveRanges {
            machine: MachineId::new(1).unwrap(),
            block_domains: Vec::new(),
            virtual_registers: Vec::new(),
            architectural_units: Vec::new(),
            interference: Vec::new().into(),
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities: vec![copy(0, 1, 2), copy(1, 2, 0)],
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
        };
        let affinities =
            PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
        let consecutive =
            PreparedConsecutiveTuples::new(domains.len(), &domain_of, &ranges.consecutive_tuples);
        let conflicts = PreparedConflicts::new(
            0,
            &domains,
            &domain_of,
            &ranges,
            env.physical(),
            &affinities,
        )
        .unwrap();

        let active = [false, false, true];
        let homes = [Some(high), None, None];
        let assigned_partner_mask = [0u128, 0u128, 1u128 << high.0];
        let viable: Vec<Vec<RegisterViewId>> = domains
            .iter()
            .map(AllocationDomain::materialize_candidates)
            .collect();

        assert_ne!(low, high);
        let mask_choice = preferred_view_mask(
            1,
            &domains,
            &masks,
            &active,
            &homes,
            &assigned_partner_mask,
            &affinities,
            &consecutive,
            &conflicts,
            env.physical(),
        );
        let fallback_choice = preferred_view(
            1,
            &domains,
            &viable,
            &active,
            &homes,
            &affinities,
            &consecutive,
            &conflicts,
            env.physical(),
        );
        assert_eq!(mask_choice, Some(high));
        assert_eq!(fallback_choice, Some(high));
    }

    #[test]
    fn multi_partner_votes_prefer_net_gain_view_over_zero_gain_lower_view() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let class = env.physical().model().views[0].class;
        let gpr_views: Vec<RegisterViewId> = env
            .physical()
            .model()
            .views
            .iter()
            .filter(|v| v.class == class)
            .take(8)
            .map(|v| v.id)
            .collect();
        let high = gpr_views[5];
        let all_mask = gpr_views.iter().fold(0u128, |m, v| m | (1u128 << v.0));

        // v0 = assigned (high), v1 = being placed, v2 = active partner linked to v0,
        // v3 = active partner with no assigned partners (peak == 0).
        let leg: Vec<_> = (0..4)
            .map(|id| VirtualRegisterAllocationLegality {
                virtual_register: VirtualRegisterId(id),
                class,
                spans: Vec::new(),
                early_clobber_points: Vec::new(),
                entry_transitions: Vec::new(),
            })
            .collect();
        let masks = [1u128 << high.0, all_mask, all_mask, all_mask];
        let domains = setup_domains(&leg, &masks);
        let domain_of = [0u32, 1, 2, 3];
        let ranges = FunctionLiveRanges {
            machine: MachineId::new(1).unwrap(),
            block_domains: Vec::new(),
            virtual_registers: Vec::new(),
            architectural_units: Vec::new(),
            interference: Vec::new().into(),
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities: vec![copy(0, 1, 2), copy(1, 2, 0), copy(2, 1, 3)],
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
        };
        let affinities =
            PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
        let consecutive =
            PreparedConsecutiveTuples::new(domains.len(), &domain_of, &ranges.consecutive_tuples);
        let conflicts = PreparedConflicts::new(
            0,
            &domains,
            &domain_of,
            &ranges,
            env.physical(),
            &affinities,
        )
        .unwrap();

        let active = [false, false, true, true];
        let homes = [Some(high), None, None, None];
        let assigned_partner_mask = [0u128, 0u128, 1u128 << high.0, 0u128];
        let viable: Vec<Vec<RegisterViewId>> = domains
            .iter()
            .map(AllocationDomain::materialize_candidates)
            .collect();

        let mask_choice = preferred_view_mask(
            1,
            &domains,
            &masks,
            &active,
            &homes,
            &assigned_partner_mask,
            &affinities,
            &consecutive,
            &conflicts,
            env.physical(),
        );
        let fallback_choice = preferred_view(
            1,
            &domains,
            &viable,
            &active,
            &homes,
            &affinities,
            &consecutive,
            &conflicts,
            env.physical(),
        );
        assert_eq!(mask_choice, Some(high));
        assert_eq!(fallback_choice, Some(high));
    }

    #[test]
    fn unreachable_partner_peak_preserves_neighbor_affinity_avoidance() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let class = env.physical().model().views[0].class;
        let gpr_views: Vec<RegisterViewId> = env
            .physical()
            .model()
            .views
            .iter()
            .filter(|v| v.class == class)
            .take(8)
            .map(|v| v.id)
            .collect();
        let low = gpr_views[0];
        let next = gpr_views[1];
        let high = gpr_views[5];
        let all_mask = gpr_views.iter().fold(0u128, |m, v| m | (1u128 << v.0));
        let without_high = all_mask & !(1u128 << high.0);

        // v0 = assigned (high), v1 = being placed (cannot use high), v2 = active partner linked
        // to v0, v3 = active neighbor interfering with v1 and linked to v4 = assigned (low).
        // Because v1 cannot join high, zero-net-gain views (< high) must not narrow away next,
        // so stolen-affinity avoidance steers v1 away from low to next.
        let leg: Vec<_> = (0..5)
            .map(|id| VirtualRegisterAllocationLegality {
                virtual_register: VirtualRegisterId(id),
                class,
                spans: Vec::new(),
                early_clobber_points: Vec::new(),
                entry_transitions: Vec::new(),
            })
            .collect();
        let masks = [
            1u128 << high.0,
            without_high,
            all_mask,
            all_mask,
            1u128 << low.0,
        ];
        let domains = setup_domains(&leg, &masks);
        let domain_of = [0u32, 1, 2, 3, 4];
        let ranges = FunctionLiveRanges {
            machine: MachineId::new(1).unwrap(),
            block_domains: Vec::new(),
            virtual_registers: Vec::new(),
            architectural_units: Vec::new(),
            interference: vec![VirtualInterference {
                lower: VirtualRegisterId(1),
                higher: VirtualRegisterId(3),
            }]
            .into(),
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities: vec![copy(0, 1, 2), copy(1, 2, 0), copy(2, 3, 4)],
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
        };
        let affinities =
            PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
        let consecutive =
            PreparedConsecutiveTuples::new(domains.len(), &domain_of, &ranges.consecutive_tuples);
        let conflicts = PreparedConflicts::new(
            0,
            &domains,
            &domain_of,
            &ranges,
            env.physical(),
            &affinities,
        )
        .unwrap();

        let active = [false, false, true, true, false];
        let homes = [Some(high), None, None, None, Some(low)];
        let assigned_partner_mask = [0u128, 0u128, 1u128 << high.0, 1u128 << low.0, 0u128];
        assert!(conflicts.uses_bitmasks());
        let mask_choice = preferred_view_mask(
            1,
            &domains,
            &masks,
            &active,
            &homes,
            &assigned_partner_mask,
            &affinities,
            &consecutive,
            &conflicts,
            env.physical(),
        );
        assert_eq!(mask_choice, Some(next));
    }

    #[test]
    fn consecutive_tuple_steers_slot3_to_v3_and_partners_to_v0_v1_v2() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let vec_class = env
            .constraint(env.selected_keys().packed_add_i16x8_reg.unwrap())
            .unwrap()
            .operands[2]
            .class;
        let vec_views: Vec<RegisterViewId> = env
            .physical()
            .model()
            .class(vec_class)
            .unwrap()
            .views
            .iter()
            .take(8)
            .copied()
            .collect();
        let all_mask = vec_views.iter().fold(0u128, |m, v| m | (1u128 << v.0));
        let leg: Vec<_> = (0..4)
            .map(|id| VirtualRegisterAllocationLegality {
                virtual_register: VirtualRegisterId(id),
                class: vec_class,
                spans: Vec::new(),
                early_clobber_points: Vec::new(),
                entry_transitions: Vec::new(),
            })
            .collect();
        let masks = [all_mask; 4];
        let domains = setup_domains(&leg, &masks);
        let domain_of = [0u32, 1, 2, 3];
        let ranges = FunctionLiveRanges {
            machine: MachineId::new(1).unwrap(),
            block_domains: Vec::new(),
            virtual_registers: Vec::new(),
            architectural_units: Vec::new(),
            interference: Vec::new().into(),
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities: Vec::new(),
            consecutive_tuples: vec![ConsecutiveRegisterTuple {
                count: 4,
                registers: [
                    VirtualRegisterId(0),
                    VirtualRegisterId(1),
                    VirtualRegisterId(2),
                    VirtualRegisterId(3),
                ],
            }],
            early_clobbers: Vec::new(),
        };
        let affinities =
            PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
        let consecutive =
            PreparedConsecutiveTuples::new(domains.len(), &domain_of, &ranges.consecutive_tuples);
        let conflicts = PreparedConflicts::new(
            0,
            &domains,
            &domain_of,
            &ranges,
            env.physical(),
            &affinities,
        )
        .unwrap();
        let active = [true, true, true, false];
        let mut homes = [None, None, None, None];
        let assigned_partner_mask = [0u128; 4];

        // Placing slot 3 (e.g. loop-invariant alpha) first must prefer vec_views[3]
        // so slots 0..2 can take vec_views[0..3] with zero st4 register moves.
        let slot3 = preferred_view_mask(
            3,
            &domains,
            &masks,
            &active,
            &homes,
            &assigned_partner_mask,
            &affinities,
            &consecutive,
            &conflicts,
            env.physical(),
        );
        assert_eq!(slot3, Some(vec_views[3]));
        homes[3] = slot3;

        // Placing slot 0 next must match vec_views[0] (slot3 - 3).
        let slot0 = preferred_view_mask(
            0,
            &domains,
            &masks,
            &[false, true, true, false],
            &homes,
            &assigned_partner_mask,
            &affinities,
            &consecutive,
            &conflicts,
            env.physical(),
        );
        assert_eq!(slot0, Some(vec_views[0]));
    }
}
