// Packed bitmask coloring, selection keys, tournament tree, and partner vote narrowing.

use super::super::domain::AllocationDomain;
use super::super::preservation_preference::ViewChoice;
use super::recolor;
use super::{
    BitmaskPlacementState, DomainPlacementMetrics, PackedSelectionTree, PlacementContext,
    PlacementReadState, PlacementScratch, PreparedPlacementTables, RegAllocPlan, ViableViewPool,
    assemble_homes,
};
use crate::allocation::{FunctionRegisterHomes, RegisterHomeError};
use crate::register_mask::RegisterMask;
use register_model::RegisterViewId;
use selected_instructions::{LiveRangePoint, VirtualRegisterId};
use std::cmp::Reverse;

pub(super) trait SelectionOrder: Copy + Ord {
    const EMPTY: Self;

    fn domain_index(self) -> usize;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct SelectionKey {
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

pub(super) fn selection_key(
    domain_index: usize,
    viable: &ViableViewPool,
    metrics: &[DomainPlacementMetrics],
    domains: &[AllocationDomain],
) -> SelectionKey {
    let domain = &domains[domain_index];
    SelectionKey {
        viable: viable.len(domain_index),
        degree: Reverse(metrics[domain_index].degree as usize),
        first_point: domain.first_point,
        leader: domain.leader(),
        domain_index,
    }
}

pub(super) trait PackedSelectionKey: SelectionOrder {
    fn pack(viable: u32, degree: usize, static_key: Self) -> Self;
}

impl SelectionOrder for u64 {
    const EMPTY: Self = u64::MAX;

    #[inline]
    fn domain_index(self) -> usize {
        (self as u16) as usize
    }
}

// Bit-packed MRV key layout: `viable` count in the high nine bits (fewest viable
// views wins), bitwise-inverted `degree` next (highest degree wins in the
// min-tree), and deterministic `static_key` (`first_point`, `leader`,
// `domain_index`) in the low bits.
impl PackedSelectionKey for u64 {
    #[inline]
    fn pack(viable: u32, degree: usize, static_key: Self) -> Self {
        let inv_degree = !(degree as u16);
        ((viable as u64) << 55) | ((inv_degree as u64) << 39) | static_key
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
        // Domain indices are bounded to 29 bits by PreparedNeighbor.
        let inv_degree = !(degree as u32) & 0x7fff_ffff;
        ((viable as u128) << 119) | ((inv_degree as u128) << 88) | static_key
    }
}

impl<Key: Copy + Default> RegAllocPlan<Key> {
    pub(super) fn prepare<'plan>(
        &'plan mut self,
        inline: &'plan mut [Key],
        count: usize,
        mut key: impl FnMut(usize) -> Key,
    ) -> &'plan [Key] {
        if let Some(keys) = inline.get_mut(..count) {
            for (index, slot) in keys.iter_mut().enumerate() {
                *slot = key(index);
            }
            keys
        } else {
            self.overflow.clear();
            self.overflow.extend((0..count).map(key));
            &self.overflow
        }
    }
}

#[test]
pub(super) fn allocation_plan_switches_sizes_without_stale_keys() {
    let mut plan = RegAllocPlan::<u64>::default();
    let mut inline = [0; 2];
    assert_eq!(plan.prepare(&mut inline, 2, |_| 3), &[3, 3]);
    assert_eq!(plan.overflow.capacity(), 0);
    assert_eq!(
        plan.prepare(&mut inline, 4, |index| index as u64),
        &[0, 1, 2, 3]
    );
    let capacity = plan.overflow.capacity();
    assert_eq!(plan.prepare(&mut inline, 1, |_| 7), &[7]);
    assert_eq!(plan.prepare(&mut inline, 3, |_| 8), &[8, 8, 8]);
    assert_eq!(plan.overflow.capacity(), capacity);
}

#[test]
fn priority_updates_match_sorted_keys_across_worker_reuse() {
    let mut tree = PackedSelectionTree::<u64>::default();
    for count in [65, 1, 33, 0, 7, 8, 9] {
        let mut keys: Vec<_> = (0..count)
            .map(|index| u64::pack(8, index % 6, index as u64))
            .collect();
        tree.reset_from_fn(count, |index| keys[index]);
        for (index, key) in keys.iter_mut().enumerate() {
            if index % 3 == 0 {
                *key = u64::pack(7, 0, index as u64);
                tree.decrease_key(index, *key);
            } else {
                *key = u64::pack(9, 0, index as u64);
                tree.set_key_increased(index, *key);
            }
        }
        keys.sort_unstable();
        for key in keys {
            assert_eq!(tree.pop_first(), Some(key.domain_index()));
        }
        assert_eq!(tree.pop_first(), None);
    }
}

impl<K: SelectionOrder> Default for PackedSelectionTree<K> {
    fn default() -> Self {
        Self {
            base: 1,
            tree: Vec::new(),
        }
    }
}

impl<K: SelectionOrder> PackedSelectionTree<K> {
    pub(super) fn reset_from_fn(
        &mut self,
        domain_count: usize,
        mut key_for: impl FnMut(usize) -> K,
    ) {
        let base = domain_count.next_power_of_two().max(1);
        self.base = base;
        self.tree.resize(2 * base, K::EMPTY);
        self.tree[base + domain_count..].fill(K::EMPTY);
        for domain_index in 0..domain_count {
            self.tree[base + domain_index] = key_for(domain_index);
        }
        for node_index in (1..base).rev() {
            self.tree[node_index] = self.tree[2 * node_index].min(self.tree[2 * node_index + 1]);
        }
    }

    #[inline]
    pub(super) fn set_key(&mut self, domain_index: usize, key: K) {
        let mut node_index = self.base + domain_index;
        self.tree[node_index] = key;
        node_index >>= 1;
        while node_index > 0 {
            let winner = self.tree[2 * node_index].min(self.tree[2 * node_index + 1]);
            if self.tree[node_index] == winner {
                break;
            }
            self.tree[node_index] = winner;
            node_index >>= 1;
        }
    }

    // Losing a viable view strictly decreases the packed key, even when
    // degree also drops. The new key is the only possible new winner.
    #[inline]
    fn decrease_key(&mut self, domain_index: usize, key: K) {
        let mut node = self.base + domain_index;
        debug_assert!(key < self.tree[node]);
        self.tree[node] = key;
        node >>= 1;
        while node != 0 && key < self.tree[node] {
            self.tree[node] = key;
            node >>= 1;
        }
    }

    #[inline]
    pub(super) fn set_key_increased(&mut self, domain_index: usize, key: K) {
        let mut node_index = self.base + domain_index;
        let old_key = self.tree[node_index];
        self.tree[node_index] = key;
        node_index >>= 1;
        while node_index > 0 {
            if self.tree[node_index] != old_key {
                break;
            }
            let winner = self.tree[2 * node_index].min(self.tree[2 * node_index + 1]);
            if self.tree[node_index] == winner {
                break;
            }
            self.tree[node_index] = winner;
            node_index >>= 1;
        }
    }

    #[inline]
    pub(super) fn pop_first(&mut self) -> Option<usize> {
        let best = self.tree[1];
        if best == K::EMPTY {
            return None;
        }
        let domain_index = best.domain_index();
        // The popped leaf won every ancestor. Only its sibling at each
        // level competes with the replacement carried up from below.
        let mut node = self.base + domain_index;
        let mut replacement = K::EMPTY;
        self.tree[node] = replacement;
        while node > 1 {
            replacement = replacement.min(self.tree[node ^ 1]);
            node >>= 1;
            self.tree[node] = replacement;
        }
        Some(domain_index)
    }
}

pub(super) fn compute_function_bitmask_with_scratch(
    context: &PlacementContext<'_>,
    pressure: Option<&mut Vec<RegisterHomeError>>,
    scratch: &mut PlacementScratch,
) -> Result<FunctionRegisterHomes, RegisterHomeError> {
    let domains = context.domains;
    scratch.viable_masks.clear();
    scratch.domain_metrics.clear();
    scratch.viable_masks.reserve(domains.len());
    scratch.domain_metrics.reserve(domains.len());
    let mut compact = domains.len() <= u16::MAX as usize;
    let mut previous = None;
    for (index, domain) in domains.iter().enumerate() {
        let degree = scratch.conflicts.degree(index);
        let leader = domain.leader();
        compact &= previous.is_none_or(|prior| prior < leader)
            && domain.first_point.0 < (1 << 23)
            && degree <= usize::from(u16::MAX);
        previous = Some(leader);
        scratch.viable_masks.push(domain.candidates_mask);
        scratch.domain_metrics.push(DomainPlacementMetrics {
            degree: degree as u32,
            viable_count: domain.candidates_mask.count_ones(),
        });
    }
    scratch.active.clear();
    scratch.active.resize(domains.len(), true);
    scratch.homes.clear();
    scratch.homes.resize(context.max_reg_id + 1, None);
    scratch.assigned_partner_mask.clear();
    if !scratch.affinities.is_empty() {
        scratch
            .assigned_partner_mask
            .resize(domains.len(), RegisterMask::EMPTY);
    }
    let prepared = PreparedPlacementTables {
        affinities: &scratch.affinities,
        two_address: &scratch.two_address,
        consecutive: &scratch.consecutive,
        conflicts: &scratch.conflicts,
    };
    let mut state = BitmaskPlacementState {
        viable_masks: &mut scratch.viable_masks,
        metrics: &mut scratch.domain_metrics,
        active: &mut scratch.active,
        homes: &mut scratch.homes,
        assigned_partner_mask: &mut scratch.assigned_partner_mask,
    };
    if compact {
        let mut inline = [0u64; 32];
        let keys = scratch
            .static_keys_u64
            .prepare(&mut inline, domains.len(), |domain_index| {
                let domain = &domains[domain_index];
                ((domain.first_point.0 as u64) << 16) | (domain_index as u64)
            });
        place_packed_with_scratch(
            context,
            &prepared,
            &mut state,
            keys,
            &mut scratch.selection_tree_u64,
            &mut scratch.exchange_scratch,
            pressure,
        )
    } else {
        let mut inline = [0u128; 32];
        let keys = scratch
            .static_keys_u128
            .prepare(&mut inline, domains.len(), |domain_index| {
                let domain = &domains[domain_index];
                ((domain.first_point.0 as u128) << 56)
                    | ((domain.leader().0 as u128) << 24)
                    | (domain_index as u128)
            });
        place_packed_with_scratch(
            context,
            &prepared,
            &mut state,
            keys,
            &mut scratch.selection_tree_u128,
            &mut scratch.exchange_scratch,
            pressure,
        )
    }
}

pub(super) fn place_packed_with_scratch<K: PackedSelectionKey>(
    context: &PlacementContext<'_>,
    prepared: &PreparedPlacementTables<'_>,
    state: &mut BitmaskPlacementState<'_>,
    static_keys: &[K],
    unassigned: &mut PackedSelectionTree<K>,
    exchange_scratch: &mut recolor::exchange::ExchangeScratch,
    pressure: Option<&mut Vec<RegisterHomeError>>,
) -> Result<FunctionRegisterHomes, RegisterHomeError> {
    let domains = context.domains;
    let mut unplaced = recolor::Unplaced::new(pressure);
    let mut colorable_remaining = 0usize;
    unassigned.reset_from_fn(domains.len(), |domain_index| {
        let metrics = state.metrics[domain_index];
        colorable_remaining += usize::from(metrics.viable_count > 0);
        K::pack(
            metrics.viable_count,
            metrics.degree as usize,
            static_keys[domain_index],
        )
    });
    let mut used_preserved_mask = RegisterMask::EMPTY;
    while let Some(domain_index) = unassigned.pop_first() {
        state.active[domain_index] = false;
        let read_state = PlacementReadState {
            domains,
            active: state.active,
            homes: state.homes,
            physical: context.physical,
        };
        let view = preferred_view_mask(
            domain_index,
            state.viable_masks,
            state.assigned_partner_mask,
            &read_state,
            prepared,
            ViewChoice {
                preference: context.preference,
                used_mask: used_preserved_mask,
                used: &[],
            },
        );
        let Some(view) = view else {
            unplaced.record(context.function, domains, domain_index)?;
            if colorable_remaining > 0 {
                for remaining in prepared.conflicts.get_constrained_neighbors(domain_index) {
                    if state.active[remaining] {
                        let metrics = &mut state.metrics[remaining];
                        metrics.degree -= 1;
                        if metrics.viable_count > 0 {
                            unassigned.set_key_increased(
                                remaining,
                                K::pack(
                                    metrics.viable_count,
                                    metrics.degree as usize,
                                    static_keys[remaining],
                                ),
                            );
                        }
                    }
                }
            }
            continue;
        };
        colorable_remaining -= 1;
        used_preserved_mask |= context.preference.aliases_of(view);
        state.homes[domains[domain_index].leader().0 as usize] = Some(view);
        for &member in &domains[domain_index].extra_members {
            state.homes[member.0 as usize] = Some(view);
        }
        if !state.assigned_partner_mask.is_empty() {
            let bit = RegisterMask::bit(usize::from(view.0));
            for affinity in prepared.affinities.get_domain_affinities(domain_index) {
                if let Some(partner_domain) = affinity.partner_domain_index() {
                    state.assigned_partner_mask[partner_domain] |= bit;
                }
            }
        }
        let view_conflict_masks = prepared.conflicts.conflict_masks_for_view(view);
        for (remaining, rev_mask) in prepared
            .conflicts
            .get_constrained_neighbors_with_rev_mask(domain_index)
        {
            if !state.active[remaining] {
                continue;
            }
            let metrics = &mut state.metrics[remaining];
            metrics.degree -= 1;
            let new_degree = metrics.degree as usize;
            let old_mask = state.viable_masks[remaining];
            let conflict_mask = view_conflict_masks[rev_mask as usize];
            if old_mask.intersects(conflict_mask) {
                let new_mask = old_mask & !conflict_mask;
                state.viable_masks[remaining] = new_mask;
                let viable_count = new_mask.count_ones();
                if viable_count == 0 {
                    colorable_remaining -= 1;
                }
                metrics.viable_count = viable_count;
                unassigned.decrease_key(
                    remaining,
                    K::pack(viable_count, new_degree, static_keys[remaining]),
                );
            } else if metrics.viable_count > 0 {
                unassigned.set_key_increased(
                    remaining,
                    K::pack(metrics.viable_count, new_degree, static_keys[remaining]),
                );
            }
        }
    }
    unplaced.resolve(context.function, domains, prepared.conflicts, state.homes)?;
    recolor::coalesce(
        domains,
        prepared.conflicts,
        state.homes,
        prepared.affinities,
        context.preference,
        exchange_scratch,
    );
    Ok(assemble_homes(context.legality, state.homes))
}

pub(super) fn preferred_view_mask(
    domain_index: usize,
    viable_masks: &[RegisterMask],
    assigned_partner_mask: &[RegisterMask],
    state: &PlacementReadState<'_>,
    prepared: &PreparedPlacementTables<'_>,
    choice: ViewChoice<'_>,
) -> Option<RegisterViewId> {
    let candidates_mask = viable_masks[domain_index];
    if candidates_mask == RegisterMask::EMPTY {
        return None;
    }
    if candidates_mask.is_power_of_two() {
        return Some(RegisterViewId(candidates_mask.trailing_zeros() as u16));
    }
    let conflicts = prepared.conflicts;
    let max_conflicts =
        if conflicts.uniform_physical_conflicts() || conflicts.max_any_physical_conflicts() <= 1 {
            conflicts.max_any_physical_conflicts()
        } else {
            candidates_mask
                .iter_ones()
                .map(|index| conflicts.max_physical_conflicts(RegisterViewId(index)))
                .max()
                .unwrap_or(0)
        };
    let mut stranded_mask = RegisterMask::EMPTY;
    if max_conflicts > 0 && (candidates_mask.count_ones() as usize) <= max_conflicts {
        for (neighbor, pair) in conflicts.get_constrained_neighbors_with_pair(domain_index) {
            if !state.active[neighbor] {
                continue;
            }
            let neighbor_mask = viable_masks[neighbor];
            let neighbor_count = neighbor_mask.count_ones() as usize;
            if neighbor_count == 0 || neighbor_count > max_conflicts {
                continue;
            }
            let mut all_conflict = candidates_mask & !stranded_mask;
            for neighbor_view in neighbor_mask.iter_ones() {
                if all_conflict == RegisterMask::EMPTY {
                    break;
                }
                all_conflict &= conflicts.conflict_mask(pair, RegisterViewId(neighbor_view));
            }
            stranded_mask |= all_conflict;
            if (candidates_mask & !stranded_mask) == RegisterMask::EMPTY {
                break;
            }
        }
    }
    let keeping_mask = candidates_mask & !stranded_mask;
    let pool_mask = if keeping_mask == RegisterMask::EMPTY {
        candidates_mask
    } else {
        keeping_mask
    };
    if (prepared.affinities.is_empty()
        && prepared.two_address.is_empty()
        && prepared.consecutive.is_empty())
        || pool_mask.is_power_of_two()
    {
        return Some(choice.pick(pool_mask));
    }
    let domain_affinities = prepared.affinities.get_domain_affinities(domain_index);
    let mut search_mask = pool_mask;
    if !domain_affinities.is_empty() {
        let mut best_guaranteed_mask = RegisterMask::EMPTY;
        let mut max_guaranteed = 0usize;
        let mut small_counts = [(0u16, 0u32); 8];
        let mut small_len = 0usize;
        let mut overflow_counts: Option<[u32; RegisterMask::CAPACITY]> = None;
        let mut has_active_partner = false;
        for affinity in domain_affinities {
            if let Some(view) = state
                .homes
                .get(affinity.partner.0 as usize)
                .copied()
                .flatten()
            {
                let view_index = usize::from(view.0);
                if pool_mask.contains(view_index) {
                    let weight = u32::from(affinity.weight);
                    let count = if let Some(counts) = overflow_counts.as_mut() {
                        let next = counts[view_index].saturating_add(weight);
                        counts[view_index] = next;
                        next
                    } else if let Some((_, existing)) = small_counts[..small_len]
                        .iter_mut()
                        .find(|(idx, _)| usize::from(*idx) == view_index)
                    {
                        *existing = existing.saturating_add(weight);
                        *existing
                    } else if small_len < small_counts.len() {
                        small_counts[small_len] = (view_index as u16, weight);
                        small_len += 1;
                        weight
                    } else {
                        let mut counts = [0u32; RegisterMask::CAPACITY];
                        for &(idx, existing) in &small_counts {
                            counts[usize::from(idx)] = existing;
                        }
                        let next = counts[view_index].saturating_add(weight);
                        counts[view_index] = next;
                        overflow_counts = Some(counts);
                        next
                    };
                    let count_usize = count as usize;
                    if count_usize > max_guaranteed {
                        max_guaranteed = count_usize;
                        best_guaranteed_mask = RegisterMask::bit(view_index);
                    } else if count_usize == max_guaranteed {
                        best_guaranteed_mask.set(view_index);
                    }
                }
            } else if let Some(partner_domain) = affinity.partner_domain_index()
                && partner_domain != domain_index
                && state.active[partner_domain]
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
        if let Some(view) = prepared.affinities.entry_view(domain_index)
            && search_mask.contains(usize::from(view.0))
        {
            return Some(view);
        }
        if has_active_partner {
            search_mask = narrow_by_partner_votes_mask(
                domain_index,
                search_mask,
                viable_masks,
                assigned_partner_mask,
                state,
                prepared,
            );
            if search_mask.is_power_of_two() {
                return Some(RegisterViewId(search_mask.trailing_zeros() as u16));
            }
        }
    }
    if !conflicts.has_affinity_neighbor(domain_index) {
        let narrowed = prepared.two_address.narrow_mask(
            domain_index,
            search_mask,
            viable_masks,
            state.active,
            state.homes,
            assigned_partner_mask,
        );
        return Some(prepared.consecutive.pick_best_from_mask(
            domain_index,
            narrowed,
            viable_masks,
            state.homes,
            state.domains,
            state.physical,
            choice,
        ));
    }
    let mut stolen_mask = RegisterMask::EMPTY;
    for (neighbor, pair) in conflicts.get_affinity_neighbors_with_pair(domain_index) {
        if !state.active[neighbor] {
            continue;
        }
        let neighbor_mask = viable_masks[neighbor];
        let common_mask = assigned_partner_mask[neighbor] & search_mask & neighbor_mask;
        if let Some(view) = prepared.affinities.entry_view(neighbor) {
            let view_index = usize::from(view.0);
            if !common_mask.contains(view_index)
                && (search_mask & neighbor_mask).contains(view_index)
                && conflicts
                    .conflict_mask(pair.reversed(), view)
                    .contains(view_index)
            {
                stolen_mask.set(view_index);
            }
        }
        if common_mask == RegisterMask::EMPTY {
            continue;
        }
        // `assigned_partner_mask[neighbor]` holds the exact bitmask of already-assigned
        // affinity partners of `neighbor`; iterate its set bits directly instead of
        // re-walking `neighbor_affinities`.
        let rev_pair = pair.reversed();
        for view_index in common_mask.iter_ones() {
            let view = RegisterViewId(view_index);
            let idx = usize::from(view_index);
            if conflicts.conflict_mask(rev_pair, view).contains(idx) {
                stolen_mask.set(idx);
            }
        }
    }
    let unstolen = search_mask & !stolen_mask;
    if unstolen != RegisterMask::EMPTY {
        let narrowed = prepared.two_address.narrow_mask(
            domain_index,
            unstolen,
            viable_masks,
            state.active,
            state.homes,
            assigned_partner_mask,
        );
        return Some(prepared.consecutive.pick_best_from_mask(
            domain_index,
            narrowed,
            viable_masks,
            state.homes,
            state.domains,
            state.physical,
            choice,
        ));
    }
    let mut stolen_by_view = [0u32; RegisterMask::CAPACITY];
    for (neighbor, pair) in conflicts.get_affinity_neighbors_with_pair(domain_index) {
        if !state.active[neighbor] {
            continue;
        }
        let neighbor_mask = viable_masks[neighbor];
        let common_mask = assigned_partner_mask[neighbor] & search_mask & neighbor_mask;
        if let Some(view) = prepared.affinities.entry_view(neighbor) {
            let view_index = usize::from(view.0);
            if !common_mask.contains(view_index)
                && (search_mask & neighbor_mask).contains(view_index)
                && conflicts
                    .conflict_mask(pair.reversed(), view)
                    .contains(view_index)
            {
                stolen_by_view[view_index] = stolen_by_view[view_index].saturating_add(1);
            }
        }
        if common_mask == RegisterMask::EMPTY {
            continue;
        }
        let neighbor_affinities = prepared.affinities.get_domain_affinities(neighbor);
        let rev_pair = pair.reversed();
        for affinity in neighbor_affinities {
            if let Some(view) = state
                .homes
                .get(affinity.partner.0 as usize)
                .copied()
                .flatten()
            {
                let view_index = usize::from(view.0);
                if common_mask.contains(view_index)
                    && conflicts.conflict_mask(rev_pair, view).contains(view_index)
                {
                    stolen_by_view[view_index] =
                        stolen_by_view[view_index].saturating_add(u32::from(affinity.weight));
                }
            }
        }
    }
    let mut best_stolen = u32::MAX;
    let mut best_stolen_mask = RegisterMask::EMPTY;
    for bit in search_mask.iter_ones() {
        let stolen = stolen_by_view[usize::from(bit)];
        if stolen < best_stolen {
            best_stolen = stolen;
            best_stolen_mask = RegisterMask::bit(usize::from(bit));
        } else if stolen == best_stolen {
            best_stolen_mask.set(usize::from(bit));
        }
    }
    let narrowed = prepared.two_address.narrow_mask(
        domain_index,
        best_stolen_mask,
        viable_masks,
        state.active,
        state.homes,
        assigned_partner_mask,
    );
    Some(prepared.consecutive.pick_best_from_mask(
        domain_index,
        narrowed,
        viable_masks,
        state.homes,
        state.domains,
        state.physical,
        choice,
    ))
}

pub(super) fn narrow_by_partner_votes_mask(
    domain_index: usize,
    search_mask: RegisterMask,
    viable_masks: &[RegisterMask],
    assigned_partner_mask: &[RegisterMask],
    state: &PlacementReadState<'_>,
    prepared: &PreparedPlacementTables<'_>,
) -> RegisterMask {
    let domain_affinities = prepared.affinities.get_domain_affinities(domain_index);
    const INLINE_PARTNERS: usize = 16;
    let mut inline_partners = [(0usize, 0usize); INLINE_PARTNERS];
    let mut inline_len = 0usize;
    let mut spill_partners = Vec::<(usize, usize)>::new();
    for affinity in domain_affinities {
        let Some(partner_domain) = affinity.partner_domain_index() else {
            continue;
        };
        if partner_domain != domain_index
            && state.active[partner_domain]
            && !prepared.conflicts.constrained(partner_domain, domain_index)
        {
            let affinity_weight = usize::from(affinity.weight);
            if spill_partners.is_empty() {
                if let Some((_, pending)) = inline_partners[..inline_len]
                    .iter_mut()
                    .find(|(domain, _)| *domain == partner_domain)
                {
                    *pending += affinity_weight;
                } else if inline_len < INLINE_PARTNERS {
                    inline_partners[inline_len] = (partner_domain, affinity_weight);
                    inline_len += 1;
                } else {
                    spill_partners.reserve(INLINE_PARTNERS + 4);
                    spill_partners.extend_from_slice(&inline_partners);
                    spill_partners.push((partner_domain, affinity_weight));
                }
            } else if let Some((_, pending)) = spill_partners
                .iter_mut()
                .find(|(domain, _)| *domain == partner_domain)
            {
                *pending += affinity_weight;
            } else {
                spill_partners.push((partner_domain, affinity_weight));
            }
        }
    }
    let partners: &[(usize, usize)] = if spill_partners.is_empty() {
        &inline_partners[..inline_len]
    } else {
        &spill_partners
    };
    if partners.is_empty() {
        return search_mask;
    }
    let single_partner = partners.len() == 1;
    let mut best_votes_mask = search_mask;
    let mut max_votes = 0usize;
    let mut vote_counts: Option<[u32; RegisterMask::CAPACITY]> = None;
    for &(partner_domain, pending) in partners {
        let v_mask = viable_masks[partner_domain];
        let candidate_v_mask = v_mask & search_mask;
        if candidate_v_mask == RegisterMask::EMPTY {
            continue;
        }
        let assigned_in_v = assigned_partner_mask[partner_domain] & v_mask;
        let mut assigned_mask = RegisterMask::EMPTY;
        let mut peak = 0usize;
        let mut small_assigned = [(0u16, 0u32); 8];
        let mut small_len = 0usize;
        let mut overflow_assigned: Option<[u32; RegisterMask::CAPACITY]> = None;
        if assigned_in_v != RegisterMask::EMPTY {
            for affinity in prepared.affinities.get_domain_affinities(partner_domain) {
                if let Some(home) = state
                    .homes
                    .get(affinity.partner.0 as usize)
                    .copied()
                    .flatten()
                {
                    let view_index = usize::from(home.0);
                    if assigned_in_v.contains(view_index) {
                        let weight = u32::from(affinity.weight);
                        let count = if let Some(counts) = overflow_assigned.as_mut() {
                            let next = if assigned_mask.contains(view_index) {
                                counts[view_index].saturating_add(weight)
                            } else {
                                assigned_mask.set(view_index);
                                weight
                            };
                            counts[view_index] = next;
                            next
                        } else if assigned_mask.contains(view_index) {
                            let (_, existing) = small_assigned[..small_len]
                                .iter_mut()
                                .find(|(idx, _)| usize::from(*idx) == view_index)
                                .expect("assigned_mask bit recorded in small_assigned");
                            *existing = existing.saturating_add(weight);
                            *existing
                        } else if small_len < small_assigned.len() {
                            assigned_mask.set(view_index);
                            small_assigned[small_len] = (view_index as u16, weight);
                            small_len += 1;
                            weight
                        } else {
                            let mut counts = [0u32; RegisterMask::CAPACITY];
                            for &(idx, existing) in &small_assigned {
                                counts[usize::from(idx)] = existing;
                            }
                            assigned_mask.set(view_index);
                            counts[view_index] = weight;
                            overflow_assigned = Some(counts);
                            weight
                        };
                        let count_usize = count as usize;
                        if count_usize > peak {
                            peak = count_usize;
                        }
                    }
                }
            }
        }
        let assigned_count_of = |view_index: usize| -> usize {
            if let Some(counts) = overflow_assigned.as_ref() {
                counts[view_index] as usize
            } else {
                small_assigned[..small_len]
                    .iter()
                    .find_map(|&(idx, count)| (usize::from(idx) == view_index).then_some(count))
                    .unwrap_or(0) as usize
            }
        };
        if single_partner {
            if peak == 0 {
                return candidate_v_mask;
            }
            let mut best_gain = 0usize;
            let mut best_mask = RegisterMask::EMPTY;
            for bit in (assigned_mask & candidate_v_mask).iter_ones() {
                let bit_mask = RegisterMask::bit(usize::from(bit));
                let count = assigned_count_of(usize::from(bit));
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
        let votes = vote_counts.get_or_insert([0u32; RegisterMask::CAPACITY]);
        let base_gain = pending.saturating_sub(peak);
        let assigned_in_candidates = assigned_mask & candidate_v_mask;
        for bit in assigned_in_candidates.iter_ones() {
            let bit_mask = RegisterMask::bit(usize::from(bit));
            let count = assigned_count_of(usize::from(bit));
            let gain = (count + pending).saturating_sub(peak);
            if gain == 0 {
                continue;
            }
            let idx = usize::from(bit);
            let total = votes[idx] as usize + gain;
            votes[idx] = total.min(u32::MAX as usize) as u32;
            if total > max_votes {
                max_votes = total;
                best_votes_mask = bit_mask;
            } else if total == max_votes {
                best_votes_mask |= bit_mask;
            }
        }
        if base_gain > 0 {
            for bit in (candidate_v_mask & !assigned_in_candidates).iter_ones() {
                let bit_mask = RegisterMask::bit(usize::from(bit));
                let idx = usize::from(bit);
                let total = votes[idx] as usize + base_gain;
                votes[idx] = total.min(u32::MAX as usize) as u32;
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
