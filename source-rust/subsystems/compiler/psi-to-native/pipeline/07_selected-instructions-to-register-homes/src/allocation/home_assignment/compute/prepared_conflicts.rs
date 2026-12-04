use register_model::{RegisterView, RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{FunctionLiveRanges, VirtualRegisterId};

use super::domain::AllocationDomain;
use super::prepared_affinities::PreparedAffinities;
use crate::allocation::RegisterHomeError;

#[derive(Clone, Copy, Default)]
pub(crate) struct DomainPair {
    pub(crate) interferes: bool,
    pub(crate) left_defines: bool,
    pub(crate) right_defines: bool,
}

impl DomainPair {
    #[inline]
    pub(crate) const fn reversed(self) -> Self {
        Self {
            interferes: self.interferes,
            left_defines: self.right_defines,
            right_defines: self.left_defines,
        }
    }
}

pub(crate) struct PreparedConflicts {
    offsets: Vec<u32>,
    entries: Vec<PreparedNeighbor>,
    affinity_offsets: Vec<u32>,
    affinity_entries: Vec<u32>,
    view_count: usize,
    physical_counts: Vec<u16>,
    max_any_physical_conflicts: usize,
    uniform_physical_conflicts: bool,
    physical_matrix: Vec<u8>,
    conflict_masks: Vec<[u128; 8]>,
}

const MASK_INTERFERES: u8 = 1;
const MASK_LEFT_DEFINES: u8 = 2;
const MASK_RIGHT_DEFINES: u8 = 4;

impl DomainPair {
    #[inline]
    const fn to_mask(self) -> u8 {
        (if self.interferes { MASK_INTERFERES } else { 0 })
            | (if self.left_defines {
                MASK_LEFT_DEFINES
            } else {
                0
            })
            | (if self.right_defines {
                MASK_RIGHT_DEFINES
            } else {
                0
            })
    }
}

const REV_MASK: [u8; 8] = [0, 1, 4, 5, 2, 3, 6, 7];

#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
struct PreparedNeighbor(u32);

const _: () = {
    assert!(std::mem::size_of::<PreparedNeighbor>() == 4);
    assert!(std::mem::align_of::<PreparedNeighbor>() == 4);
};

impl PreparedNeighbor {
    #[inline]
    fn new(neighbor: u32, pair: DomainPair) -> Self {
        debug_assert!(neighbor < (1 << 29));
        Self((neighbor << 3) | u32::from(pair.to_mask()))
    }

    #[inline]
    fn neighbor(self) -> u32 {
        self.0 >> 3
    }

    #[inline]
    fn rev_relations_mask(self) -> u8 {
        REV_MASK[(self.0 & 7) as usize]
    }

    #[inline]
    fn pair(self) -> DomainPair {
        let relations = (self.0 & 7) as u8;
        DomainPair {
            interferes: (relations & MASK_INTERFERES) != 0,
            left_defines: (relations & MASK_LEFT_DEFINES) != 0,
            right_defines: (relations & MASK_RIGHT_DEFINES) != 0,
        }
    }

    #[inline]
    fn merge(&mut self, other: Self) {
        self.0 |= other.0 & 7;
    }
}

/// Scratch shared by the large conflict rows of one function. Each bit in
/// `occupied` identifies a neighbor whose relation mask belongs to this row.
struct NeighborRelations {
    masks: Vec<u8>,
    occupied: Vec<u64>,
    touched_words: Vec<usize>,
}

impl NeighborRelations {
    fn new(domain_count: usize) -> Self {
        Self {
            masks: vec![0; domain_count],
            occupied: vec![0; domain_count.div_ceil(64)],
            touched_words: Vec::new(),
        }
    }

    fn merge_sorted(&mut self, row: &mut [PreparedNeighbor]) -> usize {
        for edge in row.iter() {
            let neighbor = edge.neighbor() as usize;
            let word = neighbor / 64;
            if self.occupied[word] == 0 {
                self.touched_words.push(word);
            }
            self.occupied[word] |= 1 << (neighbor % 64);
            self.masks[neighbor] |= (edge.0 & 7) as u8;
        }

        self.touched_words.sort_unstable();
        let mut written = 0;
        for word in self.touched_words.drain(..) {
            let mut bits = std::mem::take(&mut self.occupied[word]);
            while bits != 0 {
                let neighbor = word * 64 + bits.trailing_zeros() as usize;
                let relations = std::mem::take(&mut self.masks[neighbor]);
                row[written] = PreparedNeighbor(((neighbor as u32) << 3) | u32::from(relations));
                written += 1;
                bits &= bits - 1;
            }
        }
        written
    }
}

impl PreparedConflicts {
    pub(crate) fn new(
        function: usize,
        domains: &[AllocationDomain<'_>],
        domain_of: &[u32],
        ranges: &FunctionLiveRanges,
        physical: &ValidatedPhysicalRegisterModel,
        affinities: &PreparedAffinities,
    ) -> Result<Self, RegisterHomeError> {
        let lookup = |id: VirtualRegisterId| -> Option<usize> {
            domain_of
                .get(id.0 as usize)
                .copied()
                .filter(|&d| d != u32::MAX)
                .map(|d| d as usize)
        };
        let domain_count = domains.len();
        assert!(
            domain_count < (1 << 29),
            "domain count exceeds 29-bit packed neighbor index"
        );
        let mut counts = vec![0u32; domain_count];
        for interference in &ranges.interference {
            if let (Some(left), Some(right)) =
                (lookup(interference.lower), lookup(interference.higher))
                && left != right
            {
                counts[left] += 1;
                counts[right] += 1;
            }
        }
        for early_clobber in &ranges.early_clobbers {
            let Some(definition) = lookup(early_clobber.def_virtual_register) else {
                continue;
            };
            for used in &early_clobber.uses {
                if let Some(used_domain) = lookup(used.virtual_register)
                    && definition != used_domain
                {
                    counts[definition] += 1;
                    counts[used_domain] += 1;
                }
            }
        }
        let mut offsets = vec![0u32; domain_count + 1];
        for i in 0..domain_count {
            offsets[i + 1] = offsets[i] + counts[i];
        }
        let mut cursors = offsets.clone();
        let mut entries = vec![PreparedNeighbor::default(); offsets[domain_count] as usize];
        let mut neighbors_strictly_sorted = ranges.early_clobbers.is_empty()
            && domains.iter().all(|d| d.extra_members.is_empty())
            && domains.windows(2).all(|w| w[0].leader() < w[1].leader());
        let mut prev_pair = (VirtualRegisterId(0), VirtualRegisterId(0));
        let mut first_pair = true;
        for interference in &ranges.interference {
            if neighbors_strictly_sorted {
                if interference.lower >= interference.higher
                    || (!first_pair && (interference.lower, interference.higher) <= prev_pair)
                {
                    neighbors_strictly_sorted = false;
                }
                prev_pair = (interference.lower, interference.higher);
                first_pair = false;
            }
            let (Some(left), Some(right)) =
                (lookup(interference.lower), lookup(interference.higher))
            else {
                continue;
            };
            if left == right {
                continue;
            }
            let pair = DomainPair {
                interferes: true,
                left_defines: false,
                right_defines: false,
            };
            let lc = &mut cursors[left];
            entries[*lc as usize] = PreparedNeighbor::new(right as u32, pair);
            *lc += 1;
            let rc = &mut cursors[right];
            entries[*rc as usize] = PreparedNeighbor::new(left as u32, pair);
            *rc += 1;
        }
        for early_clobber in &ranges.early_clobbers {
            let Some(definition) = lookup(early_clobber.def_virtual_register) else {
                continue;
            };
            for used in &early_clobber.uses {
                let Some(used_domain) = lookup(used.virtual_register) else {
                    continue;
                };
                if definition == used_domain {
                    continue;
                }
                let dc = &mut cursors[definition];
                entries[*dc as usize] = PreparedNeighbor::new(
                    used_domain as u32,
                    DomainPair {
                        interferes: false,
                        left_defines: true,
                        right_defines: false,
                    },
                );
                *dc += 1;
                let uc = &mut cursors[used_domain];
                entries[*uc as usize] = PreparedNeighbor::new(
                    definition as u32,
                    DomainPair {
                        interferes: false,
                        left_defines: false,
                        right_defines: true,
                    },
                );
                *uc += 1;
            }
        }
        if !neighbors_strictly_sorted {
            let mut write_pos = 0usize;
            let mut relations = None;
            for domain in 0..domain_count {
                let start = offsets[domain] as usize;
                let end = cursors[domain] as usize;
                offsets[domain] = write_pos as u32;
                let len = end - start;
                if len == 0 {
                    continue;
                }
                if len == 1 {
                    if write_pos != start {
                        entries[write_pos] = entries[start];
                    }
                    write_pos += 1;
                    continue;
                }
                let row = &mut entries[start..end];
                if row.windows(2).all(|w| w[0].neighbor() < w[1].neighbor()) {
                    if write_pos != start {
                        entries.copy_within(start..end, write_pos);
                    }
                    write_pos += len;
                    continue;
                }
                let new_len = if len <= 32 {
                    row.sort_unstable();
                    let mut kept = 0usize;
                    for idx in 1..len {
                        if row[kept].neighbor() == row[idx].neighbor() {
                            let duplicate = row[idx];
                            row[kept].merge(duplicate);
                        } else {
                            kept += 1;
                            if kept != idx {
                                row[kept] = row[idx];
                            }
                        }
                    }
                    kept + 1
                } else {
                    relations
                        .get_or_insert_with(|| NeighborRelations::new(domain_count))
                        .merge_sorted(row)
                };
                if write_pos != start {
                    entries.copy_within(start..start + new_len, write_pos);
                }
                write_pos += new_len;
            }
            offsets[domain_count] = write_pos as u32;
            entries.truncate(write_pos);
        }
        let model = physical.model();
        let view_count = model.views.len();
        let mut used_views = vec![false; view_count];
        let all_domains_under_128 =
            view_count <= 128 || domains.iter().all(|d| d.candidates.is_empty());
        let dense_view_ids = all_domains_under_128
            && model
                .views
                .iter()
                .enumerate()
                .all(|(idx, view)| usize::from(view.id.0) == idx);
        if dense_view_ids {
            let max_class = model
                .views
                .iter()
                .map(|v| usize::from(v.class.0))
                .max()
                .unwrap_or(0);
            let mut class_masks = vec![0u128; max_class + 1];
            for (idx, view) in model.views.iter().enumerate().take(128) {
                class_masks[usize::from(view.class.0)] |= 1u128 << idx;
            }
            let mut used_views_mask = 0u128;
            for domain in domains {
                let class_idx = usize::from(domain.leader_member.class.0);
                let valid_mask = class_masks.get(class_idx).copied().unwrap_or(0);
                if domain.candidates.is_empty() {
                    let invalid = domain.candidates_mask & !valid_mask;
                    if invalid != 0 {
                        return Err(RegisterHomeError::UnknownOrIncompatibleView {
                            function,
                            register: domain.leader_member.virtual_register.0,
                            view: invalid.trailing_zeros() as u16,
                        });
                    }
                    used_views_mask |= domain.candidates_mask;
                } else {
                    for candidate in &domain.candidates {
                        let bit = usize::from(candidate.0);
                        if bit >= 128 || (valid_mask & (1u128 << bit)) == 0 {
                            return Err(RegisterHomeError::UnknownOrIncompatibleView {
                                function,
                                register: domain.leader_member.virtual_register.0,
                                view: candidate.0,
                            });
                        }
                        used_views_mask |= 1u128 << bit;
                    }
                }
            }
            for (idx, slot) in used_views.iter_mut().enumerate().take(128) {
                *slot = (used_views_mask & (1u128 << idx)) != 0;
            }
        } else {
            for domain in domains {
                if domain.candidates.is_empty() {
                    let mut mask = domain.candidates_mask;
                    while mask != 0 {
                        let bit = mask.trailing_zeros() as u16;
                        mask &= mask - 1;
                        let view = model
                            .views
                            .get(usize::from(bit))
                            .filter(|view| view.class == domain.leader_member.class)
                            .ok_or(RegisterHomeError::UnknownOrIncompatibleView {
                                function,
                                register: domain.leader_member.virtual_register.0,
                                view: bit,
                            })?;
                        used_views[usize::from(view.id.0)] = true;
                    }
                } else {
                    for candidate in &domain.candidates {
                        let view = model
                            .views
                            .get(usize::from(candidate.0))
                            .filter(|view| view.class == domain.leader_member.class)
                            .ok_or(RegisterHomeError::UnknownOrIncompatibleView {
                                function,
                                register: domain.leader_member.virtual_register.0,
                                view: candidate.0,
                            })?;
                        used_views[usize::from(view.id.0)] = true;
                    }
                }
            }
        }
        let mut physical_counts = vec![0u16; view_count];
        let use_conflict_masks = all_domains_under_128
            && used_views
                .iter()
                .enumerate()
                .all(|(idx, &used)| !used || idx < 128);
        let mut physical_matrix = if use_conflict_masks {
            Vec::new()
        } else {
            vec![0u8; view_count * view_count]
        };
        let mut conflict_masks = if use_conflict_masks {
            vec![[0u128; 8]; view_count.min(128)]
        } else {
            Vec::new()
        };
        let can_use_unit_masks = model.views.iter().all(|v| {
            let idx = usize::from(v.id.0);
            !used_views.get(idx).copied().unwrap_or(false)
                || v.units
                    .iter()
                    .chain(&v.write_units)
                    .all(|u| usize::from(u.0) < 128)
        });
        let mut record_pair = |left_idx: usize, right_idx: usize, mask: u8| -> bool {
            if mask == 0 {
                return false;
            }
            if use_conflict_masks {
                let bit = 1u128 << left_idx;
                let right_masks = &mut conflict_masks[right_idx];
                for pm in 1..8u8 {
                    if (mask & pm) != 0 {
                        right_masks[pm as usize] |= bit;
                    }
                }
            } else {
                physical_matrix[left_idx * view_count + right_idx] = mask;
            }
            true
        };
        if can_use_unit_masks {
            let mut view_masks = vec![(0u128, 0u128, 0u128); view_count];
            let mut active_indices = Vec::with_capacity(view_count);
            for view in &model.views {
                let idx = usize::from(view.id.0);
                if !used_views[idx] {
                    continue;
                }
                let mut u_mask = 0u128;
                for &u in &view.units {
                    u_mask |= 1u128 << u.0;
                }
                let mut w_mask = 0u128;
                for &u in &view.write_units {
                    w_mask |= 1u128 << u.0;
                }
                view_masks[idx] = (u_mask, w_mask, u_mask | w_mask);
                active_indices.push(idx);
            }
            if use_conflict_masks {
                for &left_idx in &active_indices {
                    let (left_u, left_w, left_all) = view_masks[left_idx];
                    let left_bit = 1u128 << left_idx;
                    let mut count = 0u16;
                    for &right_idx in &active_indices {
                        let (right_u, right_w, right_all) = view_masks[right_idx];
                        let interferes = (left_all & right_all) != 0;
                        let left_defines = (left_w & right_u) != 0;
                        let right_defines = (right_w & left_u) != 0;
                        if interferes || left_defines || right_defines {
                            let right_masks = &mut conflict_masks[right_idx];
                            if interferes {
                                right_masks[1] |= left_bit;
                            }
                            if left_defines {
                                right_masks[2] |= left_bit;
                            }
                            if right_defines {
                                right_masks[4] |= left_bit;
                            }
                            count += 1;
                        }
                    }
                    physical_counts[left_idx] = count;
                }
                for &right_idx in &active_indices {
                    let m = &mut conflict_masks[right_idx];
                    let (m1, m2, m4) = (m[1], m[2], m[4]);
                    m[3] = m1 | m2;
                    m[5] = m1 | m4;
                    m[6] = m2 | m4;
                    m[7] = m1 | m2 | m4;
                }
            } else {
                for &left_idx in &active_indices {
                    let (left_u, left_w, left_all) = view_masks[left_idx];
                    let mut count = 0u16;
                    for &right_idx in &active_indices {
                        let (right_u, right_w, right_all) = view_masks[right_idx];
                        let pair = DomainPair {
                            interferes: (left_all & right_all) != 0,
                            left_defines: (left_w & right_u) != 0,
                            right_defines: (right_w & left_u) != 0,
                        };
                        if record_pair(left_idx, right_idx, pair.to_mask()) {
                            count += 1;
                        }
                    }
                    physical_counts[left_idx] = count;
                }
            }
        } else {
            for left in &model.views {
                let left_idx = usize::from(left.id.0);
                if !used_views[left_idx] {
                    continue;
                }
                let mut count = 0u16;
                for right in &model.views {
                    let right_idx = usize::from(right.id.0);
                    if !used_views[right_idx] {
                        continue;
                    }
                    let pair = DomainPair {
                        interferes: left.footprints_overlap(right),
                        left_defines: definition_overwrites_use(left, right),
                        right_defines: definition_overwrites_use(right, left),
                    };
                    if record_pair(left_idx, right_idx, pair.to_mask()) {
                        count += 1;
                    }
                }
                physical_counts[left_idx] = count;
            }
        }
        let mut max_any_physical_conflicts = 0usize;
        let mut first_used_count = None::<usize>;
        let mut uniform_physical_conflicts = true;
        for (idx, &used) in used_views.iter().enumerate() {
            if used {
                let c = physical_counts[idx] as usize;
                max_any_physical_conflicts = max_any_physical_conflicts.max(c);
                if let Some(first) = first_used_count {
                    if c != first {
                        uniform_physical_conflicts = false;
                    }
                } else {
                    first_used_count = Some(c);
                }
            }
        }
        let mut affinity_offsets = Vec::new();
        let mut affinity_entries = Vec::new();
        if !affinities.is_empty() {
            affinity_offsets.reserve(domain_count + 1);
            affinity_offsets.push(0);
            for domain in 0..domain_count {
                let start = offsets[domain] as usize;
                let end = offsets[domain + 1] as usize;
                for (position, entry) in entries[start..end].iter().enumerate() {
                    if !affinities
                        .get_domain_affinities(entry.neighbor() as usize)
                        .is_empty()
                    {
                        affinity_entries.push((start + position) as u32);
                    }
                }
                affinity_offsets.push(affinity_entries.len() as u32);
            }
        }
        Ok(Self {
            offsets,
            entries,
            affinity_offsets,
            affinity_entries,
            view_count,
            physical_counts,
            max_any_physical_conflicts,
            uniform_physical_conflicts,
            physical_matrix,
            conflict_masks,
        })
    }

    #[inline]
    pub(crate) fn uses_bitmasks(&self) -> bool {
        !self.conflict_masks.is_empty()
    }

    #[inline]
    pub(crate) fn max_any_physical_conflicts(&self) -> usize {
        self.max_any_physical_conflicts
    }

    #[inline]
    pub(crate) fn uniform_physical_conflicts(&self) -> bool {
        self.uniform_physical_conflicts
    }

    #[inline]
    pub(crate) fn has_affinity_neighbor(&self, domain: usize) -> bool {
        self.affinity_offsets.get(domain + 1).copied().unwrap_or(0)
            > self.affinity_offsets.get(domain).copied().unwrap_or(0)
    }

    #[inline]
    pub(crate) fn get_affinity_neighbors_with_pair(
        &self,
        domain: usize,
    ) -> impl Iterator<Item = (usize, DomainPair)> + '_ {
        let start = self.affinity_offsets.get(domain).copied().unwrap_or(0) as usize;
        let end = self.affinity_offsets.get(domain + 1).copied().unwrap_or(0) as usize;
        self.affinity_entries[start..end].iter().map(|&position| {
            let entry = self.entries[position as usize];
            (entry.neighbor() as usize, entry.pair())
        })
    }

    #[inline]
    pub(crate) fn degree(&self, domain: usize) -> usize {
        (self.offsets[domain + 1] - self.offsets[domain]) as usize
    }

    #[inline]
    pub(crate) fn conflict_mask(&self, pair: DomainPair, other_view: RegisterViewId) -> u128 {
        self.conflict_masks[usize::from(other_view.0)][pair.to_mask() as usize]
    }

    #[inline]
    pub(crate) fn conflict_masks_for_view(&self, other_view: RegisterViewId) -> &[u128; 8] {
        &self.conflict_masks[usize::from(other_view.0)]
    }

    #[inline]
    fn row(&self, domain: usize) -> &[PreparedNeighbor] {
        let start = self.offsets[domain] as usize;
        let end = self.offsets[domain + 1] as usize;
        &self.entries[start..end]
    }

    pub(crate) fn get_constrained_neighbors(
        &self,
        domain: usize,
    ) -> impl Iterator<Item = usize> + '_ {
        self.row(domain)
            .iter()
            .map(|entry| entry.neighbor() as usize)
    }

    pub(crate) fn get_constrained_neighbors_with_pair(
        &self,
        domain: usize,
    ) -> impl Iterator<Item = (usize, DomainPair)> + '_ {
        self.row(domain)
            .iter()
            .map(|entry| (entry.neighbor() as usize, entry.pair()))
    }

    #[inline]
    pub(crate) fn get_constrained_neighbors_with_rev_mask(
        &self,
        domain: usize,
    ) -> impl Iterator<Item = (usize, u8)> + '_ {
        self.row(domain)
            .iter()
            .map(|entry| (entry.neighbor() as usize, entry.rev_relations_mask()))
    }

    #[inline]
    pub(crate) fn max_physical_conflicts(&self, view: RegisterViewId) -> usize {
        self.physical_counts[usize::from(view.0)] as usize
    }

    #[inline]
    pub(crate) fn conflicts_with_pair(
        &self,
        pair: DomainPair,
        view: RegisterViewId,
        other_view: RegisterViewId,
    ) -> bool {
        let physical_mask =
            self.physical_matrix[usize::from(view.0) * self.view_count + usize::from(other_view.0)];
        (physical_mask & pair.to_mask()) != 0
    }

    pub(crate) fn constrained(&self, left: usize, right: usize) -> bool {
        let pair = self.pair(left, right);
        pair.interferes || pair.left_defines || pair.right_defines
    }

    fn pair(&self, left: usize, right: usize) -> DomainPair {
        let right_u32 = right as u32;
        let row = self.row(left);
        row.binary_search_by_key(&right_u32, |entry| entry.neighbor())
            .map_or_else(|_| DomainPair::default(), |position| row[position].pair())
    }
}

fn definition_overwrites_use(definition: &RegisterView, used: &RegisterView) -> bool {
    definition
        .write_units
        .iter()
        .any(|unit| used.units.contains(unit))
}

#[cfg(test)]
mod tests {
    use super::{NeighborRelations, PreparedNeighbor};

    #[test]
    fn large_rows_merge_relations_in_domain_order_and_clear_previous_rows() {
        let mut scratch = NeighborRelations::new(1025);
        for ids in [
            &[1024u32, 64, 2, 63, 129, 127, 128, 0][..],
            &[127, 1024, 0, 65],
            &[],
        ] {
            let mut row = Vec::new();
            let mut expected = std::collections::BTreeMap::new();
            for mask in [1u32, 2, 4] {
                for &id in ids {
                    let relation = if id % 2 == 0 { mask } else { 2 };
                    row.push(PreparedNeighbor((id << 3) | relation));
                    *expected.entry(id).or_insert(0) |= relation;
                }
            }
            let count = scratch.merge_sorted(&mut row);
            let actual: Vec<_> = row[..count].iter().map(|edge| edge.0).collect();
            let expected: Vec<_> = expected
                .into_iter()
                .map(|(id, mask)| (id << 3) | mask)
                .collect();
            assert_eq!(actual, expected);
        }
    }
}
