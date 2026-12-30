// CSR interference and early-clobber conflict graph per allocation domain,
// paired with thread-locally cached inline physical view conflict masks (or a
// wide byte-matrix fallback when the register model has more than 256 views).

use crate::register_mask::RegisterMask;
use selected_instruction_analyses::live_ranges::compute::InterferenceView;
use std::cell::RefCell;
use std::sync::Arc;

use register_model::{
    PhysicalRegisterModel, PhysicalRegisterModelIdentity, RegisterView, RegisterViewId,
    ValidatedPhysicalRegisterModel,
};
use selected_instructions::{FunctionLiveRanges, VirtualRegisterId};

use super::domain::AllocationDomain;
use super::prepared_affinities::PreparedAffinities;
use crate::allocation::RegisterHomeError;

#[derive(Clone, Copy)]
struct CachedViewConflict {
    masks: [RegisterMask; 8],
    any_conflict: RegisterMask,
}

impl Default for CachedViewConflict {
    fn default() -> Self {
        Self {
            masks: [RegisterMask::EMPTY; 8],
            any_conflict: RegisterMask::EMPTY,
        }
    }
}

pub(crate) struct CachedPhysicalConflicts {
    class_masks: Vec<RegisterMask>,
    views: Vec<CachedViewConflict>,
    self_conflict_masks: [RegisterMask; 8],
}

impl CachedPhysicalConflicts {
    pub(crate) fn for_model(physical: &ValidatedPhysicalRegisterModel) -> Option<Arc<Self>> {
        let model = physical.model();
        if model.views.len() > RegisterMask::CAPACITY {
            return None;
        }
        let identity = physical.identity();
        PHYSICAL_CONFLICTS_CACHE.with(|cache| {
            let mut slot = cache.borrow_mut();
            if let Some((cached_id, cached)) = slot.as_ref()
                && *cached_id == identity
            {
                return cached.clone();
            }
            let built = Self::try_build(model).map(Arc::new);
            *slot = Some((identity, built.clone()));
            built
        })
    }

    fn try_build(model: &PhysicalRegisterModel) -> Option<Self> {
        let view_count = model.views.len();
        if view_count > RegisterMask::CAPACITY
            || !model
                .views
                .iter()
                .enumerate()
                .all(|(view_index, view)| usize::from(view.id.0) == view_index)
        {
            return None;
        }
        let max_class = model
            .views
            .iter()
            .map(|view| usize::from(view.class.0))
            .max()
            .unwrap_or(0);
        let mut class_masks = vec![RegisterMask::EMPTY; max_class + 1];
        for (view_index, view) in model.views.iter().enumerate() {
            class_masks[usize::from(view.class.0)].set(view_index);
        }
        let mut views = vec![CachedViewConflict::default(); view_count];
        let can_use_unit_masks = model.views.iter().all(|view| {
            view.units
                .iter()
                .chain(&view.write_units)
                .all(|unit| usize::from(unit.0) < RegisterMask::CAPACITY)
        });
        if can_use_unit_masks {
            let mut view_masks = [(
                RegisterMask::EMPTY,
                RegisterMask::EMPTY,
                RegisterMask::EMPTY,
            ); RegisterMask::CAPACITY];
            for (view_index, view) in model.views.iter().enumerate() {
                let mut read_units = RegisterMask::EMPTY;
                for &unit in &view.units {
                    read_units.set(usize::from(unit.0));
                }
                let mut write_units = RegisterMask::EMPTY;
                for &unit in &view.write_units {
                    write_units.set(usize::from(unit.0));
                }
                view_masks[view_index] = (read_units, write_units, read_units | write_units);
            }
            for left_idx in 0..view_count {
                let (left_reads, left_writes, left_all) = view_masks[left_idx];
                let left_bit = RegisterMask::bit(left_idx);
                let mut any_mask = RegisterMask::EMPTY;
                for right_idx in 0..view_count {
                    let (right_reads, right_writes, right_all) = view_masks[right_idx];
                    let interferes = left_all.intersects(right_all);
                    let left_defines = left_writes.intersects(right_reads);
                    let right_defines = right_writes.intersects(left_reads);
                    if interferes || left_defines || right_defines {
                        let right_masks = &mut views[right_idx].masks;
                        if interferes {
                            right_masks[1] |= left_bit;
                        }
                        if left_defines {
                            right_masks[2] |= left_bit;
                        }
                        if right_defines {
                            right_masks[4] |= left_bit;
                        }
                        any_mask.set(right_idx);
                    }
                }
                views[left_idx].any_conflict = any_mask;
            }
        } else {
            for (left_idx, left) in model.views.iter().enumerate() {
                let left_bit = RegisterMask::bit(left_idx);
                let mut any_mask = RegisterMask::EMPTY;
                for (right_idx, right) in model.views.iter().enumerate() {
                    let interferes = left.footprints_overlap(right);
                    let left_defines = definition_overwrites_use(left, right);
                    let right_defines = definition_overwrites_use(right, left);
                    if interferes || left_defines || right_defines {
                        let right_masks = &mut views[right_idx].masks;
                        if interferes {
                            right_masks[1] |= left_bit;
                        }
                        if left_defines {
                            right_masks[2] |= left_bit;
                        }
                        if right_defines {
                            right_masks[4] |= left_bit;
                        }
                        any_mask.set(right_idx);
                    }
                }
                views[left_idx].any_conflict = any_mask;
            }
        }
        let mut self_conflict_masks = [RegisterMask::EMPTY; 8];
        for (view_index, view) in views.iter_mut().enumerate() {
            let (m1, m2, m4) = (view.masks[1], view.masks[2], view.masks[4]);
            view.masks[3] = m1 | m2;
            view.masks[5] = m1 | m4;
            view.masks[6] = m2 | m4;
            view.masks[7] = m1 | m2 | m4;
            for pair_mask in 1..8usize {
                if view.masks[pair_mask].contains(view_index) {
                    self_conflict_masks[pair_mask].set(view_index);
                }
            }
        }
        Some(Self {
            class_masks,
            views,
            self_conflict_masks,
        })
    }

    #[inline]
    pub(crate) fn interference_mask(&self, view: RegisterViewId) -> RegisterMask {
        self.views[usize::from(view.0)].masks[1]
    }
}

thread_local! {
    static PHYSICAL_CONFLICTS_CACHE: RefCell<
        Option<(PhysicalRegisterModelIdentity, Option<Arc<CachedPhysicalConflicts>>)>
    > = const { RefCell::new(None) };
}

pub(crate) fn purge_thread_local_scratch() {
    let _ = PHYSICAL_CONFLICTS_CACHE.try_with(|cell| {
        if let Ok(mut cached) = cell.try_borrow_mut() {
            cached.take();
        }
    });
}

enum ConflictMasks {
    Empty,
    Owned {
        views: Vec<[RegisterMask; 8]>,
        self_conflict_masks: [RegisterMask; 8],
    },
    Shared(Arc<CachedPhysicalConflicts>),
}

impl ConflictMasks {
    #[inline]
    fn is_empty(&self) -> bool {
        match self {
            Self::Empty => true,
            Self::Owned { views, .. } => views.is_empty(),
            Self::Shared(cached) => cached.views.is_empty(),
        }
    }

    #[inline]
    fn for_view(&self, index: usize) -> &[RegisterMask; 8] {
        match self {
            Self::Empty => panic!("conflict masks unavailable for wide physical model"),
            Self::Owned { views, .. } => &views[index],
            Self::Shared(cached) => &cached.views[index].masks,
        }
    }

    #[inline]
    fn self_conflict_mask(&self, pair_mask: usize) -> RegisterMask {
        match self {
            Self::Empty => panic!("conflict masks unavailable for wide physical model"),
            Self::Owned {
                self_conflict_masks,
                ..
            } => self_conflict_masks[pair_mask],
            Self::Shared(cached) => cached.self_conflict_masks[pair_mask],
        }
    }
}

enum PhysicalCounts {
    Compact([u16; RegisterMask::CAPACITY]),
    Wide(Vec<u16>),
}

impl PhysicalCounts {
    #[inline]
    fn get(&self, index: usize) -> u16 {
        match self {
            Self::Compact(counts) => counts[index],
            Self::Wide(counts) => counts[index],
        }
    }
}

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

#[derive(Clone, Copy, Default)]
struct DomainConflictRange {
    start: u32,
    end: u32,
    affinity_start: u32,
    affinity_end: u32,
}

pub(crate) struct PreparedConflicts {
    domains: Vec<DomainConflictRange>, // Per-domain CSR ranges into `entries` and `affinity_entries`.
    entries: Vec<PreparedNeighbor>, // Sorted unique neighbors per domain, packed as `(neighbor << 3) | relation_mask`.
    affinity_entries: Vec<PreparedNeighbor>,
    all_domains_affine: bool,
    view_count: usize,
    physical_counts: PhysicalCounts, // Number of conflicting used views per physical view ID (for neighbor-stranding checks).
    max_any_physical_conflicts: usize,
    uniform_physical_conflicts: bool,
    physical_matrix: Vec<u8>, // Wide fallback `view_count * view_count` relation table when `conflict_masks` is `Empty`.
    conflict_masks: ConflictMasks, // Indexed by `[other_view][relation_mask (0..8)]` on the inline path.
    cached_physical_id: Option<PhysicalRegisterModelIdentity>,
}
impl PreparedConflicts {
    pub(crate) fn buffer_bytes(&self) -> usize {
        self.domains.capacity() * size_of::<DomainConflictRange>()
            + self.entries.capacity() * size_of::<PreparedNeighbor>()
            + self.affinity_entries.capacity() * size_of::<PreparedNeighbor>()
            + self.physical_matrix.capacity() * size_of::<u8>()
    }
}

impl Default for PreparedConflicts {
    fn default() -> Self {
        Self {
            domains: Vec::new(),
            entries: Vec::new(),
            affinity_entries: Vec::new(),
            all_domains_affine: false,
            view_count: 0,
            physical_counts: PhysicalCounts::Compact([0; RegisterMask::CAPACITY]),
            max_any_physical_conflicts: 0,
            uniform_physical_conflicts: true,
            physical_matrix: Vec::new(),
            conflict_masks: ConflictMasks::Empty,
            cached_physical_id: None,
        }
    }
}

#[derive(Default)]
pub(crate) struct PreparedConflictsScratch {
    relations: Option<NeighborRelations>,
    affine_bits: Vec<u64>,
}
impl PreparedConflictsScratch {
    pub(crate) fn buffer_bytes(&self) -> usize {
        self.affine_bits.capacity() * size_of::<u64>()
    }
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

// Swaps bits 1 (`left_defines`) and 2 (`right_defines`) while leaving bit 0
// (`interferes`) unchanged, reversing a directed 3-bit `DomainPair` mask in O(1).
const REV_MASK: [u8; 8] = [0, 1, 4, 5, 2, 3, 6, 7];

// Packs a 29-bit neighbor domain index in the upper bits and a 3-bit
// `DomainPair` relation mask in the low bits so sorting by raw `u32` orders by
// neighbor index directly.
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

#[derive(Clone, Copy)]
struct NeighborWord {
    occupied: u64,
    masks: [u8; 64],
    epoch: u32,
}

impl Default for NeighborWord {
    fn default() -> Self {
        Self {
            occupied: 0,
            masks: [0; 64],
            epoch: 0,
        }
    }
}

/// One worker owns a window of 2^17 neighbors. Wider rows are partitioned
/// in place on the high bits of the packed ID before merging each window.
struct NeighborRelations {
    words: Vec<NeighborWord>,
    touched_words: Vec<usize>,
    epoch: u32,
    domain_count: usize,
}

impl NeighborRelations {
    const WINDOW: usize = 1 << 17;

    fn new(domain_count: usize) -> Self {
        let mut scratch = Self {
            words: Vec::new(),
            touched_words: Vec::new(),
            epoch: 0,
            domain_count: 0,
        };
        scratch.ensure_capacity(domain_count);
        scratch
    }

    fn ensure_capacity(&mut self, domain_count: usize) {
        self.domain_count = domain_count;
        let words = domain_count
            .min(Self::WINDOW)
            .div_ceil(64)
            .next_power_of_two();
        if self.words.len() < words {
            self.words.resize(words, NeighborWord::default());
            self.touched_words.resize(words, 0);
        }
    }

    fn merge_sorted(&mut self, row: &mut [PreparedNeighbor], interference_only: bool) -> usize {
        if self.domain_count > Self::WINDOW {
            return self.partition(
                row,
                0,
                self.domain_count.next_power_of_two(),
                interference_only,
            );
        }
        if interference_only {
            self.merge_window_interference_only(row, 0)
        } else {
            self.merge_window(row, 0)
        }
    }

    fn partition(
        &mut self,
        row: &mut [PreparedNeighbor],
        base: usize,
        width: usize,
        interference_only: bool,
    ) -> usize {
        if row.len() < 2 {
            return row.len();
        }
        if width == Self::WINDOW {
            return if interference_only {
                self.merge_window_interference_only(row, base)
            } else {
                self.merge_window(row, base)
            };
        }
        let middle = base + width / 2;
        let mut split = 0;
        for index in 0..row.len() {
            if (row[index].neighbor() as usize) < middle {
                row.swap(split, index);
                split += 1;
            }
        }
        let left = self.partition(&mut row[..split], base, width / 2, interference_only);
        let right = self.partition(&mut row[split..], middle, width / 2, interference_only);
        row.copy_within(split..split + right, left);
        left + right
    }

    fn merge_window_interference_only(
        &mut self,
        row: &mut [PreparedNeighbor],
        base: usize,
    ) -> usize {
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            for word in &mut self.words {
                word.epoch = 0;
            }
            self.epoch = 1;
        }
        let mut offset = 0;
        for edge in row.iter() {
            let neighbor = edge.neighbor() as usize - base;
            let word = neighbor / 64;
            let bit = neighbor % 64;
            let slot = &mut self.words[word];
            if slot.epoch != self.epoch {
                slot.epoch = self.epoch;
                slot.occupied = 1u64 << bit;
                self.touched_words[offset] = word;
                offset += 1;
            } else {
                slot.occupied |= 1u64 << bit;
            }
        }
        let touched = &mut self.touched_words[..offset];
        if touched.len() > 1 && !touched.is_sorted() {
            touched.sort_unstable();
        }
        let mut written = 0;
        for &word in touched.iter() {
            let mut bits = self.words[word].occupied;
            let word_base = base + word * 64;
            while bits != 0 {
                let bit = bits.trailing_zeros() as usize;
                let neighbor = word_base + bit;
                row[written] =
                    PreparedNeighbor(((neighbor as u32) << 3) | u32::from(MASK_INTERFERES));
                written += 1;
                bits &= bits - 1;
            }
        }
        written
    }

    fn merge_window(&mut self, row: &mut [PreparedNeighbor], base: usize) -> usize {
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            for word in &mut self.words {
                word.epoch = 0;
            }
            self.epoch = 1;
        }
        // Each word claims at most one slot in this row's bump buffer.
        // Only write `slot.masks[bit]` on occupied bits to avoid 64-byte zeroing per word.
        let mut offset = 0;
        for edge in row.iter() {
            let neighbor = edge.neighbor() as usize - base;
            let word = neighbor / 64;
            let bit = neighbor % 64;
            let bit_mask = 1u64 << bit;
            let mask = (edge.0 & 7) as u8;
            let slot = &mut self.words[word];
            if slot.epoch != self.epoch {
                slot.epoch = self.epoch;
                slot.occupied = bit_mask;
                slot.masks[bit] = mask;
                self.touched_words[offset] = word;
                offset += 1;
            } else if (slot.occupied & bit_mask) == 0 {
                slot.occupied |= bit_mask;
                slot.masks[bit] = mask;
            } else {
                slot.masks[bit] |= mask;
            }
        }

        let touched = &mut self.touched_words[..offset];
        if touched.len() > 1 && !touched.is_sorted() {
            touched.sort_unstable();
        }
        let mut written = 0;
        for &word in touched.iter() {
            let slot = &self.words[word];
            let mut bits = slot.occupied;
            let word_base = base + word * 64;
            while bits != 0 {
                let bit = bits.trailing_zeros() as usize;
                let neighbor = word_base + bit;
                row[written] =
                    PreparedNeighbor(((neighbor as u32) << 3) | u32::from(slot.masks[bit]));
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
        domains: &[AllocationDomain],
        domain_of: &[u32],
        ranges: &FunctionLiveRanges,
        physical: &ValidatedPhysicalRegisterModel,
        affinities: &PreparedAffinities,
    ) -> Result<Self, RegisterHomeError> {
        let mut prepared = Self::default();
        let mut scratch = PreparedConflictsScratch::default();
        prepared.reset(
            function,
            domains,
            domain_of,
            ranges,
            InterferenceView::published(&ranges.interference),
            physical,
            affinities,
            &mut scratch,
        )?;
        Ok(prepared)
    }

    pub(crate) fn reset(
        &mut self,
        function: usize,
        domains: &[AllocationDomain],
        domain_of: &[u32],
        ranges: &FunctionLiveRanges,
        interference: InterferenceView<'_>,
        physical: &ValidatedPhysicalRegisterModel,
        affinities: &PreparedAffinities,
        scratch: &mut PreparedConflictsScratch,
    ) -> Result<(), RegisterHomeError> {
        let lookup = |id: VirtualRegisterId| -> Option<usize> {
            domain_of
                .get(id.0 as usize)
                .copied()
                .filter(|&domain_index| domain_index != u32::MAX)
                .map(|domain_index| domain_index as usize)
        };
        let domain_count = domains.len();
        assert!(
            domain_count < (1 << 29),
            "domain count exceeds 29-bit packed neighbor index"
        );
        // Build counts directly in the output. Before the affinity pass,
        // affinity_start is a dirty-row flag and affinity_end is zero.
        self.domains.clear();
        self.domains
            .resize(domain_count, DomainConflictRange::default());
        for (lower, higher_ids) in interference.runs() {
            let Some(left) = lookup(lower) else {
                continue;
            };
            let mut left_degree = 0u32;
            for higher in higher_ids {
                if let Some(right) = lookup(higher)
                    && left != right
                {
                    left_degree += 1;
                    self.domains[right].end += 1;
                }
            }
            self.domains[left].end += left_degree;
        }
        for early_clobber in &ranges.early_clobbers {
            let Some(definition) = lookup(early_clobber.def_virtual_register) else {
                continue;
            };
            for used in &early_clobber.uses {
                if let Some(used_domain) = lookup(used.virtual_register)
                    && definition != used_domain
                {
                    self.domains[definition].end += 1;
                    self.domains[used_domain].end += 1;
                }
            }
        }
        let mut total_entries = 0u32;
        for range in &mut self.domains {
            let start = total_entries;
            total_entries += range.end;
            range.start = start;
            range.end = start;
        }
        // The fill pass overwrites every active slot within each domain's `start..end`.
        // Keep high-water initialized length across functions to avoid zero-fill on reuse.
        if self.entries.len() < total_entries as usize {
            self.entries
                .resize(total_entries as usize, PreparedNeighbor::default());
        }
        let mut neighbors_strictly_sorted = ranges.early_clobbers.is_empty()
            && domains.iter().all(|domain| domain.extra_members.is_empty())
            && domains
                .windows(2)
                .all(|pair| pair[0].leader() < pair[1].leader());
        let mut any_row_unsorted = false;
        let mut prev_lower: Option<VirtualRegisterId> = None;
        let entries = &mut self.entries;
        for (lower, higher_ids) in interference.runs() {
            if neighbors_strictly_sorted && prev_lower.is_some_and(|prev| lower <= prev) {
                neighbors_strictly_sorted = false;
            }
            prev_lower = Some(lower);
            let Some(left) = lookup(lower) else {
                continue;
            };
            let left_entry = PreparedNeighbor(((left as u32) << 3) | u32::from(MASK_INTERFERES));
            let mut l_pos = self.domains[left].end as usize;
            let l_start = self.domains[left].start as usize;
            let mut prev_higher = lower;
            if neighbors_strictly_sorted {
                for higher in higher_ids {
                    if higher <= prev_higher {
                        neighbors_strictly_sorted = false;
                        if let Some(right) = lookup(higher)
                            && left != right
                        {
                            if l_pos > l_start && entries[l_pos - 1].neighbor() >= right as u32 {
                                self.domains[left].affinity_start = 1;
                                any_row_unsorted = true;
                            }
                            entries[l_pos] = PreparedNeighbor(
                                ((right as u32) << 3) | u32::from(MASK_INTERFERES),
                            );
                            l_pos += 1;
                            let right_range = &mut self.domains[right];
                            let r_pos = right_range.end as usize;
                            if r_pos > right_range.start as usize
                                && entries[r_pos - 1].neighbor() >= left as u32
                            {
                                right_range.affinity_start = 1;
                                any_row_unsorted = true;
                            }
                            entries[r_pos] = left_entry;
                            right_range.end = (r_pos + 1) as u32;
                        }
                        prev_higher = higher;
                        continue;
                    }
                    prev_higher = higher;
                    let Some(right) = lookup(higher) else {
                        continue;
                    };
                    if left == right {
                        continue;
                    }
                    entries[l_pos] =
                        PreparedNeighbor(((right as u32) << 3) | u32::from(MASK_INTERFERES));
                    l_pos += 1;
                    let right_range = &mut self.domains[right];
                    let r_pos = right_range.end as usize;
                    entries[r_pos] = left_entry;
                    right_range.end = (r_pos + 1) as u32;
                }
            } else {
                for higher in higher_ids {
                    let Some(right) = lookup(higher) else {
                        continue;
                    };
                    if left == right {
                        continue;
                    }
                    if l_pos > l_start && entries[l_pos - 1].neighbor() >= right as u32 {
                        self.domains[left].affinity_start = 1;
                        any_row_unsorted = true;
                    }
                    entries[l_pos] =
                        PreparedNeighbor(((right as u32) << 3) | u32::from(MASK_INTERFERES));
                    l_pos += 1;
                    let right_range = &mut self.domains[right];
                    let r_pos = right_range.end as usize;
                    if r_pos > right_range.start as usize
                        && entries[r_pos - 1].neighbor() >= left as u32
                    {
                        right_range.affinity_start = 1;
                        any_row_unsorted = true;
                    }
                    entries[r_pos] = left_entry;
                    right_range.end = (r_pos + 1) as u32;
                }
            }
            self.domains[left].end = l_pos as u32;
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
                let def_range = &mut self.domains[definition];
                let d_pos = def_range.end as usize;
                if d_pos > def_range.start as usize
                    && self.entries[d_pos - 1].neighbor() >= used_domain as u32
                {
                    def_range.affinity_start = 1;
                    any_row_unsorted = true;
                }
                self.entries[d_pos] = PreparedNeighbor::new(
                    used_domain as u32,
                    DomainPair {
                        interferes: false,
                        left_defines: true,
                        right_defines: false,
                    },
                );
                def_range.end = (d_pos + 1) as u32;
                let used_range = &mut self.domains[used_domain];
                let u_pos = used_range.end as usize;
                if u_pos > used_range.start as usize
                    && self.entries[u_pos - 1].neighbor() >= definition as u32
                {
                    used_range.affinity_start = 1;
                    any_row_unsorted = true;
                }
                self.entries[u_pos] = PreparedNeighbor::new(
                    definition as u32,
                    DomainPair {
                        interferes: false,
                        left_defines: false,
                        right_defines: true,
                    },
                );
                used_range.end = (u_pos + 1) as u32;
            }
        }
        if any_row_unsorted {
            for domain_range in &mut self.domains {
                if std::mem::take(&mut domain_range.affinity_start) == 0 {
                    continue;
                }
                let start = domain_range.start as usize;
                let end = domain_range.end as usize;
                let len = end - start;
                if len <= 1 {
                    continue;
                }
                let row = &mut self.entries[start..end];
                let new_len = if len <= 32 {
                    row.sort_unstable();
                    let mut kept = 0usize;
                    for row_index in 1..len {
                        if row[kept].neighbor() == row[row_index].neighbor() {
                            let duplicate = row[row_index];
                            row[kept].merge(duplicate);
                        } else {
                            kept += 1;
                            if kept != row_index {
                                row[kept] = row[row_index];
                            }
                        }
                    }
                    kept + 1
                } else {
                    let relations = scratch
                        .relations
                        .get_or_insert_with(|| NeighborRelations::new(domain_count));
                    relations.ensure_capacity(domain_count);
                    relations.merge_sorted(row, ranges.early_clobbers.is_empty())
                };
                domain_range.end = (start + new_len) as u32;
            }
        }
        let model = physical.model();
        let view_count = model.views.len();
        let cached_shared = if self.cached_physical_id == Some(physical.identity())
            && let ConflictMasks::Shared(existing) = &self.conflict_masks
        {
            Some(Arc::clone(existing))
        } else {
            CachedPhysicalConflicts::for_model(physical)
        };
        let (
            physical_counts,
            max_any_physical_conflicts,
            uniform_physical_conflicts,
            physical_matrix,
            conflict_masks,
        ) = if let Some(cached) = cached_shared {
            let mut used_views_mask = RegisterMask::EMPTY;
            for domain in domains {
                let class_idx = usize::from(domain.class.0);
                let valid_mask = cached
                    .class_masks
                    .get(class_idx)
                    .copied()
                    .unwrap_or_default();
                if domain.candidates.is_empty() {
                    let invalid = domain.candidates_mask & !valid_mask;
                    if invalid != RegisterMask::EMPTY {
                        return Err(RegisterHomeError::UnknownOrIncompatibleView {
                            function,
                            register: domain.leader().0,
                            view: invalid.trailing_zeros() as u16,
                        });
                    }
                    used_views_mask |= domain.candidates_mask;
                } else {
                    for candidate in &domain.candidates {
                        let bit = usize::from(candidate.0);
                        if !valid_mask.contains(bit) {
                            return Err(RegisterHomeError::UnknownOrIncompatibleView {
                                function,
                                register: domain.leader().0,
                                view: candidate.0,
                            });
                        }
                        used_views_mask.set(bit);
                    }
                }
            }
            let mut counts = [0u16; RegisterMask::CAPACITY];
            let mut max_any = 0usize;
            let mut first_used_count = None::<usize>;
            let mut uniform = true;
            for view_index in used_views_mask.iter_ones().map(usize::from) {
                let conflict_count =
                    (cached.views[view_index].any_conflict & used_views_mask).count_ones() as u16;
                counts[view_index] = conflict_count;
                let c_usize = conflict_count as usize;
                max_any = max_any.max(c_usize);
                if let Some(first) = first_used_count {
                    if c_usize != first {
                        uniform = false;
                    }
                } else {
                    first_used_count = Some(c_usize);
                }
            }
            (
                PhysicalCounts::Compact(counts),
                max_any,
                uniform,
                Vec::new(),
                ConflictMasks::Shared(cached),
            )
        } else {
            let mut used_views = vec![false; view_count];
            let all_domains_inline = view_count <= RegisterMask::CAPACITY
                || domains.iter().all(|domain| domain.candidates.is_empty());
            let dense_view_ids = all_domains_inline
                && model
                    .views
                    .iter()
                    .enumerate()
                    .all(|(view_index, view)| usize::from(view.id.0) == view_index);
            if dense_view_ids {
                let max_class = model
                    .views
                    .iter()
                    .map(|view| usize::from(view.class.0))
                    .max()
                    .unwrap_or(0);
                let mut class_masks = vec![RegisterMask::EMPTY; max_class + 1];
                for (view_index, view) in
                    model.views.iter().enumerate().take(RegisterMask::CAPACITY)
                {
                    class_masks[usize::from(view.class.0)].set(view_index);
                }
                let mut used_views_mask = RegisterMask::EMPTY;
                for domain in domains {
                    let class_idx = usize::from(domain.class.0);
                    let valid_mask = class_masks.get(class_idx).copied().unwrap_or_default();
                    if domain.candidates.is_empty() {
                        let invalid = domain.candidates_mask & !valid_mask;
                        if invalid != RegisterMask::EMPTY {
                            return Err(RegisterHomeError::UnknownOrIncompatibleView {
                                function,
                                register: domain.leader().0,
                                view: invalid.trailing_zeros() as u16,
                            });
                        }
                        used_views_mask |= domain.candidates_mask;
                    } else {
                        for candidate in &domain.candidates {
                            let bit = usize::from(candidate.0);
                            if !valid_mask.contains(bit) {
                                return Err(RegisterHomeError::UnknownOrIncompatibleView {
                                    function,
                                    register: domain.leader().0,
                                    view: candidate.0,
                                });
                            }
                            used_views_mask.set(bit);
                        }
                    }
                }
                for (view_index, slot) in used_views
                    .iter_mut()
                    .enumerate()
                    .take(RegisterMask::CAPACITY)
                {
                    *slot = used_views_mask.contains(view_index);
                }
            } else {
                for domain in domains {
                    if domain.candidates.is_empty() {
                        for bit in domain.candidates_mask.iter_ones() {
                            let view = model
                                .views
                                .get(usize::from(bit))
                                .filter(|view| view.class == domain.class)
                                .ok_or(RegisterHomeError::UnknownOrIncompatibleView {
                                    function,
                                    register: domain.leader().0,
                                    view: bit,
                                })?;
                            used_views[usize::from(view.id.0)] = true;
                        }
                    } else {
                        for candidate in &domain.candidates {
                            let view = model
                                .views
                                .get(usize::from(candidate.0))
                                .filter(|view| view.class == domain.class)
                                .ok_or(RegisterHomeError::UnknownOrIncompatibleView {
                                    function,
                                    register: domain.leader().0,
                                    view: candidate.0,
                                })?;
                            used_views[usize::from(view.id.0)] = true;
                        }
                    }
                }
            }
            let mut physical_counts = vec![0u16; view_count];
            let use_conflict_masks = all_domains_inline
                && used_views
                    .iter()
                    .enumerate()
                    .all(|(view_index, &used)| !used || view_index < RegisterMask::CAPACITY);
            let mut physical_matrix = if use_conflict_masks {
                Vec::new()
            } else {
                vec![0u8; view_count * view_count]
            };
            let mut conflict_masks = if use_conflict_masks {
                vec![[RegisterMask::EMPTY; 8]; view_count.min(RegisterMask::CAPACITY)]
            } else {
                Vec::new()
            };
            let can_use_unit_masks = model.views.iter().all(|view| {
                let view_index = usize::from(view.id.0);
                !used_views.get(view_index).copied().unwrap_or(false)
                    || view
                        .units
                        .iter()
                        .chain(&view.write_units)
                        .all(|unit| usize::from(unit.0) < RegisterMask::CAPACITY)
            });
            let mut record_pair = |left_idx: usize, right_idx: usize, mask: u8| -> bool {
                if mask == 0 {
                    return false;
                }
                if use_conflict_masks {
                    let bit = RegisterMask::bit(left_idx);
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
                let mut view_masks = vec![
                    (
                        RegisterMask::EMPTY,
                        RegisterMask::EMPTY,
                        RegisterMask::EMPTY
                    );
                    view_count
                ];
                let mut active_indices = Vec::with_capacity(view_count);
                for view in &model.views {
                    let view_index = usize::from(view.id.0);
                    if !used_views[view_index] {
                        continue;
                    }
                    let mut read_units = RegisterMask::EMPTY;
                    for &unit in &view.units {
                        read_units.set(usize::from(unit.0));
                    }
                    let mut write_units = RegisterMask::EMPTY;
                    for &unit in &view.write_units {
                        write_units.set(usize::from(unit.0));
                    }
                    view_masks[view_index] = (read_units, write_units, read_units | write_units);
                    active_indices.push(view_index);
                }
                if use_conflict_masks {
                    for &left_idx in &active_indices {
                        let (left_reads, left_writes, left_all) = view_masks[left_idx];
                        let left_bit = RegisterMask::bit(left_idx);
                        let mut count = 0u16;
                        for &right_idx in &active_indices {
                            let (right_reads, right_writes, right_all) = view_masks[right_idx];
                            let interferes = left_all.intersects(right_all);
                            let left_defines = left_writes.intersects(right_reads);
                            let right_defines = right_writes.intersects(left_reads);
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
                        let masks = &mut conflict_masks[right_idx];
                        let (m1, m2, m4) = (masks[1], masks[2], masks[4]);
                        masks[3] = m1 | m2;
                        masks[5] = m1 | m4;
                        masks[6] = m2 | m4;
                        masks[7] = m1 | m2 | m4;
                    }
                } else {
                    for &left_idx in &active_indices {
                        let (left_reads, left_writes, left_all) = view_masks[left_idx];
                        let mut count = 0u16;
                        for &right_idx in &active_indices {
                            let (right_reads, right_writes, right_all) = view_masks[right_idx];
                            let pair = DomainPair {
                                interferes: left_all.intersects(right_all),
                                left_defines: left_writes.intersects(right_reads),
                                right_defines: right_writes.intersects(left_reads),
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
            for (view_index, &used) in used_views.iter().enumerate() {
                if used {
                    let conflict_count = physical_counts[view_index] as usize;
                    max_any_physical_conflicts = max_any_physical_conflicts.max(conflict_count);
                    if let Some(first) = first_used_count {
                        if conflict_count != first {
                            uniform_physical_conflicts = false;
                        }
                    } else {
                        first_used_count = Some(conflict_count);
                    }
                }
            }
            let conflict_masks = if conflict_masks.is_empty() {
                ConflictMasks::Empty
            } else {
                let mut self_conflict_masks = [RegisterMask::EMPTY; 8];
                for (view_index, masks) in conflict_masks.iter().enumerate() {
                    for pair_mask in 1..8usize {
                        if masks[pair_mask].contains(view_index) {
                            self_conflict_masks[pair_mask].set(view_index);
                        }
                    }
                }
                ConflictMasks::Owned {
                    views: conflict_masks,
                    self_conflict_masks,
                }
            };
            (
                PhysicalCounts::Wide(physical_counts),
                max_any_physical_conflicts,
                uniform_physical_conflicts,
                physical_matrix,
                conflict_masks,
            )
        };
        self.affinity_entries.clear();
        // When every domain participates in a copy, filtering would
        // reproduce the same ordered conflict rows, including clobber direction.
        self.all_domains_affine = affinities.covers_all_domains();
        if !self.all_domains_affine && !affinities.is_empty() {
            // Precompute a compact L1-resident 1-bit-per-domain mask once in O(V),
            // then filter each conflict row in place order without hitting
            // `PreparedAffinities` CSR offsets on every conflict edge.
            let word_count = domain_count.div_ceil(64);
            scratch.affine_bits.clear();
            scratch.affine_bits.resize(word_count, 0u64);
            for domain_index in 0..domain_count {
                if !affinities.get_domain_affinities(domain_index).is_empty() {
                    scratch.affine_bits[domain_index >> 6] |= 1u64 << (domain_index & 63);
                }
            }
            let affine_bits = scratch.affine_bits.as_slice();
            for range in &mut self.domains {
                range.affinity_start = self.affinity_entries.len() as u32;
                let row = &self.entries[range.start as usize..range.end as usize];
                for &entry in row {
                    let neighbor = entry.neighbor() as usize;
                    if (affine_bits[neighbor >> 6] & (1u64 << (neighbor & 63))) != 0 {
                        self.affinity_entries.push(entry);
                    }
                }
                range.affinity_end = self.affinity_entries.len() as u32;
            }
        }
        self.view_count = view_count;
        self.physical_counts = physical_counts;
        self.max_any_physical_conflicts = max_any_physical_conflicts;
        self.uniform_physical_conflicts = uniform_physical_conflicts;
        self.physical_matrix = physical_matrix;
        self.cached_physical_id =
            matches!(conflict_masks, ConflictMasks::Shared(_)).then(|| physical.identity());
        self.conflict_masks = conflict_masks;
        Ok(())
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
    fn affinity_row(&self, domain: usize) -> &[PreparedNeighbor] {
        let Some(range) = self.domains.get(domain) else {
            return &[];
        };
        if self.all_domains_affine {
            return &self.entries[range.start as usize..range.end as usize];
        }
        &self.affinity_entries[range.affinity_start as usize..range.affinity_end as usize]
    }

    #[inline]
    pub(crate) fn has_affinity_neighbor(&self, domain: usize) -> bool {
        !self.affinity_row(domain).is_empty()
    }

    #[inline]
    pub(crate) fn get_affinity_neighbors_with_pair(
        &self,
        domain: usize,
    ) -> impl Iterator<Item = (usize, DomainPair)> + '_ {
        self.affinity_row(domain)
            .iter()
            .map(|&entry| (entry.neighbor() as usize, entry.pair()))
    }

    #[inline]
    pub(crate) fn degree(&self, domain: usize) -> usize {
        let range = self.domains[domain];
        (range.end - range.start) as usize
    }

    #[inline]
    pub(crate) fn conflict_mask(
        &self,
        pair: DomainPair,
        other_view: RegisterViewId,
    ) -> RegisterMask {
        self.conflict_masks.for_view(usize::from(other_view.0))[pair.to_mask() as usize]
    }

    #[inline]
    pub(crate) fn conflict_masks_for_view(&self, other_view: RegisterViewId) -> &[RegisterMask; 8] {
        self.conflict_masks.for_view(usize::from(other_view.0))
    }

    #[inline]
    pub(crate) fn self_conflict_mask(&self, pair: DomainPair) -> RegisterMask {
        self.conflict_masks
            .self_conflict_mask(pair.to_mask() as usize)
    }

    #[inline]
    fn row(&self, domain: usize) -> &[PreparedNeighbor] {
        let range = self.domains[domain];
        &self.entries[range.start as usize..range.end as usize]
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
        self.physical_counts.get(usize::from(view.0)) as usize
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
    use crate::register_mask::RegisterMask;

    #[test]
    fn x86_cached_masks_match_all_physical_aliases_and_directed_clobbers() {
        let environment = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_x64(),
        )
        .unwrap();
        let physical = environment.physical();
        let model = physical.model();
        assert!(model.views.len() > 128 && model.units.len() > 128);
        let cached = super::CachedPhysicalConflicts::for_model(physical).unwrap();
        assert!(std::sync::Arc::ptr_eq(
            &cached,
            &super::CachedPhysicalConflicts::for_model(physical).unwrap()
        ));
        for left in &model.views {
            let index = usize::from(left.id.0);
            assert!(cached.class_masks[usize::from(left.class.0)].contains(index));
            for right in &model.views {
                let conflicts = &cached.views[usize::from(right.id.0)].masks;
                assert_eq!(conflicts[1].contains(index), left.footprints_overlap(right));
                assert_eq!(
                    conflicts[2].contains(index),
                    super::definition_overwrites_use(left, right)
                );
                assert_eq!(
                    conflicts[4].contains(index),
                    super::definition_overwrites_use(right, left)
                );
                assert_eq!(
                    conflicts[7].contains(index),
                    cached.views[index]
                        .any_conflict
                        .contains(usize::from(right.id.0))
                );
            }
        }
    }

    #[test]
    fn wide_rows_preserve_all_relation_bits_across_windows_and_epoch_wrap() {
        let mut scratch = NeighborRelations::new(64);
        let mut first = [PreparedNeighbor(7)];
        scratch.merge_sorted(&mut first, false);
        scratch.epoch = u32::MAX;
        scratch.ensure_capacity(1 << 29);
        let window = NeighborRelations::WINDOW as u32;
        let mut row = Vec::new();
        for mask in [4, 1, 2] {
            for neighbor in [(1 << 29) - 1, window, window - 1, 1, 0] {
                row.push(PreparedNeighbor(
                    (neighbor << 3) | if neighbor == 0 { 1 } else { mask },
                ));
            }
        }
        let count = scratch.merge_sorted(&mut row, false);
        assert_eq!(
            row[..count].iter().map(|edge| edge.0).collect::<Vec<_>>(),
            [1, 15, ((window - 1) << 3) | 7, (window << 3) | 7, u32::MAX]
        );
        assert!(
            scratch.words.capacity() * size_of::<super::NeighborWord>()
                + scratch.touched_words.capacity() * size_of::<usize>()
                + size_of::<NeighborRelations>()
                <= 256 * 1024
        );
    }

    #[test]
    fn large_rows_merge_relations_in_domain_order_and_clear_previous_rows() {
        let mut scratch = NeighborRelations::new(1025);
        for ids in [
            &[1024u32, 64, 2, 63, 129, 127, 128, 0][..],
            &[127, 1024, 0, 65],
            &[],
        ] {
            let mut row = Vec::new();
            let mut expected: Vec<(u32, u32)> = Vec::new();
            for mask in [1u32, 2, 4] {
                for &id in ids {
                    let relation = if id % 2 == 0 { mask } else { 2 };
                    row.push(PreparedNeighbor((id << 3) | relation));
                    match expected.binary_search_by_key(&id, |&(key, _)| key) {
                        Ok(slot) => expected[slot].1 |= relation,
                        Err(slot) => expected.insert(slot, (id, relation)),
                    }
                }
            }
            let count = scratch.merge_sorted(&mut row, false);
            let actual: Vec<_> = row[..count].iter().map(|edge| edge.0).collect();
            let expected: Vec<_> = expected
                .into_iter()
                .map(|(id, mask)| (id << 3) | mask)
                .collect();
            assert_eq!(actual, expected);
        }
    }

    #[test]
    fn mixed_sorted_rows_and_affinity_neighbors_preserve_exact_directed_pairs() {
        use super::super::domain::AllocationDomain;
        use super::super::prepared_affinities::PreparedAffinities;
        use super::PreparedConflicts;
        use register_environment::baseline_target_register_environment;
        use register_homes::VirtualRegisterAllocationLegality;
        use selected_instructions::{
            CopyAffinity, EarlyClobberConstraint, EarlyClobberUse, FunctionLiveRanges,
            LiveRangePoint, LivenessPosition, SelectedBlockId, SelectedInstructionId,
            VirtualInterference, VirtualRegisterId,
        };
        use semantic_vocabulary::MachineId;
        use target::NativeTarget;

        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let view = &env.physical().model().views[0];
        let leg: Vec<_> = (0..4)
            .map(|id| VirtualRegisterAllocationLegality {
                virtual_register: VirtualRegisterId(id),
                class: view.class,
                spans: register_homes::LegalitySpanSlice::EMPTY,
                early_clobber_points: Vec::new(),
                entry_transitions: Vec::new(),
            })
            .collect();
        // Domain 0 merges v0 and v3 (creating a duplicate/out-of-order edge),
        // while domains 1 and 2 are singletons.
        let domains = vec![
            AllocationDomain {
                leader: leg[0].virtual_register,
                class: leg[0].class,
                extra_members: vec![leg[3].virtual_register],
                first_point: LiveRangePoint(0),
                candidates_mask: RegisterMask::bit(usize::from(view.id.0)),
                candidates: Vec::new(),
            },
            AllocationDomain {
                leader: leg[1].virtual_register,
                class: leg[1].class,
                extra_members: Vec::new(),
                first_point: LiveRangePoint(0),
                candidates_mask: RegisterMask::bit(usize::from(view.id.0)),
                candidates: Vec::new(),
            },
            AllocationDomain {
                leader: leg[2].virtual_register,
                class: leg[2].class,
                extra_members: Vec::new(),
                first_point: LiveRangePoint(0),
                candidates_mask: RegisterMask::bit(usize::from(view.id.0)),
                candidates: Vec::new(),
            },
        ];
        let domain_of = vec![0u32, 1, 2, 0];
        let ranges = FunctionLiveRanges {
            machine: MachineId::new(1).unwrap(),
            block_domains: Default::default(),
            virtual_occurrences: Box::new([]),
            virtual_fixed_constraints: Box::new([]),
            virtual_fragments: Box::new([]),
            virtual_edge_connectors: Box::new([]),
            arch_actions: Box::new([]),
            arch_fragments: Box::new([]),
            arch_edge_connectors: Box::new([]),
            virtual_registers: Vec::new(),
            architectural_units: Vec::new(),
            interference: vec![
                VirtualInterference {
                    lower: VirtualRegisterId(0),
                    higher: VirtualRegisterId(2),
                },
                VirtualInterference {
                    lower: VirtualRegisterId(1),
                    higher: VirtualRegisterId(3),
                },
                VirtualInterference {
                    lower: VirtualRegisterId(2),
                    higher: VirtualRegisterId(3),
                },
            ]
            .into(),
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities: vec![CopyAffinity {
                block: SelectedBlockId(0),
                instruction: SelectedInstructionId(0),
                source: VirtualRegisterId(1),
                destination: VirtualRegisterId(2),
            }],
            consecutive_tuples: Vec::new(),
            early_clobbers: vec![EarlyClobberConstraint {
                block: SelectedBlockId(0),
                position: LivenessPosition(1),
                instruction: SelectedInstructionId(1),
                early_point: LiveRangePoint(1),
                def_operand: 0,
                def_virtual_register: VirtualRegisterId(0),
                def_class: view.class,
                def_point: LiveRangePoint(2),
                uses: vec![EarlyClobberUse {
                    operand: 1,
                    virtual_register: VirtualRegisterId(1),
                    class: view.class,
                }],
            }],
        };
        let affinities =
            PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
        let conflicts = PreparedConflicts::new(
            0,
            &domains,
            &domain_of,
            &ranges,
            env.physical(),
            &affinities,
        )
        .unwrap();

        // Domain 0 defines against domain 1 (early clobber) and interferes with both 1 and 2.
        let first_domain_conflicts: Vec<_> = conflicts
            .get_constrained_neighbors_with_pair(0)
            .map(|(neighbor, pair)| {
                (
                    neighbor,
                    pair.interferes,
                    pair.left_defines,
                    pair.right_defines,
                )
            })
            .collect();
        assert_eq!(
            first_domain_conflicts,
            vec![(1, true, true, false), (2, true, false, false)]
        );

        // Domain 1 sees domain 0 as right_defines + interferes, and neither 0 nor 2 has an
        // affinity edge back to domain 1 except domain 2 is not constrained with domain 1.
        let second_domain_conflicts: Vec<_> = conflicts
            .get_constrained_neighbors_with_pair(1)
            .map(|(neighbor, pair)| {
                (
                    neighbor,
                    pair.interferes,
                    pair.left_defines,
                    pair.right_defines,
                )
            })
            .collect();
        assert_eq!(second_domain_conflicts, vec![(0, true, false, true)]);

        // Affinity neighbors of domain 0 must match domains 1 and 2 with exact directed flags.
        let aff0: Vec<_> = conflicts
            .get_affinity_neighbors_with_pair(0)
            .map(|(neighbor, pair)| {
                (
                    neighbor,
                    pair.interferes,
                    pair.left_defines,
                    pair.right_defines,
                )
            })
            .collect();
        assert_eq!(aff0, vec![(1, true, true, false), (2, true, false, false)]);
        assert!(!conflicts.has_affinity_neighbor(1));
        assert!(!conflicts.has_affinity_neighbor(2));
    }
}
