// Detects exact fixed-array index equivalence classes in `0..64` so `reference_ends` computes one representative lifetime per symmetric group and transposes its locations.

#[cfg(test)]
use crate::descriptor_lifetimes::DescriptorFlowStep;
use crate::descriptor_lifetimes::{
    DescriptorContentsStep, DescriptorFlowBinding, DescriptorFlowSource, DescriptorLocation,
    DescriptorPathSegment, DescriptorPosition,
};
#[cfg(test)]
use crate::descriptor_results::FlatIdMap;
use arena::BuildIndexHasher;
use std::hash::{BuildHasher, Hash};
use terminal_psi::StructuralAccess;

pub(crate) type FlatLocationMap = Vec<(DescriptorPosition, Vec<DescriptorLocation>)>;

struct MaskAccumulator<K> {
    entries: Vec<(K, u64)>,
}

impl<K: Ord> MaskAccumulator<K> {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    fn clear(&mut self) {
        self.entries.clear();
    }

    fn record(&mut self, key: K, bit: u64) {
        self.entries.push((key, bit));
    }

    fn flush(&mut self, mut on_mask: impl FnMut(u64)) {
        if self.entries.is_empty() {
            return;
        }
        if self.entries.len() == 1 {
            on_mask(self.entries[0].1);
            return;
        }
        if !self.entries.windows(2).all(|pair| pair[0].0 <= pair[1].0) {
            self.entries
                .sort_unstable_by(|left, right| left.0.cmp(&right.0));
        }
        let mut current = 0;
        let mut combined = self.entries[0].1;
        for entry_index in 1..self.entries.len() {
            if self.entries[entry_index].0 == self.entries[current].0 {
                combined |= self.entries[entry_index].1;
            } else {
                on_mask(combined);
                current = entry_index;
                combined = self.entries[entry_index].1;
            }
        }
        on_mask(combined);
    }
}

type SingleMasks = MaskAccumulator<DescriptorLocation>;
type PairMasks = MaskAccumulator<(DescriptorLocation, DescriptorLocation, u8)>;

/// Small flat open-addressed linear-probing table mapping keys to dense group
/// indices, caching 64-bit hashes so growth never re-hashes and hits avoid
/// allocating owned keys.
struct FlatGroupIndex<K> {
    slots: Vec<Option<(u64, K, usize)>>, // Power-of-two linear-probing table storing `(cached_hash, key, group_index)`.
    len: usize, // Occupied count; grows at 70% load (`(len + 1) * 10 >= slots.len() * 7`).
}

impl<K> FlatGroupIndex<K> {
    fn new() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
        }
    }

    fn hash_query<Q: Hash + ?Sized>(query: &Q) -> u64 {
        BuildIndexHasher.hash_one(query)
    }

    fn get_or_insert_with(
        &mut self,
        hash: u64,
        matches: impl Fn(&K) -> bool,
        make_key: impl FnOnce() -> K,
        new_value: usize,
    ) -> (usize, bool) {
        if !self.slots.is_empty() {
            let mask = self.slots.len() - 1;
            let mut slot_index = (hash as usize) & mask;
            while let Some((existing_hash, existing_key, value)) = &self.slots[slot_index] {
                if *existing_hash == hash && matches(existing_key) {
                    return (*value, false);
                }
                slot_index = (slot_index + 1) & mask;
            }
            if (self.len + 1) * 10 < self.slots.len() * 7 {
                self.slots[slot_index] = Some((hash, make_key(), new_value));
                self.len += 1;
                return (new_value, true);
            }
        }
        self.grow();
        let mask = self.slots.len() - 1;
        let mut slot_index = (hash as usize) & mask;
        while self.slots[slot_index].is_some() {
            slot_index = (slot_index + 1) & mask;
        }
        self.slots[slot_index] = Some((hash, make_key(), new_value));
        self.len += 1;
        (new_value, true)
    }

    fn grow(&mut self) {
        let new_capacity = (self.slots.len() * 2).max(8);
        let mut next: Vec<Option<(u64, K, usize)>> = Vec::with_capacity(new_capacity);
        next.resize_with(new_capacity, || None);
        let mask = new_capacity - 1;
        for entry in self.slots.drain(..).flatten() {
            let mut slot_index = (entry.0 as usize) & mask;
            while next[slot_index].is_some() {
                slot_index = (slot_index + 1) & mask;
            }
            next[slot_index] = Some(entry);
        }
        self.slots = next;
    }
}

pub(crate) struct FixedIndexSymmetry {
    /// Disjoint non-empty bitmasks partitioning `0..64` in `classes[..class_count]`.
    classes: [u64; 64],
    class_count: usize,
    /// Class index for each index `0..64`.
    class_of: [u8; 64],
    /// Indices `< 64` that appear in any `flow` or `contents` location or range.
    touched_small: u64,
    /// Sorted unique indices `>= 64` that appear explicitly in `flow` or `contents`.
    touched_large: Vec<u64>,
    /// Conservative flag when a `FixedRange` reaches `>= 64`.
    touched_large_range: bool,
}

enum SegmentsScan {
    Zero,
    One { index: u8, offset: usize },
    Complex,
}

impl FixedIndexSymmetry {
    pub(crate) fn collect(
        flow: &impl crate::descriptor_lifetimes::DescriptorSteps,
        contents: &[(DescriptorPosition, DescriptorLocation)],
    ) -> Self {
        let mut classes = [0u64; 64];
        classes[0] = !0u64;
        let mut this = Self {
            classes,
            class_count: 1,
            class_of: [0; 64],
            touched_small: 0,
            touched_large: Vec::new(),
            touched_large_range: false,
        };
        let mut single_masks = SingleMasks::new();
        let mut pair_masks = PairMasks::new();

        for (_, step) in flow.iter() {
            this.record_single_iter(step.observed_inputs(), &mut single_masks);
            this.record_single_slice(&step.definitions, &mut single_masks);
            this.record_pair_slice(&step.derivations, 0, &mut pair_masks);
            this.record_pair_slice(&step.authority_derivations, 0, &mut pair_masks);
            this.record_single_slice(&step.invocation_addresses, &mut single_masks);
            for edge in &step.successors {
                this.record_single_slice(&edge.parameters, &mut single_masks);
                this.record_single_slice(&edge.definitions, &mut single_masks);
                for (_, effect) in &edge.effects {
                    this.record_single_iter(effect.observed_inputs(), &mut single_masks);
                    this.record_single_slice(&effect.definitions, &mut single_masks);
                    this.record_pair_slice(&effect.derivations, 0, &mut pair_masks);
                    this.record_pair_slice(&effect.authority_derivations, 0, &mut pair_masks);
                    this.record_single_slice(&effect.invocation_addresses, &mut single_masks);
                }
                this.record_bindings(&edge.bindings, &mut pair_masks);
            }
        }

        let mut cursor = 0;
        while cursor < contents.len() {
            let at = contents[cursor].0;
            let mut end = cursor + 1;
            while end < contents.len() && contents[end].0 == at {
                end += 1;
            }
            this.record_single_iter(
                contents[cursor..end].iter().map(|(_, loc)| loc),
                &mut single_masks,
            );
            cursor = end;
        }

        if this.touched_large.len() > 1
            && !this.touched_large.windows(2).all(|pair| pair[0] < pair[1])
        {
            this.touched_large.sort_unstable();
            this.touched_large.dedup();
        }
        for (class_id, &mask) in this.classes[..this.class_count].iter().enumerate() {
            let mut bits = mask;
            while bits != 0 {
                let bit_index = bits.trailing_zeros() as usize;
                this.class_of[bit_index] = class_id as u8;
                bits &= bits - 1;
            }
        }
        this
    }

    #[inline]
    fn all_singletons(&self) -> bool {
        self.class_count == 64
    }

    #[inline]
    pub(crate) fn is_touched(&self, index: u64) -> bool {
        if index < 64 {
            (self.touched_small & (1u64 << index)) != 0
        } else {
            self.touched_large_range || self.touched_large.binary_search(&index).is_ok()
        }
    }

    #[inline]
    pub(crate) fn class_id(&self, index: u64) -> Option<u8> {
        (index < 64).then(|| self.class_of[index as usize])
    }

    #[inline]
    pub(crate) fn class_size(&self, index: u64) -> u32 {
        if index < 64 {
            self.classes[self.class_of[index as usize] as usize].count_ones()
        } else {
            1
        }
    }

    fn refine_mask(&mut self, mask: u64) {
        if mask == 0 || mask == !0u64 || self.all_singletons() {
            return;
        }
        let existing = self.class_count;
        for class_index in 0..existing {
            let class = self.classes[class_index];
            if class.count_ones() <= 1 {
                continue;
            }
            let inside = class & mask;
            if inside != 0 && inside != class {
                self.classes[class_index] = inside;
                self.classes[self.class_count] = class & !mask;
                self.class_count += 1;
            }
        }
    }

    fn split_singletons(&mut self, mask: u64) {
        if mask == 0 || self.all_singletons() {
            return;
        }
        let existing = self.class_count;
        for class_index in 0..existing {
            let class = self.classes[class_index];
            if class.count_ones() <= 1 {
                continue;
            }
            let mut singletons = class & mask;
            if singletons == 0 {
                continue;
            }
            let remainder = class & !mask;
            if remainder != 0 {
                self.classes[class_index] = remainder;
            } else {
                let first_bit = singletons.isolate_lowest_one();
                self.classes[class_index] = first_bit;
                singletons ^= first_bit;
            }
            while singletons != 0 {
                let bit = singletons.isolate_lowest_one();
                self.classes[self.class_count] = bit;
                self.class_count += 1;
                singletons ^= bit;
            }
        }
    }

    fn record_touched_and_scan(&mut self, segments: &[DescriptorPathSegment]) -> SegmentsScan {
        let mut count = 0usize;
        let mut single_index = 0u8;
        let mut single_offset = 0usize;
        let mut small_mask = 0u64;
        let mut has_range = false;

        for (offset, segment) in segments.iter().enumerate() {
            match *segment {
                DescriptorPathSegment::FixedIndex(index) => {
                    if index < 64 {
                        let bit = 1u64 << index;
                        self.touched_small |= bit;
                        small_mask |= bit;
                        if count == 0 {
                            single_index = index as u8;
                            single_offset = offset;
                        }
                    } else {
                        self.touched_large.push(index);
                        count = 2;
                    }
                    count += 1;
                }
                DescriptorPathSegment::FixedRange { start, end } => {
                    has_range = true;
                    let mask = range_mask(start, end);
                    self.touched_small |= mask;
                    if end > 64 {
                        self.touched_large_range = true;
                    }
                    self.refine_mask(mask);
                }
                DescriptorPathSegment::Field(_)
                | DescriptorPathSegment::Case(_)
                | DescriptorPathSegment::RuntimeIndex { .. }
                | DescriptorPathSegment::Extent
                | DescriptorPathSegment::RepresentationView { .. }
                | DescriptorPathSegment::Referent
                | DescriptorPathSegment::AnyElement
                | DescriptorPathSegment::UnknownContents => {}
            }
        }

        if count == 0 {
            SegmentsScan::Zero
        } else if count == 1 && !has_range {
            SegmentsScan::One {
                index: single_index,
                offset: single_offset,
            }
        } else {
            self.split_singletons(small_mask);
            SegmentsScan::Complex
        }
    }

    fn split_all_indices(&mut self, segments: &[DescriptorPathSegment]) {
        let mut small_mask = 0u64;
        for segment in segments {
            match *segment {
                DescriptorPathSegment::FixedIndex(index) => {
                    if index < 64 {
                        let bit = 1u64 << index;
                        self.touched_small |= bit;
                        small_mask |= bit;
                    } else {
                        self.touched_large.push(index);
                    }
                }
                DescriptorPathSegment::FixedRange { start, end } => {
                    let mask = range_mask(start, end);
                    self.touched_small |= mask;
                    if end > 64 {
                        self.touched_large_range = true;
                    }
                    self.refine_mask(mask);
                }
                DescriptorPathSegment::Field(_)
                | DescriptorPathSegment::Case(_)
                | DescriptorPathSegment::RuntimeIndex { .. }
                | DescriptorPathSegment::Extent
                | DescriptorPathSegment::RepresentationView { .. }
                | DescriptorPathSegment::Referent
                | DescriptorPathSegment::AnyElement
                | DescriptorPathSegment::UnknownContents => {}
            }
        }
        self.split_singletons(small_mask);
    }

    fn record_single_slice(&mut self, locs: &[DescriptorLocation], masks: &mut SingleMasks) {
        if locs.is_empty() {
            return;
        }
        self.record_single_iter(locs.iter(), masks);
    }

    fn record_single_iter<'a>(
        &mut self,
        locs: impl IntoIterator<Item = &'a DescriptorLocation>,
        masks: &mut SingleMasks,
    ) {
        masks.clear();
        for loc in locs {
            match self.record_touched_and_scan(&loc.path) {
                SegmentsScan::Zero | SegmentsScan::Complex => {}
                SegmentsScan::One { index, offset } => {
                    if !self.all_singletons() {
                        let key = wildcard_location(loc, offset);
                        masks.record(key, 1u64 << index);
                    }
                }
            }
        }
        masks.flush(|mask| self.refine_mask(mask));
    }

    fn record_pair_slice(
        &mut self,
        pairs: &[(DescriptorLocation, DescriptorLocation)],
        tag: u8,
        masks: &mut PairMasks,
    ) {
        if pairs.is_empty() {
            return;
        }
        masks.clear();
        for (source, destination) in pairs {
            self.record_pair(source, destination, tag, masks);
        }
        masks.flush(|mask| self.refine_mask(mask));
    }

    fn record_pair(
        &mut self,
        source: &DescriptorLocation,
        destination: &DescriptorLocation,
        tag: u8,
        masks: &mut PairMasks,
    ) {
        let source_scan = self.record_touched_and_scan(&source.path);
        let destination_scan = self.record_touched_and_scan(&destination.path);
        if self.all_singletons() {
            return;
        }
        match (source_scan, destination_scan) {
            (SegmentsScan::Zero, SegmentsScan::Zero) => {}
            (SegmentsScan::One { index, offset }, SegmentsScan::Zero) => {
                let key = (wildcard_location(source, offset), destination.clone(), tag);
                masks.record(key, 1u64 << index);
            }
            (SegmentsScan::Zero, SegmentsScan::One { index, offset }) => {
                let key = (source.clone(), wildcard_location(destination, offset), tag);
                masks.record(key, 1u64 << index);
            }
            (
                SegmentsScan::One {
                    index: source_index,
                    offset: source_offset,
                },
                SegmentsScan::One {
                    index: destination_index,
                    offset: destination_offset,
                },
            ) => {
                if source_index == destination_index {
                    let key = (
                        wildcard_location(source, source_offset),
                        wildcard_location(destination, destination_offset),
                        tag,
                    );
                    masks.record(key, 1u64 << source_index);
                } else {
                    self.split_singletons((1u64 << source_index) | (1u64 << destination_index));
                }
            }
            (SegmentsScan::One { index, .. }, SegmentsScan::Complex)
            | (SegmentsScan::Complex, SegmentsScan::One { index, .. }) => {
                self.split_singletons(1u64 << index);
            }
            (SegmentsScan::Zero, SegmentsScan::Complex)
            | (SegmentsScan::Complex, SegmentsScan::Zero)
            | (SegmentsScan::Complex, SegmentsScan::Complex) => {}
        }
    }

    fn record_bindings(&mut self, bindings: &[DescriptorFlowBinding], masks: &mut PairMasks) {
        if bindings.is_empty() {
            return;
        }
        masks.clear();
        for binding in bindings {
            let src_obs = binding.source.observation();
            if let Some((captured, _)) = &binding.captured_storage {
                self.split_all_indices(&captured.path);
                self.split_all_indices(&binding.parameter.path);
                self.split_all_indices(&src_obs.path);
                if let DescriptorFlowSource::Contents(query) = &binding.source {
                    self.split_contents_query(query);
                }
                continue;
            }
            if let DescriptorFlowSource::Contents(query) = &binding.source {
                self.split_contents_query(query);
                self.split_all_indices(&binding.parameter.path);
                self.split_all_indices(&src_obs.path);
                continue;
            }
            let tag = binding_tag(binding);
            self.record_pair(&src_obs, &binding.parameter, tag, masks);
        }
        masks.flush(|mask| self.refine_mask(mask));
    }

    fn split_contents_query(
        &mut self,
        query: &crate::descriptor_lifetimes::DescriptorContentsQuery,
    ) {
        let mut small_mask = 0u64;
        for step in &query.steps {
            let DescriptorContentsStep::Address(segment) = step else {
                continue;
            };
            match *segment {
                DescriptorPathSegment::FixedIndex(index) => {
                    if index < 64 {
                        let bit = 1u64 << index;
                        self.touched_small |= bit;
                        small_mask |= bit;
                    } else {
                        self.touched_large.push(index);
                    }
                }
                DescriptorPathSegment::FixedRange { start, end } => {
                    let mask = range_mask(start, end);
                    self.touched_small |= mask;
                    if end > 64 {
                        self.touched_large_range = true;
                    }
                    self.refine_mask(mask);
                }
                DescriptorPathSegment::Field(_)
                | DescriptorPathSegment::Case(_)
                | DescriptorPathSegment::RuntimeIndex { .. }
                | DescriptorPathSegment::Extent
                | DescriptorPathSegment::RepresentationView { .. }
                | DescriptorPathSegment::Referent
                | DescriptorPathSegment::AnyElement
                | DescriptorPathSegment::UnknownContents => {}
            }
        }
        self.split_singletons(small_mask);
    }
}

#[inline]
fn range_mask(start: u64, end: u64) -> u64 {
    let low = start.min(64);
    let high = end.min(64);
    if low >= high {
        return 0;
    }
    let width = high - low;
    let bits = if width == 64 {
        !0u64
    } else {
        (1u64 << width) - 1
    };
    bits << low
}

#[inline]
fn access_bits(access: StructuralAccess) -> u8 {
    match access {
        StructuralAccess::Owned => 0,
        StructuralAccess::SharedBorrow => 1,
        StructuralAccess::MutableBorrow => 2,
        StructuralAccess::WriteOnlyBorrow => 3,
    }
}

#[inline]
fn binding_tag(binding: &DescriptorFlowBinding) -> u8 {
    let source_kind = match binding.source {
        DescriptorFlowSource::Location(_) => 1u8,
        DescriptorFlowSource::Contents(_) => 2u8,
        DescriptorFlowSource::Unavailable(_) => 3u8,
    };
    access_bits(binding.access) | (access_bits(binding.source_access) << 2) | (source_kind << 4)
}

#[inline]
fn wildcard_location(loc: &DescriptorLocation, offset: usize) -> DescriptorLocation {
    let mut path = loc.path.clone();
    path[offset] = DescriptorPathSegment::FixedIndex(u64::MAX);
    DescriptorLocation {
        root: loc.root,
        path,
    }
}

#[derive(Clone)]
pub(crate) enum SlotSymmetryExpansion<'t> {
    UnusedTail {
        rep_tail: &'t [DescriptorPathSegment],
        extra_tails: Vec<&'t [DescriptorPathSegment]>,
    },
    IndexSwap {
        rep_index: u64,
        extra_indices: Vec<u64>,
    },
}

impl<'t> SlotSymmetryExpansion<'t> {
    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        match self {
            Self::UnusedTail { extra_tails, .. } => extra_tails.is_empty(),
            Self::IndexSwap { extra_indices, .. } => extra_indices.is_empty(),
        }
    }

    pub(crate) fn for_each_expanded(
        &self,
        loc: &DescriptorLocation,
        mut emit: impl FnMut(DescriptorLocation),
    ) {
        match self {
            Self::UnusedTail {
                rep_tail,
                extra_tails,
            } => {
                for &extra_tail in extra_tails {
                    emit(substitute_tail(loc, rep_tail, extra_tail));
                }
            }
            Self::IndexSwap {
                rep_index,
                extra_indices,
            } => {
                for &extra_index in extra_indices {
                    emit(swap_fixed_index(loc, *rep_index, extra_index));
                }
            }
        }
    }

    pub(crate) fn matches_input(
        &self,
        input: &DescriptorLocation,
        authorities: &[DescriptorLocation],
    ) -> bool {
        match self {
            Self::UnusedTail {
                rep_tail,
                extra_tails,
            } => extra_tails.iter().any(|&extra_tail| {
                input.path.ends_with(extra_tail)
                    && authorities
                        .binary_search(&substitute_tail(input, extra_tail, rep_tail))
                        .is_ok()
            }),
            Self::IndexSwap {
                rep_index,
                extra_indices,
            } => extra_indices.iter().any(|&extra_index| {
                let contains_swapped = input.path.iter().any(|segment| {
                    matches!(
                        *segment,
                        DescriptorPathSegment::FixedIndex(index)
                            if index == extra_index || index == *rep_index
                    )
                });
                if !contains_swapped {
                    authorities.binary_search(input).is_ok()
                } else {
                    authorities
                        .binary_search(&swap_fixed_index(input, extra_index, *rep_index))
                        .is_ok()
                }
            }),
        }
    }

    pub(crate) fn for_each_matching_parent(
        &self,
        input: &DescriptorLocation,
        authorities: &[DescriptorLocation],
        rep_authorized: &[(DescriptorPosition, Vec<DescriptorLocation>)],
        rep_surviving: &[(DescriptorPosition, Vec<DescriptorLocation>)],
        mut on_match: impl FnMut(
            &[(DescriptorPosition, Vec<DescriptorLocation>)],
            &[(DescriptorPosition, Vec<DescriptorLocation>)],
        ),
    ) {
        match self {
            Self::UnusedTail {
                rep_tail,
                extra_tails,
            } => {
                for &extra_tail in extra_tails {
                    if input.path.ends_with(extra_tail) {
                        let canonical_input = substitute_tail(input, extra_tail, rep_tail);
                        if authorities.binary_search(&canonical_input).is_ok() {
                            let mapped_auth =
                                substitute_map_tail(rep_authorized, rep_tail, extra_tail);
                            let mapped_surv =
                                substitute_map_tail(rep_surviving, rep_tail, extra_tail);
                            on_match(&mapped_auth, &mapped_surv);
                        }
                    }
                }
            }
            Self::IndexSwap {
                rep_index,
                extra_indices,
            } => {
                for &extra_index in extra_indices {
                    let canonical_input = swap_fixed_index(input, extra_index, *rep_index);
                    if authorities.binary_search(&canonical_input).is_ok() {
                        let mapped_auth =
                            swap_map_fixed_index(rep_authorized, *rep_index, extra_index);
                        let mapped_surv =
                            swap_map_fixed_index(rep_surviving, *rep_index, extra_index);
                        on_match(&mapped_auth, &mapped_surv);
                    }
                }
            }
        }
    }
}

pub(crate) struct SlotSymmetryGroup<'t> {
    pub(crate) rep_path: &'t [DescriptorPathSegment],
    pub(crate) expansion: SlotSymmetryExpansion<'t>,
}

pub(crate) fn group_symmetric_slots<'t>(
    slots: &'t [Vec<DescriptorPathSegment>],
    symmetry: &FixedIndexSymmetry,
) -> Vec<SlotSymmetryGroup<'t>> {
    let mut groups: Vec<SlotSymmetryGroup<'t>> = Vec::with_capacity(slots.len());
    let mut by_swap_key: FlatGroupIndex<(Vec<DescriptorPathSegment>, u8)> = FlatGroupIndex::new();
    let mut by_tail_key: FlatGroupIndex<Vec<DescriptorPathSegment>> = FlatGroupIndex::new();
    let mut key_path_buffer: Vec<DescriptorPathSegment> = Vec::new();

    for path in slots {
        let mut index_count = 0usize;
        let mut single_index = 0u64;
        let mut single_offset = 0usize;
        for (offset, seg) in path.iter().enumerate() {
            if let DescriptorPathSegment::FixedIndex(fixed_index) = *seg {
                if index_count == 0 {
                    single_index = fixed_index;
                    single_offset = offset;
                }
                index_count += 1;
            }
        }

        if index_count == 0 {
            groups.push(SlotSymmetryGroup {
                rep_path: path.as_slice(),
                expansion: SlotSymmetryExpansion::UnusedTail {
                    rep_tail: &[],
                    extra_tails: Vec::new(),
                },
            });
            continue;
        }

        if index_count == 1
            && let Some(class_id) = symmetry.class_id(single_index)
        {
            if symmetry.class_size(single_index) < 2 {
                groups.push(SlotSymmetryGroup {
                    rep_path: path.as_slice(),
                    expansion: SlotSymmetryExpansion::IndexSwap {
                        rep_index: single_index,
                        extra_indices: Vec::new(),
                    },
                });
                continue;
            }
            key_path_buffer.clear();
            key_path_buffer.extend_from_slice(path);
            key_path_buffer[single_offset] = DescriptorPathSegment::FixedIndex(u64::MAX);
            let query_slice = key_path_buffer.as_slice();
            let hash = FlatGroupIndex::<(Vec<DescriptorPathSegment>, u8)>::hash_query(&(
                query_slice,
                class_id,
            ));
            let next_group_index = groups.len();
            let (group_index, inserted) = by_swap_key.get_or_insert_with(
                hash,
                |(existing_path, existing_class)| {
                    *existing_class == class_id && existing_path.as_slice() == query_slice
                },
                || (query_slice.to_vec(), class_id),
                next_group_index,
            );
            if inserted {
                groups.push(SlotSymmetryGroup {
                    rep_path: path.as_slice(),
                    expansion: SlotSymmetryExpansion::IndexSwap {
                        rep_index: single_index,
                        extra_indices: Vec::new(),
                    },
                });
            } else if let SlotSymmetryExpansion::IndexSwap { extra_indices, .. } =
                &mut groups[group_index].expansion
            {
                extra_indices.push(single_index);
            }
            continue;
        }

        let first_untouched = path.iter().position(|seg| {
            matches!(*seg, DescriptorPathSegment::FixedIndex(fixed_index) if !symmetry.is_touched(fixed_index))
        });
        let Some(split_idx) = first_untouched else {
            groups.push(SlotSymmetryGroup {
                rep_path: path.as_slice(),
                expansion: SlotSymmetryExpansion::UnusedTail {
                    rep_tail: &[],
                    extra_tails: Vec::new(),
                },
            });
            continue;
        };
        key_path_buffer.clear();
        key_path_buffer.extend(path.iter().map(|seg| match *seg {
            DescriptorPathSegment::FixedIndex(fixed_index) if !symmetry.is_touched(fixed_index) => {
                DescriptorPathSegment::FixedIndex(u64::MAX)
            }
            other => other,
        }));
        let query_slice = key_path_buffer.as_slice();
        let hash = FlatGroupIndex::<Vec<DescriptorPathSegment>>::hash_query(query_slice);
        let next_group_index = groups.len();
        let (group_index, inserted) = by_tail_key.get_or_insert_with(
            hash,
            |existing_path| existing_path.as_slice() == query_slice,
            || query_slice.to_vec(),
            next_group_index,
        );
        if inserted {
            groups.push(SlotSymmetryGroup {
                rep_path: path.as_slice(),
                expansion: SlotSymmetryExpansion::UnusedTail {
                    rep_tail: &path[split_idx..],
                    extra_tails: Vec::new(),
                },
            });
        } else if let SlotSymmetryExpansion::UnusedTail { extra_tails, .. } =
            &mut groups[group_index].expansion
        {
            extra_tails.push(&path[split_idx..]);
        }
    }
    groups
}

fn substitute_tail(
    loc: &DescriptorLocation,
    from_tail: &[DescriptorPathSegment],
    to_tail: &[DescriptorPathSegment],
) -> DescriptorLocation {
    debug_assert!(
        loc.path.ends_with(from_tail),
        "symmetric transport must preserve trailing untouched FixedIndex suffix"
    );
    let prefix_len = loc.path.len() - from_tail.len();
    let mut path = Vec::with_capacity(prefix_len + to_tail.len());
    path.extend_from_slice(&loc.path[..prefix_len]);
    path.extend_from_slice(to_tail);
    DescriptorLocation {
        root: loc.root,
        path,
    }
}

fn substitute_map_tail(
    map: &[(DescriptorPosition, Vec<DescriptorLocation>)],
    from_tail: &[DescriptorPathSegment],
    to_tail: &[DescriptorPathSegment],
) -> FlatLocationMap {
    map.iter()
        .map(|(position, locs)| {
            let mut mapped: Vec<DescriptorLocation> = locs
                .iter()
                .map(|loc| substitute_tail(loc, from_tail, to_tail))
                .collect();
            if mapped.len() > 1 && !mapped.windows(2).all(|pair| pair[0] < pair[1]) {
                mapped.sort_unstable();
                mapped.dedup();
            }
            (*position, mapped)
        })
        .collect()
}

fn swap_fixed_index(
    loc: &DescriptorLocation,
    first_index: u64,
    second_index: u64,
) -> DescriptorLocation {
    let mut path = Vec::with_capacity(loc.path.len());
    for seg in &loc.path {
        path.push(match *seg {
            DescriptorPathSegment::FixedIndex(fixed_index) if fixed_index == first_index => {
                DescriptorPathSegment::FixedIndex(second_index)
            }
            DescriptorPathSegment::FixedIndex(fixed_index) if fixed_index == second_index => {
                DescriptorPathSegment::FixedIndex(first_index)
            }
            other => other,
        });
    }
    DescriptorLocation {
        root: loc.root,
        path,
    }
}

fn swap_map_fixed_index(
    map: &[(DescriptorPosition, Vec<DescriptorLocation>)],
    first_index: u64,
    second_index: u64,
) -> FlatLocationMap {
    map.iter()
        .map(|(position, locs)| {
            let mut mapped: Vec<DescriptorLocation> = locs
                .iter()
                .map(|loc| swap_fixed_index(loc, first_index, second_index))
                .collect();
            if mapped.len() > 1 && !mapped.windows(2).all(|pair| pair[0] < pair[1]) {
                mapped.sort_unstable();
                mapped.dedup();
            }
            (*position, mapped)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{BlockId, PlaceId, StructuralFieldId};

    fn loc(place: u64, path: Vec<DescriptorPathSegment>) -> DescriptorLocation {
        DescriptorLocation {
            root: PlaceId::new(place).unwrap(),
            path,
        }
    }

    fn field(id: u64) -> DescriptorPathSegment {
        DescriptorPathSegment::Field(StructuralFieldId::new(id).unwrap())
    }

    fn idx(k: u64) -> DescriptorPathSegment {
        DescriptorPathSegment::FixedIndex(k)
    }

    #[test]
    fn symmetric_call_definitions_and_diagonal_derivations_collapse_into_one_group() {
        let mut flow = FlatIdMap::new();
        let mut step = DescriptorFlowStep::default();
        for k in 0..32u64 {
            let src = loc(1, vec![field(1), idx(k), field(2)]);
            let destination = loc(2, vec![field(1), idx(k), field(2)]);
            step.definitions.push(destination.clone());
            step.derivations.push((src, destination));
        }
        flow.insert((BlockId::new(1).unwrap(), 0), step);

        let symmetry = FixedIndexSymmetry::collect(&flow, &[]);
        assert_eq!(symmetry.class_size(0), 32);
        assert_eq!(symmetry.class_id(0), symmetry.class_id(31));
        assert_ne!(symmetry.class_id(0), symmetry.class_id(32));

        let slots: Vec<_> = (0..32u64)
            .map(|k| vec![field(1), idx(k), field(2)])
            .collect();
        let groups = group_symmetric_slots(&slots, &symmetry);
        assert_eq!(groups.len(), 1);
        match &groups[0].expansion {
            SlotSymmetryExpansion::IndexSwap {
                rep_index,
                extra_indices,
            } => {
                assert_eq!(*rep_index, 0);
                assert_eq!(extra_indices.len(), 31);
            }
            SlotSymmetryExpansion::UnusedTail { .. } => panic!("expected IndexSwap expansion"),
        }
    }

    #[test]
    fn asymmetric_index_and_off_diagonal_derivation_split_out_of_symmetry_class() {
        let mut flow = FlatIdMap::new();
        let mut step = DescriptorFlowStep::default();
        for k in 0..8u64 {
            step.definitions.push(loc(2, vec![field(1), idx(k)]));
        }
        // Index 3 is additionally observed alone, and 5 -> 6 is off-diagonal.
        step.inputs
            .push((Some(loc(2, vec![field(1), idx(3)])), None));
        step.derivations.push((
            loc(2, vec![field(1), idx(5)]),
            loc(2, vec![field(1), idx(6)]),
        ));
        flow.insert((BlockId::new(1).unwrap(), 0), step);

        let symmetry = FixedIndexSymmetry::collect(&flow, &[]);
        assert_eq!(symmetry.class_size(3), 1);
        assert_eq!(symmetry.class_size(5), 1);
        assert_eq!(symmetry.class_size(6), 1);
        // Remaining {0, 1, 2, 4, 7} stay mutually symmetric.
        assert_eq!(symmetry.class_size(0), 5);
        assert_eq!(symmetry.class_id(0), symmetry.class_id(7));
        assert_ne!(symmetry.class_id(0), symmetry.class_id(3));
        assert_ne!(symmetry.class_id(0), symmetry.class_id(5));
        assert_ne!(symmetry.class_id(5), symmetry.class_id(6));

        let slots: Vec<_> = (0..8u64).map(|k| vec![field(1), idx(k)]).collect();
        let groups = group_symmetric_slots(&slots, &symmetry);
        // 1 group for {0,1,2,4,7} + 3 singletons for 3, 5, 6 = 4 groups.
        assert_eq!(groups.len(), 4);
    }

    #[test]
    fn fixed_range_splits_inside_and_outside_indices() {
        let mut flow = FlatIdMap::new();
        let mut step = DescriptorFlowStep::default();
        step.definitions.push(loc(
            1,
            vec![DescriptorPathSegment::FixedRange { start: 2, end: 5 }],
        ));
        flow.insert((BlockId::new(1).unwrap(), 0), step);

        let symmetry = FixedIndexSymmetry::collect(&flow, &[]);
        assert_eq!(symmetry.class_size(2), 3);
        assert_eq!(symmetry.class_id(2), symmetry.class_id(4));
        assert_ne!(symmetry.class_id(1), symmetry.class_id(2));
        assert_ne!(symmetry.class_id(4), symmetry.class_id(5));
    }
}
