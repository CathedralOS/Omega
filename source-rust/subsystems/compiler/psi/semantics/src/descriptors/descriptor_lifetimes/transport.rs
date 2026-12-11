//! Forward transport of descriptor locations and authorization bitsets through
//! control-flow steps and edges.

use super::lifetimes::{FlowPredecessors, root_bit};
use super::live_positions::{DeadTailCutoff, DescriptorStart, LocationsByPosition};
use super::{DescriptorFlowStep, DescriptorLocation, DescriptorPosition};
use arena::BuildIndexHasher;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

pub(super) fn transported_locations(
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    start: DescriptorStart,
    invalidate_containers: bool,
    surviving: Option<&mut LocationsByPosition>,
) -> LocationsByPosition {
    transported_locations_with_predecessors(
        steps,
        None,
        None,
        None,
        birth,
        descriptor,
        start,
        invalidate_containers,
        true,
        surviving,
    )
}

#[derive(Clone)]
pub(crate) enum LocSet {
    Small(u64),
    Large(Vec<u64>),
}

impl Default for LocSet {
    #[inline]
    fn default() -> Self {
        Self::Small(0)
    }
}

impl PartialEq for LocSet {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Small(a), Self::Small(b)) => a == b,
            (Self::Small(a), Self::Large(b)) | (Self::Large(b), Self::Small(a)) => {
                b.first().copied().unwrap_or(0) == *a && b.iter().skip(1).all(|&w| w == 0)
            }
            (Self::Large(a), Self::Large(b)) => {
                let n = a.len().max(b.len());
                (0..n).all(|i| a.get(i).copied().unwrap_or(0) == b.get(i).copied().unwrap_or(0))
            }
        }
    }
}

impl Eq for LocSet {}

impl LocSet {
    const EMPTY: Self = Self::Small(0);

    #[inline]
    fn is_empty(&self) -> bool {
        match self {
            Self::Small(bits) => *bits == 0,
            Self::Large(words) => words.iter().all(|&w| w == 0),
        }
    }

    #[inline]
    pub(crate) fn contains(&self, location_id: u32) -> bool {
        let word_index = (location_id / 64) as usize;
        let location_bit = 1u64 << (location_id % 64);
        match self {
            Self::Small(bits) => word_index == 0 && (*bits & location_bit) != 0,
            Self::Large(words) => words
                .get(word_index)
                .is_some_and(|&w| (w & location_bit) != 0),
        }
    }

    #[inline]
    fn insert(&mut self, location_id: u32) -> bool {
        let word_index = (location_id / 64) as usize;
        let location_bit = 1u64 << (location_id % 64);
        match self {
            Self::Small(bits) if word_index == 0 => {
                let previous_bits = *bits;
                *bits |= location_bit;
                *bits != previous_bits
            }
            Self::Small(bits) => {
                let mut words = vec![0u64; word_index + 1];
                words[0] = *bits;
                words[word_index] = location_bit;
                *self = Self::Large(words);
                true
            }
            Self::Large(words) => {
                if word_index >= words.len() {
                    words.resize(word_index + 1, 0);
                }
                let previous_bits = words[word_index];
                words[word_index] |= location_bit;
                words[word_index] != previous_bits
            }
        }
    }

    #[inline]
    fn union_with(&mut self, other: &Self) -> bool {
        match (self, other) {
            (Self::Small(dst), Self::Small(src)) => {
                let prev = *dst;
                *dst |= *src;
                *dst != prev
            }
            (Self::Large(dst), Self::Small(src)) => {
                if *src == 0 {
                    return false;
                }
                if dst.is_empty() {
                    dst.push(*src);
                    return true;
                }
                let prev = dst[0];
                dst[0] |= *src;
                dst[0] != prev
            }
            (this @ Self::Small(_), Self::Large(src)) => {
                let Self::Small(prev0) = *this else {
                    unreachable!();
                };
                if src.iter().skip(1).all(|&w| w == 0) {
                    let s0 = src.first().copied().unwrap_or(0);
                    *this = Self::Small(prev0 | s0);
                    return (prev0 | s0) != prev0;
                }
                let mut words = src.clone();
                words[0] |= prev0;
                let changed = words[0] != prev0 || words.iter().skip(1).any(|&w| w != 0);
                *this = Self::Large(words);
                changed
            }
            (Self::Large(dst), Self::Large(src)) => {
                if src.len() > dst.len() {
                    dst.resize(src.len(), 0);
                }
                let mut changed = false;
                for (d, &s) in dst.iter_mut().zip(src.iter()) {
                    let prev = *d;
                    *d |= s;
                    if *d != prev {
                        changed = true;
                    }
                }
                changed
            }
        }
    }

    #[inline]
    fn intersect_with(&mut self, other: &Self) {
        match (self, other) {
            (Self::Small(dst), Self::Small(src)) => *dst &= *src,
            (Self::Small(dst), Self::Large(src)) => *dst &= src.first().copied().unwrap_or(0),
            (Self::Large(dst), Self::Small(src)) => {
                if let Some(first) = dst.first_mut() {
                    *first &= *src;
                }
                for w in dst.iter_mut().skip(1) {
                    *w = 0;
                }
            }
            (Self::Large(dst), Self::Large(src)) => {
                for (i, d) in dst.iter_mut().enumerate() {
                    *d &= src.get(i).copied().unwrap_or(0);
                }
            }
        }
    }

    #[inline]
    pub(crate) fn for_each_bit(&self, mut f: impl FnMut(u32)) {
        match self {
            Self::Small(bits) => {
                let mut bits = *bits;
                while bits != 0 {
                    let tz = bits.trailing_zeros();
                    f(tz);
                    bits &= bits - 1;
                }
            }
            Self::Large(words) => {
                for (word_idx, &word) in words.iter().enumerate() {
                    let mut bits = word;
                    let base = (word_idx as u32) * 64;
                    while bits != 0 {
                        let tz = bits.trailing_zeros();
                        f(base + tz);
                        bits &= bits - 1;
                    }
                }
            }
        }
    }

    #[inline]
    fn filter_bits(&self, mut keep: impl FnMut(u32) -> bool) -> Self {
        match self {
            Self::Small(bits) => {
                let mut rem = *bits;
                let mut out = 0u64;
                while rem != 0 {
                    let tz = rem.trailing_zeros();
                    if keep(tz) {
                        out |= 1u64 << tz;
                    }
                    rem &= rem - 1;
                }
                Self::Small(out)
            }
            Self::Large(words) => {
                let mut out = vec![0u64; words.len()];
                for (word_idx, &word) in words.iter().enumerate() {
                    let mut rem = word;
                    let base = (word_idx as u32) * 64;
                    let mut dst = 0u64;
                    while rem != 0 {
                        let tz = rem.trailing_zeros();
                        if keep(base + tz) {
                            dst |= 1u64 << tz;
                        }
                        rem &= rem - 1;
                    }
                    out[word_idx] = dst;
                }
                Self::Large(out)
            }
        }
    }

    fn to_btree_set(&self, locs: &[DescriptorLocation]) -> BTreeSet<DescriptorLocation> {
        let mut set = BTreeSet::new();
        self.for_each_bit(|id| {
            set.insert(locs[id as usize].clone());
        });
        set
    }
}

/// Compact per-position descriptor location sets using dense bitsets over
/// a shared location table, avoiding per-position `BTreeSet` allocations.
pub(crate) struct CompactLocations {
    pub(crate) locs: Vec<DescriptorLocation>,
    /// Entries `(pos_idx, loc_set)` sorted by `pos_idx`, with non-empty sets.
    pub(crate) by_pos: Vec<(u32, LocSet)>,
    /// Rare entries for positions outside `FlowPredecessors::positions`.
    pub(crate) overflow: Vec<(DescriptorPosition, LocSet)>,
}

impl CompactLocations {
    pub(crate) fn empty() -> Self {
        Self {
            locs: Vec::new(),
            by_pos: Vec::new(),
            overflow: Vec::new(),
        }
    }

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.by_pos.is_empty() && self.overflow.is_empty()
    }

    #[inline]
    pub(crate) fn loc_id(&self, loc: &DescriptorLocation) -> Option<u32> {
        self.locs
            .iter()
            .position(|existing| existing == loc)
            .map(|idx| idx as u32)
    }

    #[inline]
    pub(crate) fn set_at_pos(&self, pos_idx: u32) -> Option<&LocSet> {
        self.by_pos
            .binary_search_by_key(&pos_idx, |&(p, _)| p)
            .ok()
            .map(|idx| &self.by_pos[idx].1)
    }

    #[inline]
    pub(crate) fn set_at_overflow(&self, pos: DescriptorPosition) -> Option<&LocSet> {
        self.overflow
            .binary_search_by_key(&pos, |&(p, _)| p)
            .ok()
            .map(|idx| &self.overflow[idx].1)
    }

    #[cfg(test)]
    pub(crate) fn to_btree_map(&self, positions: &[DescriptorPosition]) -> LocationsByPosition {
        let mut out = BTreeMap::new();
        for &(pos_idx, ref set) in &self.by_pos {
            if !set.is_empty() {
                out.insert(positions[pos_idx as usize], set.to_btree_set(&self.locs));
            }
        }
        for &(pos, ref set) in &self.overflow {
            if !set.is_empty() {
                out.insert(pos, set.to_btree_set(&self.locs));
            }
        }
        out
    }
}

#[inline]
fn intern_transport_loc(
    locs: &mut Vec<DescriptorLocation>,
    loc_root_bits: &mut Vec<u64>,
    loc_ids: &mut HashMap<DescriptorLocation, u32, BuildIndexHasher>,
    loc: DescriptorLocation,
) -> u32 {
    if locs.len() <= 8 {
        if let Some(id) = locs.iter().position(|existing| existing == &loc) {
            return id as u32;
        }
        let id = locs.len() as u32;
        loc_root_bits.push(root_bit(loc.root));
        locs.push(loc);
        if locs.len() > 8 {
            for (i, existing) in locs.iter().enumerate() {
                loc_ids.insert(existing.clone(), i as u32);
            }
        }
        return id;
    }
    if let Some(&id) = loc_ids.get(&loc) {
        return id;
    }
    let id = locs.len() as u32;
    loc_root_bits.push(root_bit(loc.root));
    locs.push(loc.clone());
    loc_ids.insert(loc, id);
    id
}

#[inline]
fn lookup_transport_loc(
    locs: &[DescriptorLocation],
    loc_ids: &HashMap<DescriptorLocation, u32, BuildIndexHasher>,
    loc: &DescriptorLocation,
) -> Option<u32> {
    if locs.len() <= 8 {
        locs.iter()
            .position(|existing| existing == loc)
            .map(|id| id as u32)
    } else {
        loc_ids.get(loc).copied()
    }
}

struct TransportScratch {
    pos_count: usize,
    stamp: u32,
    locs: Vec<DescriptorLocation>,
    loc_root_bits: Vec<u64>,
    loc_ids: HashMap<DescriptorLocation, u32, BuildIndexHasher>,
    established: Vec<LocSet>,
    established_stamp: Vec<u32>,
    touched: Vec<u32>,
    in_worklist: Vec<bool>,
    worklist: VecDeque<u32>,
    must_seeds: Vec<u32>,
    candidates: Vec<DescriptorLocation>,
}

impl TransportScratch {
    fn new() -> Self {
        Self {
            pos_count: 0,
            stamp: 0,
            locs: Vec::new(),
            loc_root_bits: Vec::new(),
            loc_ids: HashMap::with_hasher(BuildIndexHasher),
            established: Vec::new(),
            established_stamp: Vec::new(),
            touched: Vec::new(),
            in_worklist: Vec::new(),
            worklist: VecDeque::new(),
            must_seeds: Vec::new(),
            candidates: Vec::new(),
        }
    }

    fn reset(&mut self, pos_count: usize) {
        self.locs.clear();
        self.loc_root_bits.clear();
        self.loc_ids.clear();
        self.touched.clear();
        self.must_seeds.clear();
        self.candidates.clear();
        if !self.worklist.is_empty() {
            self.in_worklist.fill(false);
            self.worklist.clear();
        }

        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 || self.pos_count != pos_count {
            self.pos_count = pos_count;
            self.stamp = 1;
            self.established.clear();
            self.established_stamp.clear();
            self.in_worklist.clear();
            if self.established.capacity() > 16_384 {
                self.established = Vec::new();
                self.established_stamp = Vec::new();
                self.in_worklist = Vec::new();
            }
            self.established.resize(pos_count, LocSet::EMPTY);
            self.established_stamp.resize(pos_count, 0);
            self.in_worklist.resize(pos_count, false);
        }
    }

    fn release_oversized(&mut self) {
        self.locs.clear();
        self.loc_root_bits.clear();
        self.loc_ids.clear();
        self.candidates.clear();
        if self.locs.capacity() > 16_384 {
            self.locs = Vec::new();
            self.loc_root_bits = Vec::new();
            self.loc_ids = HashMap::with_hasher(BuildIndexHasher);
        }
        if self.established.capacity() > 16_384 {
            self.pos_count = 0;
            self.stamp = 0;
            self.established = Vec::new();
            self.established_stamp = Vec::new();
            self.in_worklist = Vec::new();
            self.touched = Vec::new();
            self.worklist = VecDeque::new();
            self.must_seeds = Vec::new();
        }
    }

    #[inline]
    fn established_is_empty(&self, position_index: u32) -> bool {
        let position_offset = position_index as usize;
        self.established_stamp[position_offset] != self.stamp
            || self.established[position_offset].is_empty()
    }

    #[inline]
    fn established_mut(&mut self, position_index: u32) -> &mut LocSet {
        let position_offset = position_index as usize;
        if self.established_stamp[position_offset] != self.stamp {
            self.established_stamp[position_offset] = self.stamp;
            self.established[position_offset] = LocSet::EMPTY;
            self.touched.push(position_index);
        }
        &mut self.established[position_offset]
    }

    #[inline]
    fn set_established(&mut self, position_index: u32, value: LocSet) -> bool {
        let position_offset = position_index as usize;
        if self.established_stamp[position_offset] != self.stamp {
            if value.is_empty() {
                return false;
            }
            self.established_stamp[position_offset] = self.stamp;
            self.established[position_offset] = value;
            self.touched.push(position_index);
            return true;
        }
        if self.established[position_offset] != value {
            self.established[position_offset] = value;
            true
        } else {
            false
        }
    }
}

thread_local! {
    static TRANSPORT_SCRATCH: RefCell<TransportScratch> = RefCell::new(
        TransportScratch::new()
    );
}

#[allow(clippy::too_many_arguments)]
fn transport_authority_mask(
    index: &FlowPredecessors<'_>,
    pos_idx: usize,
    before: &LocSet,
    locs: &mut Vec<DescriptorLocation>,
    loc_root_bits: &mut Vec<u64>,
    loc_ids: &mut HashMap<DescriptorLocation, u32, BuildIndexHasher>,
    candidates: &mut Vec<DescriptorLocation>,
    def_root_mask: u64,
    deriv_root_mask: u64,
    invalidate_containers: bool,
    may: bool,
) -> LocSet {
    let mut after = if def_root_mask == 0 {
        before.clone()
    } else {
        before.filter_bits(|id| {
            if (def_root_mask & loc_root_bits[id as usize]) == 0 {
                return true;
            }
            let location = &locs[id as usize];
            !index.step_any_def_conflicts(pos_idx, location, invalidate_containers)
        })
    };
    if deriv_root_mask == 0 {
        return after;
    }
    candidates.clear();
    before.for_each_bit(|id| {
        if (deriv_root_mask & loc_root_bits[id as usize]) == 0 {
            return;
        }
        let location = &locs[id as usize];
        index.step_for_each_auth_from(pos_idx, location, |source, destination| {
            if let Some(derived) = location.transported(source, destination) {
                candidates.push(derived);
            }
        });
    });
    if may {
        // Every candidate was derived directly from a `(source, destination)`
        // whose `source` is present in `before`, so the existential `may`
        // condition is already satisfied without re-scanning `derivations`.
        for candidate in candidates.drain(..) {
            let id = intern_transport_loc(locs, loc_root_bits, loc_ids, candidate);
            after.insert(id);
        }
        return after;
    }
    if candidates.len() > 1 {
        candidates.sort_unstable();
        candidates.dedup();
    }
    for candidate in candidates.drain(..) {
        let mut any_source = false;
        let mut ok = true;
        index.step_for_each_auth_to(pos_idx, &candidate, |source, destination| {
            if let Some(src) = candidate.transported(destination, source) {
                any_source = true;
                let present =
                    lookup_transport_loc(locs, loc_ids, &src).is_some_and(|id| before.contains(id));
                if !present {
                    ok = false;
                    return false;
                }
            }
            true
        });
        if any_source && ok {
            let id = intern_transport_loc(locs, loc_root_bits, loc_ids, candidate);
            after.insert(id);
        }
    }
    after
}

fn snapshot_compact_loc_sets(
    scratch: &TransportScratch,
    overflow: &BTreeMap<DescriptorPosition, LocSet>,
) -> CompactLocations {
    let mut by_pos = Vec::with_capacity(scratch.touched.len());
    for &pos_idx in &scratch.touched {
        let set = &scratch.established[pos_idx as usize];
        if !set.is_empty() {
            by_pos.push((pos_idx, set.clone()));
        }
    }
    if by_pos.len() > 1 {
        by_pos.sort_unstable_by_key(|&(pos_idx, _)| pos_idx);
    }
    let mut ov = Vec::with_capacity(overflow.len());
    for (&pos, set) in overflow {
        if !set.is_empty() {
            ov.push((pos, set.clone()));
        }
    }
    CompactLocations {
        locs: scratch.locs.clone(),
        by_pos,
        overflow: ov,
    }
}

fn take_compact_loc_sets(
    scratch: &mut TransportScratch,
    overflow: BTreeMap<DescriptorPosition, LocSet>,
) -> CompactLocations {
    let mut by_pos = Vec::with_capacity(scratch.touched.len());
    for &pos_idx in &scratch.touched {
        let set = std::mem::replace(&mut scratch.established[pos_idx as usize], LocSet::EMPTY);
        if !set.is_empty() {
            by_pos.push((pos_idx, set));
        }
    }
    if by_pos.len() > 1 {
        by_pos.sort_unstable_by_key(|&(pos_idx, _)| pos_idx);
    }
    let mut ov = Vec::with_capacity(overflow.len());
    for (pos, set) in overflow {
        if !set.is_empty() {
            ov.push((pos, set));
        }
    }
    let locs = std::mem::take(&mut scratch.locs);
    CompactLocations {
        locs,
        by_pos,
        overflow: ov,
    }
}

/// Compact transport returning `(authorized, distinct_surviving)` without
/// allocating per-position `BTreeSet`s. When `include_surviving` is true and
/// `distinct_surviving` is `None`, surviving equals `authorized`.
#[allow(clippy::too_many_arguments)]
pub(super) fn transported_locations_compact_with_predecessors(
    index: &FlowPredecessors<'_>,
    cutoff: Option<&DeadTailCutoff>,
    same_block_max: Option<DescriptorPosition>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    start: DescriptorStart,
    invalidate_containers: bool,
    include_surviving: bool,
) -> (CompactLocations, Option<CompactLocations>) {
    TRANSPORT_SCRATCH
        .try_with(|cell| match cell.try_borrow_mut() {
            Ok(mut scratch) => {
                let res = transported_locations_compact_with_scratch(
                    &mut scratch,
                    index,
                    cutoff,
                    same_block_max,
                    birth,
                    descriptor,
                    start,
                    invalidate_containers,
                    include_surviving,
                );
                scratch.release_oversized();
                Some(res)
            }
            Err(_) => None,
        })
        .ok()
        .flatten()
        .unwrap_or_else(|| {
            let mut scratch = TransportScratch::new();
            transported_locations_compact_with_scratch(
                &mut scratch,
                index,
                cutoff,
                same_block_max,
                birth,
                descriptor,
                start,
                invalidate_containers,
                include_surviving,
            )
        })
}

fn materialize_loc_sets(
    index: &FlowPredecessors<'_>,
    scratch: &TransportScratch,
    overflow: &BTreeMap<DescriptorPosition, LocSet>,
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    pad_empty_positions: bool,
) -> LocationsByPosition {
    let mut out = BTreeMap::new();
    for &pos_idx in &scratch.touched {
        let set = &scratch.established[pos_idx as usize];
        if !set.is_empty() {
            out.insert(
                index.positions[pos_idx as usize],
                set.to_btree_set(&scratch.locs),
            );
        }
    }
    for (&pos, set) in overflow {
        if !set.is_empty() {
            out.insert(pos, set.to_btree_set(&scratch.locs));
        }
    }
    if pad_empty_positions {
        for &position in steps.keys() {
            out.entry(position).or_default();
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
pub(super) fn transported_locations_with_predecessors(
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    predecessors: Option<&FlowPredecessors<'_>>,
    cutoff: Option<&DeadTailCutoff>,
    same_block_max: Option<DescriptorPosition>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    start: DescriptorStart,
    invalidate_containers: bool,
    pad_empty_positions: bool,
    surviving: Option<&mut LocationsByPosition>,
) -> LocationsByPosition {
    let owned_predecessors;
    let index = match predecessors {
        Some(predecessors) => predecessors,
        None => {
            owned_predecessors = FlowPredecessors::new(steps);
            &owned_predecessors
        }
    };
    let mut surviving = surviving;
    TRANSPORT_SCRATCH
        .try_with(|cell| match cell.try_borrow_mut() {
            Ok(mut scratch) => {
                let result = transported_locations_with_scratch(
                    &mut scratch,
                    steps,
                    index,
                    cutoff,
                    same_block_max,
                    birth,
                    descriptor,
                    start,
                    invalidate_containers,
                    pad_empty_positions,
                    surviving.as_deref_mut(),
                );
                scratch.release_oversized();
                Some(result)
            }
            Err(_) => None,
        })
        .ok()
        .flatten()
        .unwrap_or_else(|| {
            let mut scratch = TransportScratch::new();
            transported_locations_with_scratch(
                &mut scratch,
                steps,
                index,
                cutoff,
                same_block_max,
                birth,
                descriptor,
                start,
                invalidate_containers,
                pad_empty_positions,
                surviving,
            )
        })
}

/// Runs the forward `may` transport pass, populating `scratch` and returning
/// `(desc_id, birth_idx, needs_must_pass, overflow)`.
#[allow(clippy::too_many_arguments)]
fn run_forward_may_pass(
    scratch: &mut TransportScratch,
    index: &FlowPredecessors<'_>,
    cutoff: Option<&DeadTailCutoff>,
    same_block_max: Option<DescriptorPosition>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    start: DescriptorStart,
    invalidate_containers: bool,
) -> (u32, Option<u32>, bool, BTreeMap<DescriptorPosition, LocSet>) {
    let pos_count = index.positions.len();
    scratch.reset(pos_count);
    let desc_id = intern_transport_loc(
        &mut scratch.locs,
        &mut scratch.loc_root_bits,
        &mut scratch.loc_ids,
        descriptor.clone(),
    );

    let mut overflow: BTreeMap<DescriptorPosition, LocSet> = BTreeMap::new();
    let birth_idx = index.position_index(birth);
    if start == DescriptorStart::AtEntry {
        if let Some(bi) = birth_idx {
            scratch.established_mut(bi).insert(desc_id);
        } else {
            overflow.entry(birth).or_default().insert(desc_id);
        }
    }

    if let Some(bi) = birth_idx {
        scratch.in_worklist[bi as usize] = true;
        scratch.worklist.push_back(bi);
    }
    let mut needs_must_pass = false;

    while let Some(pos_idx) = scratch.worklist.pop_front() {
        scratch.in_worklist[pos_idx as usize] = false;
        let position = index.positions[pos_idx as usize];
        let step = index.steps[pos_idx as usize];
        if step.authority_derivations.len() > 1 {
            needs_must_pass = true;
            for &target_idx in &index.edge_targets[pos_idx as usize] {
                if target_idx != u32::MAX && Some(target_idx) != birth_idx {
                    scratch.must_seeds.push(target_idx);
                }
            }
        }
        let needs_birth_insert = start == DescriptorStart::AfterDefinition && position == birth;
        let before = if scratch.established_stamp[pos_idx as usize] == scratch.stamp {
            &scratch.established[pos_idx as usize]
        } else {
            &LocSet::EMPTY
        };
        let masks = index.root_masks[pos_idx as usize];
        let mut after = if before.is_empty() {
            LocSet::EMPTY
        } else if (masks.definitions | masks.authority_derivations) == 0 {
            before.clone()
        } else if let LocSet::Small(bits) = *before
            && bits.is_power_of_two()
            && ((masks.definitions | masks.authority_derivations)
                & scratch.loc_root_bits[bits.trailing_zeros() as usize])
                == 0
        {
            LocSet::Small(bits)
        } else {
            transport_authority_mask(
                index,
                pos_idx as usize,
                before,
                &mut scratch.locs,
                &mut scratch.loc_root_bits,
                &mut scratch.loc_ids,
                &mut scratch.candidates,
                masks.definitions,
                masks.authority_derivations,
                invalidate_containers,
                true,
            )
        };
        if needs_birth_insert {
            after.insert(desc_id);
        }
        if after.is_empty() && !matches!(start, DescriptorStart::OnEdgeTo(_)) {
            continue;
        }
        let targets = &index.edge_targets[pos_idx as usize];
        for (edge, &target_idx) in step.successors.iter().zip(targets) {
            if edge.target == birth {
                continue;
            }
            if let Some((block, max_ord)) = same_block_max
                && (edge.target.0 != block || edge.target.1 > max_ord)
            {
                continue;
            }
            let edge_birth = start == DescriptorStart::OnEdgeTo(edge.target) && position == birth;
            if edge.is_plain_fallthrough() && !edge_birth {
                if after.is_empty() {
                    continue;
                }
                let kept = if let Some(cutoff) = cutoff {
                    let filtered = after.filter_bits(|id| {
                        !cutoff.stops_after(scratch.locs[id as usize].root, position)
                    });
                    if filtered.is_empty() {
                        continue;
                    }
                    filtered
                } else {
                    after.clone()
                };
                if target_idx != u32::MAX {
                    if index.pred_edges[target_idx as usize].len() > 1 {
                        needs_must_pass = true;
                        scratch.must_seeds.push(target_idx);
                    }
                    if scratch.established_mut(target_idx).union_with(&kept)
                        && !scratch.in_worklist[target_idx as usize]
                    {
                        scratch.in_worklist[target_idx as usize] = true;
                        scratch.worklist.push_back(target_idx);
                    }
                } else {
                    overflow.entry(edge.target).or_default().union_with(&kept);
                }
                continue;
            }
            if !edge.effects.is_empty() || edge.bindings.len() > 1 {
                needs_must_pass = true;
                if target_idx != u32::MAX {
                    scratch.must_seeds.push(target_idx);
                }
            }
            let mut transported = if after.is_empty() {
                LocSet::EMPTY
            } else {
                let filtered = if let Some(cutoff) = cutoff {
                    after.filter_bits(|id| {
                        !cutoff.stops_after(scratch.locs[id as usize].root, position)
                    })
                } else {
                    after.clone()
                };
                if filtered.is_empty() {
                    LocSet::EMPTY
                } else {
                    let set = filtered.to_btree_set(&scratch.locs);
                    let moved = edge.transport_locations(&set, invalidate_containers, true);
                    let mut mask = LocSet::EMPTY;
                    for loc in moved {
                        let id = intern_transport_loc(
                            &mut scratch.locs,
                            &mut scratch.loc_root_bits,
                            &mut scratch.loc_ids,
                            loc,
                        );
                        mask.insert(id);
                    }
                    mask
                }
            };
            if edge_birth {
                transported.insert(desc_id);
            }
            if transported.is_empty() {
                continue;
            }
            if target_idx != u32::MAX {
                if index.pred_edges[target_idx as usize].len() > 1 {
                    needs_must_pass = true;
                    scratch.must_seeds.push(target_idx);
                }
                if scratch.established_mut(target_idx).union_with(&transported)
                    && !scratch.in_worklist[target_idx as usize]
                {
                    scratch.in_worklist[target_idx as usize] = true;
                    scratch.worklist.push_back(target_idx);
                }
            } else {
                overflow
                    .entry(edge.target)
                    .or_default()
                    .union_with(&transported);
            }
        }
    }
    (desc_id, birth_idx, needs_must_pass, overflow)
}

#[allow(clippy::too_many_arguments)]
fn run_must_refinement_pass(
    scratch: &mut TransportScratch,
    index: &FlowPredecessors<'_>,
    cutoff: Option<&DeadTailCutoff>,
    desc_id: u32,
    birth_idx: Option<u32>,
    start: DescriptorStart,
    invalidate_containers: bool,
) {
    for seed_index in 0..scratch.must_seeds.len() {
        let position_index = scratch.must_seeds[seed_index];
        if Some(position_index) != birth_idx
            && !scratch.established_is_empty(position_index)
            && !scratch.in_worklist[position_index as usize]
        {
            scratch.in_worklist[position_index as usize] = true;
            scratch.worklist.push_back(position_index);
        }
    }
    scratch.must_seeds.clear();
    while let Some(pos_idx) = scratch.worklist.pop_front() {
        scratch.in_worklist[pos_idx as usize] = false;
        let position = index.positions[pos_idx as usize];
        let preds = &index.pred_edges[pos_idx as usize];
        let any_empty_pred = preds.is_empty()
            || preds.iter().any(|&(pred_idx, _)| {
                let has_birth = (start == DescriptorStart::AfterDefinition
                    && Some(pred_idx) == birth_idx)
                    || (start == DescriptorStart::OnEdgeTo(position)
                        && Some(pred_idx) == birth_idx);
                !has_birth && scratch.established_is_empty(pred_idx)
            });
        let current = if any_empty_pred {
            LocSet::EMPTY
        } else {
            let mut current: Option<LocSet> = None;
            for &(pred_idx, edge) in preds {
                let pred_pos = index.positions[pred_idx as usize];
                let before = if scratch.established_stamp[pred_idx as usize] == scratch.stamp {
                    &scratch.established[pred_idx as usize]
                } else {
                    &LocSet::EMPTY
                };
                let masks = index.root_masks[pred_idx as usize];
                let mut after = if before.is_empty() {
                    LocSet::EMPTY
                } else if (masks.definitions | masks.authority_derivations) == 0 {
                    before.clone()
                } else if let LocSet::Small(bits) = *before
                    && bits.is_power_of_two()
                    && ((masks.definitions | masks.authority_derivations)
                        & scratch.loc_root_bits[bits.trailing_zeros() as usize])
                        == 0
                {
                    LocSet::Small(bits)
                } else {
                    transport_authority_mask(
                        index,
                        pred_idx as usize,
                        before,
                        &mut scratch.locs,
                        &mut scratch.loc_root_bits,
                        &mut scratch.loc_ids,
                        &mut scratch.candidates,
                        masks.definitions,
                        masks.authority_derivations,
                        invalidate_containers,
                        false,
                    )
                };
                if start == DescriptorStart::AfterDefinition && Some(pred_idx) == birth_idx {
                    after.insert(desc_id);
                }
                let mut transported = if after.is_empty() {
                    LocSet::EMPTY
                } else if edge.is_plain_fallthrough() {
                    if let Some(cutoff) = cutoff {
                        after.filter_bits(|id| {
                            !cutoff.stops_after(scratch.locs[id as usize].root, pred_pos)
                        })
                    } else {
                        after
                    }
                } else {
                    let filtered = if let Some(cutoff) = cutoff {
                        after.filter_bits(|id| {
                            !cutoff.stops_after(scratch.locs[id as usize].root, pred_pos)
                        })
                    } else {
                        after
                    };
                    if filtered.is_empty() {
                        LocSet::EMPTY
                    } else {
                        let set = filtered.to_btree_set(&scratch.locs);
                        let moved = edge.transport_locations(&set, invalidate_containers, false);
                        let mut mask = LocSet::EMPTY;
                        for loc in moved {
                            let id = intern_transport_loc(
                                &mut scratch.locs,
                                &mut scratch.loc_root_bits,
                                &mut scratch.loc_ids,
                                loc,
                            );
                            mask.insert(id);
                        }
                        mask
                    }
                };
                if start == DescriptorStart::OnEdgeTo(position) && Some(pred_idx) == birth_idx {
                    transported.insert(desc_id);
                }
                match &mut current {
                    None => current = Some(transported),
                    Some(existing) => existing.intersect_with(&transported),
                }
                if current.as_ref().is_some_and(LocSet::is_empty) {
                    break;
                }
            }
            current.unwrap_or(LocSet::EMPTY)
        };
        if scratch.set_established(pos_idx, current) {
            for &target_idx in &index.edge_targets[pos_idx as usize] {
                if target_idx != u32::MAX
                    && Some(target_idx) != birth_idx
                    && !scratch.established_is_empty(target_idx)
                    && !scratch.in_worklist[target_idx as usize]
                {
                    scratch.in_worklist[target_idx as usize] = true;
                    scratch.worklist.push_back(target_idx);
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn transported_locations_compact_with_scratch(
    scratch: &mut TransportScratch,
    index: &FlowPredecessors<'_>,
    cutoff: Option<&DeadTailCutoff>,
    same_block_max: Option<DescriptorPosition>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    start: DescriptorStart,
    invalidate_containers: bool,
    include_surviving: bool,
) -> (CompactLocations, Option<CompactLocations>) {
    let (desc_id, birth_idx, needs_must_pass, overflow) = run_forward_may_pass(
        scratch,
        index,
        cutoff,
        same_block_max,
        birth,
        descriptor,
        start,
        invalidate_containers,
    );
    if !needs_must_pass {
        return (take_compact_loc_sets(scratch, overflow), None);
    }
    let surviving = include_surviving.then(|| snapshot_compact_loc_sets(scratch, &overflow));
    run_must_refinement_pass(
        scratch,
        index,
        cutoff,
        desc_id,
        birth_idx,
        start,
        invalidate_containers,
    );
    (take_compact_loc_sets(scratch, overflow), surviving)
}

#[allow(clippy::too_many_arguments)]
fn transported_locations_with_scratch(
    scratch: &mut TransportScratch,
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    index: &FlowPredecessors<'_>,
    cutoff: Option<&DeadTailCutoff>,
    same_block_max: Option<DescriptorPosition>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    start: DescriptorStart,
    invalidate_containers: bool,
    pad_empty_positions: bool,
    surviving: Option<&mut LocationsByPosition>,
) -> LocationsByPosition {
    let (desc_id, birth_idx, needs_must_pass, overflow) = run_forward_may_pass(
        scratch,
        index,
        cutoff,
        same_block_max,
        birth,
        descriptor,
        start,
        invalidate_containers,
    );
    if !needs_must_pass {
        let authorized =
            materialize_loc_sets(index, scratch, &overflow, steps, pad_empty_positions);
        if let Some(surviving) = surviving {
            *surviving = authorized.clone();
        }
        return authorized;
    }
    if let Some(surviving) = surviving {
        *surviving = materialize_loc_sets(index, scratch, &overflow, steps, pad_empty_positions);
    }
    run_must_refinement_pass(
        scratch,
        index,
        cutoff,
        desc_id,
        birth_idx,
        start,
        invalidate_containers,
    );
    materialize_loc_sets(index, scratch, &overflow, steps, pad_empty_positions)
}

pub(super) fn transport_authority<'locations>(
    before: &BTreeSet<DescriptorLocation>,
    definitions: &[DescriptorLocation],
    derivations: impl Clone
    + Iterator<
        Item = (
            &'locations DescriptorLocation,
            &'locations DescriptorLocation,
        ),
    >,
    invalidate_containers: bool,
    may: bool,
) -> BTreeSet<DescriptorLocation> {
    let mut after = before
        .iter()
        .filter(|location| {
            !definitions.iter().any(|definition| {
                definition.contains(location)
                    || (invalidate_containers && location.contains(definition))
            })
        })
        .cloned()
        .collect::<BTreeSet<_>>();
    if may {
        // Every candidate derived from `before` already has at least one source
        // in `before`, so insert directly without re-scanning `derivations`.
        for location in before {
            for (source, destination) in derivations.clone() {
                if let Some(candidate) = location.transported(source, destination) {
                    after.insert(candidate);
                }
            }
        }
        return after;
    }
    let candidates = before
        .iter()
        .flat_map(|location| {
            derivations
                .clone()
                .filter_map(move |(source, destination)| location.transported(source, destination))
        })
        .collect::<BTreeSet<_>>();
    for candidate in candidates {
        let mut any_source = false;
        let mut all_present = true;
        for (source, destination) in derivations.clone() {
            if let Some(src) = candidate.transported(destination, source) {
                any_source = true;
                if !before.contains(&src) {
                    all_present = false;
                    break;
                }
            }
        }
        if any_source && all_present {
            after.insert(candidate);
        }
    }
    after
}
