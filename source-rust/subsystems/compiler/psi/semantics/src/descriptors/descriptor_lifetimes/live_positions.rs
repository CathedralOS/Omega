//! Backward liveness and demand computation for descriptor locations across a
//! machine's flow graph.

use super::lifetimes::root_bit;
use super::{DescriptorFlowStep, DescriptorLocation, DescriptorPosition, FlowPredecessors};
use crate::descriptor_results::{FlatIdMap, FlatIdSet};
use arena::BuildIndexHasher;
use std::cell::RefCell;
use std::hash::BuildHasher;

const SMALL_LOC_LINEAR_LIMIT: usize = 8;
const LOCATION_TABLE_INITIAL_CAPACITY: usize = 32;
const EMPTY_LOCATION_BUCKET: u32 = u32::MAX;

const OCC_EMPTY_KEY: u64 = u64::MAX;
const OCC_INITIAL_CAPACITY: usize = 64;
const SCRATCH_RETENTION_LIMIT: usize = 16_384;

#[inline]
fn hash_location(location: &DescriptorLocation) -> u64 {
    BuildIndexHasher.hash_one(location)
}

#[inline]
fn location_bucket_slot(hash: u64, mask: usize) -> usize {
    let mixed = hash.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    ((mixed ^ (mixed >> 32)) as usize) & mask
}

#[inline]
fn occ_key(pos_idx: u32, loc_idx: u32) -> u64 {
    ((loc_idx as u64) << 32) | (pos_idx as u64)
}

#[inline]
fn occ_hash(key: u64, mask: usize) -> usize {
    let mixed = key.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    ((mixed ^ (mixed >> 32)) as usize) & mask
}

struct LivePositionsScratch {
    pos_count: usize, // Position count of the current machine; mismatch forces stamp arrays to resize.
    stamp: u32,       // Monotonic walk generation counter; wrapping to 0 clears stamp arrays once.
    /// First occurrence per position. An entry is current only if the
    /// reverse mapping in this walk's occ_pos points back to the position.
    first_occurrence: Vec<u32>,
    /// Additional locations at the same position use sparse packed keys.
    occ_keys: Vec<u64>,
    occ_vals: Vec<u32>,
    occ_count: usize,
    locs: Vec<DescriptorLocation>, // Interned locations for this walk; dense index is `loc_idx`.
    loc_root_bits: Vec<u64>,       // Precomputed `root_bit(loc.root)` parallel to `locs`.
    loc_hashes: Vec<u64>,          // Cached hashes parallel to `locs` for open-addressing probes.
    /// Flat open-addressing index table mapping location hashes to dense indices
    /// in `locs` without cloning `DescriptorLocation` into a separate map.
    loc_buckets: Vec<u32>,
    loc_table_active: bool, // Promoted once `locs.len() > SMALL_LOC_LINEAR_LIMIT`; below that we scan linearly.
    derived: Vec<DescriptorLocation>,
    occ_pos: Vec<u32>, // Dense position index for each interned `(pos_idx, loc_idx)` occurrence.
    occ_loc: Vec<u32>, // Dense location index parallel to `occ_pos`.
    pred_head: Vec<u32>, // Intrusive linked-list head into `pred_src`/`pred_next` per occurrence, or `u32::MAX`.
    pred_src: Vec<u32>,  // Source occurrence id for each backward demand edge.
    pred_next: Vec<u32>, // Next edge index in the intrusive predecessor list, or `u32::MAX`.
    pending: Vec<u32>,
    observations: Vec<u32>,
    escaped: Vec<u32>,
    outputs: Vec<u32>,
    observed: Vec<bool>,
    live_pos_stamp: Vec<u32>, // Equals `stamp` when position is already recorded in `touched_live_pos`.
    touched_live_pos: Vec<u32>, // Deduplicated dense position indices marked live during this walk.
    escaped_pos_stamp: Vec<u32>, // Equals `stamp` when an escaped descriptor has already propagated through this position.
}

impl LivePositionsScratch {
    fn new() -> Self {
        Self {
            pos_count: 0,
            stamp: 0,
            first_occurrence: Vec::new(),
            occ_keys: Vec::new(),
            occ_vals: Vec::new(),
            occ_count: 0,
            locs: Vec::new(),
            loc_root_bits: Vec::new(),
            loc_hashes: Vec::new(),
            loc_buckets: Vec::new(),
            loc_table_active: false,
            derived: Vec::new(),
            occ_pos: Vec::new(),
            occ_loc: Vec::new(),
            pred_head: Vec::new(),
            pred_src: Vec::new(),
            pred_next: Vec::new(),
            pending: Vec::new(),
            observations: Vec::new(),
            escaped: Vec::new(),
            outputs: Vec::new(),
            observed: Vec::new(),
            live_pos_stamp: Vec::new(),
            touched_live_pos: Vec::new(),
            escaped_pos_stamp: Vec::new(),
        }
    }

    fn reset(&mut self, pos_count: usize) {
        self.locs.clear();
        self.loc_root_bits.clear();
        self.loc_hashes.clear();
        if self.loc_table_active {
            self.loc_buckets.fill(EMPTY_LOCATION_BUCKET);
            self.loc_table_active = false;
        }
        self.derived.clear();
        self.occ_pos.clear();
        self.occ_loc.clear();
        self.pred_head.clear();
        self.pred_src.clear();
        self.pred_next.clear();
        self.pending.clear();
        self.observations.clear();
        self.escaped.clear();
        self.outputs.clear();
        self.observed.clear();
        self.touched_live_pos.clear();
        if self.occ_count > 0 {
            self.occ_keys.fill(OCC_EMPTY_KEY);
            self.occ_count = 0;
        }

        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 || self.pos_count != pos_count {
            self.pos_count = pos_count;
            self.stamp = 1;
            // Oversized walks discard position scratch after every query.
            // Keep their occurrence index sparse even on a short walk.
            if pos_count <= SCRATCH_RETENTION_LIMIT {
                self.first_occurrence.resize(pos_count, u32::MAX);
            } else {
                self.first_occurrence.clear();
            }
            self.live_pos_stamp.clear();
            self.live_pos_stamp.resize(pos_count, 0);
            self.escaped_pos_stamp.clear();
            self.escaped_pos_stamp.resize(pos_count, 0);
        }
    }

    /// Releases oversized slabs after a large machine finishes so Rayon
    /// worker threads do not retain multi-megabyte thread-local scratch.
    fn release_oversized(&mut self) {
        self.locs.clear();
        self.loc_root_bits.clear();
        self.loc_hashes.clear();
        if self.loc_table_active {
            self.loc_buckets.fill(EMPTY_LOCATION_BUCKET);
            self.loc_table_active = false;
        }
        self.derived.clear();
        if self.locs.capacity() > SCRATCH_RETENTION_LIMIT {
            self.locs = Vec::new();
            self.loc_root_bits = Vec::new();
            self.loc_hashes = Vec::new();
        }
        if self.loc_buckets.capacity() > SCRATCH_RETENTION_LIMIT {
            self.loc_buckets = Vec::new();
            self.loc_table_active = false;
        }
        if self.derived.capacity() > SCRATCH_RETENTION_LIMIT {
            self.derived = Vec::new();
        }
        if self.occ_keys.capacity() > SCRATCH_RETENTION_LIMIT {
            self.occ_keys = Vec::new();
            self.occ_vals = Vec::new();
            self.occ_count = 0;
        }
        if self.occ_pos.capacity() > SCRATCH_RETENTION_LIMIT {
            self.occ_pos = Vec::new();
            self.occ_loc = Vec::new();
            self.pred_head = Vec::new();
            self.pending = Vec::new();
            self.observations = Vec::new();
            self.observed = Vec::new();
        }
        if self.pred_src.capacity() > SCRATCH_RETENTION_LIMIT {
            self.pred_src = Vec::new();
            self.pred_next = Vec::new();
        }
        if self.live_pos_stamp.capacity() > SCRATCH_RETENTION_LIMIT {
            self.pos_count = 0;
            self.stamp = 0;
            self.first_occurrence = Vec::new();
            self.live_pos_stamp = Vec::new();
            self.escaped_pos_stamp = Vec::new();
            self.touched_live_pos = Vec::new();
            self.escaped = Vec::new();
        }
    }

    fn grow_occ_table(&mut self, new_capacity: usize) {
        debug_assert!(new_capacity.is_power_of_two());
        let mut new_keys = vec![OCC_EMPTY_KEY; new_capacity];
        let mut new_occurrence_ids = vec![u32::MAX; new_capacity];
        let mask = new_capacity - 1;
        for (&key, &occurrence_id) in self.occ_keys.iter().zip(&self.occ_vals) {
            if key == OCC_EMPTY_KEY {
                continue;
            }
            let mut bucket_index = occ_hash(key, mask);
            while new_keys[bucket_index] != OCC_EMPTY_KEY {
                bucket_index = (bucket_index + 1) & mask;
            }
            new_keys[bucket_index] = key;
            new_occurrence_ids[bucket_index] = occurrence_id;
        }
        self.occ_keys = new_keys;
        self.occ_vals = new_occurrence_ids;
    }

    fn grow_location_table(&mut self, new_capacity: usize) {
        debug_assert!(new_capacity.is_power_of_two());
        let mut new_buckets = vec![EMPTY_LOCATION_BUCKET; new_capacity];
        let mask = new_capacity - 1;
        for (location_index, &hash) in self.loc_hashes.iter().enumerate() {
            let mut bucket_index = location_bucket_slot(hash, mask);
            while new_buckets[bucket_index] != EMPTY_LOCATION_BUCKET {
                bucket_index = (bucket_index + 1) & mask;
            }
            new_buckets[bucket_index] = location_index as u32;
        }
        self.loc_buckets = new_buckets;
        self.loc_table_active = true;
    }

    fn activate_location_table(&mut self) {
        self.loc_hashes.clear();
        self.loc_hashes.reserve(self.locs.len());
        for existing in &self.locs {
            self.loc_hashes.push(hash_location(existing));
        }
        let needed_capacity = (self.locs.len() * 2)
            .next_power_of_two()
            .max(LOCATION_TABLE_INITIAL_CAPACITY);
        if self.loc_buckets.len() >= needed_capacity {
            self.loc_buckets.fill(EMPTY_LOCATION_BUCKET);
            let mask = self.loc_buckets.len() - 1;
            for (location_index, &hash) in self.loc_hashes.iter().enumerate() {
                let mut bucket_index = location_bucket_slot(hash, mask);
                while self.loc_buckets[bucket_index] != EMPTY_LOCATION_BUCKET {
                    bucket_index = (bucket_index + 1) & mask;
                }
                self.loc_buckets[bucket_index] = location_index as u32;
            }
            self.loc_table_active = true;
        } else {
            self.grow_location_table(needed_capacity);
        }
    }

    fn find_location_bucket(&mut self, location: &DescriptorLocation) -> Result<u32, (u64, usize)> {
        if (self.locs.len() + 1) * 2 > self.loc_buckets.len() {
            let new_capacity = (self.loc_buckets.len() * 2).max(LOCATION_TABLE_INITIAL_CAPACITY);
            self.grow_location_table(new_capacity);
        }
        let hash = hash_location(location);
        let mask = self.loc_buckets.len() - 1;
        let mut bucket_index = location_bucket_slot(hash, mask);
        loop {
            let slot = self.loc_buckets[bucket_index];
            if slot == EMPTY_LOCATION_BUCKET {
                return Err((hash, bucket_index));
            }
            let entry_index = slot as usize;
            if self.loc_hashes[entry_index] == hash && self.locs[entry_index] == *location {
                return Ok(slot);
            }
            bucket_index = (bucket_index + 1) & mask;
        }
    }

    fn intern_loc_ref(&mut self, location: &DescriptorLocation) -> u32 {
        if !self.loc_table_active {
            if let Some(id) = self.locs.iter().position(|existing| existing == location) {
                return id as u32;
            }
            let id = self.locs.len() as u32;
            self.loc_root_bits.push(root_bit(location.root));
            self.locs.push(location.clone());
            if self.locs.len() > SMALL_LOC_LINEAR_LIMIT {
                self.activate_location_table();
            }
            return id;
        }
        match self.find_location_bucket(location) {
            Ok(existing_id) => existing_id,
            Err((hash, bucket_index)) => {
                let id = self.locs.len() as u32;
                self.loc_root_bits.push(root_bit(location.root));
                self.loc_hashes.push(hash);
                self.locs.push(location.clone());
                self.loc_buckets[bucket_index] = id;
                id
            }
        }
    }

    fn intern_loc(&mut self, loc: DescriptorLocation) -> u32 {
        if !self.loc_table_active {
            if let Some(id) = self.locs.iter().position(|existing| existing == &loc) {
                return id as u32;
            }
            let id = self.locs.len() as u32;
            self.loc_root_bits.push(root_bit(loc.root));
            self.locs.push(loc);
            if self.locs.len() > SMALL_LOC_LINEAR_LIMIT {
                self.activate_location_table();
            }
            return id;
        }
        match self.find_location_bucket(&loc) {
            Ok(existing_id) => existing_id,
            Err((hash, bucket_index)) => {
                let id = self.locs.len() as u32;
                self.loc_root_bits.push(root_bit(loc.root));
                self.loc_hashes.push(hash);
                self.locs.push(loc);
                self.loc_buckets[bucket_index] = id;
                id
            }
        }
    }

    #[inline]
    fn push_occurrence(&mut self, position_index: u32, location_index: u32) -> u32 {
        let occurrence_id = self.occ_pos.len() as u32;
        self.occ_pos.push(position_index);
        self.occ_loc.push(location_index);
        self.pred_head.push(u32::MAX);
        self.pending.push(occurrence_id);
        occurrence_id
    }

    #[inline]
    fn intern_occ(&mut self, position_index: u32, location_index: u32) -> u32 {
        let Some(&first) = self.first_occurrence.get(position_index as usize) else {
            return self.intern_additional_occurrence(position_index, location_index);
        };
        // reset clears occ_pos. A reused ID belonging to a different
        // position cannot match, so no per-walk table clear is necessary.
        if self.occ_pos.get(first as usize) != Some(&position_index) {
            let id = self.push_occurrence(position_index, location_index);
            self.first_occurrence[position_index as usize] = id;
            return id;
        }
        if self.occ_loc[first as usize] == location_index {
            return first;
        }
        self.intern_additional_occurrence(position_index, location_index)
    }

    fn intern_additional_occurrence(&mut self, position_index: u32, location_index: u32) -> u32 {
        let key = occ_key(position_index, location_index);
        if self.occ_keys.is_empty() {
            self.occ_keys = vec![OCC_EMPTY_KEY; OCC_INITIAL_CAPACITY];
            self.occ_vals = vec![u32::MAX; OCC_INITIAL_CAPACITY];
        } else if (self.occ_count + 1) * 2 > self.occ_keys.len() {
            self.grow_occ_table(self.occ_keys.len() * 2);
        }
        let mask = self.occ_keys.len() - 1;
        let mut bucket_index = occ_hash(key, mask);
        loop {
            let stored_key = self.occ_keys[bucket_index];
            if stored_key == key {
                return self.occ_vals[bucket_index];
            }
            if stored_key == OCC_EMPTY_KEY {
                let occurrence_id = self.push_occurrence(position_index, location_index);
                self.occ_keys[bucket_index] = key;
                self.occ_vals[bucket_index] = occurrence_id;
                self.occ_count += 1;
                return occurrence_id;
            }
            bucket_index = (bucket_index + 1) & mask;
        }
    }

    fn mark_live(&mut self, pos_idx: u32) {
        let slot = &mut self.live_pos_stamp[pos_idx as usize];
        if *slot != self.stamp {
            *slot = self.stamp;
            self.touched_live_pos.push(pos_idx);
        }
    }
}

thread_local! {
    static LIVE_POSITIONS_SCRATCH: RefCell<LivePositionsScratch> = RefCell::new(
        LivePositionsScratch::new()
    );
}

pub(crate) fn descriptor_location_live_positions(
    steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
) -> FlatIdSet<DescriptorPosition> {
    location_live_positions(
        steps,
        None,
        birth,
        descriptor,
        DescriptorStart::AfterDefinition,
        false,
        None,
        false,
        |_, _| false,
    )
    .live
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum DescriptorStart {
    AtEntry,
    AfterDefinition,
    OnEdgeTo(DescriptorPosition),
}

pub(super) type LocationsByPosition = FlatIdMap<DescriptorPosition, FlatIdSet<DescriptorLocation>>;

pub(super) struct DescriptorDemand {
    pub(super) escaped: bool,
    pub(super) live: FlatIdSet<DescriptorPosition>,
    pub(super) names: FlatIdMap<DescriptorPosition, FlatIdSet<DescriptorLocation>>,
}

/// Exact per-place dead-tail cutoff for `reference_ends::candidates`.
/// When `cutoff[place] == Some((block, stop_ordinal))`, `place` is never
/// touched again after `stop_ordinal - 1`, never escapes, is never borrowed
/// from, and the step from `stop_ordinal - 1` to `stop_ordinal` is a
/// single-predecessor plain fallthrough in an acyclic block graph. Neither
/// liveness nor reference-end eligibility can change past `(block, stop_ordinal)`,
/// so walks can stop propagating `place` there.
pub struct DeadTailCutoff {
    acyclic: bool, // True only when the machine's block graph is acyclic, validating linear fallthrough cutoffs.
    stops: Vec<Option<DescriptorPosition>>, // Indexed by `place.get() - 1`; `Some((block, ord))` halts propagation at `>= ord`.
}

impl DeadTailCutoff {
    pub(crate) fn new(acyclic: bool, stops: Vec<Option<DescriptorPosition>>) -> Self {
        Self { acyclic, stops }
    }

    pub(crate) fn is_acyclic(&self) -> bool {
        self.acyclic
    }

    pub(crate) fn stops_after(
        &self,
        place: semantic_vocabulary::PlaceId,
        at: DescriptorPosition,
    ) -> bool {
        let Some(place_index) = usize::try_from(place.get() - 1).ok() else {
            return false;
        };
        let Some(Some((block, stop_ordinal))) = self.stops.get(place_index).copied() else {
            return false;
        };
        at.0 == block && at.1 >= stop_ordinal
    }
}

pub(super) fn location_live_positions(
    steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
    predecessors: Option<&FlowPredecessors<'_>>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    start: DescriptorStart,
    borrowed_authority: bool,
    cutoff: Option<&DeadTailCutoff>,
    include_demanded: bool,
    needs_contents: impl Fn(DescriptorPosition, &DescriptorLocation) -> bool,
) -> DescriptorDemand {
    let owned_predecessors;
    let index = match predecessors {
        Some(predecessors) => predecessors,
        None => {
            owned_predecessors = FlowPredecessors::new(steps);
            &owned_predecessors
        }
    };
    let run = |scratch: &mut LivePositionsScratch| {
        location_live_positions_with_scratch(
            scratch,
            index,
            birth,
            descriptor,
            start,
            borrowed_authority,
            cutoff,
            include_demanded,
            &needs_contents,
        )
    };
    LIVE_POSITIONS_SCRATCH
        .try_with(|cell| match cell.try_borrow_mut() {
            Ok(mut scratch) => {
                let demand = run(&mut scratch);
                scratch.release_oversized();
                Some(demand)
            }
            Err(_) => None,
        })
        .ok()
        .flatten()
        .unwrap_or_else(|| {
            let mut scratch = LivePositionsScratch::new();
            run(&mut scratch)
        })
}

/// Compact version of `location_live_positions` returning sorted dense
/// `pos_idx` values in `index.positions` instead of a `BTreeSet<DescriptorPosition>`.
/// When `birth` is live without escape and `steps[birth].view_reborrow.is_some()`,
/// returns the observed locations at `birth` for `final_view_reborrow`.
pub(super) fn location_live_positions_compact_indexed(
    index: &FlowPredecessors<'_>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    start: DescriptorStart,
    borrowed_authority: bool,
    cutoff: Option<&DeadTailCutoff>,
    needs_contents: &impl Fn(DescriptorPosition, &DescriptorLocation) -> bool,
) -> (Vec<u32>, bool, Option<FlatIdSet<DescriptorLocation>>) {
    let run = |scratch: &mut LivePositionsScratch| {
        let has_escape = run_live_positions_with_scratch(
            scratch,
            index,
            birth,
            descriptor,
            start,
            borrowed_authority,
            cutoff,
            needs_contents,
        );
        let stamp = scratch.stamp;
        let mut live_pos = scratch.touched_live_pos.clone();
        if live_pos.len() > 1 && !live_pos.is_sorted() {
            live_pos.sort_unstable();
        }
        let birth_names = if !has_escape
            && let Some(birth_idx) = index.position_index(birth)
            && scratch.live_pos_stamp[birth_idx as usize] == stamp
            && index.steps[birth_idx as usize].view_reborrow.is_some()
        {
            let mut set = FlatIdSet::new();
            for (occ_id, (&pos_idx, &loc_idx)) in
                scratch.occ_pos.iter().zip(&scratch.occ_loc).enumerate()
            {
                if pos_idx == birth_idx && scratch.observed[occ_id] {
                    set.insert(scratch.locs[loc_idx as usize].clone());
                }
            }
            (!set.is_empty()).then_some(set)
        } else {
            None
        };
        (live_pos, has_escape, birth_names)
    };
    LIVE_POSITIONS_SCRATCH
        .try_with(|cell| match cell.try_borrow_mut() {
            Ok(mut scratch) => {
                let compact_result = run(&mut scratch);
                scratch.release_oversized();
                Some(compact_result)
            }
            Err(_) => None,
        })
        .ok()
        .flatten()
        .unwrap_or_else(|| {
            let mut scratch = LivePositionsScratch::new();
            run(&mut scratch)
        })
}

fn location_live_positions_with_scratch(
    scratch: &mut LivePositionsScratch,
    index: &FlowPredecessors<'_>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    start: DescriptorStart,
    borrowed_authority: bool,
    cutoff: Option<&DeadTailCutoff>,
    include_demanded: bool,
    needs_contents: &impl Fn(DescriptorPosition, &DescriptorLocation) -> bool,
) -> DescriptorDemand {
    let has_escape = run_live_positions_with_scratch(
        scratch,
        index,
        birth,
        descriptor,
        start,
        borrowed_authority,
        cutoff,
        needs_contents,
    );
    let stamp = scratch.stamp;
    let live = scratch
        .touched_live_pos
        .iter()
        .map(|&pos_idx| index.positions[pos_idx as usize])
        .collect();
    let mut names = LocationsByPosition::new();
    if include_demanded {
        names = demanded_names(scratch, &index.positions);
    } else if !has_escape
        && let Some(birth_idx) = index.position_index(birth)
        && scratch.live_pos_stamp[birth_idx as usize] == stamp
    {
        for (occ_id, (&pos_idx, &loc_idx)) in
            scratch.occ_pos.iter().zip(&scratch.occ_loc).enumerate()
        {
            if pos_idx == birth_idx && scratch.observed[occ_id] {
                names
                    .entry_or_default(birth)
                    .insert(scratch.locs[loc_idx as usize].clone());
            }
        }
    }
    DescriptorDemand {
        live,
        names,
        escaped: has_escape,
    }
}

/// Discovery order can put each new position near the front of the flat
/// map. Reuse the drained worklist to group occurrences in position order
/// so the map only appends. Occurrence IDs and their observation bits stay
/// paired throughout, including when several names share one position.
fn demanded_names(
    scratch: &mut LivePositionsScratch,
    positions: &[DescriptorPosition],
) -> LocationsByPosition {
    debug_assert!(scratch.pending.is_empty());
    for (id, &position_index) in scratch.occ_pos.iter().enumerate() {
        if scratch.observed[id]
            || scratch.escaped_pos_stamp[position_index as usize] == scratch.stamp
        {
            scratch.pending.push(id as u32);
        }
    }
    scratch
        .pending
        .sort_unstable_by_key(|&id| scratch.occ_pos[id as usize]);
    let mut names = LocationsByPosition::new();
    for id in scratch.pending.drain(..) {
        let position_index = scratch.occ_pos[id as usize];
        let loc = scratch.occ_loc[id as usize];
        names
            .entry_or_default(positions[position_index as usize])
            .insert(scratch.locs[loc as usize].clone());
    }
    names
}

fn run_live_positions_with_scratch(
    scratch: &mut LivePositionsScratch,
    index: &FlowPredecessors<'_>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    start: DescriptorStart,
    borrowed_authority: bool,
    cutoff: Option<&DeadTailCutoff>,
    needs_contents: &impl Fn(DescriptorPosition, &DescriptorLocation) -> bool,
) -> bool {
    let pos_count = index.positions.len();
    scratch.reset(pos_count);
    let stamp = scratch.stamp;

    match start {
        DescriptorStart::OnEdgeTo(target) => {
            if let Some(target_idx) = index.position_index(target) {
                let loc_idx = scratch.intern_loc_ref(descriptor);
                scratch.intern_occ(target_idx, loc_idx);
            }
        }
        DescriptorStart::AtEntry => {
            if let Some(birth_idx) = index.position_index(birth) {
                let loc_idx = scratch.intern_loc_ref(descriptor);
                scratch.intern_occ(birth_idx, loc_idx);
            }
        }
        DescriptorStart::AfterDefinition => {
            if let Some(birth_idx) = index.position_index(birth) {
                let step = index.steps[birth_idx as usize];
                let targets = index.edge_targets_for(birth_idx as usize);
                for (edge, &target_idx) in step.successors.iter().zip(targets) {
                    if target_idx == u32::MAX {
                        continue;
                    }
                    for name in edge.forward(descriptor) {
                        let loc_idx = scratch.intern_loc(name);
                        scratch.intern_occ(target_idx, loc_idx);
                    }
                }
            }
        }
    }

    while let Some(occ_id) = scratch.pending.pop() {
        let pos_idx = scratch.occ_pos[occ_id as usize];
        let loc_idx = scratch.occ_loc[occ_id as usize];
        let position = index.positions[pos_idx as usize];
        let step = index.steps[pos_idx as usize];
        let masks = index.root_masks[pos_idx as usize];
        let rbit = scratch.loc_root_bits[loc_idx as usize];
        {
            let name = &scratch.locs[loc_idx as usize];
            if (masks.observed & rbit) != 0 && index.step_observes_location(pos_idx as usize, name)
            {
                scratch.observations.push(occ_id);
                if step.may_escape
                    && !(borrowed_authority && step.invocation_addresses.contains(name))
                {
                    scratch.escaped.push(pos_idx);
                }
            } else if needs_contents(position, name) {
                scratch.observations.push(occ_id);
            }
            scratch.outputs.clear();
            if (masks.definitions & rbit) == 0
                || !index.step_any_def_contains(pos_idx as usize, name)
            {
                scratch.outputs.push(loc_idx);
            }
        }
        if (masks.derivations & rbit) != 0 {
            scratch.derived.clear();
            {
                let name = &scratch.locs[loc_idx as usize];
                let derived = &mut scratch.derived;
                index.step_for_each_deriv_from(pos_idx as usize, name, |source, result| {
                    if let Some(loc) = name.transported(source, result) {
                        derived.push(loc);
                    }
                });
            }
            let mut derived = std::mem::take(&mut scratch.derived);
            for derived_loc in derived.drain(..) {
                let derived_id = scratch.intern_loc(derived_loc);
                scratch.outputs.push(derived_id);
            }
            scratch.derived = derived;
        }
        let targets = index.edge_targets_for(pos_idx as usize);
        let out_count = scratch.outputs.len();
        for (edge, &target_idx) in step.successors.iter().zip(targets) {
            if target_idx == u32::MAX {
                continue;
            }
            if edge.is_plain_fallthrough() {
                for out_i in 0..out_count {
                    let out_loc = scratch.outputs[out_i];
                    if cutoff.is_some_and(|dead_tail_cutoff| {
                        dead_tail_cutoff.stops_after(scratch.locs[out_loc as usize].root, position)
                    }) {
                        continue;
                    }
                    let next_occ = scratch.intern_occ(target_idx, out_loc);
                    let edge_idx = scratch.pred_src.len() as u32;
                    scratch.pred_src.push(occ_id);
                    scratch.pred_next.push(scratch.pred_head[next_occ as usize]);
                    scratch.pred_head[next_occ as usize] = edge_idx;
                }
                continue;
            }
            for out_i in 0..out_count {
                let out_loc = scratch.outputs[out_i];
                if cutoff.is_some_and(|dead_tail_cutoff| {
                    dead_tail_cutoff.stops_after(scratch.locs[out_loc as usize].root, position)
                }) {
                    continue;
                }
                let destinations: Vec<DescriptorLocation> = {
                    let output = &scratch.locs[out_loc as usize];
                    let mut destinations = if borrowed_authority {
                        edge.forward_authority(output)
                    } else {
                        edge.forward(output)
                    };
                    if !edge.bindings.is_empty() {
                        destinations.extend(edge.bindings.iter().filter_map(|binding| {
                            let source = binding.indexed_borrow_source()?;
                            source.overlaps(output).then(|| binding.parameter.clone())
                        }));
                    }
                    destinations
                };
                for destination in destinations {
                    let dest_loc = scratch.intern_loc(destination);
                    let next_occ = scratch.intern_occ(target_idx, dest_loc);
                    let edge_idx = scratch.pred_src.len() as u32;
                    scratch.pred_src.push(occ_id);
                    scratch.pred_next.push(scratch.pred_head[next_occ as usize]);
                    scratch.pred_head[next_occ as usize] = edge_idx;
                }
            }
        }
    }

    scratch.observed.resize(scratch.occ_pos.len(), false);
    while let Some(occ_id) = scratch.observations.pop() {
        if scratch.observed[occ_id as usize] {
            continue;
        }
        scratch.observed[occ_id as usize] = true;
        let pos_idx = scratch.occ_pos[occ_id as usize];
        scratch.mark_live(pos_idx);
        let mut edge_idx = scratch.pred_head[occ_id as usize];
        while edge_idx != u32::MAX {
            let source_occurrence = scratch.pred_src[edge_idx as usize];
            if !scratch.observed[source_occurrence as usize] {
                scratch.observations.push(source_occurrence);
            }
            edge_idx = scratch.pred_next[edge_idx as usize];
        }
    }
    let has_escape = !scratch.escaped.is_empty();
    while let Some(pos_idx) = scratch.escaped.pop() {
        if scratch.escaped_pos_stamp[pos_idx as usize] == stamp {
            continue;
        }
        scratch.escaped_pos_stamp[pos_idx as usize] = stamp;
        scratch.mark_live(pos_idx);
        for &target_idx in index.edge_targets_for(pos_idx as usize) {
            if target_idx != u32::MAX && scratch.escaped_pos_stamp[target_idx as usize] != stamp {
                scratch.escaped.push(target_idx);
            }
        }
    }
    has_escape
}

#[test]
fn occurrence_ids_match_first_visit_order_across_walks() {
    let mut scratch = LivePositionsScratch::new();
    for positions in [64, 64, 7, 32, 64] {
        scratch.reset(positions);
        let mut seen = Vec::new();
        for location in [12, 9, 12, 4, 1, 4, 9, 8] {
            for step in 0..positions {
                let position = (step * 3 + location) % positions;
                let pair = (position as u32, location as u32);
                let expected = seen.iter().position(|row| *row == pair).unwrap_or_else(|| {
                    seen.push(pair);
                    seen.len() - 1
                });
                assert_eq!(scratch.intern_occ(pair.0, pair.1) as usize, expected);
            }
        }
        assert!(
            scratch
                .occ_pos
                .iter()
                .copied()
                .zip(scratch.occ_loc.iter().copied())
                .eq(seen)
        );
        assert!(
            scratch
                .pending
                .iter()
                .copied()
                .eq(0..scratch.occ_pos.len() as u32)
        );
        assert_eq!(scratch.pred_head, vec![u32::MAX; scratch.occ_pos.len()]);
    }
    scratch.reset(3);
    assert_eq!(scratch.intern_occ(1, 4), 0);
    scratch.reset(3);
    assert_eq!(scratch.intern_occ(2, 4), 0);
    assert_eq!(scratch.intern_occ(1, 4), 1);
    assert_eq!(scratch.intern_occ(2, 4), 0);
    for _ in 0..2 {
        scratch.reset(SCRATCH_RETENTION_LIMIT + 1);
        assert!(scratch.first_occurrence.is_empty());
        assert_eq!(scratch.intern_occ(7, 4), 0);
        assert_eq!(scratch.intern_occ(7, 5), 1);
        assert_eq!(scratch.intern_occ(7, 4), 0);
        scratch.release_oversized();
    }
}

#[test]
fn demanded_names_match_unordered_observed_and_escaped_occurrences() {
    use semantic_vocabulary::{BlockId, PlaceId};

    let positions: Vec<_> = (0..64).map(|i| (BlockId::new(1).unwrap(), i)).collect();
    let mut scratch = LivePositionsScratch::new();
    for shift in [0, 13] {
        scratch.reset(positions.len());
        let mut expected = LocationsByPosition::new();
        for root in [3, 1, 2] {
            let name = DescriptorLocation::whole(PlaceId::new(root).unwrap());
            let loc = scratch.intern_loc_ref(&name);
            for step in 0..64 {
                let pos = (step * 37 + shift) % 64;
                let id = scratch.intern_occ(pos, loc);
                let observed = (pos + root as u32).is_multiple_of(4);
                assert_eq!(id as usize, scratch.observed.len());
                scratch.observed.push(observed);
                if pos.is_multiple_of(5) {
                    scratch.escaped_pos_stamp[pos as usize] = scratch.stamp;
                }
                if observed || pos.is_multiple_of(5) {
                    expected
                        .entry_or_default(positions[pos as usize])
                        .insert(name.clone());
                }
            }
        }
        scratch.pending.clear();
        assert_eq!(demanded_names(&mut scratch, &positions), expected);
        assert!(scratch.pending.is_empty());
    }
}
