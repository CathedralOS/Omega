//! Backward liveness and demand computation for descriptor locations across a
//! machine's flow graph.

use super::lifetimes::root_bit;
use super::{DescriptorLocation, DescriptorPosition, DescriptorSteps, FlowPredecessors};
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
fn occ_key(position_index: u32, location_index: u32) -> u64 {
    ((location_index as u64) << 32) | (position_index as u64)
}

#[inline]
fn occ_hash(key: u64, mask: usize) -> usize {
    let mixed = key.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    ((mixed ^ (mixed >> 32)) as usize) & mask
}

#[derive(Clone, Copy)]
struct PositionScratchSlot {
    first_occurrence: u32,
    live_stamp: u32,
    escaped_stamp: u32,
}

impl PositionScratchSlot {
    const EMPTY: Self = Self {
        first_occurrence: u32::MAX,
        live_stamp: 0,
        escaped_stamp: 0,
    };
}

struct InternedLocation {
    location: DescriptorLocation,
    root_bit: u64,
    hash: u64,
    cutoff_stop: Option<DescriptorPosition>,
}

#[derive(Clone, Copy)]
struct OccurrenceSlot {
    pos: u32,
    loc: u32,
    pred_head: u32,
    observed: bool,
}

struct LivePositionsScratch {
    pos_count: usize, // Position count of the current machine; mismatch forces position slots to resize.
    stamp: u32, // Monotonic walk generation counter; wrapping to 0 clears position slots once.
    /// Per-position first occurrence and live/escaped walk stamps.
    pos_slots: Vec<PositionScratchSlot>,
    /// Additional locations at the same position use sparse packed `(key, occurrence_id)` slots.
    occ_table: Vec<(u64, u32)>,
    occ_count: usize,
    locs: Vec<InternedLocation>, // Interned locations for this walk; dense index is `loc_idx`.
    /// Flat open-addressing index table mapping location hashes to dense indices
    /// in `locs` without cloning `DescriptorLocation` into a separate map.
    loc_buckets: Vec<u32>,
    loc_table_active: bool, // Promoted once `locs.len() > SMALL_LOC_LINEAR_LIMIT`; below that we scan linearly.
    derived: Vec<DescriptorLocation>,
    occurrences: Vec<OccurrenceSlot>, // Dense `(pos_idx, loc_idx, pred_head, observed)` records per occurrence.
    pred_edges: Vec<(u32, u32)>, // Intrusive `(source_occurrence, next_edge)` backward demand edges.
    pending: Vec<u32>,
    observations: Vec<u32>,
    escaped: Vec<u32>,
    outputs: Vec<u32>,
    touched_live_pos: Vec<u32>, // Deduplicated dense position indices marked live during this walk.
}

impl LivePositionsScratch {
    fn new() -> Self {
        Self {
            pos_count: 0,
            stamp: 0,
            pos_slots: Vec::new(),
            occ_table: Vec::new(),
            occ_count: 0,
            locs: Vec::new(),
            loc_buckets: Vec::new(),
            loc_table_active: false,
            derived: Vec::new(),
            occurrences: Vec::new(),
            pred_edges: Vec::new(),
            pending: Vec::new(),
            observations: Vec::new(),
            escaped: Vec::new(),
            outputs: Vec::new(),
            touched_live_pos: Vec::new(),
        }
    }

    fn reset(&mut self, pos_count: usize) {
        self.locs.clear();
        if self.loc_table_active {
            self.loc_buckets.fill(EMPTY_LOCATION_BUCKET);
            self.loc_table_active = false;
        }
        self.derived.clear();
        self.occurrences.clear();
        self.pred_edges.clear();
        self.pending.clear();
        self.observations.clear();
        self.escaped.clear();
        self.outputs.clear();
        self.touched_live_pos.clear();
        if self.occ_count > 0 {
            self.occ_table.fill((OCC_EMPTY_KEY, u32::MAX));
            self.occ_count = 0;
        }

        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 || self.pos_count != pos_count {
            self.pos_count = pos_count;
            self.stamp = 1;
            self.pos_slots.clear();
            self.pos_slots.resize(pos_count, PositionScratchSlot::EMPTY);
        }
    }

    /// Releases oversized slabs after a large machine finishes so Rayon
    /// worker threads do not retain multi-megabyte thread-local scratch.
    fn release_oversized(&mut self) {
        self.locs.clear();
        if self.loc_table_active {
            self.loc_buckets.fill(EMPTY_LOCATION_BUCKET);
            self.loc_table_active = false;
        }
        self.derived.clear();
        if self.locs.capacity() > SCRATCH_RETENTION_LIMIT {
            self.locs = Vec::new();
        }
        if self.loc_buckets.capacity() > SCRATCH_RETENTION_LIMIT {
            self.loc_buckets = Vec::new();
            self.loc_table_active = false;
        }
        if self.derived.capacity() > SCRATCH_RETENTION_LIMIT {
            self.derived = Vec::new();
        }
        if self.occ_table.capacity() > SCRATCH_RETENTION_LIMIT {
            self.occ_table = Vec::new();
            self.occ_count = 0;
        }
        if self.occurrences.capacity() > SCRATCH_RETENTION_LIMIT {
            self.occurrences = Vec::new();
            self.pending = Vec::new();
            self.observations = Vec::new();
        }
        if self.pred_edges.capacity() > SCRATCH_RETENTION_LIMIT {
            self.pred_edges = Vec::new();
        }
        if self.pos_slots.capacity() > SCRATCH_RETENTION_LIMIT {
            self.pos_count = 0;
            self.stamp = 0;
            self.pos_slots = Vec::new();
            self.touched_live_pos = Vec::new();
            self.escaped = Vec::new();
        }
    }

    fn grow_occ_table(&mut self, new_capacity: usize) {
        debug_assert!(new_capacity.is_power_of_two());
        let mut new_table = vec![(OCC_EMPTY_KEY, u32::MAX); new_capacity];
        let mask = new_capacity - 1;
        for &(key, occurrence_id) in &self.occ_table {
            if key == OCC_EMPTY_KEY {
                continue;
            }
            let mut bucket_index = occ_hash(key, mask);
            while new_table[bucket_index].0 != OCC_EMPTY_KEY {
                bucket_index = (bucket_index + 1) & mask;
            }
            new_table[bucket_index] = (key, occurrence_id);
        }
        self.occ_table = new_table;
    }

    fn grow_location_table(&mut self, new_capacity: usize) {
        debug_assert!(new_capacity.is_power_of_two());
        let mut new_buckets = vec![EMPTY_LOCATION_BUCKET; new_capacity];
        let mask = new_capacity - 1;
        for (location_index, entry) in self.locs.iter().enumerate() {
            let mut bucket_index = location_bucket_slot(entry.hash, mask);
            while new_buckets[bucket_index] != EMPTY_LOCATION_BUCKET {
                bucket_index = (bucket_index + 1) & mask;
            }
            new_buckets[bucket_index] = location_index as u32;
        }
        self.loc_buckets = new_buckets;
        self.loc_table_active = true;
    }

    fn activate_location_table(&mut self) {
        for existing in &mut self.locs {
            existing.hash = hash_location(&existing.location);
        }
        let needed_capacity = (self.locs.len() * 2)
            .next_power_of_two()
            .max(LOCATION_TABLE_INITIAL_CAPACITY);
        if self.loc_buckets.len() >= needed_capacity {
            self.loc_buckets.fill(EMPTY_LOCATION_BUCKET);
            let mask = self.loc_buckets.len() - 1;
            for (location_index, entry) in self.locs.iter().enumerate() {
                let mut bucket_index = location_bucket_slot(entry.hash, mask);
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
            let entry = &self.locs[slot as usize];
            if entry.hash == hash && entry.location == *location {
                return Ok(slot);
            }
            bucket_index = (bucket_index + 1) & mask;
        }
    }

    fn intern_loc_ref(
        &mut self,
        location: &DescriptorLocation,
        cutoff: Option<&DeadTailCutoff>,
    ) -> u32 {
        if !self.loc_table_active {
            if let Some(id) = self
                .locs
                .iter()
                .position(|existing| existing.location == *location)
            {
                return id as u32;
            }
            let id = self.locs.len() as u32;
            let cutoff_stop = cutoff.and_then(|dead_tail| dead_tail.stop_for(location.root));
            self.locs.push(InternedLocation {
                root_bit: root_bit(location.root),
                location: location.clone(),
                hash: 0,
                cutoff_stop,
            });
            if self.locs.len() > SMALL_LOC_LINEAR_LIMIT {
                self.activate_location_table();
            }
            return id;
        }
        match self.find_location_bucket(location) {
            Ok(existing_id) => existing_id,
            Err((hash, bucket_index)) => {
                let id = self.locs.len() as u32;
                let cutoff_stop = cutoff.and_then(|dead_tail| dead_tail.stop_for(location.root));
                self.locs.push(InternedLocation {
                    root_bit: root_bit(location.root),
                    location: location.clone(),
                    hash,
                    cutoff_stop,
                });
                self.loc_buckets[bucket_index] = id;
                id
            }
        }
    }

    fn intern_loc(&mut self, loc: DescriptorLocation, cutoff: Option<&DeadTailCutoff>) -> u32 {
        if !self.loc_table_active {
            if let Some(id) = self
                .locs
                .iter()
                .position(|existing| existing.location == loc)
            {
                return id as u32;
            }
            let id = self.locs.len() as u32;
            let cutoff_stop = cutoff.and_then(|dead_tail| dead_tail.stop_for(loc.root));
            self.locs.push(InternedLocation {
                root_bit: root_bit(loc.root),
                location: loc,
                hash: 0,
                cutoff_stop,
            });
            if self.locs.len() > SMALL_LOC_LINEAR_LIMIT {
                self.activate_location_table();
            }
            return id;
        }
        match self.find_location_bucket(&loc) {
            Ok(existing_id) => existing_id,
            Err((hash, bucket_index)) => {
                let id = self.locs.len() as u32;
                let cutoff_stop = cutoff.and_then(|dead_tail| dead_tail.stop_for(loc.root));
                self.locs.push(InternedLocation {
                    root_bit: root_bit(loc.root),
                    location: loc,
                    hash,
                    cutoff_stop,
                });
                self.loc_buckets[bucket_index] = id;
                id
            }
        }
    }

    #[inline]
    fn push_occurrence(&mut self, position_index: u32, location_index: u32) -> u32 {
        let occurrence_id = self.occurrences.len() as u32;
        self.occurrences.push(OccurrenceSlot {
            pos: position_index,
            loc: location_index,
            pred_head: u32::MAX,
            observed: false,
        });
        self.pending.push(occurrence_id);
        occurrence_id
    }

    #[inline]
    fn intern_occ(&mut self, position_index: u32, location_index: u32) -> u32 {
        let first = self.pos_slots[position_index as usize].first_occurrence;
        // reset clears occurrences. A reused ID belonging to a different
        // position cannot match, so no per-walk table clear is necessary.
        if let Some(existing) = self.occurrences.get(first as usize)
            && existing.pos == position_index
        {
            if existing.loc == location_index {
                return first;
            }
            return self.intern_additional_occurrence(position_index, location_index);
        }
        let id = self.push_occurrence(position_index, location_index);
        self.pos_slots[position_index as usize].first_occurrence = id;
        id
    }

    fn intern_additional_occurrence(&mut self, position_index: u32, location_index: u32) -> u32 {
        let key = occ_key(position_index, location_index);
        if self.occ_table.is_empty() {
            self.occ_table = vec![(OCC_EMPTY_KEY, u32::MAX); OCC_INITIAL_CAPACITY];
        } else if (self.occ_count + 1) * 2 > self.occ_table.len() {
            self.grow_occ_table(self.occ_table.len() * 2);
        }
        let mask = self.occ_table.len() - 1;
        let mut bucket_index = occ_hash(key, mask);
        loop {
            let (stored_key, stored_val) = self.occ_table[bucket_index];
            if stored_key == key {
                return stored_val;
            }
            if stored_key == OCC_EMPTY_KEY {
                let occurrence_id = self.push_occurrence(position_index, location_index);
                self.occ_table[bucket_index] = (key, occurrence_id);
                self.occ_count += 1;
                return occurrence_id;
            }
            bucket_index = (bucket_index + 1) & mask;
        }
    }

    fn mark_live(&mut self, position_index: u32) {
        let slot = &mut self.pos_slots[position_index as usize].live_stamp;
        if *slot != self.stamp {
            *slot = self.stamp;
            self.touched_live_pos.push(position_index);
        }
    }
}

thread_local! {
    static LIVE_POSITIONS_SCRATCH: RefCell<LivePositionsScratch> = RefCell::new(
        LivePositionsScratch::new()
    );
}

pub(crate) fn purge_thread_local_scratch() {
    let _ = LIVE_POSITIONS_SCRATCH.try_with(|cell| {
        if let Ok(mut scratch) = cell.try_borrow_mut() {
            *scratch = LivePositionsScratch::new();
        }
    });
}

pub(crate) fn descriptor_location_live_positions(
    steps: &impl DescriptorSteps,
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

    #[inline]
    pub(crate) fn stop_for(
        &self,
        place: semantic_vocabulary::PlaceId,
    ) -> Option<DescriptorPosition> {
        let place_index = usize::try_from(place.get() - 1).ok()?;
        self.stops.get(place_index).copied().flatten()
    }
}

pub(super) fn location_live_positions(
    steps: &impl DescriptorSteps,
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
            && scratch.pos_slots[birth_idx as usize].live_stamp == stamp
            && index.steps[birth_idx as usize].view_reborrow.is_some()
        {
            let mut set = FlatIdSet::new();
            for occ in &scratch.occurrences {
                if occ.pos == birth_idx && occ.observed {
                    set.insert(scratch.locs[occ.loc as usize].location.clone());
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
        && scratch.pos_slots[birth_idx as usize].live_stamp == stamp
    {
        for occ in &scratch.occurrences {
            if occ.pos == birth_idx && occ.observed {
                names
                    .entry_or_default(birth)
                    .insert(scratch.locs[occ.loc as usize].location.clone());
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
    for (id, occ) in scratch.occurrences.iter().enumerate() {
        if occ.observed || scratch.pos_slots[occ.pos as usize].escaped_stamp == scratch.stamp {
            scratch.pending.push(id as u32);
        }
    }
    scratch
        .pending
        .sort_unstable_by_key(|&id| scratch.occurrences[id as usize].pos);
    let mut names = LocationsByPosition::new();
    for id in scratch.pending.drain(..) {
        let occ = scratch.occurrences[id as usize];
        names
            .entry_or_default(positions[occ.pos as usize])
            .insert(scratch.locs[occ.loc as usize].location.clone());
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
                let loc_idx = scratch.intern_loc_ref(descriptor, cutoff);
                scratch.intern_occ(target_idx, loc_idx);
            }
        }
        DescriptorStart::AtEntry => {
            if let Some(birth_idx) = index.position_index(birth) {
                let loc_idx = scratch.intern_loc_ref(descriptor, cutoff);
                scratch.intern_occ(birth_idx, loc_idx);
            }
        }
        DescriptorStart::AfterDefinition => {
            if let Some(birth_idx) = index.position_index(birth) {
                let step = index.steps[birth_idx as usize];
                let targets = index.edge_targets_for(birth_idx as usize);
                match step.flow_successors() {
                    super::FlowSuccessors::Fallthrough(_) => {
                        if let Some(&target_idx) = targets.first()
                            && target_idx != u32::MAX
                        {
                            let loc_idx = scratch.intern_loc_ref(descriptor, cutoff);
                            scratch.intern_occ(target_idx, loc_idx);
                        }
                    }
                    super::FlowSuccessors::Edges(edges) => {
                        for (edge, &target_idx) in edges.iter().zip(targets) {
                            if target_idx == u32::MAX {
                                continue;
                            }
                            if edge.is_plain_fallthrough() {
                                let loc_idx = scratch.intern_loc_ref(descriptor, cutoff);
                                scratch.intern_occ(target_idx, loc_idx);
                            } else {
                                for name in edge.forward(descriptor) {
                                    let loc_idx = scratch.intern_loc(name, cutoff);
                                    scratch.intern_occ(target_idx, loc_idx);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    while let Some(occ_id) = scratch.pending.pop() {
        let occ = scratch.occurrences[occ_id as usize];
        let position_index = occ.pos;
        let loc_idx = occ.loc;
        let position = index.positions[position_index as usize];
        let step = index.steps[position_index as usize];
        let masks = index.root_masks[position_index as usize];
        let rbit = scratch.locs[loc_idx as usize].root_bit;
        let survives_step = {
            let name = &scratch.locs[loc_idx as usize].location;
            if (masks.observed & rbit) != 0
                && index.step_observes_location(position_index as usize, name)
            {
                scratch.observations.push(occ_id);
                if step.may_escape
                    && !(borrowed_authority && step.invocation_addresses.contains(name))
                {
                    scratch.escaped.push(position_index);
                }
            } else if needs_contents(position, name) {
                scratch.observations.push(occ_id);
            }
            (masks.definitions & rbit) == 0
                || !index.step_any_def_contains(position_index as usize, name)
        };
        let has_derivations = (masks.derivations & rbit) != 0;
        let targets = index.edge_targets_for(position_index as usize);
        // Fast path: single plain fallthrough edge with no matching derivations
        // (most steps in a basic block) avoids populating `scratch.outputs`.
        if !has_derivations && step.plain_fallthrough_target().is_some() {
            let target_idx = targets[0];
            if survives_step && target_idx != u32::MAX {
                let stopped = scratch.locs[loc_idx as usize].cutoff_stop.is_some_and(
                    |(stop_block, stop_ordinal)| {
                        position.0 == stop_block && position.1 >= stop_ordinal
                    },
                );
                if !stopped {
                    let next_occ = scratch.intern_occ(target_idx, loc_idx);
                    let edge_index = scratch.pred_edges.len() as u32;
                    let next_head = &mut scratch.occurrences[next_occ as usize].pred_head;
                    scratch.pred_edges.push((occ_id, *next_head));
                    *next_head = edge_index;
                }
            }
            continue;
        }
        scratch.outputs.clear();
        if survives_step {
            scratch.outputs.push(loc_idx);
        }
        if has_derivations {
            scratch.derived.clear();
            {
                let name = &scratch.locs[loc_idx as usize].location;
                let derived = &mut scratch.derived;
                index.step_for_each_deriv_from(position_index as usize, name, |source, result| {
                    if let Some(loc) = name.transported(source, result) {
                        derived.push(loc);
                    }
                });
            }
            let mut derived = std::mem::take(&mut scratch.derived);
            for derived_loc in derived.drain(..) {
                let derived_id = scratch.intern_loc(derived_loc, cutoff);
                scratch.outputs.push(derived_id);
            }
            scratch.derived = derived;
        }
        let out_count = scratch.outputs.len();
        if let super::FlowSuccessors::Fallthrough(_) = step.flow_successors() {
            if let Some(&target_idx) = targets.first()
                && target_idx != u32::MAX
            {
                for out_i in 0..out_count {
                    let out_loc = scratch.outputs[out_i];
                    if scratch.locs[out_loc as usize].cutoff_stop.is_some_and(
                        |(stop_block, stop_ordinal)| {
                            position.0 == stop_block && position.1 >= stop_ordinal
                        },
                    ) {
                        continue;
                    }
                    let next_occ = scratch.intern_occ(target_idx, out_loc);
                    let edge_index = scratch.pred_edges.len() as u32;
                    let next_head = &mut scratch.occurrences[next_occ as usize].pred_head;
                    scratch.pred_edges.push((occ_id, *next_head));
                    *next_head = edge_index;
                }
            }
            continue;
        }
        for (edge, &target_idx) in step.successors.iter().zip(targets) {
            if target_idx == u32::MAX {
                continue;
            }
            if edge.is_plain_fallthrough() {
                for out_i in 0..out_count {
                    let out_loc = scratch.outputs[out_i];
                    if scratch.locs[out_loc as usize].cutoff_stop.is_some_and(
                        |(stop_block, stop_ordinal)| {
                            position.0 == stop_block && position.1 >= stop_ordinal
                        },
                    ) {
                        continue;
                    }
                    let next_occ = scratch.intern_occ(target_idx, out_loc);
                    let edge_index = scratch.pred_edges.len() as u32;
                    let next_head = &mut scratch.occurrences[next_occ as usize].pred_head;
                    scratch.pred_edges.push((occ_id, *next_head));
                    *next_head = edge_index;
                }
                continue;
            }
            if edge.effects.is_empty() {
                let binding_source_mask = if edge.bindings.is_empty() {
                    0u64
                } else {
                    edge.bindings.iter().fold(0u64, |mask, binding| {
                        mask | root_bit(binding.source.observation().root)
                    })
                };
                for out_i in 0..out_count {
                    let out_loc = scratch.outputs[out_i];
                    if scratch.locs[out_loc as usize].cutoff_stop.is_some_and(
                        |(stop_block, stop_ordinal)| {
                            position.0 == stop_block && position.1 >= stop_ordinal
                        },
                    ) {
                        continue;
                    }
                    let (survives, out_rbit) = {
                        let entry = &scratch.locs[out_loc as usize];
                        let output = &entry.location;
                        let killed = (!edge.borrowed_header_ends.is_empty()
                            && output.path.is_empty()
                            && edge.borrowed_header_ends.contains(&output.root))
                            || edge
                                .parameters
                                .iter()
                                .chain(&edge.definitions)
                                .any(|definition| definition.contains(output));
                        (!killed, entry.root_bit)
                    };
                    if survives {
                        let next_occ = scratch.intern_occ(target_idx, out_loc);
                        let edge_index = scratch.pred_edges.len() as u32;
                        let next_head = &mut scratch.occurrences[next_occ as usize].pred_head;
                        scratch.pred_edges.push((occ_id, *next_head));
                        *next_head = edge_index;
                    }
                    if (binding_source_mask & out_rbit) != 0 {
                        scratch.derived.clear();
                        {
                            let output = &scratch.locs[out_loc as usize].location;
                            let derived = &mut scratch.derived;
                            if borrowed_authority {
                                for (actual, parameter) in edge.authority_derivations() {
                                    if let Some(moved) = output.transported(actual, parameter) {
                                        derived.push(moved);
                                    }
                                }
                                derived.extend(edge.borrowed_authority(output));
                            } else {
                                for (actual, parameter) in edge.derivations() {
                                    if let Some(moved) = output.transported(actual, parameter) {
                                        derived.push(moved);
                                    }
                                }
                            }
                            for binding in &edge.bindings {
                                if let Some(source) = binding.indexed_borrow_source()
                                    && source.overlaps(output)
                                {
                                    derived.push(binding.parameter.clone());
                                }
                            }
                        }
                        let mut derived = std::mem::take(&mut scratch.derived);
                        for destination in derived.drain(..) {
                            let dest_loc = scratch.intern_loc(destination, cutoff);
                            let next_occ = scratch.intern_occ(target_idx, dest_loc);
                            let edge_index = scratch.pred_edges.len() as u32;
                            let next_head = &mut scratch.occurrences[next_occ as usize].pred_head;
                            scratch.pred_edges.push((occ_id, *next_head));
                            *next_head = edge_index;
                        }
                        scratch.derived = derived;
                    }
                }
                continue;
            }
            for out_i in 0..out_count {
                let out_loc = scratch.outputs[out_i];
                if scratch.locs[out_loc as usize].cutoff_stop.is_some_and(
                    |(stop_block, stop_ordinal)| {
                        position.0 == stop_block && position.1 >= stop_ordinal
                    },
                ) {
                    continue;
                }
                let destinations: Vec<DescriptorLocation> = {
                    let output = &scratch.locs[out_loc as usize].location;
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
                    let dest_loc = scratch.intern_loc(destination, cutoff);
                    let next_occ = scratch.intern_occ(target_idx, dest_loc);
                    let edge_index = scratch.pred_edges.len() as u32;
                    let next_head = &mut scratch.occurrences[next_occ as usize].pred_head;
                    scratch.pred_edges.push((occ_id, *next_head));
                    *next_head = edge_index;
                }
            }
        }
    }

    while let Some(occ_id) = scratch.observations.pop() {
        let occ = &mut scratch.occurrences[occ_id as usize];
        if occ.observed {
            continue;
        }
        occ.observed = true;
        let position_index = occ.pos;
        let mut edge_index = occ.pred_head;
        scratch.mark_live(position_index);
        while edge_index != u32::MAX {
            let (source_occurrence, next_edge) = scratch.pred_edges[edge_index as usize];
            if !scratch.occurrences[source_occurrence as usize].observed {
                scratch.observations.push(source_occurrence);
            }
            edge_index = next_edge;
        }
    }
    let has_escape = !scratch.escaped.is_empty();
    while let Some(position_index) = scratch.escaped.pop() {
        if scratch.pos_slots[position_index as usize].escaped_stamp == stamp {
            continue;
        }
        scratch.pos_slots[position_index as usize].escaped_stamp = stamp;
        scratch.mark_live(position_index);
        for &target_idx in index.edge_targets_for(position_index as usize) {
            if target_idx != u32::MAX
                && scratch.pos_slots[target_idx as usize].escaped_stamp != stamp
            {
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
                .occurrences
                .iter()
                .map(|occ| (occ.pos, occ.loc))
                .eq(seen)
        );
        assert!(
            scratch
                .pending
                .iter()
                .copied()
                .eq(0..scratch.occurrences.len() as u32)
        );
        assert!(
            scratch
                .occurrences
                .iter()
                .all(|occ| occ.pred_head == u32::MAX)
        );
    }
    scratch.reset(3);
    assert_eq!(scratch.intern_occ(1, 4), 0);
    scratch.reset(3);
    assert_eq!(scratch.intern_occ(2, 4), 0);
    assert_eq!(scratch.intern_occ(1, 4), 1);
    assert_eq!(scratch.intern_occ(2, 4), 0);
    for _ in 0..2 {
        scratch.reset(SCRATCH_RETENTION_LIMIT + 1);
        assert_eq!(scratch.intern_occ(7, 4), 0);
        assert_eq!(scratch.intern_occ(7, 5), 1);
        assert_eq!(scratch.intern_occ(7, 4), 0);
        scratch.release_oversized();
        assert!(scratch.pos_slots.is_empty());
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
            let loc = scratch.intern_loc_ref(&name, None);
            for step in 0..64 {
                let pos = (step * 37 + shift) % 64;
                let id = scratch.intern_occ(pos, loc);
                let observed = (pos + root as u32).is_multiple_of(4);
                scratch.occurrences[id as usize].observed = observed;
                if pos.is_multiple_of(5) {
                    scratch.pos_slots[pos as usize].escaped_stamp = scratch.stamp;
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
