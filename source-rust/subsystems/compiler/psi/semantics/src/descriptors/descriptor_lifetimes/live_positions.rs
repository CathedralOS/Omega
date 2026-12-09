//! Backward liveness and demand computation for descriptor locations across a
//! machine's flow graph.

use super::lifetimes::root_bit;
use super::{DescriptorFlowStep, DescriptorLocation, DescriptorPosition, FlowPredecessors};
use arena::BuildIndexHasher;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};

const SMALL_LOC_LINEAR_LIMIT: usize = 8;

const OCC_EMPTY_KEY: u64 = u64::MAX;
const OCC_INITIAL_CAPACITY: usize = 64;
const SCRATCH_RETENTION_LIMIT: usize = 16_384;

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
    pos_count: usize,
    stamp: u32,
    /// Flat open-addressing hash slab mapping `(loc_idx << 32) | pos_idx` to
    /// dense occurrence IDs (`0..occ_pos.len()`), sizing memory to actual
    /// visited `(pos, loc)` pairs instead of `|locs| * |positions|`.
    occ_keys: Vec<u64>,
    occ_vals: Vec<u32>,
    occ_count: usize,
    locs: Vec<DescriptorLocation>,
    loc_root_bits: Vec<u64>,
    loc_ids: HashMap<DescriptorLocation, u32, BuildIndexHasher>,
    derived: Vec<DescriptorLocation>,
    occ_pos: Vec<u32>,
    occ_loc: Vec<u32>,
    pred_head: Vec<u32>,
    pred_src: Vec<u32>,
    pred_next: Vec<u32>,
    pending: Vec<u32>,
    observations: Vec<u32>,
    escaped: Vec<u32>,
    outputs: Vec<u32>,
    observed: Vec<bool>,
    live_pos_stamp: Vec<u32>,
    touched_live_pos: Vec<u32>,
    escaped_pos_stamp: Vec<u32>,
}

impl LivePositionsScratch {
    fn new() -> Self {
        Self {
            pos_count: 0,
            stamp: 0,
            occ_keys: Vec::new(),
            occ_vals: Vec::new(),
            occ_count: 0,
            locs: Vec::new(),
            loc_root_bits: Vec::new(),
            loc_ids: HashMap::with_hasher(BuildIndexHasher),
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
        self.loc_ids.clear();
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
        self.loc_ids.clear();
        self.derived.clear();
        if self.locs.capacity() > SCRATCH_RETENTION_LIMIT {
            self.locs = Vec::new();
            self.loc_root_bits = Vec::new();
            self.loc_ids = HashMap::with_hasher(BuildIndexHasher);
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
            self.live_pos_stamp = Vec::new();
            self.escaped_pos_stamp = Vec::new();
            self.touched_live_pos = Vec::new();
            self.escaped = Vec::new();
        }
    }

    fn grow_occ_table(&mut self, new_cap: usize) {
        debug_assert!(new_cap.is_power_of_two());
        let mut new_keys = vec![OCC_EMPTY_KEY; new_cap];
        let mut new_vals = vec![u32::MAX; new_cap];
        let mask = new_cap - 1;
        for (&key, &val) in self.occ_keys.iter().zip(&self.occ_vals) {
            if key == OCC_EMPTY_KEY {
                continue;
            }
            let mut idx = occ_hash(key, mask);
            while new_keys[idx] != OCC_EMPTY_KEY {
                idx = (idx + 1) & mask;
            }
            new_keys[idx] = key;
            new_vals[idx] = val;
        }
        self.occ_keys = new_keys;
        self.occ_vals = new_vals;
    }

    fn intern_loc(&mut self, loc: DescriptorLocation) -> u32 {
        if self.loc_ids.is_empty() {
            if let Some(id) = self.locs.iter().position(|existing| existing == &loc) {
                return id as u32;
            }
            let id = self.locs.len() as u32;
            self.loc_root_bits.push(root_bit(loc.root));
            self.locs.push(loc);
            if self.locs.len() > SMALL_LOC_LINEAR_LIMIT {
                for (idx, existing) in self.locs.iter().enumerate() {
                    self.loc_ids.insert(existing.clone(), idx as u32);
                }
            }
            return id;
        }
        if let Some(&id) = self.loc_ids.get(&loc) {
            return id;
        }
        let id = self.locs.len() as u32;
        self.loc_root_bits.push(root_bit(loc.root));
        self.loc_ids.insert(loc.clone(), id);
        self.locs.push(loc);
        id
    }

    fn intern_occ(&mut self, pos_idx: u32, loc_idx: u32) -> u32 {
        let key = occ_key(pos_idx, loc_idx);
        if self.occ_keys.is_empty() {
            self.occ_keys = vec![OCC_EMPTY_KEY; OCC_INITIAL_CAPACITY];
            self.occ_vals = vec![u32::MAX; OCC_INITIAL_CAPACITY];
        } else if (self.occ_count + 1) * 2 > self.occ_keys.len() {
            self.grow_occ_table(self.occ_keys.len() * 2);
        }
        let mask = self.occ_keys.len() - 1;
        let mut idx = occ_hash(key, mask);
        loop {
            let existing = self.occ_keys[idx];
            if existing == key {
                return self.occ_vals[idx];
            }
            if existing == OCC_EMPTY_KEY {
                let id = self.occ_pos.len() as u32;
                self.occ_keys[idx] = key;
                self.occ_vals[idx] = id;
                self.occ_count += 1;
                self.occ_pos.push(pos_idx);
                self.occ_loc.push(loc_idx);
                self.pred_head.push(u32::MAX);
                self.pending.push(id);
                return id;
            }
            idx = (idx + 1) & mask;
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
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
) -> BTreeSet<DescriptorPosition> {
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

pub(super) type LocationsByPosition = BTreeMap<DescriptorPosition, BTreeSet<DescriptorLocation>>;

pub(super) struct DescriptorDemand {
    pub(super) escaped: bool,
    pub(super) live: BTreeSet<DescriptorPosition>,
    pub(super) names: BTreeMap<DescriptorPosition, BTreeSet<DescriptorLocation>>,
}

/// Exact per-place dead-tail cutoff for `reference_ends::candidates`.
/// When `cutoff[place] == Some((block, stop_ordinal))`, `place` is never
/// touched again after `stop_ordinal - 1`, never escapes, is never borrowed
/// from, and the step from `stop_ordinal - 1` to `stop_ordinal` is a
/// single-predecessor plain fallthrough in an acyclic block graph. Neither
/// liveness nor reference-end eligibility can change past `(block, stop_ordinal)`,
/// so walks can stop propagating `place` there.
pub struct DeadTailCutoff {
    acyclic: bool,
    stops: Vec<Option<DescriptorPosition>>,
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
        let Some(idx) = usize::try_from(place.get() - 1).ok() else {
            return false;
        };
        let Some(Some((block, stop_ordinal))) = self.stops.get(idx).copied() else {
            return false;
        };
        at.0 == block && at.1 >= stop_ordinal
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn location_live_positions(
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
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
#[allow(clippy::too_many_arguments)]
pub(super) fn location_live_positions_compact_indexed(
    index: &FlowPredecessors<'_>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    start: DescriptorStart,
    borrowed_authority: bool,
    cutoff: Option<&DeadTailCutoff>,
    needs_contents: &impl Fn(DescriptorPosition, &DescriptorLocation) -> bool,
) -> (Vec<u32>, bool, Option<BTreeSet<DescriptorLocation>>) {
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
        live_pos.sort_unstable();
        let birth_names = if !has_escape
            && let Some(birth_idx) = index.position_index(birth)
            && scratch.live_pos_stamp[birth_idx as usize] == stamp
            && index.steps[birth_idx as usize].view_reborrow.is_some()
        {
            let mut set = BTreeSet::new();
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
                let res = run(&mut scratch);
                scratch.release_oversized();
                Some(res)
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

#[allow(clippy::too_many_arguments)]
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
    let mut live = BTreeSet::new();
    for &pos_idx in &scratch.touched_live_pos {
        live.insert(index.positions[pos_idx as usize]);
    }
    let mut names = BTreeMap::<DescriptorPosition, BTreeSet<DescriptorLocation>>::new();
    if include_demanded {
        for (occ_id, (&pos_idx, &loc_idx)) in
            scratch.occ_pos.iter().zip(&scratch.occ_loc).enumerate()
        {
            if scratch.observed[occ_id] || scratch.escaped_pos_stamp[pos_idx as usize] == stamp {
                names
                    .entry(index.positions[pos_idx as usize])
                    .or_default()
                    .insert(scratch.locs[loc_idx as usize].clone());
            }
        }
    } else if !has_escape
        && let Some(birth_idx) = index.position_index(birth)
        && scratch.live_pos_stamp[birth_idx as usize] == stamp
    {
        for (occ_id, (&pos_idx, &loc_idx)) in
            scratch.occ_pos.iter().zip(&scratch.occ_loc).enumerate()
        {
            if pos_idx == birth_idx && scratch.observed[occ_id] {
                names
                    .entry(birth)
                    .or_default()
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

#[allow(clippy::too_many_arguments)]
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
                let loc_idx = scratch.intern_loc(descriptor.clone());
                scratch.intern_occ(target_idx, loc_idx);
            }
        }
        DescriptorStart::AtEntry => {
            if let Some(birth_idx) = index.position_index(birth) {
                let loc_idx = scratch.intern_loc(descriptor.clone());
                scratch.intern_occ(birth_idx, loc_idx);
            }
        }
        DescriptorStart::AfterDefinition => {
            if let Some(birth_idx) = index.position_index(birth) {
                let step = index.steps[birth_idx as usize];
                let targets = &index.edge_targets[birth_idx as usize];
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
            for derived_idx in 0..scratch.derived.len() {
                let derived_loc = std::mem::replace(
                    &mut scratch.derived[derived_idx],
                    DescriptorLocation::whole(semantic_vocabulary::PlaceId::new(1).expect("1")),
                );
                let derived_id = scratch.intern_loc(derived_loc);
                scratch.outputs.push(derived_id);
            }
            scratch.derived.clear();
        }
        let targets = &index.edge_targets[pos_idx as usize];
        let out_count = scratch.outputs.len();
        for (edge, &target_idx) in step.successors.iter().zip(targets) {
            if target_idx == u32::MAX {
                continue;
            }
            if edge.is_plain_fallthrough() {
                for out_i in 0..out_count {
                    let out_loc = scratch.outputs[out_i];
                    if cutoff.is_some_and(|c| {
                        c.stops_after(scratch.locs[out_loc as usize].root, position)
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
                if cutoff
                    .is_some_and(|c| c.stops_after(scratch.locs[out_loc as usize].root, position))
                {
                    continue;
                }
                let destinations: Vec<DescriptorLocation> = {
                    let output = &scratch.locs[out_loc as usize];
                    let mut destinations = if borrowed_authority {
                        edge.forward_authority(output)
                    } else {
                        edge.forward(output)
                    };
                    destinations.extend(edge.bindings.iter().filter_map(|binding| {
                        let source = binding.indexed_borrow_source()?;
                        source.overlaps(output).then(|| binding.parameter.clone())
                    }));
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
            let src = scratch.pred_src[edge_idx as usize];
            if !scratch.observed[src as usize] {
                scratch.observations.push(src);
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
        for &target_idx in &index.edge_targets[pos_idx as usize] {
            if target_idx != u32::MAX && scratch.escaped_pos_stamp[target_idx as usize] != stamp {
                scratch.escaped.push(target_idx);
            }
        }
    }
    has_escape
}
