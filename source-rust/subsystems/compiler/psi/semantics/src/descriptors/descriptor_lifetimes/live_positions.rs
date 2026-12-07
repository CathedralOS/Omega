//! Backward liveness and demand computation for descriptor locations across a
//! machine's flow graph.

use super::lifetimes::root_bit;
use super::{DescriptorFlowStep, DescriptorLocation, DescriptorPosition, FlowPredecessors};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

const SMALL_LOC_LINEAR_LIMIT: usize = 8;

struct LivePositionsScratch {
    pos_count: usize,
    stamp: u32,
    occ_stamp: Vec<u32>,
    occ_id: Vec<u32>,
    locs: Vec<DescriptorLocation>,
    loc_root_bits: Vec<u64>,
    loc_ids: BTreeMap<DescriptorLocation, u32>,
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
    const fn new() -> Self {
        Self {
            pos_count: 0,
            stamp: 0,
            occ_stamp: Vec::new(),
            occ_id: Vec::new(),
            locs: Vec::new(),
            loc_root_bits: Vec::new(),
            loc_ids: BTreeMap::new(),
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

        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 || self.pos_count != pos_count {
            self.pos_count = pos_count;
            self.stamp = 1;
            self.occ_stamp.clear();
            self.occ_id.clear();
            if self.occ_stamp.capacity() > 1_048_576 {
                self.occ_stamp.shrink_to(0);
                self.occ_id.shrink_to(0);
            }
            self.live_pos_stamp.clear();
            self.live_pos_stamp.resize(pos_count, 0);
            self.escaped_pos_stamp.clear();
            self.escaped_pos_stamp.resize(pos_count, 0);
        }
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
        let slot = loc_idx as usize * self.pos_count + pos_idx as usize;
        if slot >= self.occ_stamp.len() {
            let new_len = (loc_idx as usize + 1) * self.pos_count;
            self.occ_stamp.resize(new_len, 0);
            self.occ_id.resize(new_len, u32::MAX);
        }
        if self.occ_stamp[slot] == self.stamp {
            return self.occ_id[slot];
        }
        let id = self.occ_pos.len() as u32;
        self.occ_stamp[slot] = self.stamp;
        self.occ_id[slot] = id;
        self.occ_pos.push(pos_idx);
        self.occ_loc.push(loc_idx);
        self.pred_head.push(u32::MAX);
        self.pending.push(id);
        id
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
    static LIVE_POSITIONS_SCRATCH: RefCell<LivePositionsScratch> = const {
        RefCell::new(LivePositionsScratch::new())
    };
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
            Ok(mut scratch) => Some(run(&mut scratch)),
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
            if (masks.observed & rbit) != 0
                && step
                    .observed_inputs()
                    .any(|input| input.contains(name) || name.contains(input))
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
                || !step
                    .definitions
                    .iter()
                    .any(|definition| definition.contains(name))
            {
                scratch.outputs.push(loc_idx);
            }
        }
        if (masks.derivations & rbit) != 0 {
            let derived: Vec<DescriptorLocation> = {
                let name = &scratch.locs[loc_idx as usize];
                step.derivations
                    .iter()
                    .filter_map(|(source, result)| name.transported(source, result))
                    .collect()
            };
            for derived_loc in derived {
                let derived_id = scratch.intern_loc(derived_loc);
                scratch.outputs.push(derived_id);
            }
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
