//! Backward liveness and demand computation for descriptor locations across a
//! machine's flow graph.

use super::{DescriptorFlowStep, DescriptorLocation, DescriptorPosition, FlowPredecessors};
use std::collections::{BTreeMap, BTreeSet};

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
    let pos_count = index.positions.len();
    let mut locs: Vec<DescriptorLocation> = Vec::with_capacity(16);
    let mut loc_ids: BTreeMap<DescriptorLocation, u32> = BTreeMap::new();
    let intern_loc = |locs: &mut Vec<DescriptorLocation>,
                      loc_ids: &mut BTreeMap<DescriptorLocation, u32>,
                      loc: DescriptorLocation|
     -> u32 {
        if let Some(&id) = loc_ids.get(&loc) {
            return id;
        }
        let id = locs.len() as u32;
        loc_ids.insert(loc.clone(), id);
        locs.push(loc);
        id
    };
    let mut occ_table: Vec<u32> = Vec::new();
    let mut occ_pos: Vec<u32> = Vec::new();
    let mut occ_loc: Vec<u32> = Vec::new();
    let mut pred_head: Vec<u32> = Vec::new();
    let mut pred_src: Vec<u32> = Vec::new();
    let mut pred_next: Vec<u32> = Vec::new();
    let mut pending: Vec<u32> = Vec::new();
    let intern_occ = |occ_table: &mut Vec<u32>,
                      occ_pos: &mut Vec<u32>,
                      occ_loc: &mut Vec<u32>,
                      pred_head: &mut Vec<u32>,
                      pending: &mut Vec<u32>,
                      pos_idx: u32,
                      loc_idx: u32|
     -> u32 {
        let slot = loc_idx as usize * pos_count + pos_idx as usize;
        if slot >= occ_table.len() {
            occ_table.resize((loc_idx as usize + 1) * pos_count, u32::MAX);
        }
        let existing = occ_table[slot];
        if existing != u32::MAX {
            return existing;
        }
        let id = occ_pos.len() as u32;
        occ_table[slot] = id;
        occ_pos.push(pos_idx);
        occ_loc.push(loc_idx);
        pred_head.push(u32::MAX);
        pending.push(id);
        id
    };

    match start {
        DescriptorStart::OnEdgeTo(target) => {
            if let Some(target_idx) = index.position_index(target) {
                let loc_idx = intern_loc(&mut locs, &mut loc_ids, descriptor.clone());
                intern_occ(
                    &mut occ_table,
                    &mut occ_pos,
                    &mut occ_loc,
                    &mut pred_head,
                    &mut pending,
                    target_idx,
                    loc_idx,
                );
            }
        }
        DescriptorStart::AtEntry => {
            if let Some(birth_idx) = index.position_index(birth) {
                let loc_idx = intern_loc(&mut locs, &mut loc_ids, descriptor.clone());
                intern_occ(
                    &mut occ_table,
                    &mut occ_pos,
                    &mut occ_loc,
                    &mut pred_head,
                    &mut pending,
                    birth_idx,
                    loc_idx,
                );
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
                        let loc_idx = intern_loc(&mut locs, &mut loc_ids, name);
                        intern_occ(
                            &mut occ_table,
                            &mut occ_pos,
                            &mut occ_loc,
                            &mut pred_head,
                            &mut pending,
                            target_idx,
                            loc_idx,
                        );
                    }
                }
            }
        }
    }

    let mut observations: Vec<u32> = Vec::new();
    let mut escaped: Vec<u32> = Vec::new();
    let mut outputs: Vec<u32> = Vec::new();
    while let Some(occ_id) = pending.pop() {
        let pos_idx = occ_pos[occ_id as usize];
        let loc_idx = occ_loc[occ_id as usize];
        let position = index.positions[pos_idx as usize];
        let step = index.steps[pos_idx as usize];
        {
            let name = &locs[loc_idx as usize];
            if step
                .observed_inputs()
                .any(|input| input.contains(name) || name.contains(input))
            {
                observations.push(occ_id);
                if step.may_escape
                    && !(borrowed_authority && step.invocation_addresses.contains(name))
                {
                    escaped.push(pos_idx);
                }
            } else if needs_contents(position, name) {
                observations.push(occ_id);
            }
            outputs.clear();
            if !step
                .definitions
                .iter()
                .any(|definition| definition.contains(name))
            {
                outputs.push(loc_idx);
            }
        }
        if !step.derivations.is_empty() {
            let derived: Vec<DescriptorLocation> = {
                let name = &locs[loc_idx as usize];
                step.derivations
                    .iter()
                    .filter_map(|(source, result)| name.transported(source, result))
                    .collect()
            };
            for derived_loc in derived {
                outputs.push(intern_loc(&mut locs, &mut loc_ids, derived_loc));
            }
        }
        let targets = &index.edge_targets[pos_idx as usize];
        for (edge, &target_idx) in step.successors.iter().zip(targets) {
            if target_idx == u32::MAX {
                continue;
            }
            if edge.is_plain_fallthrough() {
                for &out_loc in &outputs {
                    if cutoff.is_some_and(|c| c.stops_after(locs[out_loc as usize].root, position))
                    {
                        continue;
                    }
                    let next_occ = intern_occ(
                        &mut occ_table,
                        &mut occ_pos,
                        &mut occ_loc,
                        &mut pred_head,
                        &mut pending,
                        target_idx,
                        out_loc,
                    );
                    let edge_idx = pred_src.len() as u32;
                    pred_src.push(occ_id);
                    pred_next.push(pred_head[next_occ as usize]);
                    pred_head[next_occ as usize] = edge_idx;
                }
                continue;
            }
            for &out_loc in &outputs {
                if cutoff.is_some_and(|c| c.stops_after(locs[out_loc as usize].root, position)) {
                    continue;
                }
                let destinations: Vec<DescriptorLocation> = {
                    let output = &locs[out_loc as usize];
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
                    let dest_loc = intern_loc(&mut locs, &mut loc_ids, destination);
                    let next_occ = intern_occ(
                        &mut occ_table,
                        &mut occ_pos,
                        &mut occ_loc,
                        &mut pred_head,
                        &mut pending,
                        target_idx,
                        dest_loc,
                    );
                    let edge_idx = pred_src.len() as u32;
                    pred_src.push(occ_id);
                    pred_next.push(pred_head[next_occ as usize]);
                    pred_head[next_occ as usize] = edge_idx;
                }
            }
        }
    }

    let mut observed = vec![false; occ_pos.len()];
    let mut live_pos = vec![false; pos_count];
    while let Some(occ_id) = observations.pop() {
        if observed[occ_id as usize] {
            continue;
        }
        observed[occ_id as usize] = true;
        live_pos[occ_pos[occ_id as usize] as usize] = true;
        let mut edge_idx = pred_head[occ_id as usize];
        while edge_idx != u32::MAX {
            let src = pred_src[edge_idx as usize];
            if !observed[src as usize] {
                observations.push(src);
            }
            edge_idx = pred_next[edge_idx as usize];
        }
    }
    let has_escape = !escaped.is_empty();
    let mut escaped_pos = vec![false; pos_count];
    while let Some(pos_idx) = escaped.pop() {
        if escaped_pos[pos_idx as usize] {
            continue;
        }
        escaped_pos[pos_idx as usize] = true;
        live_pos[pos_idx as usize] = true;
        for &target_idx in &index.edge_targets[pos_idx as usize] {
            if target_idx != u32::MAX && !escaped_pos[target_idx as usize] {
                escaped.push(target_idx);
            }
        }
    }
    let mut live = BTreeSet::new();
    for (pos_idx, &is_live) in live_pos.iter().enumerate() {
        if is_live {
            live.insert(index.positions[pos_idx]);
        }
    }
    let mut names = BTreeMap::<DescriptorPosition, BTreeSet<DescriptorLocation>>::new();
    if include_demanded {
        for (occ_id, (&pos_idx, &loc_idx)) in occ_pos.iter().zip(&occ_loc).enumerate() {
            if observed[occ_id] || escaped_pos[pos_idx as usize] {
                names
                    .entry(index.positions[pos_idx as usize])
                    .or_default()
                    .insert(locs[loc_idx as usize].clone());
            }
        }
    } else if !has_escape
        && let Some(birth_idx) = index.position_index(birth)
        && live_pos[birth_idx as usize]
    {
        for (occ_id, (&pos_idx, &loc_idx)) in occ_pos.iter().zip(&occ_loc).enumerate() {
            if pos_idx == birth_idx && observed[occ_id] {
                names
                    .entry(birth)
                    .or_default()
                    .insert(locs[loc_idx as usize].clone());
            }
        }
    }
    DescriptorDemand {
        live,
        names,
        escaped: has_escape,
    }
}
