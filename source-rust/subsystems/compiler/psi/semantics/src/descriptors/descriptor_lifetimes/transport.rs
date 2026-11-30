//! Forward transport of descriptor locations and authorization bitsets through
//! control-flow steps and edges.

use super::lifetimes::FlowPredecessors;
use super::live_positions::{DeadTailCutoff, DescriptorStart, LocationsByPosition};
use super::{DescriptorFlowStep, DescriptorLocation, DescriptorPosition};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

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
enum LocSet {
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
    fn contains(&self, id: u32) -> bool {
        let idx = (id / 64) as usize;
        let bit = 1u64 << (id % 64);
        match self {
            Self::Small(bits) => idx == 0 && (*bits & bit) != 0,
            Self::Large(words) => words.get(idx).is_some_and(|&w| (w & bit) != 0),
        }
    }

    #[inline]
    fn insert(&mut self, id: u32) -> bool {
        let idx = (id / 64) as usize;
        let bit = 1u64 << (id % 64);
        match self {
            Self::Small(bits) if idx == 0 => {
                let prev = *bits;
                *bits |= bit;
                *bits != prev
            }
            Self::Small(bits) => {
                let mut words = vec![0u64; idx + 1];
                words[0] = *bits;
                words[idx] = bit;
                *self = Self::Large(words);
                true
            }
            Self::Large(words) => {
                if idx >= words.len() {
                    words.resize(idx + 1, 0);
                }
                let prev = words[idx];
                words[idx] |= bit;
                words[idx] != prev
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
    fn for_each_bit(&self, mut f: impl FnMut(u32)) {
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

#[inline]
fn intern_transport_loc(
    locs: &mut Vec<DescriptorLocation>,
    loc_ids: &mut BTreeMap<DescriptorLocation, u32>,
    loc: DescriptorLocation,
) -> u32 {
    if locs.len() <= 8 {
        if let Some(id) = locs.iter().position(|existing| existing == &loc) {
            return id as u32;
        }
        let id = locs.len() as u32;
        locs.push(loc.clone());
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
    locs.push(loc.clone());
    loc_ids.insert(loc, id);
    id
}

#[inline]
fn lookup_transport_loc(
    locs: &[DescriptorLocation],
    loc_ids: &BTreeMap<DescriptorLocation, u32>,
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

fn transport_authority_mask(
    before: &LocSet,
    locs: &mut Vec<DescriptorLocation>,
    loc_ids: &mut BTreeMap<DescriptorLocation, u32>,
    definitions: &[DescriptorLocation],
    derivations: &[(DescriptorLocation, DescriptorLocation)],
    invalidate_containers: bool,
    may: bool,
) -> LocSet {
    let mut after = if definitions.is_empty() {
        before.clone()
    } else {
        before.filter_bits(|id| {
            let location = &locs[id as usize];
            !definitions.iter().any(|definition| {
                definition.contains(location)
                    || (invalidate_containers && location.contains(definition))
            })
        })
    };
    if derivations.is_empty() {
        return after;
    }
    let mut candidates = Vec::new();
    before.for_each_bit(|id| {
        let location = &locs[id as usize];
        for (source, destination) in derivations {
            if let Some(derived) = location.transported(source, destination)
                && !candidates.contains(&derived)
            {
                candidates.push(derived);
            }
        }
    });
    for candidate in candidates {
        let mut any_source = false;
        let mut ok = !may;
        for (source, destination) in derivations {
            if let Some(src) = candidate.transported(destination, source) {
                any_source = true;
                let present =
                    lookup_transport_loc(locs, loc_ids, &src).is_some_and(|id| before.contains(id));
                if may {
                    if present {
                        ok = true;
                        break;
                    }
                } else if !present {
                    ok = false;
                    break;
                }
            }
        }
        if any_source && ok {
            let id = intern_transport_loc(locs, loc_ids, candidate);
            after.insert(id);
        }
    }
    after
}

fn materialize_loc_sets(
    index: &FlowPredecessors<'_>,
    established: &[LocSet],
    overflow: &BTreeMap<DescriptorPosition, LocSet>,
    locs: &[DescriptorLocation],
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    pad_empty_positions: bool,
) -> LocationsByPosition {
    let mut out = BTreeMap::new();
    for (pos_idx, set) in established.iter().enumerate() {
        if !set.is_empty() {
            out.insert(index.positions[pos_idx], set.to_btree_set(locs));
        }
    }
    for (&pos, set) in overflow {
        if !set.is_empty() {
            out.insert(pos, set.to_btree_set(locs));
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
    let pos_count = index.positions.len();
    let mut locs: Vec<DescriptorLocation> = Vec::with_capacity(8);
    let mut loc_ids: BTreeMap<DescriptorLocation, u32> = BTreeMap::new();
    let desc_id = intern_transport_loc(&mut locs, &mut loc_ids, descriptor.clone());

    let mut established: Vec<LocSet> = vec![LocSet::EMPTY; pos_count];
    let mut overflow: BTreeMap<DescriptorPosition, LocSet> = BTreeMap::new();
    let birth_idx = index.position_index(birth);
    if start == DescriptorStart::AtEntry {
        if let Some(bi) = birth_idx {
            established[bi as usize].insert(desc_id);
        } else {
            overflow.entry(birth).or_default().insert(desc_id);
        }
    }

    let mut in_worklist = vec![false; pos_count];
    let mut worklist = VecDeque::new();
    if let Some(bi) = birth_idx {
        in_worklist[bi as usize] = true;
        worklist.push_back(bi);
    }
    let mut must_seeds: Vec<u32> = Vec::new();
    let mut needs_must_pass = false;

    while let Some(pos_idx) = worklist.pop_front() {
        in_worklist[pos_idx as usize] = false;
        let position = index.positions[pos_idx as usize];
        let step = index.steps[pos_idx as usize];
        let before = &established[pos_idx as usize];
        if step.authority_derivations.len() > 1 {
            needs_must_pass = true;
            for &target_idx in &index.edge_targets[pos_idx as usize] {
                if target_idx != u32::MAX && Some(target_idx) != birth_idx {
                    must_seeds.push(target_idx);
                }
            }
        }
        let needs_birth_insert = start == DescriptorStart::AfterDefinition && position == birth;
        let mut after = if before.is_empty() {
            LocSet::EMPTY
        } else if step.definitions.is_empty() && step.authority_derivations.is_empty() {
            before.clone()
        } else {
            transport_authority_mask(
                before,
                &mut locs,
                &mut loc_ids,
                &step.definitions,
                &step.authority_derivations,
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
                    let filtered = after
                        .filter_bits(|id| !cutoff.stops_after(locs[id as usize].root, position));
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
                        must_seeds.push(target_idx);
                    }
                    if established[target_idx as usize].union_with(&kept)
                        && !in_worklist[target_idx as usize]
                    {
                        in_worklist[target_idx as usize] = true;
                        worklist.push_back(target_idx);
                    }
                } else {
                    overflow.entry(edge.target).or_default().union_with(&kept);
                }
                continue;
            }
            if !edge.effects.is_empty() || edge.bindings.len() > 1 {
                needs_must_pass = true;
                if target_idx != u32::MAX {
                    must_seeds.push(target_idx);
                }
            }
            let mut transported = if after.is_empty() {
                LocSet::EMPTY
            } else {
                let filtered = if let Some(cutoff) = cutoff {
                    after.filter_bits(|id| !cutoff.stops_after(locs[id as usize].root, position))
                } else {
                    after.clone()
                };
                if filtered.is_empty() {
                    LocSet::EMPTY
                } else {
                    let set = filtered.to_btree_set(&locs);
                    let moved = edge.transport_locations(&set, invalidate_containers, true);
                    let mut mask = LocSet::EMPTY;
                    for loc in moved {
                        let id = intern_transport_loc(&mut locs, &mut loc_ids, loc);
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
                    must_seeds.push(target_idx);
                }
                if established[target_idx as usize].union_with(&transported)
                    && !in_worklist[target_idx as usize]
                {
                    in_worklist[target_idx as usize] = true;
                    worklist.push_back(target_idx);
                }
            } else {
                overflow
                    .entry(edge.target)
                    .or_default()
                    .union_with(&transported);
            }
        }
    }

    if let Some(surviving) = surviving {
        *surviving = materialize_loc_sets(
            index,
            &established,
            &overflow,
            &locs,
            steps,
            pad_empty_positions,
        );
    }

    // Start with every name this borrow can reach, then remove names missing
    // on any arrival. When no reached node has multiple predecessors or
    // multi-source derivations, `must` is identical to `may`.
    if needs_must_pass {
        let mut shrink_worklist = VecDeque::new();
        for pos_idx in must_seeds {
            if Some(pos_idx) != birth_idx
                && !established[pos_idx as usize].is_empty()
                && !in_worklist[pos_idx as usize]
            {
                in_worklist[pos_idx as usize] = true;
                shrink_worklist.push_back(pos_idx);
            }
        }
        while let Some(pos_idx) = shrink_worklist.pop_front() {
            in_worklist[pos_idx as usize] = false;
            let position = index.positions[pos_idx as usize];
            let preds = &index.pred_edges[pos_idx as usize];
            let any_empty_pred = preds.is_empty()
                || preds.iter().any(|&(pred_idx, _)| {
                    let has_birth = (start == DescriptorStart::AfterDefinition
                        && Some(pred_idx) == birth_idx)
                        || (start == DescriptorStart::OnEdgeTo(position)
                            && Some(pred_idx) == birth_idx);
                    !has_birth && established[pred_idx as usize].is_empty()
                });
            let current = if any_empty_pred {
                LocSet::EMPTY
            } else {
                let mut current: Option<LocSet> = None;
                for &(pred_idx, edge) in preds {
                    let pred_pos = index.positions[pred_idx as usize];
                    let step = index.steps[pred_idx as usize];
                    let before = &established[pred_idx as usize];
                    let mut after = if before.is_empty() {
                        LocSet::EMPTY
                    } else if step.definitions.is_empty() && step.authority_derivations.is_empty() {
                        before.clone()
                    } else {
                        transport_authority_mask(
                            before,
                            &mut locs,
                            &mut loc_ids,
                            &step.definitions,
                            &step.authority_derivations,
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
                                !cutoff.stops_after(locs[id as usize].root, pred_pos)
                            })
                        } else {
                            after
                        }
                    } else {
                        let filtered = if let Some(cutoff) = cutoff {
                            after.filter_bits(|id| {
                                !cutoff.stops_after(locs[id as usize].root, pred_pos)
                            })
                        } else {
                            after
                        };
                        if filtered.is_empty() {
                            LocSet::EMPTY
                        } else {
                            let set = filtered.to_btree_set(&locs);
                            let moved =
                                edge.transport_locations(&set, invalidate_containers, false);
                            let mut mask = LocSet::EMPTY;
                            for loc in moved {
                                let id = intern_transport_loc(&mut locs, &mut loc_ids, loc);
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
            if established[pos_idx as usize] != current {
                established[pos_idx as usize] = current;
                for &target_idx in &index.edge_targets[pos_idx as usize] {
                    if target_idx != u32::MAX
                        && Some(target_idx) != birth_idx
                        && !established[target_idx as usize].is_empty()
                        && !in_worklist[target_idx as usize]
                    {
                        in_worklist[target_idx as usize] = true;
                        shrink_worklist.push_back(target_idx);
                    }
                }
            }
        }
    }

    materialize_loc_sets(
        index,
        &established,
        &overflow,
        &locs,
        steps,
        pad_empty_positions,
    )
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
    let candidates = before
        .iter()
        .flat_map(|location| {
            derivations
                .clone()
                .filter_map(move |(source, destination)| location.transported(source, destination))
        })
        .collect::<BTreeSet<_>>();
    for candidate in candidates {
        let sources = derivations
            .clone()
            .filter_map(|(source, destination)| candidate.transported(destination, source))
            .collect::<Vec<_>>();
        if !sources.is_empty()
            && if may {
                sources.iter().any(|source| before.contains(source))
            } else {
                sources.iter().all(|source| before.contains(source))
            }
        {
            after.insert(candidate);
        }
    }
    after
}
