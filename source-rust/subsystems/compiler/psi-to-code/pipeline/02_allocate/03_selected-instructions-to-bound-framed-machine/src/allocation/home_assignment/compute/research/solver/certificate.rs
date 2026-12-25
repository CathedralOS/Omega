// Branch-and-bound optimality certifier combining clique-matching callee-save
// lower bounds, spanning-forest copy-cost message passing, and view-symmetry
// breaking against a validated incumbent assignment.

use std::collections::VecDeque;

use super::{Cost, MAX_TRIALS, Problem, View, interferes, overlap};

const CONSTRAINT_INTERFERES: u8 = 0;
const CONSTRAINT_EARLY_SOURCE_WRITES: u8 = 1;
const CONSTRAINT_EARLY_TARGET_WRITES: u8 = 2;
const UNOWNED_U32: u32 = u32::MAX;

/// Flat compressed-sparse-row `u32` adjacency/group table (two allocations total).
struct FlatCsr {
    offsets: Vec<u32>,
    entries: Vec<u32>,
}

impl FlatCsr {
    #[inline]
    fn row(&self, index: usize) -> &[u32] {
        let start = self.offsets[index] as usize;
        let end = self.offsets[index + 1] as usize;
        &self.entries[start..end]
    }

    #[inline]
    fn row_count(&self) -> usize {
        self.offsets.len().saturating_sub(1)
    }

    fn from_undirected_edges(count: usize, edges: &[(usize, usize)]) -> Self {
        let mut offsets = vec![0u32; count + 1];
        for &(left, right) in edges {
            offsets[left + 1] += 1;
            offsets[right + 1] += 1;
        }
        let mut running = 0u32;
        for slot in 0..count {
            let deg = offsets[slot + 1];
            offsets[slot + 1] = running;
            running += deg;
        }
        let mut entries = vec![0u32; running as usize];
        for &(left, right) in edges {
            let lpos = offsets[left + 1] as usize;
            entries[lpos] = right as u32;
            offsets[left + 1] += 1;
            let rpos = offsets[right + 1] as usize;
            entries[rpos] = left as u32;
            offsets[right + 1] += 1;
        }
        Self { offsets, entries }
    }
}

/// Flat row-major view symmetry matrix (zero allocations when disabled).
struct SymmetryTable {
    stride: usize,
    data: Vec<bool>,
}

impl SymmetryTable {
    #[inline]
    fn get(&self, left: usize, right: usize) -> bool {
        !self.data.is_empty() && self.data[left * self.stride + right]
    }
}

/// Flat directed CSR of interference and early-clobber constraints built once
/// per `certify` call so singleton propagation visits only neighbors of fixed
/// variables instead of rescanning every edge on every fixpoint round.
struct PropagationGraph {
    self_interference: Vec<u32>,
    self_early: Vec<u32>,
    offsets: Vec<u32>,
    edges: Vec<(u32, u8)>,
}

impl PropagationGraph {
    fn new(problem: &Problem, count: usize) -> Self {
        let mut self_interference = Vec::new();
        let mut self_early = Vec::new();
        let mut offsets = vec![0u32; count + 1];
        for &(left, right) in &problem.interference {
            if left == right {
                self_interference.push(left as u32);
            } else {
                offsets[left + 1] += 1;
                offsets[right + 1] += 1;
            }
        }
        for &(left, right) in &problem.early {
            if left == right {
                self_early.push(left as u32);
            } else {
                offsets[left + 1] += 1;
                offsets[right + 1] += 1;
            }
        }
        let mut running = 0u32;
        for slot in 0..count {
            let degree = offsets[slot + 1];
            offsets[slot + 1] = running;
            running += degree;
        }
        let mut edges = vec![(0u32, 0u8); running as usize];
        for &(left, right) in &problem.interference {
            if left != right {
                let left_pos = offsets[left + 1] as usize;
                edges[left_pos] = (right as u32, CONSTRAINT_INTERFERES);
                offsets[left + 1] += 1;
                let right_pos = offsets[right + 1] as usize;
                edges[right_pos] = (left as u32, CONSTRAINT_INTERFERES);
                offsets[right + 1] += 1;
            }
        }
        for &(left, right) in &problem.early {
            if left != right {
                let left_pos = offsets[left + 1] as usize;
                edges[left_pos] = (right as u32, CONSTRAINT_EARLY_SOURCE_WRITES);
                offsets[left + 1] += 1;
                let right_pos = offsets[right + 1] as usize;
                edges[right_pos] = (left as u32, CONSTRAINT_EARLY_TARGET_WRITES);
                offsets[right + 1] += 1;
            }
        }
        Self {
            self_interference,
            self_early,
            offsets,
            edges,
        }
    }

    fn prune_self_loops(&self, problem: &Problem, lists: &mut Lists) -> bool {
        if let Some(&vertex) = self.self_interference.first() {
            lists[vertex as usize].clear();
            return false;
        }
        for &vertex in &self.self_early {
            let vertex_index = vertex as usize;
            lists[vertex_index].retain(|&candidate| {
                let view = &problem.views[candidate];
                !overlap(&view.read, &view.write)
            });
            if lists[vertex_index].is_empty() {
                return false;
            }
        }
        true
    }

    fn propagate(
        &self,
        problem: &Problem,
        lists: &mut Lists,
        queue: &mut VecDeque<u32>,
        processed: &mut [bool],
    ) -> bool {
        processed.fill(false);
        queue.clear();
        for (vertex, choices) in lists.iter().enumerate() {
            if choices.is_empty() {
                return false;
            }
            if choices.len() == 1 {
                processed[vertex] = true;
                queue.push_back(vertex as u32);
            }
        }
        while let Some(source_u32) = queue.pop_front() {
            let source = source_u32 as usize;
            if lists[source].is_empty() {
                return false;
            }
            let fixed = &problem.views[lists[source][0]];
            let start = self.offsets[source] as usize;
            let end = self.offsets[source + 1] as usize;
            for &(target_u32, constraint_kind) in &self.edges[start..end] {
                let target = target_u32 as usize;
                lists[target].retain(|&candidate| {
                    let other = &problem.views[candidate];
                    match constraint_kind {
                        CONSTRAINT_INTERFERES => !interferes(fixed, other),
                        CONSTRAINT_EARLY_SOURCE_WRITES => !overlap(&fixed.write, &other.read),
                        _ => !overlap(&other.write, &fixed.read),
                    }
                });
                if lists[target].is_empty() {
                    return false;
                }
                if lists[target].len() == 1 && !processed[target] {
                    processed[target] = true;
                    queue.push_back(target_u32);
                }
            }
        }
        true
    }
}

pub(super) struct Answer {
    pub status: &'static str,
    pub cost: Option<Cost>,
    pub lower: Cost,
    pub homes: Vec<usize>,
    pub nodes: usize,
}

struct Search<'problem> {
    problem: &'problem Problem,
    propagation: PropagationGraph,
    prop_queue: VecDeque<u32>,
    prop_processed: Vec<bool>,
    neighbors: FlatCsr,
    cliques: FlatCsr,
    incidence: FlatCsr,
    symmetry: SymmetryTable,
    best: Cost,
    homes: Vec<usize>,
    nodes: usize,
}

type Lists = Vec<Vec<usize>>;

fn build_sorted_dedup_neighbors(problem: &Problem, lists: &Lists, count: usize) -> FlatCsr {
    let mut degrees = vec![0u32; count];
    for &(left, right) in &problem.interference {
        degrees[left] += 1;
        degrees[right] += 1;
    }
    let mut sep_early: Vec<(u32, u32)> = Vec::new();
    for &(definition, used) in &problem.early {
        if separates_marks(problem, lists, definition, used) {
            sep_early.push((definition as u32, used as u32));
            degrees[definition] += 1;
            degrees[used] += 1;
        }
    }
    let mut raw_offsets = vec![0u32; count + 1];
    let mut running = 0u32;
    for slot in 0..count {
        raw_offsets[slot + 1] = running;
        running += degrees[slot];
    }
    let mut raw_entries = vec![0u32; running as usize];
    for &(left, right) in &problem.interference {
        let lp = raw_offsets[left + 1] as usize;
        raw_entries[lp] = right as u32;
        raw_offsets[left + 1] += 1;
        let rp = raw_offsets[right + 1] as usize;
        raw_entries[rp] = left as u32;
        raw_offsets[right + 1] += 1;
    }
    for &(definition, used) in &sep_early {
        let dp = raw_offsets[definition as usize + 1] as usize;
        raw_entries[dp] = used;
        raw_offsets[definition as usize + 1] += 1;
        let up = raw_offsets[used as usize + 1] as usize;
        raw_entries[up] = definition;
        raw_offsets[used as usize + 1] += 1;
    }
    // Sort and deduplicate each bucket in place, compacting into dense CSR.
    let mut offsets = Vec::with_capacity(count + 1);
    offsets.push(0u32);
    let mut write = 0usize;
    for slot in 0..count {
        let start = raw_offsets[slot] as usize;
        let end = raw_offsets[slot + 1] as usize;
        let bucket = &mut raw_entries[start..end];
        if bucket.len() > 1 {
            bucket.sort_unstable();
        }
        let mut prev = u32::MAX;
        for entry_position in start..end {
            let neighbor = raw_entries[entry_position];
            if neighbor != prev {
                raw_entries[write] = neighbor;
                write += 1;
                prev = neighbor;
            }
        }
        offsets.push(write as u32);
    }
    raw_entries.truncate(write);
    FlatCsr {
        offsets,
        entries: raw_entries,
    }
}

// Greedy clique generation only affects tightness. Every member must be
// adjacent to every preceding member, even on nonchordal input.
fn cliques(neighbors: &FlatCsr) -> FlatCsr {
    let count = neighbors.row_count();
    let mut spans: Vec<(u32, u32)> = Vec::with_capacity(count);
    let mut raw_entries: Vec<u32> = Vec::with_capacity(count * 4);
    let mut candidates: Vec<u32> = Vec::new();
    for vertex in 0..count {
        let adjacent = neighbors.row(vertex);
        let start = raw_entries.len();
        raw_entries.push(vertex as u32);
        candidates.clear();
        candidates.extend_from_slice(adjacent);
        candidates.sort_by_key(|&peer| std::cmp::Reverse(neighbors.row(peer as usize).len()));
        for &peer in &candidates {
            let peer_row = neighbors.row(peer as usize);
            if raw_entries[start..]
                .iter()
                .all(|member| peer_row.binary_search(member).is_ok())
            {
                raw_entries.push(peer);
            }
        }
        let end = raw_entries.len();
        raw_entries[start..end].sort_unstable();
        spans.push((start as u32, end as u32));
    }
    spans.sort_unstable_by(|&(a_start, a_end), &(b_start, b_end)| {
        raw_entries[a_start as usize..a_end as usize]
            .cmp(&raw_entries[b_start as usize..b_end as usize])
    });
    spans.dedup_by(|&mut (a_start, a_end), &mut (b_start, b_end)| {
        raw_entries[a_start as usize..a_end as usize]
            == raw_entries[b_start as usize..b_end as usize]
    });
    let total: usize = spans
        .iter()
        .map(|&(start, end)| (end - start) as usize)
        .sum();
    let mut offsets = Vec::with_capacity(spans.len() + 1);
    let mut entries = Vec::with_capacity(total);
    offsets.push(0u32);
    for (start, end) in spans {
        entries.extend_from_slice(&raw_entries[start as usize..end as usize]);
        offsets.push(entries.len() as u32);
    }
    FlatCsr { offsets, entries }
}

// Each clique can only use each view once. Charge the minimum number of
// new marked units for a nonfree choice. A maximum matching on free
// choices bounds how many members can avoid that charge. Interfering
// members' writes are disjoint, so these charges cannot double count.
fn augment(member: u32, free: &FlatCsr, owners: &mut [u32], seen: &mut [bool]) -> bool {
    for &color_u32 in free.row(member as usize) {
        let color = color_u32 as usize;
        if std::mem::replace(&mut seen[color], true) {
            continue;
        }
        if owners[color] == UNOWNED_U32 || augment(owners[color], free, owners, seen) {
            owners[color] = member;
            return true;
        }
    }
    false
}

fn saved_bound(problem: &Problem, lists: &Lists, cliques: &FlatCsr) -> (usize, Vec<u16>) {
    let mut forced = Vec::new();
    for choices in lists {
        for &unit in &problem.views[choices[0]].saved {
            if !forced.contains(&unit)
                && choices
                    .iter()
                    .all(|&view| problem.views[view].saved.contains(&unit))
            {
                forced.push(unit);
            }
        }
    }
    let costs = problem
        .views
        .iter()
        .map(|view| {
            view.saved
                .iter()
                .filter(|unit| !forced.contains(unit))
                .count()
        })
        .collect::<Vec<_>>();
    // Inactive alias views can be cheaper than every actual choice.
    // Use the same price in a dense physical model and a sparse replay.
    let Some(price) = lists
        .iter()
        .flatten()
        .map(|&view| costs[view])
        .filter(|&cost| cost > 0)
        .min()
    else {
        return (forced.len(), forced);
    };
    let mut free_offsets = Vec::with_capacity(lists.len() + 1);
    let mut free_entries = Vec::new();
    free_offsets.push(0u32);
    for choices in lists {
        for &view in choices {
            if costs[view] == 0 {
                free_entries.push(view as u32);
            }
        }
        free_offsets.push(free_entries.len() as u32);
    }
    let free = FlatCsr {
        offsets: free_offsets,
        entries: free_entries,
    };
    let mut extra = 0;
    let mut owners = vec![UNOWNED_U32; costs.len()];
    let mut seen = vec![false; costs.len()];
    for clique_idx in 0..cliques.row_count() {
        let clique = cliques.row(clique_idx);
        if clique.len() * price <= extra {
            continue;
        }
        owners.fill(UNOWNED_U32);
        let mut missing = 0;
        for &member in clique {
            seen.fill(false);
            missing += usize::from(!augment(member, &free, &mut owners, &mut seen));
        }
        extra = extra.max(missing * price);
    }
    (forced.len() + extra, forced)
}

struct FlatPenalties {
    offsets: Vec<u32>,
    values: Vec<usize>,
}

impl FlatPenalties {
    #[inline]
    fn row(&self, index: usize) -> &[usize] {
        let start = self.offsets[index] as usize;
        let end = self.offsets[index + 1] as usize;
        &self.values[start..end]
    }
}

fn write_message(
    lists: &Lists,
    source: usize,
    target: usize,
    row: &[usize],
    output: &mut Vec<usize>,
) {
    let broken = row.iter().min().unwrap() + 1;
    let source_row = &lists[source];
    for view in &lists[target] {
        let charge = source_row
            .iter()
            .position(|choice| choice == view)
            .map_or(broken, |index| broken.min(row[index]));
        output.push(charge);
    }
}

// Keep every unary cost. Relax the remaining pairwise preferences to a
// spanning forest. Missing rows (including duplicate edges) cost zero in
// this relaxation only. They are always charged by the final scorer.
fn copy_costs(problem: &Problem, lists: &Lists) -> (usize, FlatPenalties) {
    let count = lists.len();
    let mut floor = 0;
    let mut cost_offsets = Vec::with_capacity(count + 1);
    cost_offsets.push(0u32);
    let mut total_entries = 0usize;
    for row in lists {
        total_entries += row.len();
        cost_offsets.push(total_entries as u32);
    }
    let mut cost_values = vec![0usize; total_entries];
    let mut active_pairs: Vec<(usize, usize)> = Vec::new();
    for &(left, right) in &problem.copies {
        if left == right {
            continue;
        }
        let (source, target) = if lists[left].len() == 1 {
            (left, right)
        } else {
            (right, left)
        };
        if lists[source].len() == 1 {
            let target_start = cost_offsets[target] as usize;
            let source_view = lists[source][0];
            for (index, &view) in lists[target].iter().enumerate() {
                cost_values[target_start + index] += usize::from(view != source_view);
            }
        } else if lists[left].iter().any(|view| lists[right].contains(view)) {
            active_pairs.push((left, right));
        } else {
            floor += 1;
        }
    }
    let neighbors = FlatCsr::from_undirected_edges(count, &active_pairs);
    let mut order: Vec<u32> = Vec::with_capacity(count);
    let mut parent = vec![UNOWNED_U32; count];
    let mut stack: Vec<u32> = Vec::new();
    for root in 0..count {
        if parent[root] != UNOWNED_U32 {
            continue;
        }
        let root_u32 = root as u32;
        parent[root] = root_u32;
        stack.push(root_u32);
        while let Some(vertex_u32) = stack.pop() {
            order.push(vertex_u32);
            for &peer_u32 in neighbors.row(vertex_u32 as usize) {
                let peer = peer_u32 as usize;
                if parent[peer] == UNOWNED_U32 {
                    parent[peer] = vertex_u32;
                    stack.push(peer_u32);
                }
            }
        }
    }

    // Condition each subtree on its parent's view. The child can match
    // that view or pay one broken preference and use its cheapest view.
    let mut incoming_spans = vec![(0u32, 0u32); count];
    let mut incoming_values: Vec<usize> = Vec::with_capacity(total_entries);
    for &child_u32 in order.iter().rev() {
        let child = child_u32 as usize;
        let above = parent[child] as usize;
        let child_start = cost_offsets[child] as usize;
        let child_end = cost_offsets[child + 1] as usize;
        if above == child {
            floor += cost_values[child_start..child_end].iter().min().unwrap();
        } else {
            let msg_start = incoming_values.len();
            write_message(
                lists,
                child,
                above,
                &cost_values[child_start..child_end],
                &mut incoming_values,
            );
            let msg_end = incoming_values.len();
            incoming_spans[child] = (msg_start as u32, msg_end as u32);
            let above_start = cost_offsets[above] as usize;
            let above_end = cost_offsets[above + 1] as usize;
            for (total, &charge) in cost_values[above_start..above_end]
                .iter_mut()
                .zip(&incoming_values[msg_start..msg_end])
            {
                *total += charge;
            }
        }
    }
    // Send the complement back down, subtracting the child's own message
    // first. Each row now contains full conditional tree costs.
    let mut rest: Vec<usize> = Vec::new();
    let mut outside: Vec<usize> = Vec::new();
    for child_u32 in order {
        let child = child_u32 as usize;
        let above = parent[child] as usize;
        if child == above {
            continue;
        }
        let above_start = cost_offsets[above] as usize;
        let above_end = cost_offsets[above + 1] as usize;
        let (msg_start, msg_end) = incoming_spans[child];
        rest.clear();
        rest.extend(
            cost_values[above_start..above_end]
                .iter()
                .zip(&incoming_values[msg_start as usize..msg_end as usize])
                .map(|(&total, &charge)| total - charge),
        );
        outside.clear();
        write_message(lists, above, child, &rest, &mut outside);
        let child_start = cost_offsets[child] as usize;
        let child_end = cost_offsets[child + 1] as usize;
        for (total, &charge) in cost_values[child_start..child_end].iter_mut().zip(&outside) {
            *total += charge;
        }
    }
    for pair in cost_offsets.windows(2) {
        let row = &mut cost_values[pair[0] as usize..pair[1] as usize];
        let minimum = *row.iter().min().unwrap();
        for cost in row {
            *cost -= minimum;
        }
    }
    (
        floor,
        FlatPenalties {
            offsets: cost_offsets,
            values: cost_values,
        },
    )
}

// Restrict an interchangeable palette to a canonical prefix. A permutation
// of these marked views preserves every list, hard relation and copy cost.
// With disjoint equal-size marks the incumbent bounds the prefix length.
fn restrict_palette(problem: &Problem, lists: &mut Lists, symmetry: &SymmetryTable, budget: usize) {
    let mut palette = lists
        .iter()
        .flatten()
        .copied()
        .filter(|&index| !problem.views[index].saved.is_empty())
        .collect::<Vec<_>>();
    palette.sort_unstable();
    palette.dedup();
    let Some(&first) = palette.first() else {
        return;
    };
    for (offset, &left) in palette.iter().enumerate() {
        if lists
            .iter()
            .any(|row| row.contains(&left) != row.contains(&first))
            || palette[..offset].iter().any(|&right| {
                !symmetry.get(left, right)
                    || overlap(&problem.views[left].saved, &problem.views[right].saved)
            })
        {
            return;
        }
    }
    let available = budget / problem.views[first].saved.len();
    if available < palette.len() {
        for choices in lists {
            choices.retain(|view| !palette[available..].contains(view));
        }
    }
}

// An early-write pair is a clique edge for the save bound only if every
// permitted pair of views is distinct and writes disjoint marked units.
fn separates_marks(problem: &Problem, lists: &Lists, definition: usize, used: usize) -> bool {
    definition != used
        && lists[definition].iter().all(|&left| {
            lists[used].iter().all(|&right| {
                let writes = &problem.views[left];
                let reads = &problem.views[right];
                overlap(&writes.write, &reads.read)
                    || (left != right && !overlap(&writes.saved, &reads.saved))
            })
        })
}

// Swap only views with identical relations to the active palette. Their
// private marked units can be renamed without changing the size of a union.
fn equivalent<'view>(
    first: &View,
    second: &View,
    mut others: impl Iterator<Item = &'view View>,
) -> bool {
    let early = |definition: &View, used: &View| overlap(&definition.write, &used.read);
    first.saved.len() == second.saved.len()
        && early(first, first) == early(second, second)
        && early(first, second) == early(second, first)
        && others.all(|peer| {
            !overlap(&first.saved, &peer.saved)
                && !overlap(&second.saved, &peer.saved)
                && interferes(first, peer) == interferes(second, peer)
                && early(first, peer) == early(second, peer)
                && early(peer, first) == early(peer, second)
        })
}

fn symmetry(problem: &Problem) -> SymmetryTable {
    let mut palette = problem
        .domains
        .iter()
        .flatten()
        .copied()
        .collect::<Vec<_>>();
    palette.sort_unstable();
    palette.dedup();
    let stride = problem.views.len();
    if palette.len() > 128 {
        return SymmetryTable {
            stride,
            data: Vec::new(),
        };
    }
    let mut data = vec![false; stride * stride];
    for (offset, &left) in palette.iter().enumerate() {
        for &right in &palette[..offset] {
            let others = palette
                .iter()
                .copied()
                .filter(|&index| index != left && index != right)
                .map(|index| &problem.views[index]);
            let interchangeable = equivalent(&problem.views[left], &problem.views[right], others);
            data[left * stride + right] = interchangeable;
            data[right * stride + left] = interchangeable;
        }
    }
    SymmetryTable { stride, data }
}

impl Search<'_> {
    fn visit(&mut self, mut lists: Lists) -> bool {
        let (bound, penalties) = loop {
            if !self.propagation.propagate(
                self.problem,
                &mut lists,
                &mut self.prop_queue,
                &mut self.prop_processed,
            ) {
                return true;
            }
            let (saved, forced) = saved_bound(self.problem, &lists, &self.cliques);
            let (broken, penalties) = copy_costs(self.problem, &lists);
            let bound = (saved, broken);
            if bound >= self.best {
                return true;
            }
            let mut changed = false;
            for (index, row) in lists.iter_mut().enumerate() {
                let before = row.len();
                let mut positions = penalties.row(index).iter();
                row.retain(|&view| {
                    let charge = self.problem.views[view]
                        .saved
                        .iter()
                        .filter(|unit| !forced.contains(unit))
                        .count();
                    (
                        saved.max(forced.len() + charge),
                        broken + positions.next().unwrap(),
                    ) < self.best
                });
                if row.is_empty() {
                    return true;
                }
                changed |= row.len() != before;
            }
            if !changed {
                break (bound, penalties);
            }
        };
        let selected = lists
            .iter()
            .enumerate()
            .filter(|(_, row)| row.len() > 1)
            .min_by_key(|(index, row)| {
                let votes = self
                    .incidence
                    .row(*index)
                    .iter()
                    .filter(|&&peer| lists[peer as usize].len() > 1)
                    .count();
                let degree = self
                    .neighbors
                    .row(*index)
                    .iter()
                    .filter(|&&peer| lists[peer as usize].len() > 1)
                    .count();
                (
                    votes == 0 && penalties.row(*index).iter().all(|&cost| cost == 0),
                    std::cmp::Reverse(votes),
                    row.len(),
                    std::cmp::Reverse(degree),
                )
            });
        let Some((index, choices)) = selected else {
            let homes = lists.iter().map(|row| row[0]).collect::<Vec<_>>();
            if let Some(score) = self.problem.score(&homes)
                && score < self.best
            {
                self.best = score;
                self.homes = homes;
            }
            return true;
        };
        let mut order = choices.iter().copied().enumerate().collect::<Vec<_>>();
        order.sort_by_key(|&(offset, view)| {
            let support = self
                .incidence
                .row(index)
                .iter()
                .filter(|&&other| lists[other as usize].contains(&view))
                .count();
            (
                self.problem.views[view].saved.len(),
                penalties.row(index)[offset],
                std::cmp::Reverse(support),
                view,
            )
        });
        let mut tried = Vec::new();
        for (_, view) in order {
            if bound >= self.best {
                break;
            }
            if tried.iter().any(|&previous: &usize| {
                self.symmetry.get(view, previous)
                    && lists
                        .iter()
                        .all(|row| row.contains(&view) == row.contains(&previous))
            }) {
                continue;
            }
            if self.nodes == MAX_TRIALS {
                return false;
            }
            self.nodes += 1;
            tried.push(view);
            let mut child = lists.clone();
            child[index] = vec![view];
            if !self.visit(child) {
                return false;
            }
        }
        true
    }
}

pub(super) fn certify(problem: &Problem, homes: &[usize]) -> Answer {
    let empty = |status| Answer {
        status,
        cost: None,
        lower: (0, 0),
        homes: Vec::new(),
        nodes: 0,
    };
    if !problem.valid() {
        return empty("invalid");
    }
    let Some(best) = problem.score(homes) else {
        return empty("invalid");
    };
    let direct = |status| Answer {
        status,
        cost: Some(best),
        lower: best,
        homes: homes.to_vec(),
        nodes: 0,
    };
    if best == (0, 0) {
        return direct("zero");
    }
    let count = problem.domains.len();
    if count > 512
        || problem.views.len() > 1024
        || problem.domains.iter().map(Vec::len).sum::<usize>() > 32768
    {
        return empty("unsupported");
    }
    let propagation = PropagationGraph::new(problem, count);
    let mut prop_queue = VecDeque::with_capacity(count);
    let mut prop_processed = vec![false; count];
    let mut lists = problem.domains.clone();
    assert!(
        propagation.prune_self_loops(problem, &mut lists)
            && propagation.propagate(problem, &mut lists, &mut prop_queue, &mut prop_processed)
    );
    let neighbors = build_sorted_dedup_neighbors(problem, &lists, count);
    let incidence = FlatCsr::from_undirected_edges(count, &problem.copies);
    let cliques = cliques(&neighbors);
    let saved = saved_bound(problem, &lists, &cliques).0;
    let broken = copy_costs(problem, &lists).0;
    if (saved, broken) == best {
        return direct("bound");
    }
    let symmetry = symmetry(problem);
    restrict_palette(problem, &mut lists, &symmetry, best.0);
    let mut search = Search {
        problem,
        propagation,
        prop_queue,
        prop_processed,
        neighbors,
        cliques,
        incidence,
        symmetry,
        best,
        homes: homes.to_vec(),
        nodes: 0,
    };
    let complete = search.visit(lists);
    let status = if !complete {
        "budget"
    } else if search.nodes == 0 {
        "reduction"
    } else {
        "search"
    };
    Answer {
        status,
        cost: complete.then_some(search.best),
        lower: (saved, broken),
        homes: search.homes,
        nodes: search.nodes,
    }
}
