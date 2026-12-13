//! Certified upper bounds from validated homes. Lower bounds do not read those homes.
use std::collections::VecDeque;

use super::{Cost, MAX_TRIALS, Problem, View, interferes, overlap};

const CONSTRAINT_INTERFERES: u8 = 0;
const CONSTRAINT_EARLY_SOURCE_WRITES: u8 = 1;
const CONSTRAINT_EARLY_TARGET_WRITES: u8 = 2;

/// Flat directed CSR of interference and early-clobber constraints built once
/// per `certify` call so singleton propagation visits only neighbors of fixed
/// variables instead of rescanning every edge on every fixpoint round.
struct PropagationGraph {
    self_interference: Vec<usize>,
    self_early: Vec<usize>,
    offsets: Vec<usize>,
    edges: Vec<(usize, u8)>,
}

impl PropagationGraph {
    fn new(problem: &Problem, count: usize) -> Self {
        let mut self_interference = Vec::new();
        let mut self_early = Vec::new();
        let mut counts = vec![0usize; count];
        for &(left, right) in &problem.interference {
            if left == right {
                self_interference.push(left);
            } else {
                counts[left] += 1;
                counts[right] += 1;
            }
        }
        for &(left, right) in &problem.early {
            if left == right {
                self_early.push(left);
            } else {
                counts[left] += 1;
                counts[right] += 1;
            }
        }
        let mut offsets = Vec::with_capacity(count + 1);
        let mut cursors = Vec::with_capacity(count);
        let mut running = 0usize;
        offsets.push(0);
        for &degree in &counts {
            cursors.push(running);
            running += degree;
            offsets.push(running);
        }
        let mut edges = vec![(0usize, 0u8); running];
        for &(left, right) in &problem.interference {
            if left != right {
                let left_pos = cursors[left];
                edges[left_pos] = (right, CONSTRAINT_INTERFERES);
                cursors[left] = left_pos + 1;
                let right_pos = cursors[right];
                edges[right_pos] = (left, CONSTRAINT_INTERFERES);
                cursors[right] = right_pos + 1;
            }
        }
        for &(left, right) in &problem.early {
            if left != right {
                let left_pos = cursors[left];
                edges[left_pos] = (right, CONSTRAINT_EARLY_SOURCE_WRITES);
                cursors[left] = left_pos + 1;
                let right_pos = cursors[right];
                edges[right_pos] = (left, CONSTRAINT_EARLY_TARGET_WRITES);
                cursors[right] = right_pos + 1;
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
            lists[vertex].clear();
            return false;
        }
        for &vertex in &self.self_early {
            lists[vertex].retain(|&candidate| {
                let view = &problem.views[candidate];
                !overlap(&view.read, &view.write)
            });
            if lists[vertex].is_empty() {
                return false;
            }
        }
        true
    }

    fn propagate(
        &self,
        problem: &Problem,
        lists: &mut Lists,
        queue: &mut VecDeque<usize>,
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
                queue.push_back(vertex);
            }
        }
        while let Some(source) = queue.pop_front() {
            if lists[source].is_empty() {
                return false;
            }
            let fixed = &problem.views[lists[source][0]];
            for &(target, constraint_kind) in
                &self.edges[self.offsets[source]..self.offsets[source + 1]]
            {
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
                    queue.push_back(target);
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
    prop_queue: VecDeque<usize>,
    prop_processed: Vec<bool>,
    neighbors: Vec<Vec<usize>>,
    cliques: Vec<Vec<usize>>,
    incidence: Vec<Vec<usize>>,
    symmetry: Vec<Vec<bool>>,
    best: Cost,
    homes: Vec<usize>,
    nodes: usize,
}

type Lists = Vec<Vec<usize>>;

// Greedy clique generation only affects tightness. Every member must be
// adjacent to every preceding member, even on nonchordal input.
fn cliques(neighbors: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut result = Vec::new();
    for (vertex, adjacent) in neighbors.iter().enumerate() {
        let mut clique = vec![vertex];
        let mut candidates = adjacent.clone();
        candidates.sort_by_key(|&peer| std::cmp::Reverse(neighbors[peer].len()));
        for peer in candidates {
            if clique
                .iter()
                .all(|member| neighbors[peer].binary_search(member).is_ok())
            {
                clique.push(peer);
            }
        }
        clique.sort_unstable();
        result.push(clique);
    }
    result.sort_unstable();
    result.dedup();
    result
}

// Each clique can only use each view once. Charge the minimum number of
// new marked units for a nonfree choice. A maximum matching on free
// choices bounds how many members can avoid that charge. Interfering
// members' writes are disjoint, so these charges cannot double count.
fn augment(member: usize, free: &[Vec<usize>], owners: &mut [usize], seen: &mut [bool]) -> bool {
    for &color in &free[member] {
        if std::mem::replace(&mut seen[color], true) {
            continue;
        }
        if owners[color] == usize::MAX || augment(owners[color], free, owners, seen) {
            owners[color] = member;
            return true;
        }
    }
    false
}

fn saved_bound(problem: &Problem, lists: &Lists, cliques: &[Vec<usize>]) -> (usize, Vec<u16>) {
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
    let free = lists
        .iter()
        .map(|choices| {
            choices
                .iter()
                .copied()
                .filter(|&view| costs[view] == 0)
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    let mut extra = 0;
    let mut owners = vec![usize::MAX; costs.len()];
    let mut seen = vec![false; costs.len()];
    for clique in cliques {
        if clique.len() * price <= extra {
            continue;
        }
        owners.fill(usize::MAX);
        let mut missing = 0;
        for &member in clique {
            seen.fill(false);
            missing += usize::from(!augment(member, &free, &mut owners, &mut seen));
        }
        extra = extra.max(missing * price);
    }
    (forced.len() + extra, forced)
}

// Keep every unary cost. Relax the remaining pairwise preferences to a
// spanning forest. Missing rows (including duplicate edges) cost zero in
// this relaxation only. They are always charged by the final scorer.
fn copy_costs(problem: &Problem, lists: &Lists) -> (usize, Vec<Vec<usize>>) {
    let mut floor = 0;
    let mut costs = lists
        .iter()
        .map(|row| vec![0; row.len()])
        .collect::<Vec<_>>();
    let mut neighbors = vec![Vec::new(); lists.len()];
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
            for (index, &view) in lists[target].iter().enumerate() {
                costs[target][index] += usize::from(view != lists[source][0]);
            }
        } else if lists[left].iter().any(|view| lists[right].contains(view)) {
            neighbors[left].push(right);
            neighbors[right].push(left);
        } else {
            floor += 1;
        }
    }
    let mut order = Vec::new();
    let mut parent = vec![usize::MAX; lists.len()];
    for root in 0..lists.len() {
        if parent[root] != usize::MAX {
            continue;
        }
        parent[root] = root;
        let mut stack = vec![root];
        while let Some(vertex) = stack.pop() {
            order.push(vertex);
            for &peer in &neighbors[vertex] {
                if parent[peer] == usize::MAX {
                    parent[peer] = vertex;
                    stack.push(peer);
                }
            }
        }
    }

    // Condition each subtree on its parent's view. The child can match
    // that view or pay one broken preference and use its cheapest view.
    let message = |source: usize, target: usize, row: &[usize]| {
        let broken = row.iter().min().unwrap() + 1;
        lists[target]
            .iter()
            .map(|view| {
                lists[source]
                    .iter()
                    .position(|choice| choice == view)
                    .map_or(broken, |index| broken.min(row[index]))
            })
            .collect::<Vec<_>>()
    };
    let mut incoming = vec![Vec::new(); lists.len()];
    for &child in order.iter().rev() {
        let above = parent[child];
        if above == child {
            floor += costs[child].iter().min().unwrap();
        } else {
            incoming[child] = message(child, above, &costs[child]);
            for (total, charge) in costs[above].iter_mut().zip(&incoming[child]) {
                *total += charge;
            }
        }
    }
    // Send the complement back down, subtracting the child's own message
    // first. Each row now contains full conditional tree costs.
    for child in order {
        let above = parent[child];
        if child == above {
            continue;
        }
        let rest = costs[above]
            .iter()
            .zip(&incoming[child])
            .map(|(total, charge)| total - charge)
            .collect::<Vec<_>>();
        let outside = message(above, child, &rest);
        for (total, charge) in costs[child].iter_mut().zip(outside) {
            *total += charge;
        }
    }
    for row in &mut costs {
        let minimum = *row.iter().min().unwrap();
        for cost in row {
            *cost -= minimum;
        }
    }
    (floor, costs)
}

// Restrict an interchangeable palette to a canonical prefix. A permutation
// of these marked views preserves every list, hard relation and copy cost.
// With disjoint equal-size marks the incumbent bounds the prefix length.
fn restrict_palette(problem: &Problem, lists: &mut Lists, symmetry: &[Vec<bool>], budget: usize) {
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
                !symmetry[left][right]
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

fn symmetry(problem: &Problem) -> Vec<Vec<bool>> {
    let mut palette = problem
        .domains
        .iter()
        .flatten()
        .copied()
        .collect::<Vec<_>>();
    palette.sort_unstable();
    palette.dedup();
    let mut table = vec![vec![false; problem.views.len()]; problem.views.len()];
    if palette.len() > 128 {
        return table;
    }
    for (offset, &left) in palette.iter().enumerate() {
        for &right in &palette[..offset] {
            let others = palette
                .iter()
                .copied()
                .filter(|&index| index != left && index != right)
                .map(|index| &problem.views[index]);
            let interchangeable = equivalent(&problem.views[left], &problem.views[right], others);
            table[left][right] = interchangeable;
            table[right][left] = interchangeable;
        }
    }
    table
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
                let mut positions = penalties[index].iter();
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
                let votes = self.incidence[*index]
                    .iter()
                    .filter(|&&peer| lists[peer].len() > 1)
                    .count();
                let degree = self.neighbors[*index]
                    .iter()
                    .filter(|&&peer| lists[peer].len() > 1)
                    .count();
                (
                    votes == 0 && penalties[*index].iter().all(|&cost| cost == 0),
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
            let support = self.incidence[index]
                .iter()
                .filter(|&&other| lists[other].contains(&view))
                .count();
            (
                self.problem.views[view].saved.len(),
                penalties[index][offset],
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
                self.symmetry[view][previous]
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
    let mut neighbors = vec![Vec::new(); count];
    let mut incidence = vec![Vec::new(); count];
    for &(left, right) in &problem.interference {
        neighbors[left].push(right);
        neighbors[right].push(left);
    }
    for &(definition, used) in &problem.early {
        if separates_marks(problem, &lists, definition, used) {
            neighbors[definition].push(used);
            neighbors[used].push(definition);
        }
    }
    for row in &mut neighbors {
        row.sort_unstable();
        row.dedup();
    }
    for &(left, right) in &problem.copies {
        incidence[left].push(right);
        incidence[right].push(left);
    }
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
