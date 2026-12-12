//! Certified upper bounds from validated homes. Lower bounds do not read those homes.
use super::{Cost, MAX_TRIALS, Problem, View, interferes, overlap};

pub(super) struct Answer {
    pub status: &'static str,
    pub cost: Option<Cost>,
    pub homes: Vec<usize>,
    pub nodes: usize,
}

struct Search<'problem> {
    problem: &'problem Problem,
    neighbors: Vec<Vec<usize>>,
    cliques: Vec<Vec<usize>>,
    incidence: Vec<Vec<usize>>,
    symmetry: Vec<Vec<bool>>,
    best: Cost,
    homes: Vec<usize>,
    nodes: usize,
}

type Lists = Vec<Vec<usize>>;

fn propagate(problem: &Problem, lists: &mut Lists) -> bool {
    loop {
        let mut changed = false;
        for (edges, early) in [(&problem.interference, false), (&problem.early, true)] {
            for &(left, right) in edges {
                if left == right {
                    let before = lists[left].len();
                    lists[left].retain(|&candidate| {
                        let view = &problem.views[candidate];
                        early && !overlap(&view.read, &view.write)
                    });
                    if lists[left].is_empty() {
                        return false;
                    }
                    changed |= before != lists[left].len();
                    continue;
                }
                for (source, target) in [(left, right), (right, left)] {
                    if lists[source].len() != 1 {
                        continue;
                    }
                    let fixed = &problem.views[lists[source][0]];
                    let before = lists[target].len();
                    lists[target].retain(|&candidate| {
                        let other = &problem.views[candidate];
                        if !early {
                            !interferes(fixed, other)
                        } else if source == left {
                            !overlap(&fixed.write, &other.read)
                        } else {
                            !overlap(&other.write, &fixed.read)
                        }
                    });
                    if lists[target].is_empty() {
                        return false;
                    }
                    changed |= before != lists[target].len();
                }
            }
        }
        if !changed {
            return true;
        }
    }
}

// Greedy clique generation only affects tightness. Every member must be
// adjacent to every preceding member, even on nonchordal input.
fn cliques(neighbors: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut result = Vec::new();
    for (vertex, adjacent) in neighbors.iter().enumerate() {
        let mut clique = vec![vertex];
        let mut candidates = adjacent.clone();
        candidates.sort_by_key(|&peer| std::cmp::Reverse(neighbors[peer].len()));
        for peer in candidates {
            if clique.iter().all(|member| neighbors[peer].contains(member)) {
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
    let Some(price) = costs.iter().copied().filter(|&cost| cost > 0).min() else {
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

fn copy_costs(problem: &Problem, lists: &Lists) -> (usize, Vec<Vec<usize>>) {
    let mut floor = 0;
    let mut votes = lists
        .iter()
        .map(|choices| vec![0; choices.len()])
        .collect::<Vec<_>>();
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
                votes[target][index] += usize::from(view != lists[source][0]);
            }
        } else if !lists[left].iter().any(|view| lists[right].contains(view)) {
            floor += 1;
        }
    }
    for row in &mut votes {
        let minimum = *row.iter().min().unwrap();
        floor += minimum;
        for cost in row {
            *cost -= minimum;
        }
    }
    (floor, votes)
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
            if !propagate(self.problem, &mut lists) {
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
                    row.len(),
                    std::cmp::Reverse(votes),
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
        homes: homes.to_vec(),
        nodes: 0,
    };
    if best == (0, 0) {
        return direct("zero");
    }
    let count = problem.domains.len();
    if count > 512 || problem.views.len() > 1024 {
        return empty("unsupported");
    }
    let mut lists = problem.domains.clone();
    assert!(propagate(problem, &mut lists));
    let mut neighbors = vec![Vec::new(); count];
    let mut incidence = vec![Vec::new(); count];
    for &(left, right) in &problem.interference {
        neighbors[left].push(right);
        neighbors[right].push(left);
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
    let mut search = Search {
        problem,
        neighbors,
        cliques,
        incidence,
        symmetry: symmetry(problem),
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
        homes: search.homes,
        nodes: search.nodes,
    }
}
