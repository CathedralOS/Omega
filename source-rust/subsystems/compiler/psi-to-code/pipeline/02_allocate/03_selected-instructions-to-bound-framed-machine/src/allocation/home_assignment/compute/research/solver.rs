// Independent branch-and-bound optimality solver and maximum-cardinality-search
// chordality/treewidth analyzer over plain frozen whole-lifetime domains.

use std::collections::BinaryHeap;

mod certificate;
#[cfg(test)]
mod replay;

pub(super) const HEADER: &str = "production_status,production_saved,production_broken,solver_status,opt_saved,opt_broken,search_nodes,interference_chordal,width_lower,width_upper";

pub(super) struct View {
    pub read: Vec<u16>,  // Physical register units read by this view.
    pub write: Vec<u16>, // Physical register units overwritten when defining this view.
    pub saved: Vec<u16>, // Subset of `write` units that are callee-saved under the active ABI.
}

pub(super) struct Problem {
    pub views: Vec<View>,
    pub domains: Vec<Vec<usize>>, // Legal view indices per collapsed allocation domain.
    pub interference: Vec<(usize, usize)>, // Undirected domain interference edges.
    pub early: Vec<(usize, usize)>, // Directed `(def_domain, use_domain)` early-clobber edges.
    pub copies: Vec<(usize, usize)>, // Unit pair costs. Multiplicity encodes capped loop weight.
}

type Cost = (usize, usize);
const MAX_DOMAINS: usize = 128;
const MAX_TRIALS: usize = 8192;

fn overlap(left: &[u16], right: &[u16]) -> bool {
    left.iter().any(|unit| right.contains(unit))
}

fn interferes(left: &View, right: &View) -> bool {
    overlap(&left.read, &right.read)
        || overlap(&left.read, &right.write)
        || overlap(&left.write, &right.read)
        || overlap(&left.write, &right.write)
}

impl Problem {
    fn valid(&self) -> bool {
        let count = self.domains.len();
        self.domains.iter().flatten().all(|&index| {
            self.views.get(index).is_some_and(|view| {
                !view.read.is_empty()
                    && view.saved.iter().enumerate().all(|(offset, unit)| {
                        view.write.contains(unit) && !view.saved[..offset].contains(unit)
                    })
            })
        }) && self
            .interference
            .iter()
            .chain(&self.early)
            .chain(&self.copies)
            .all(|&(left, right)| left < count && right < count)
    }

    fn score(&self, homes: &[usize]) -> Option<Cost> {
        if homes.len() != self.domains.len()
            || self
                .domains
                .iter()
                .zip(homes)
                .any(|(domain, view)| !domain.contains(view))
        {
            return None;
        }
        let view = |domain: usize| &self.views[homes[domain]];
        if self
            .interference
            .iter()
            .any(|&(left, right)| interferes(view(left), view(right)))
            || self
                .early
                .iter()
                .any(|&(definition, used)| overlap(&view(definition).write, &view(used).read))
        {
            return None;
        }
        let mut saved: Vec<_> = homes
            .iter()
            .flat_map(|&index| self.views[index].saved.iter().copied())
            .collect();
        saved.sort_unstable();
        saved.dedup();
        let broken = self
            .copies
            .iter()
            .filter(|&&(from, to)| homes[from] != homes[to])
            .count();
        Some((saved.len(), broken))
    }
}

pub(super) struct FlatCsr<T> {
    pub(super) offsets: Vec<u32>,
    pub(super) entries: Vec<T>,
}

impl<T> FlatCsr<T> {
    #[inline]
    pub(super) fn row(&self, index: usize) -> &[T] {
        let start = self.offsets[index] as usize;
        let end = self.offsets[index + 1] as usize;
        &self.entries[start..end]
    }

    #[inline]
    pub(super) fn row_count(&self) -> usize {
        self.offsets.len().saturating_sub(1)
    }
}

impl FlatCsr<u32> {
    fn from_directed(row_count: usize, pairs: &[(u32, u32)]) -> Self {
        let mut counts = vec![0u32; row_count];
        for &(row, _) in pairs {
            counts[row as usize] += 1;
        }
        let mut offsets = Vec::with_capacity(row_count + 1);
        let mut total = 0u32;
        for &deg in &counts {
            offsets.push(total);
            total += deg;
        }
        offsets.push(total);
        let mut cursor = offsets[..row_count].to_vec();
        let mut entries = vec![0u32; total as usize];
        for &(row, value) in pairs {
            let row_index = row as usize;
            entries[cursor[row_index] as usize] = value;
            cursor[row_index] += 1;
        }
        Self { offsets, entries }
    }

    pub(super) fn from_undirected_edges(count: usize, edges: &[(usize, usize)]) -> Self {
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

    fn from_undirected_dedup(vertex_count: usize, edges: &[(usize, usize)]) -> Self {
        let mut counts = vec![0u32; vertex_count];
        for &(left, right) in edges {
            if left != right {
                counts[left] += 1;
                counts[right] += 1;
            }
        }
        let mut offsets = Vec::with_capacity(vertex_count + 1);
        let mut total = 0u32;
        for &deg in &counts {
            offsets.push(total);
            total += deg;
        }
        offsets.push(total);
        let mut cursor = offsets[..vertex_count].to_vec();
        let mut entries = vec![0u32; total as usize];
        for &(left, right) in edges {
            if left != right {
                entries[cursor[left] as usize] = right as u32;
                cursor[left] += 1;
                entries[cursor[right] as usize] = left as u32;
                cursor[right] += 1;
            }
        }
        let mut write = 0usize;
        let mut new_offsets = Vec::with_capacity(vertex_count + 1);
        for vertex in 0..vertex_count {
            let start = offsets[vertex] as usize;
            let end = offsets[vertex + 1] as usize;
            entries[start..end].sort_unstable();
            new_offsets.push(write as u32);
            let mut prev = u32::MAX;
            for entry_index in start..end {
                let nb = entries[entry_index];
                if nb != prev {
                    entries[write] = nb;
                    write += 1;
                    prev = nb;
                }
            }
        }
        new_offsets.push(write as u32);
        entries.truncate(write);
        Self {
            offsets: new_offsets,
            entries,
        }
    }
}

// Maximum cardinality search. In selection order a vertex's earlier neighbors
// form a clique if they are all adjacent to their latest member (excluding
// itself) and the inherited clique property holds. A failed check witnesses
// nonchordality. The largest live prefix frontier always bounds width above.
fn width(problem: &Problem) -> (bool, usize, usize) {
    let count = problem.domains.len();
    let adjacent = FlatCsr::from_undirected_dedup(count, &problem.interference);
    let mut queue = BinaryHeap::from_iter((0..count).map(|domain| (0u32, domain as u32)));
    let mut rank = vec![u32::MAX; count];
    let mut selected_neighbors = vec![0u32; count];
    let mut chordal = true;
    let mut lower = 0usize;
    let mut frontier = 0usize;
    let mut upper = 0usize;
    let mut next_rank = 0u32;
    while let Some((weight, domain_u32)) = queue.pop() {
        let domain = domain_u32 as usize;
        if rank[domain] != u32::MAX {
            continue;
        }
        let row = adjacent.row(domain);
        if chordal {
            let mut earlier = row
                .iter()
                .copied()
                .filter(|&other| rank[other as usize] != u32::MAX);
            if let Some(parent) = earlier.clone().max_by_key(|&other| rank[other as usize]) {
                let parent_row = adjacent.row(parent as usize);
                chordal = earlier
                    .all(|other| other == parent || parent_row.binary_search(&other).is_ok());
            }
            if chordal {
                lower = lower.max(weight as usize);
            }
        }
        rank[domain] = next_rank;
        next_rank += 1;
        for &other_u32 in row {
            let other = other_u32 as usize;
            selected_neighbors[other] += 1;
            if rank[other] == u32::MAX {
                queue.push((selected_neighbors[other], other_u32));
            } else if selected_neighbors[other] as usize == adjacent.row(other).len() {
                frontier -= 1;
            }
        }
        frontier += usize::from((weight as usize) < row.len());
        upper = upper.max(frontier);
    }
    if chordal {
        (true, lower, lower)
    } else {
        (false, lower.max(2), upper)
    }
}

#[derive(Clone, Copy)]
struct SearchOrderEntry {
    domain: u32,
    cand_start: u32,
    cand_end: u32,
}

// Each edge is charged exactly when the second endpoint acquires a view.
struct Search<'a> {
    problem: &'a Problem,
    disjoint: FlatCsr<u32>,
    overwrites: FlatCsr<u32>,
    overwritten_by: FlatCsr<u32>,
    copies: FlatCsr<u32>,
    order: Vec<SearchOrderEntry>,
    cand_views: Vec<u32>,
    homes: Vec<u32>,
    saved: Vec<u16>,
    best: Option<Cost>,
    trials: usize,
}

impl Search<'_> {
    // False means the budget cut off a subtree. A partial incumbent must
    // never be published as a minimum.
    fn visit(&mut self, depth: usize, broken: usize) -> bool {
        let cost = (self.saved.len(), broken);
        if self.best.is_some_and(|best| best <= cost) {
            return true;
        }
        if depth == self.order.len() {
            self.best = Some(cost);
            return true;
        }
        let entry = self.order[depth];
        let domain = entry.domain as usize;
        let cand_start = entry.cand_start as usize;
        let cand_end = entry.cand_end as usize;
        for cand_pos in cand_start..cand_end {
            if self.best.is_some_and(|best| best <= cost) {
                break;
            }
            if self.trials == MAX_TRIALS {
                return false;
            }
            self.trials += 1;
            let candidate_u32 = self.cand_views[cand_pos];
            let candidate = candidate_u32 as usize;
            self.homes[domain] = candidate_u32;
            let view = &self.problem.views[candidate];
            let other = |peer: u32| &self.problem.views[self.homes[peer as usize] as usize];
            if self
                .disjoint
                .row(domain)
                .iter()
                .any(|&peer| interferes(view, other(peer)))
                || self
                    .overwrites
                    .row(domain)
                    .iter()
                    .any(|&peer| overlap(&view.write, &other(peer).read))
                || self
                    .overwritten_by
                    .row(domain)
                    .iter()
                    .any(|&peer| overlap(&other(peer).write, &view.read))
            {
                continue;
            }
            let extra = self
                .copies
                .row(domain)
                .iter()
                .filter(|&&peer| self.homes[peer as usize] != candidate_u32)
                .count();
            let previous = self.saved.len();
            for &unit in &view.saved {
                if !self.saved.contains(&unit) {
                    self.saved.push(unit);
                }
            }
            if !self.visit(depth + 1, broken + extra) {
                return false;
            }
            self.saved.truncate(previous);
        }
        true
    }
}

fn solve(problem: &Problem) -> (&'static str, Option<Cost>, usize) {
    let count = problem.domains.len();
    if problem.domains.iter().any(Vec::is_empty)
        || problem
            .interference
            .iter()
            .any(|(left, right)| left == right)
    {
        return ("infeasible", None, 0);
    }
    if count > MAX_DOMAINS {
        return ("unsupported", None, 0);
    }
    let mut order_domains: Vec<u32> = (0..count as u32).collect();
    order_domains.sort_by_key(|&domain| problem.domains[domain as usize].len());
    let total_cands: usize = problem.domains.iter().map(Vec::len).sum();
    let mut order = Vec::with_capacity(count);
    let mut cand_views = Vec::with_capacity(total_cands);
    let mut rank = vec![0u32; count];
    let mut saved: Vec<u16> = Vec::new();
    for (position, domain_u32) in order_domains.into_iter().enumerate() {
        let domain = domain_u32 as usize;
        rank[domain] = position as u32;
        let start = cand_views.len();
        cand_views.extend(
            problem.domains[domain]
                .iter()
                .map(|&view_index| view_index as u32),
        );
        let end = cand_views.len();
        cand_views[start..end].sort_by_key(|&index| problem.views[index as usize].saved.len());
        order.push(SearchOrderEntry {
            domain: domain_u32,
            cand_start: start as u32,
            cand_end: end as u32,
        });
        // Every completion must pay for the units common to all candidates.
        let first_view = cand_views[start] as usize;
        for &unit in &problem.views[first_view].saved {
            if !saved.contains(&unit)
                && cand_views[start..end]
                    .iter()
                    .all(|&index| problem.views[index as usize].saved.contains(&unit))
            {
                saved.push(unit);
            }
        }
    }
    let ordered = |left: usize, right: usize| {
        if rank[left] <= rank[right] {
            (left as u32, right as u32)
        } else {
            (right as u32, left as u32)
        }
    };
    let mut disjoint_pairs = Vec::with_capacity(problem.interference.len());
    for &(left, right) in &problem.interference {
        let (earlier, later) = ordered(left, right);
        disjoint_pairs.push((later, earlier));
    }
    let mut overwrites_pairs = Vec::new();
    let mut overwritten_by_pairs = Vec::new();
    for &(definition, used) in &problem.early {
        if rank[definition] >= rank[used] {
            overwrites_pairs.push((definition as u32, used as u32));
        } else {
            overwritten_by_pairs.push((used as u32, definition as u32));
        }
    }
    let mut unavoidable = 0;
    let mut copies_pairs = Vec::new();
    for &(from, to) in &problem.copies {
        let (earlier, later) = ordered(from, to);
        if problem.domains[earlier as usize]
            .iter()
            .all(|view| !problem.domains[later as usize].contains(view))
        {
            unavoidable += 1;
        } else if earlier != later {
            copies_pairs.push((later, earlier));
        }
    }
    let mut search = Search {
        problem,
        disjoint: FlatCsr::from_directed(count, &disjoint_pairs),
        overwrites: FlatCsr::from_directed(count, &overwrites_pairs),
        overwritten_by: FlatCsr::from_directed(count, &overwritten_by_pairs),
        copies: FlatCsr::from_directed(count, &copies_pairs),
        order,
        cand_views,
        homes: vec![u32::MAX; count],
        saved,
        best: None,
        trials: 0,
    };
    if !search.visit(0, unavoidable) {
        ("budget", None, search.trials)
    } else if search.best.is_some() {
        ("optimal", search.best, search.trials)
    } else {
        ("infeasible", None, search.trials)
    }
}

pub(super) fn report(problem: &Problem, production: Option<&[usize]>) -> String {
    if !problem.valid() {
        return "unsupported,,,invalid,,,0,,,".into();
    }
    let score = production.and_then(|homes| problem.score(homes));
    let production_status = match (production, score) {
        (None, _) => "absent",
        (_, Some(_)) => "valid",
        _ => "invalid",
    };
    let (chordal, lower, upper) = width(problem);
    let (status, optimum, trials) = if let Some(homes) = production
        && score.is_some()
    {
        let answer = certificate::certify(problem, homes);
        if let Some(cost) = answer.cost {
            assert!(answer.lower <= cost);
            assert_eq!(problem.score(&answer.homes), Some(cost));
            ("optimal", Some(cost), answer.nodes)
        } else {
            (answer.status, None, answer.nodes)
        }
    } else {
        solve(problem)
    };
    let fields = |cost: Option<Cost>| {
        cost.map_or_else(
            || ",".to_owned(),
            |(saved, broken)| format!("{saved},{broken}"),
        )
    };
    format!(
        "{production_status},{},{status},{},{trials},{chordal},{lower},{upper}",
        fields(score),
        fields(optimum)
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn prism_dispatch_has_ten_excess_broken_affinities() {
        let csv = include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/tests/fixtures/allocation_research/positive/prism/witnesses.csv"
        ));
        let fields = csv.lines().nth(1).unwrap().split(',').collect::<Vec<_>>();
        let (problem, mut assignment) = super::replay::problem(&fields);
        assert!(problem.valid());
        assert_eq!(problem.score(&assignment), Some((0, 31)));
        assert_eq!(solve(&problem).1, Some((0, 21)));
        assert_eq!(
            certificate::certify(&problem, &assignment).cost,
            Some((0, 21))
        );
        // Independently check one explicit optimum for the five non-singletons.
        for (domain, view) in [(1, 44), (3, 36), (4, 40), (7, 0), (8, 10)] {
            assignment[domain] = view;
        }
        assert_eq!(problem.score(&assignment), Some((0, 21)));
    }

    fn triangle() -> Problem {
        Problem {
            views: (0..3)
                .map(|unit| View {
                    read: vec![unit],
                    write: vec![unit],
                    saved: Vec::new(),
                })
                .collect(),
            domains: vec![vec![0, 1], vec![0, 2], vec![0, 2]],
            interference: vec![(0, 1), (1, 2), (2, 0)],
            early: Vec::new(),
            copies: Vec::new(),
        }
    }

    #[test]
    fn hot_pair_penalty_wins_over_two_cold_copies_with_two_colors() {
        let mut problem = triangle();
        problem.domains = vec![vec![0], vec![1], vec![0, 1]];
        problem.interference = vec![(0, 1)];
        problem.copies = vec![(0, 2); 2];
        problem.copies.extend([(1, 2); 4]);
        let cold = [0, 1, 0];
        assert_eq!(problem.score(&cold), Some((0, 4)));
        assert_eq!(solve(&problem).1, Some((0, 2)));
        let answer = certificate::certify(&problem, &cold);
        assert_eq!(answer.homes, [0, 1, 1]);
    }

    #[test]
    fn first_fit_dead_end_has_a_legal_solution() {
        let problem = triangle();
        assert_eq!(problem.score(&[0, 2, 2]), None);
        assert_eq!(problem.score(&[1, 0, 2]), Some((0, 0)));
        assert_eq!(solve(&problem).1, Some((0, 0)));
        assert_eq!(width(&problem), (true, 2, 2));
        assert_eq!(
            report(&problem, None).split(',').count(),
            HEADER.split(',').count()
        );
    }

    #[test]
    fn unit_aliases_early_direction_and_duplicate_copies_match_cartesian_search() {
        let mut problem = triangle();
        problem.interference = vec![(0, 1)];
        problem.views[1].write.push(0);
        problem.views[1].saved.push(0);
        problem.views[0].saved.push(0);
        problem.copies = vec![(2, 2), (0, 2), (0, 2), (2, 1)];
        for early in [(2, 0), (0, 2)] {
            problem.early = vec![early];
            for first_mask in 1..8 {
                for second_mask in 1..8 {
                    for third_mask in 1..8 {
                        problem.domains = [first_mask, second_mask, third_mask]
                            .into_iter()
                            .map(|mask| (0..3).filter(|&view| mask & (1 << view) != 0).collect())
                            .collect();
                        let brute = (0..27)
                            .filter_map(|index| {
                                problem.score(&[index / 9, index / 3 % 3, index % 3])
                            })
                            .min();
                        assert_eq!(solve(&problem).1, brute);
                    }
                }
            }
        }
    }

    #[test]
    fn one_saved_unit_outweighs_two_broken_affinities() {
        let mut problem = triangle();
        problem.interference.clear();
        problem.views[0].saved.push(0);
        problem.copies = vec![(0, 1), (0, 1)];
        assert_eq!(problem.score(&[0, 0, 0]), Some((1, 0)));
        assert_eq!(solve(&problem).1, Some((0, 2)));
        assert!(report(&problem, Some(&[0, 0, 0])).starts_with("valid,1,0,optimal,0,2,"));
    }

    #[test]
    fn width_bounds_keep_nonchordal_and_disconnected_graphs_distinct() {
        let mut problem = triangle();
        problem.domains.extend([vec![0], vec![1]]);
        problem.interference = vec![(0, 1), (1, 2), (2, 3), (3, 0), (1, 0)];
        assert_eq!(width(&problem), (false, 2, 2));
        problem.interference.push((1, 3));
        assert_eq!(width(&problem), (true, 2, 2));
    }

    #[test]
    fn unavailable_optima_stay_blank() {
        let mut problem = triangle();
        problem.domains[0].clear();
        assert!(report(&problem, None).starts_with("absent,,,infeasible,,,0,"));
        problem.domains[0].push(42);
        assert_eq!(report(&problem, None), "unsupported,,,invalid,,,0,,,");
        problem.domains = vec![vec![0]; MAX_DOMAINS + 1];
        assert!(report(&problem, None).starts_with("absent,,,unsupported,,,0,"));
        problem.views.extend((3..6).map(|unit| View {
            read: vec![unit],
            write: vec![unit],
            saved: Vec::new(),
        }));
        problem.domains = vec![(0..6).collect(); 7];
        problem.interference = (0..7)
            .flat_map(|left| (0..left).map(move |right| (left, right)))
            .collect();
        assert_eq!(solve(&problem), ("budget", None, MAX_TRIALS));
    }

    #[test]
    fn certificates_match_complete_enumeration_including_failed_local_choices() {
        let mut problem = triangle();
        problem.views[1].write.push(0);
        problem.views[1].saved.push(0);
        problem.views[0].saved.push(0);
        problem.copies = vec![(0, 0), (0, 1), (1, 2), (1, 2), (2, 0)];
        for original in [(0, 1), (1, 0)] {
            problem.early = vec![original];
            problem.interference = vec![(0, 2)];
            for mask in 0..343 {
                problem.domains = (0..3)
                    .map(|position| {
                        let bits = 1 + mask / 7usize.pow(position) % 7;
                        (0..3).filter(|&view| bits & (1 << view) != 0).collect()
                    })
                    .collect();
                let legal = (0..27)
                    .filter_map(|index| {
                        let homes = [index / 9, index / 3 % 3, index % 3];
                        problem.score(&homes).map(|cost| (cost, homes))
                    })
                    .collect::<Vec<_>>();
                if let Some(&(minimum, _)) = legal.iter().min() {
                    for (_, homes) in legal {
                        let proof = certificate::certify(&problem, &homes);
                        assert_eq!(proof.cost, Some(minimum));
                        assert_eq!(problem.score(&proof.homes), proof.cost);
                    }
                }
            }
        }
    }

    #[test]
    fn validates_before_certifying_and_uses_distinct_marked_units() {
        let mut problem = triangle();
        assert!(certificate::certify(&problem, &[0, 2, 2]).cost.is_none());
        let valid = [1, 0, 2];
        assert_eq!(certificate::certify(&problem, &valid).status, "zero");
        problem.domains = vec![vec![0, 1, 2]; 3];
        problem.views[2].saved.push(2);
        let proof = certificate::certify(&problem, &valid);
        assert_eq!(
            (proof.status, proof.cost, proof.nodes),
            ("bound", Some((1, 0)), 0)
        );
        problem.interference.clear();
        let proof = certificate::certify(&problem, &valid);
        assert_eq!(proof.cost, Some((0, 0)));
    }

    #[test]
    fn mcs_width_and_csr_solver_64_domains() {
        let views: Vec<View> = (0..3)
            .map(|unit| View {
                read: vec![unit],
                write: vec![unit],
                saved: Vec::new(),
            })
            .collect();
        // 64-domain 2-tree (chordal, treewidth 2): edges (i, i+1) and (i, i+2).
        let mut interference = Vec::new();
        for vertex in 0..63 {
            interference.push((vertex, vertex + 1));
            if vertex + 2 < 64 {
                interference.push((vertex, vertex + 2));
            }
        }
        let chordal = Problem {
            views,
            domains: vec![vec![0, 1, 2]; 64],
            interference,
            early: Vec::new(),
            copies: vec![(0, 3), (3, 6)],
        };
        assert_eq!(width(&chordal), (true, 2, 2));
        assert_eq!(solve(&chordal).1, Some((0, 0)));

        // Non-chordal 64-domain graph: 4-cycle (0-1-2-3-0) + 60-vertex chain (3-4-...-63).
        let mut nonchordal_edges = vec![(0, 1), (1, 2), (2, 3), (3, 0), (1, 0)];
        for vertex in 3..63 {
            nonchordal_edges.push((vertex, vertex + 1));
        }
        let mut nonchordal = Problem {
            views: chordal.views,
            domains: vec![vec![0, 1, 2]; 64],
            interference: nonchordal_edges,
            early: Vec::new(),
            copies: Vec::new(),
        };
        assert_eq!(width(&nonchordal), (false, 2, 2));
        nonchordal.interference.push((1, 3));
        assert_eq!(width(&nonchordal), (true, 2, 2));
    }
}
