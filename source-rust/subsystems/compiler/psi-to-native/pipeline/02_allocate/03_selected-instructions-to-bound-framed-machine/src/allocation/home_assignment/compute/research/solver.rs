//! Independent enumeration over a frozen set of whole-lifetime domains.
//! This module consumes plain data. It cannot call the allocator or rewrite its program.
use std::collections::BinaryHeap;

mod certificate;
#[cfg(test)]
mod replay;

pub(super) const HEADER: &str = "production_status,production_saved,production_broken,solver_status,opt_saved,opt_broken,search_nodes,interference_chordal,width_lower,width_upper";

pub(super) struct View {
    pub read: Vec<u16>,
    pub write: Vec<u16>,
    pub saved: Vec<u16>,
}

pub(super) struct Problem {
    pub views: Vec<View>,
    pub domains: Vec<Vec<usize>>,
    pub interference: Vec<(usize, usize)>,
    pub early: Vec<(usize, usize)>,
    pub copies: Vec<(usize, usize)>,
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

// Maximum cardinality search. In selection order a vertex's earlier neighbors
// form a clique if they are all adjacent to their latest member (excluding
// itself) and the inherited clique property holds. A failed check witnesses
// nonchordality. The largest live prefix frontier always bounds width above.
fn width(problem: &Problem) -> (bool, usize, usize) {
    let count = problem.domains.len();
    let mut adjacent = vec![Vec::new(); count];
    for &(left, right) in &problem.interference {
        if left != right {
            adjacent[left].push(right);
            adjacent[right].push(left);
        }
    }
    for neighbors in &mut adjacent {
        neighbors.sort_unstable();
        neighbors.dedup();
    }
    let mut queue = BinaryHeap::from_iter((0..count).map(|domain| (0usize, domain)));
    let mut rank = vec![usize::MAX; count];
    let mut selected_neighbors = vec![0usize; count];
    let mut chordal = true;
    let mut lower = 0usize;
    let mut frontier = 0usize;
    let mut upper = 0usize;
    let mut next_rank = 0;
    while let Some((weight, domain)) = queue.pop() {
        if rank[domain] != usize::MAX {
            continue;
        }
        if chordal {
            let mut earlier = adjacent[domain]
                .iter()
                .copied()
                .filter(|&other| rank[other] != usize::MAX);
            if let Some(parent) = earlier.clone().max_by_key(|&other| rank[other]) {
                chordal = earlier
                    .all(|other| other == parent || adjacent[parent].binary_search(&other).is_ok());
            }
            if chordal {
                lower = lower.max(weight);
            }
        }
        rank[domain] = next_rank;
        next_rank += 1;
        for &other in &adjacent[domain] {
            selected_neighbors[other] += 1;
            if rank[other] == usize::MAX {
                queue.push((selected_neighbors[other], other));
            } else if selected_neighbors[other] == adjacent[other].len() {
                frontier -= 1;
            }
        }
        frontier += usize::from(weight < adjacent[domain].len());
        upper = upper.max(frontier);
    }
    if chordal {
        (true, lower, lower)
    } else {
        (false, lower.max(2), upper)
    }
}

// Each edge is charged exactly when the second endpoint acquires a view.
#[derive(Default)]
struct Row {
    disjoint: Vec<usize>,
    overwrites: Vec<usize>,
    overwritten_by: Vec<usize>,
    copies: Vec<usize>,
}

struct Search<'a> {
    problem: &'a Problem,
    rows: Vec<Row>,
    homes: Vec<usize>,
    saved: Vec<u16>,
    best: Option<Cost>,
    trials: usize,
}

impl Search<'_> {
    // False means the budget cut off a subtree. A partial incumbent must
    // never be published as a minimum.
    fn visit(&mut self, order: &[(usize, Vec<usize>)], broken: usize) -> bool {
        let cost = (self.saved.len(), broken);
        if self.best.is_some_and(|best| best <= cost) {
            return true;
        }
        let Some(((domain, candidates), tail)) = order.split_first() else {
            self.best = Some(cost);
            return true;
        };
        for &candidate in candidates {
            if self.best.is_some_and(|best| best <= cost) {
                break;
            }
            if self.trials == MAX_TRIALS {
                return false;
            }
            self.trials += 1;
            self.homes[*domain] = candidate;
            let view = &self.problem.views[candidate];
            let other = |peer: usize| &self.problem.views[self.homes[peer]];
            let row = &self.rows[*domain];
            if row
                .disjoint
                .iter()
                .any(|&peer| interferes(view, other(peer)))
                || row
                    .overwrites
                    .iter()
                    .any(|&peer| overlap(&view.write, &other(peer).read))
                || row
                    .overwritten_by
                    .iter()
                    .any(|&peer| overlap(&other(peer).write, &view.read))
            {
                continue;
            }
            let extra = row
                .copies
                .iter()
                .filter(|&&peer| self.homes[peer] != candidate)
                .count();
            let previous = self.saved.len();
            for &unit in &view.saved {
                if !self.saved.contains(&unit) {
                    self.saved.push(unit);
                }
            }
            if !self.visit(tail, broken + extra) {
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
    let mut order = problem
        .domains
        .iter()
        .cloned()
        .enumerate()
        .collect::<Vec<_>>();
    order.sort_by_key(|(_, candidates)| candidates.len());
    let mut search = Search {
        problem,
        rows: (0..count).map(|_| Row::default()).collect(),
        homes: vec![usize::MAX; count],
        saved: Vec::new(),
        best: None,
        trials: 0,
    };
    let mut rank = vec![0; count];
    for (position, (domain, candidates)) in order.iter_mut().enumerate() {
        rank[*domain] = position;
        candidates.sort_by_key(|&index| problem.views[index].saved.len());
        // Every completion must pay for the units common to all candidates.
        for &unit in &problem.views[candidates[0]].saved {
            if !search.saved.contains(&unit)
                && candidates
                    .iter()
                    .all(|&index| problem.views[index].saved.contains(&unit))
            {
                search.saved.push(unit);
            }
        }
    }
    let ordered = |left: usize, right: usize| {
        if rank[left] <= rank[right] {
            (left, right)
        } else {
            (right, left)
        }
    };
    for &(left, right) in &problem.interference {
        let (earlier, later) = ordered(left, right);
        search.rows[later].disjoint.push(earlier);
    }
    for &(definition, used) in &problem.early {
        if rank[definition] >= rank[used] {
            search.rows[definition].overwrites.push(used);
        } else {
            search.rows[used].overwritten_by.push(definition);
        }
    }
    let mut unavoidable = 0;
    for &(from, to) in &problem.copies {
        let (earlier, later) = ordered(from, to);
        if problem.domains[earlier]
            .iter()
            .all(|view| !problem.domains[later].contains(view))
        {
            unavoidable += 1;
        } else if earlier != later {
            search.rows[later].copies.push(earlier);
        }
    }
    if !search.visit(&order, unavoidable) {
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
        let units = |field: &str| {
            field
                .split_terminator('.')
                .map(|unit| unit.parse::<u16>().unwrap())
                .collect::<Vec<_>>()
        };
        let indices = |field: &str| {
            field
                .split('.')
                .map(|id| id.parse::<usize>().unwrap())
                .collect::<Vec<_>>()
        };
        let edges = |field: &str| {
            field
                .split_whitespace()
                .map(|pair| {
                    let endpoints = indices(pair);
                    (endpoints[0], endpoints[1])
                })
                .collect::<Vec<_>>()
        };
        let mut views = Vec::new();
        for row in fields[2].split_whitespace() {
            let parts = row.split(':').collect::<Vec<_>>();
            let index = parts[0].parse::<usize>().unwrap();
            views.resize_with(index + 1, || View {
                read: Vec::new(),
                write: Vec::new(),
                saved: Vec::new(),
            });
            views[index] = View {
                read: units(parts[1]),
                write: units(parts[2]),
                saved: units(parts[3]),
            };
        }
        let problem = Problem {
            views,
            domains: fields[3].split_whitespace().map(indices).collect(),
            interference: edges(fields[4]),
            early: edges(fields[5]),
            copies: edges(fields[6]),
        };
        let mut assignment = indices(fields[7]);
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
}
