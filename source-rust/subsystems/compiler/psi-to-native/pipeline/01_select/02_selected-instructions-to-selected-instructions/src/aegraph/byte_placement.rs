//! Independent proof over recorded scalar alternatives. The oracle chooses
//! one definition for each demanded class. It pays for each extra destination
//! in advance. Placement can also save an input or defer a result for one copy.

use super::byte_oracle::{Graph, Solution, search, verify};

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Placement {
    // For an input, save its raw value before any writes. For a computed
    // class, write its result to scratch and fill its output at the end.
    pub saved: Vec<usize>,
    // (class, alternative) for raw reads before its equivalent literal.
    pub raw: Vec<(usize, usize)>,
    pub order: Vec<usize>,
}

struct Lifetimes {
    first: Vec<Option<usize>>,
    limits: Vec<Vec<Option<usize>>>,
}

impl Lifetimes {
    fn read(graph: &Graph, cutoffs: &str) -> Option<Self> {
        if graph.classes.len() > u64::BITS as usize {
            return None;
        }
        let mut first = vec![None; graph.classes.len()];
        for (position, &root) in graph.roots.iter().enumerate() {
            first.get_mut(root)?.get_or_insert(position);
        }
        let mut fields = cutoffs.split(',');
        if !fields.next()?.is_empty() {
            return None;
        }
        // The trace carries a cutoff for each alternative, including
        // different external homes for the same proven value.
        let mut limits = Vec::new();
        for choices in &graph.classes {
            let mut row = Vec::new();
            for choice in choices {
                if choice.name.starts_with("input~") || choice.name.starts_with("vector~") {
                    let limit = fields.next()?.parse::<usize>().ok()?;
                    if limit > graph.roots.len() || !choice.children.is_empty() {
                        return None;
                    }
                    row.push(Some(limit));
                } else {
                    row.push(None);
                }
            }
            limits.push(row);
        }
        fields.next().is_none().then_some(Self { first, limits })
    }

    fn input(&self, plan: &[Option<usize>], class: usize) -> Option<usize> {
        self.limits[class][plan[class]?]
    }
}

// Each action is a computation or the first copy of a rooted input. The
// earliest destination dominates all later ones since it threatens a subset
// of the same inputs. Remaining output copies can wait until all reads end.
struct Actions {
    pending: u64,
    inputs: u64,
    candidates: u64,
    dependencies: Vec<u64>,
    readers: Vec<u64>,
    threatened: Vec<u64>,
    literals: Vec<Option<(usize, usize)>>,
    optional_reads: Vec<(usize, usize)>,
}

fn members(mut mask: u64) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let index = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(index)
    })
}

impl Actions {
    fn new(graph: &Graph, plan: &[Option<usize>], times: &Lifetimes) -> Self {
        let mut actions = Self {
            pending: 0,
            inputs: 0,
            candidates: 0,
            dependencies: vec![0; plan.len()],
            readers: vec![0; plan.len()],
            threatened: vec![0; plan.len()],
            literals: vec![None; plan.len()],
            optional_reads: Vec::new(),
        };
        // The same value can be available from a raw input before its
        // constant output is materialized. Of equivalent inputs the one
        // with the latest cutoff stays available at least as long.
        for (class, &chosen) in plan.iter().enumerate() {
            let Some(index) = chosen else { continue };
            let choice = &graph.classes[class][index];
            if times.first[class].is_some()
                && choice.children.is_empty()
                && choice.name.starts_with("Const(")
            {
                actions.literals[class] = times.limits[class]
                    .iter()
                    .enumerate()
                    .filter_map(|(source, &cutoff)| Some((source, cutoff?)))
                    .max_by_key(|&(_, cutoff)| cutoff);
            }
        }
        for (class, &chosen) in plan.iter().enumerate() {
            let Some(index) = chosen else { continue };
            let bit = 1u64 << class;
            if times.input(plan, class).is_some() {
                actions.inputs |= bit;
                if times.first[class].is_none() {
                    continue;
                }
                // Before the first copy a consumer can read the raw home.
                // Afterwards it can read the output, so only the copy
                // itself has to precede an overlapping write.
                actions.readers[class] = bit;
            }
            actions.pending |= bit;
            for &child in &graph.classes[class][index].children {
                if times.input(plan, child).is_none() {
                    actions.dependencies[class] |= 1 << child;
                } else if times.first[child].is_none() {
                    actions.readers[child] |= bit;
                }
            }
            for source in members(actions.dependencies[class]) {
                if actions.literals[source].is_some() {
                    actions.optional_reads.push((class, source));
                }
            }
            if let Some(position) = times.first[class] {
                actions.candidates |= bit;
                for source in 0..plan.len() {
                    if times
                        .input(plan, source)
                        .or_else(|| actions.literals[source].map(|(_, cutoff)| cutoff))
                        .is_some_and(|limit| limit <= position)
                    {
                        actions.threatened[class] |= 1 << source;
                        actions.candidates |= 1 << source;
                    }
                }
            }
        }
        actions
    }

    // Each consumer independently waits for the literal or reads the
    // equivalent raw home. Enumerate those decisions as a binary counter.
    // Carrying past the last read restores all original dependencies.
    fn next_reads(&mut self) -> bool {
        for &(consumer, source) in &self.optional_reads {
            self.dependencies[consumer] ^= 1 << source;
            self.readers[source] ^= 1 << consumer;
            if self.readers[source] & (1 << consumer) != 0 {
                return true;
            }
        }
        false
    }

    // Fixing the saves and reads gives a topological sort. Issuing
    // a ready action can only remove outstanding dependencies and raw reads.
    // A writer may read an input itself before it overwrites that home.
    fn order(&self, saved: u64, order: &mut Vec<usize>) -> bool {
        order.clear();
        let mut pending = self.pending & !(saved & self.inputs);
        while pending != 0 {
            let Some(class) = members(pending).find(|&class| {
                let bit = 1u64 << class;
                self.dependencies[class] & pending == 0
                    && (saved & bit != 0
                        || members(self.threatened[class] & !(saved & self.inputs))
                            .all(|source| self.readers[source] & pending & !bit == 0))
            }) else {
                return false;
            };
            order.push(class);
            pending &= !(1 << class);
        }
        true
    }
}

// Consider every subset in increasing cost. A preserved input can always be
// saved at entry, and all scratch-to-output copies can wait until the end.
// These transformations do not increase cost or extend any raw input read.
fn cheapest(
    mut actions: Actions,
    copy: u32,
    ceiling: u64,
    remaining: &mut usize,
) -> Result<Option<(u64, Placement)>, &'static str> {
    let candidates = members(actions.candidates).collect::<Vec<_>>();
    let mut order = Vec::with_capacity(actions.dependencies.len());
    for count in 0..=candidates.len() {
        let premium = count as u64 * u64::from(copy);
        if premium >= ceiling {
            break;
        }
        let mut positions = (0..count).collect::<Vec<_>>();
        loop {
            let saved = positions
                .iter()
                .fold(0u64, |mask, &index| mask | (1 << candidates[index]));
            loop {
                *remaining = remaining.checked_sub(1).ok_or("placement_unproved")?;
                if actions.order(saved, &mut order) {
                    let raw = actions
                        .literals
                        .iter()
                        .enumerate()
                        .filter_map(|(class, &source)| {
                            (actions.readers[class] != 0).then_some((class, source?.0))
                        })
                        .collect();
                    return Ok(Some((
                        premium,
                        Placement {
                            saved: members(saved).collect(),
                            raw,
                            order,
                        },
                    )));
                }
                if !actions.next_reads() {
                    break;
                }
            }
            let Some(pivot) = (0..count)
                .rev()
                .find(|&index| positions[index] < candidates.len() - count + index)
            else {
                break;
            };
            positions[pivot] += 1;
            for index in pivot + 1..count {
                positions[index] = positions[index - 1] + 1;
            }
        }
    }
    Ok(None)
}

/// Replay a proposed order as a stream of actual reads and writes. This
/// checks the alternative graph and all copies without using the search's
/// predecessor sets or readiness logic.
fn check(
    graph: &Graph,
    times: &Lifetimes,
    copy: u32,
    answer: &Solution,
    placement: &Placement,
) -> bool {
    let plan = &answer.plan;
    let Ok(bytes) = verify(graph, plan) else {
        return false;
    };
    if bytes + placement.saved.len() as u64 * u64::from(copy) != answer.bytes {
        return false;
    }
    let mut written = vec![false; plan.len()];
    let mut saved = vec![false; plan.len()];
    let mut raw = (0..plan.len())
        .map(|class| times.input(plan, class))
        .collect::<Vec<_>>();
    for &(class, source) in &placement.raw {
        let Some(&Some(index)) = plan.get(class) else {
            return false;
        };
        let literal = &graph.classes[class][index];
        if times.first[class].is_none()
            || !literal.name.starts_with("Const(")
            || !literal.children.is_empty()
            || !graph.classes[class]
                .get(source)
                .is_some_and(|choice| choice.name.starts_with("input~"))
            || raw[class].is_some()
        {
            return false;
        }
        raw[class] = times.limits[class][source];
    }
    for &class in &placement.saved {
        if class >= plan.len()
            || plan[class].is_none()
            || std::mem::replace(&mut saved[class], true)
        {
            return false;
        }
        if times.input(plan, class).is_some() {
            written[class] = true;
        } else if times.first[class].is_none() {
            return false;
        }
    }
    for &class in &placement.order {
        let Some(&Some(index)) = plan.get(class) else {
            return false;
        };
        if written[class] {
            return false;
        }
        if times.input(plan, class).is_some() {
            if raw[class].is_none() || times.first[class].is_none() {
                return false;
            }
        } else if graph.classes[class][index]
            .children
            .iter()
            .any(|&source| !written[source] && raw[source].is_none())
        {
            return false;
        }
        written[class] = true;
        if !saved[class]
            && let Some(position) = times.first[class]
        {
            for source in &mut raw {
                if source.is_some_and(|cutoff| cutoff <= position) {
                    *source = None;
                }
            }
        }
    }
    plan.iter().enumerate().all(|(class, choice)| {
        choice.is_none()
            || written[class]
            || (times.input(plan, class).is_some() && times.first[class].is_none())
    })
}

/// Find a graph placement strictly cheaper than the always-legal original.
/// A complete search without such a plan proves the original optimal. An
/// exhausted search returns an error even if it found a partial incumbent.
pub(super) fn minimum(
    graph: &Graph,
    relaxed: &Solution,
    cutoffs: &str,
    copy: u32,
    original: u64,
    mut remaining: usize,
) -> Result<Option<(Solution, Placement)>, &'static str> {
    let times = Lifetimes::read(graph, cutoffs).ok_or("placement_unproved")?;
    if copy == 0 || verify(graph, &relaxed.plan)? != relaxed.bytes {
        return Err("invalid_plan");
    }
    if relaxed.bytes >= original {
        return Ok(None);
    }
    // If no saves are required even treating all register banks as one,
    // the relaxed lower bound is attained. Extra saves need known bank costs.
    let mut order = Vec::new();
    if Actions::new(graph, &relaxed.plan, &times).order(0, &mut order) {
        let placement = Placement {
            saved: Vec::new(),
            raw: Vec::new(),
            order,
        };
        assert!(check(graph, &times, copy, relaxed, &placement));
        return Ok(Some((relaxed.clone(), placement)));
    }
    if graph
        .classes
        .iter()
        .flatten()
        .any(|choice| choice.name.starts_with("vector~") || choice.name.starts_with("Vec"))
    {
        return Err("placement_unproved");
    }
    let answer = search(graph, 100_000, original, |plan, ceiling| {
        cheapest(
            Actions::new(graph, plan, &times),
            copy,
            ceiling,
            &mut remaining,
        )
    })?;
    if let Some((solution, placement)) = &answer {
        assert!(check(graph, &times, copy, solution, placement));
    }
    Ok(answer)
}

#[test]
fn computed_outputs_still_need_their_producers_when_deferred() {
    use super::byte_oracle::{Choice, solve};
    let graph = Graph {
        roots: vec![0, 1],
        classes: [
            ("Const(1)~1", 5, vec![]),
            ("Add(_,_)~1", 4, vec![0, 2]),
            ("input~0", 0, vec![]),
        ]
        .into_iter()
        .map(|(name, bytes, children)| {
            vec![Choice {
                name: name.into(),
                bytes: Some(bytes),
                children,
            }]
        })
        .collect(),
    };
    let relaxed = solve(&graph, 10).unwrap();
    let (answer, mut placement) = minimum(&graph, &relaxed, ",0", 3, 20, 100)
        .unwrap()
        .unwrap();
    assert_eq!(answer.bytes, 12);
    let times = Lifetimes::read(&graph, ",0").unwrap();
    // Defer the producer until after its consumer reads the raw input.
    placement.saved = vec![0];
    assert!(check(&graph, &times, 3, &answer, &placement));
    placement.order.reverse();
    assert!(!check(&graph, &times, 3, &answer, &placement));
    placement.order.reverse();
    // Deferring the consumer instead loses the input at the first write.
    placement.saved = vec![1];
    assert!(!check(&graph, &times, 3, &answer, &placement));
}
