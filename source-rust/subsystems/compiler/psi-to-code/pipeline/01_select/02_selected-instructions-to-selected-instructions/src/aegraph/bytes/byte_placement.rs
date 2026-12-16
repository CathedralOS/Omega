//! Independent proof over recorded scalar and SIMD alternatives. The oracle chooses
//! one definition for each demanded class. It pays for each extra destination
//! in advance. Placement can also save an input or defer a result for one copy.

use super::byte_oracle::{Choice, Graph, Solution, search, verify};

/// Trace names distinguish raw vector inputs and vector-producing operations.
pub(super) fn vector_result(choice: &Choice) -> bool {
    choice.name.starts_with("vector~") || choice.name.starts_with("Vec")
}

#[derive(Clone, Copy)]
pub(super) struct CopyBytes {
    pub scalar: u32,
    pub vector: Option<u32>,
}

impl CopyBytes {
    pub(super) fn for_class(self, vector: bool) -> Option<u32> {
        if vector {
            self.vector
        } else {
            Some(self.scalar)
        }
        .filter(|&price| price != 0)
    }
}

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
    vectors: u128,
    first: Vec<Option<usize>>,
    limits: Vec<Vec<Option<usize>>>,
}

impl Lifetimes {
    fn read(graph: &Graph, cutoffs: &str) -> Option<Self> {
        if graph.classes.len() > u128::BITS as usize {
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
        let mut vectors = 0u128;
        for (class, choices) in graph.classes.iter().enumerate() {
            let vector = choices.first().is_some_and(vector_result);
            if choices.iter().any(|choice| vector_result(choice) != vector) {
                return None;
            }
            if vector {
                vectors |= 1 << class;
            }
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
        fields.next().is_none().then_some(Self {
            vectors,
            first,
            limits,
        })
    }

    fn vector(&self, class: usize) -> bool {
        self.vectors & (1 << class) != 0
    }

    fn input(&self, plan: &[Option<usize>], class: usize) -> Option<usize> {
        self.limits[class][plan[class]?]
    }
}

// Each action is a computation or the first copy of a rooted input. The
// earliest destination dominates all later ones since it threatens a subset
// of the same inputs. Remaining output copies can wait until all reads end.
struct Actions {
    pending: u128,
    inputs: u128,
    candidates: u128,
    dependencies: Vec<u128>,
    readers: Vec<u128>,
    threatened: Vec<u128>,
    literals: Vec<Option<(usize, usize)>>,
    optional_reads: Vec<(usize, usize)>,
}

fn members(mut mask: u128) -> impl Iterator<Item = usize> {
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
            let bit = 1u128 << class;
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
                    if times.vector(source) == times.vector(class)
                        && times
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
    fn order(&self, saved: u128, order: &mut Vec<usize>) -> bool {
        order.clear();
        let mut pending = self.pending & !(saved & self.inputs);
        while pending != 0 {
            let Some(class) = members(pending).find(|&class| {
                let bit = 1u128 << class;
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

// Consider every subset by cardinality. A preserved input can always be
// saved at entry, and all scratch-to-output copies can wait until the end.
// These transformations do not increase cost or extend any raw input read.
fn cheapest(
    mut actions: Actions,
    vectors: u128,
    copy: CopyBytes,
    mut ceiling: u64,
    remaining: &mut usize,
) -> Result<Option<(u64, Placement)>, &'static str> {
    let candidates = members(actions.candidates).collect::<Vec<_>>();
    let mut order = Vec::with_capacity(actions.dependencies.len());
    // Equal numbers of saves can have different prices across banks.
    // Only stop when no unseen subset can beat the best legal order.
    let mut best = None;
    let cheapest_copy = members(actions.candidates)
        .map(|class| copy.for_class(vectors & (1 << class) != 0).unwrap_or(1))
        .min()
        .unwrap_or(1);
    for count in 0..=candidates.len() {
        let floor = count as u64 * u64::from(cheapest_copy);
        if floor >= ceiling {
            break;
        }
        let mut positions = (0..count).collect::<Vec<_>>();
        loop {
            let saved = positions
                .iter()
                .fold(0u128, |mask, &index| mask | (1 << candidates[index]));
            let premium = members(saved)
                .try_fold(0u64, |total, class| {
                    let price = copy.for_class(vectors & (1 << class) != 0)?;
                    Some(total + u64::from(price))
                })
                .ok_or("placement_unproved")?;
            loop {
                *remaining = remaining.checked_sub(1).ok_or("placement_unproved")?;
                if premium >= ceiling {
                    break;
                }
                if actions.order(saved, &mut order) {
                    let raw = actions
                        .literals
                        .iter()
                        .enumerate()
                        .filter_map(|(class, &source)| {
                            (actions.readers[class] != 0).then_some((class, source?.0))
                        })
                        .collect();
                    best = Some((
                        premium,
                        Placement {
                            saved: members(saved).collect(),
                            raw,
                            order: std::mem::take(&mut order),
                        },
                    ));
                    if premium == floor {
                        return Ok(best);
                    }
                    ceiling = premium;
                    // A witness can end the binary counter partway through.
                    // Restore literal dependencies for the next subset.
                    for &(consumer, source) in &actions.optional_reads {
                        actions.dependencies[consumer] |= 1 << source;
                        actions.readers[source] &= !(1 << consumer);
                    }
                    break;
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
    Ok(best)
}

/// Replay a proposed order as a stream of actual reads and writes. This
/// checks the alternative graph and all copies without using the search's
/// predecessor sets or readiness logic.
fn check(
    graph: &Graph,
    times: &Lifetimes,
    copy: CopyBytes,
    answer: &Solution,
    placement: &Placement,
) -> bool {
    let plan = &answer.plan;
    let Ok(bytes) = verify(graph, plan) else {
        return false;
    };
    let mut actual = bytes;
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
        let Some(price) = copy.for_class(times.vector(class)) else {
            return false;
        };
        actual += u64::from(price);
        if times.input(plan, class).is_some() {
            written[class] = true;
        } else if times.first[class].is_none() {
            return false;
        }
    }
    if actual != answer.bytes {
        return false;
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
            for (source, cutoff) in raw.iter_mut().enumerate() {
                if times.vector(source) == times.vector(class)
                    && cutoff.is_some_and(|limit| limit <= position)
                {
                    *cutoff = None;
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
    copy: CopyBytes,
    original: u64,
    mut remaining: usize,
) -> Result<Option<(Solution, Placement)>, &'static str> {
    let times = Lifetimes::read(graph, cutoffs).ok_or("placement_unproved")?;
    if copy.scalar == 0 || verify(graph, &relaxed.plan)? != relaxed.bytes {
        return Err("invalid_plan");
    }
    if relaxed.bytes >= original {
        return Ok(None);
    }
    // A legal order without saves attains the relaxed lower bound.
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
    let answer = search(graph, 100_000, original, |plan, ceiling| {
        cheapest(
            Actions::new(graph, plan, &times),
            times.vectors,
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

/// Price all and only covers attaining the original extraction minimum.
/// The charged graph has the same choices, with mandatory copies added.
/// Keeping the original remains legal even if every such cover loses.
pub(super) fn best_at_minimum(
    uncharged: &Graph,
    minimum_bytes: u64,
    charged: &Graph,
    cutoffs: &str,
    copy: CopyBytes,
    original: u64,
) -> Result<u64, &'static str> {
    let times = Lifetimes::read(charged, cutoffs).ok_or("placement_unproved")?;
    let mut remaining = 1_000_000;
    let answer = search(charged, 100_000, original, |plan, ceiling| {
        if verify(uncharged, plan)? != minimum_bytes {
            return Ok(None);
        }
        cheapest(
            Actions::new(charged, plan, &times),
            times.vectors,
            copy,
            ceiling,
            &mut remaining,
        )
    })?;
    if let Some((solution, placement)) = answer {
        assert!(check(charged, &times, copy, &solution, &placement));
        return Ok(solution.bytes);
    }
    Ok(original)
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
    let copy = CopyBytes {
        scalar: 3,
        vector: None,
    };
    let (answer, mut placement) = minimum(&graph, &relaxed, ",0", copy, 20, 100)
        .unwrap()
        .unwrap();
    assert_eq!(answer.bytes, 12);
    let times = Lifetimes::read(&graph, ",0").unwrap();
    // Defer the producer until after its consumer reads the raw input.
    placement.saved = vec![0];
    assert!(check(&graph, &times, copy, &answer, &placement));
    placement.order.reverse();
    assert!(!check(&graph, &times, copy, &answer, &placement));
    placement.order.reverse();
    // Deferring the consumer instead loses the input at the first write.
    placement.saved = vec![1];
    assert!(!check(&graph, &times, copy, &answer, &placement));
}
