// Independent placement solver and stream checker over recorded scalar and SIMD DAG
// alternatives, pricing input saves and deferred output copies against raw register lifetimes.

use super::byte_oracle::{Choice, Graph, Solution, search, verify};

// Distinguish widths within a class, but all SIMD views occupy the same bank.
fn result_class(choice: &Choice) -> super::RegFileClass {
    if choice.name.starts_with("Vec512") || choice.name.starts_with("vector512~") {
        super::RegFileClass::Vec512
    } else if choice.name.starts_with("Float32") || choice.name.starts_with("float32~") {
        super::RegFileClass::Float32
    } else if choice.name.starts_with("Float64") || choice.name.starts_with("float64~") {
        super::RegFileClass::Float64
    } else if choice.name.starts_with("Vec256")
        || choice.name.starts_with("vector256~")
        || choice.name.starts_with("Wide(")
    {
        super::RegFileClass::Vec256
    } else if choice.name.starts_with("vector~") || choice.name.starts_with("Vec") {
        super::RegFileClass::Vec128
    } else {
        super::RegFileClass::Gpr
    }
}

pub(super) fn vector_result(choice: &Choice) -> bool {
    result_class(choice) != super::RegFileClass::Gpr
}

#[derive(Clone, Copy)]
pub(super) struct CopyBytes {
    pub scalar: u32, // Encoded byte cost of one scalar register-to-register copy; must be non-zero.
    pub vector: Option<u32>, // Distinct low XMM and YMM copies both take four bytes.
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
    pub saved: Vec<usize>, // Inputs saved at entry or computed outputs deferred to scratch.
    pub raw: Vec<(usize, usize)>, // (class, alternative) pairs read from a raw home before its literal.
    pub order: Vec<usize>,        // Topological emission order of non-saved-input actions.
}

const NO_POS: u32 = u32::MAX; // Sentinel for absent root positions and non-input alternatives.

struct Lifetimes {
    vectors: u128,   // Bitmask of classes in the vector register bank (max 128 classes).
    first: Vec<u32>, // Earliest root position per class, or NO_POS if unrooted.
    limit_offsets: Vec<u32>, // CSR offsets into `limits`, one range per class.
    limits: Vec<u32>, // Last-use root cutoff per alternative, or NO_POS for computed forms.
}

impl Lifetimes {
    fn read(graph: &Graph, cutoffs: &str) -> Option<Self> {
        if graph.classes.len() > u128::BITS as usize || graph.roots.len() >= NO_POS as usize {
            return None;
        }
        let mut first = vec![NO_POS; graph.classes.len()];
        for (position, &root) in graph.roots.iter().enumerate() {
            let slot = first.get_mut(root)?;
            if *slot == NO_POS {
                *slot = position as u32;
            }
        }
        let mut fields = cutoffs.split(',');
        if !fields.next()?.is_empty() {
            return None;
        }
        let total_choices = graph
            .classes
            .iter()
            .try_fold(0usize, |total, choices| total.checked_add(choices.len()))?;
        if total_choices >= NO_POS as usize {
            return None;
        }
        // The trace carries a cutoff for each alternative, including
        // different external homes for the same proven value.
        let mut limit_offsets = Vec::with_capacity(graph.classes.len() + 1);
        limit_offsets.push(0u32);
        let mut limits = Vec::with_capacity(total_choices);
        let mut vectors = 0u128;
        for (class, choices) in graph.classes.iter().enumerate() {
            let register_class = result_class(choices.first()?);
            if choices
                .iter()
                .any(|choice| result_class(choice) != register_class)
            {
                return None;
            }
            if register_class != super::RegFileClass::Gpr {
                vectors |= 1 << class;
            }
            for choice in choices {
                if choice.name.starts_with("input~")
                    || choice.name.starts_with("vector~")
                    || choice.name.starts_with("vector256~")
                    || choice.name.starts_with("vector512~")
                    || choice.name.starts_with("float32~")
                    || choice.name.starts_with("float64~")
                {
                    let limit = fields.next()?.parse::<usize>().ok()?;
                    if limit > graph.roots.len() || !choice.children.is_empty() {
                        return None;
                    }
                    limits.push(limit as u32);
                } else {
                    limits.push(NO_POS);
                }
            }
            limit_offsets.push(limits.len() as u32);
        }
        fields.next().is_none().then_some(Self {
            vectors,
            first,
            limit_offsets,
            limits,
        })
    }

    #[inline]
    fn vector(&self, class: usize) -> bool {
        self.vectors & (1 << class) != 0
    }

    #[inline]
    fn first_pos(&self, class: usize) -> Option<u32> {
        let position = self.first[class];
        (position != NO_POS).then_some(position)
    }

    #[inline]
    fn class_limits(&self, class: usize) -> &[u32] {
        let start = self.limit_offsets[class] as usize;
        let end = self.limit_offsets[class + 1] as usize;
        &self.limits[start..end]
    }

    #[inline]
    fn limit(&self, class: usize, choice: usize) -> Option<u32> {
        let value = self.class_limits(class)[choice];
        (value != NO_POS).then_some(value)
    }

    #[inline]
    fn input(&self, plan: &[Option<usize>], class: usize) -> Option<u32> {
        self.limit(class, plan[class]?)
    }
}

// Each action is a computation or the first copy of a rooted input. The
// earliest destination dominates all later ones since it threatens a subset
// of the same inputs; remaining output copies can wait until all reads end.
struct Actions {
    pending: u128,                 // Bitmask of classes that must be scheduled in `order`.
    inputs: u128,                  // Bitmask of classes whose chosen form is a raw external input.
    candidates: u128, // Classes that either write a rooted output or are threatened by one.
    dependencies: Vec<u128>, // Per-class bitmask of computed producers that must run first.
    readers: Vec<u128>, // Per-class bitmask of consumers currently reading its raw home.
    threatened: Vec<u128>, // Per-class bitmask of same-bank raw homes overwritten by this write.
    literals: Vec<(u32, u32)>, // (best_raw_alt, cutoff) for rooted Const classes with an input twin.
    optional_reads: Vec<(u8, u8)>, // (consumer, literal_class) pairs toggled by `next_reads`.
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
    #[inline]
    fn literal(&self, class: usize) -> Option<(usize, u32)> {
        let (source, cutoff) = self.literals[class];
        (source != NO_POS).then_some((source as usize, cutoff))
    }

    fn new(graph: &Graph, plan: &[Option<usize>], times: &Lifetimes) -> Self {
        let mut actions = Self {
            pending: 0,
            inputs: 0,
            candidates: 0,
            dependencies: vec![0; plan.len()],
            readers: vec![0; plan.len()],
            threatened: vec![0; plan.len()],
            literals: vec![(NO_POS, NO_POS); plan.len()],
            optional_reads: Vec::new(),
        };
        // The same value can be available from a raw input before its
        // constant output is materialized. Of equivalent inputs the one
        // with the latest cutoff stays available at least as long.
        for (class, &chosen) in plan.iter().enumerate() {
            let Some(index) = chosen else { continue };
            let choice = &graph.classes[class][index];
            if times.first_pos(class).is_some()
                && choice.children.is_empty()
                && choice.name.starts_with("Const(")
                && let Some((source, cutoff)) = times
                    .class_limits(class)
                    .iter()
                    .enumerate()
                    .filter_map(|(source, &cutoff)| (cutoff != NO_POS).then_some((source, cutoff)))
                    .max_by_key(|&(_, cutoff)| cutoff)
            {
                actions.literals[class] = (source as u32, cutoff);
            }
        }
        for (class, &chosen) in plan.iter().enumerate() {
            let Some(index) = chosen else { continue };
            let bit = 1u128 << class;
            if times.input(plan, class).is_some() {
                actions.inputs |= bit;
                if times.first_pos(class).is_none() {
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
                } else if times.first_pos(child).is_none() {
                    actions.readers[child] |= bit;
                }
            }
            for source in members(actions.dependencies[class]) {
                if actions.literals[source].0 != NO_POS {
                    actions.optional_reads.push((class as u8, source as u8));
                }
            }
            if let Some(position) = times.first_pos(class) {
                actions.candidates |= bit;
                for source in 0..plan.len() {
                    if times.vector(source) == times.vector(class)
                        && times
                            .input(plan, source)
                            .or_else(|| actions.literal(source).map(|(_, cutoff)| cutoff))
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
            let consumer = usize::from(consumer);
            let source = usize::from(source);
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
    let mut candidates = [0u8; 128];
    let mut cand_len = 0usize;
    for class in members(actions.candidates) {
        candidates[cand_len] = class as u8;
        cand_len += 1;
    }
    let mut positions = [0u8; 128];
    let mut order = Vec::with_capacity(actions.dependencies.len());
    // Equal numbers of saves can have different prices across banks.
    // Only stop when no unseen subset can beat the best legal order.
    let mut best = None;
    let cheapest_copy = members(actions.candidates)
        .map(|class| copy.for_class(vectors & (1 << class) != 0).unwrap_or(1))
        .min()
        .unwrap_or(1);
    for count in 0..=cand_len {
        let floor = count as u64 * u64::from(cheapest_copy);
        if floor >= ceiling {
            break;
        }
        for (slot, position) in positions[..count].iter_mut().enumerate() {
            *position = slot as u8;
        }
        loop {
            let saved = positions[..count].iter().fold(0u128, |mask, &index| {
                mask | (1u128 << candidates[usize::from(index)])
            });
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
                    let raw = (0..actions.literals.len())
                        .filter_map(|class| {
                            (actions.readers[class] != 0)
                                .then(|| actions.literal(class).map(|(source, _)| (class, source)))
                                .flatten()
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
                        let consumer = usize::from(consumer);
                        let source = usize::from(source);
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
                .find(|&index| usize::from(positions[index]) < cand_len - count + index)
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
    if plan.len() > u128::BITS as usize {
        return false;
    }
    let Ok(bytes) = verify(graph, plan) else {
        return false;
    };
    let mut actual = bytes;
    let mut written = 0u128;
    let mut saved = 0u128;
    let mut raw = [NO_POS; 128];
    for (class, slot) in raw[..plan.len()].iter_mut().enumerate() {
        *slot = times.input(plan, class).unwrap_or(NO_POS);
    }
    for &(class, source) in &placement.raw {
        let Some(&Some(index)) = plan.get(class) else {
            return false;
        };
        let literal = &graph.classes[class][index];
        if times.first_pos(class).is_none()
            || !literal.name.starts_with("Const(")
            || !literal.children.is_empty()
            || !graph.classes[class]
                .get(source)
                .is_some_and(|choice| choice.name.starts_with("input~"))
            || raw[class] != NO_POS
        {
            return false;
        }
        raw[class] = times.class_limits(class)[source];
    }
    for &class in &placement.saved {
        if class >= plan.len() || plan[class].is_none() {
            return false;
        }
        let bit = 1u128 << class;
        if (saved & bit) != 0 {
            return false;
        }
        saved |= bit;
        let Some(price) = copy.for_class(times.vector(class)) else {
            return false;
        };
        actual += u64::from(price);
        if times.input(plan, class).is_some() {
            written |= bit;
        } else if times.first_pos(class).is_none() {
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
        let bit = 1u128 << class;
        if (written & bit) != 0 {
            return false;
        }
        if times.input(plan, class).is_some() {
            if raw[class] == NO_POS || times.first_pos(class).is_none() {
                return false;
            }
        } else if graph.classes[class][index]
            .children
            .iter()
            .any(|&source| (written & (1u128 << source)) == 0 && raw[source] == NO_POS)
        {
            return false;
        }
        written |= bit;
        if (saved & bit) == 0
            && let Some(position) = times.first_pos(class)
        {
            for (source, cutoff) in raw[..plan.len()].iter_mut().enumerate() {
                if times.vector(source) == times.vector(class)
                    && *cutoff != NO_POS
                    && *cutoff <= position
                {
                    *cutoff = NO_POS;
                }
            }
        }
    }
    plan.iter().enumerate().all(|(class, choice)| {
        choice.is_none()
            || (written & (1u128 << class)) != 0
            || (times.input(plan, class).is_some() && times.first_pos(class).is_none())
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
