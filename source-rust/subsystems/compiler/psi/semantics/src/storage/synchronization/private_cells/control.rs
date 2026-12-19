// Schedule and join forked abstract `Execution` states in reverse-postorder
// coordinate order via `Frontier`, `PendingFrontier`, `VisitedCoordinateSet`,
// and `Coverage`.

use super::super::facts::Facts;
use super::activation::Frame;
use super::storage::Storage;
use semantic_vocabulary::{BlockId, EdgeId, MachineId};
use std::cmp::Ordering;
use std::rc::Rc;

/// Tracks returned arm indices for a forked execution. Forks up to 64 arms
/// stay inline in a single bitmask without heap allocation (matching Omega
/// `control_coverage_and_frontier.omg`), falling back to a sorted vector for
/// larger sums.
#[derive(Clone)]
pub(super) enum ReturnedArms {
    Inline(u64),
    Overflow(Vec<usize>),
}

impl ReturnedArms {
    fn single(arm: usize) -> Self {
        if arm < u64::BITS as usize {
            Self::Inline(1u64 << arm)
        } else {
            Self::Overflow(vec![arm])
        }
    }

    fn count(&self) -> usize {
        match self {
            Self::Inline(bits) => bits.count_ones() as usize,
            Self::Overflow(arms) => arms.len(),
        }
    }

    fn inline_to_sorted_vec(mut bits: u64) -> Vec<usize> {
        let mut arms = Vec::with_capacity(bits.count_ones() as usize);
        while bits != 0 {
            let arm = bits.trailing_zeros() as usize;
            arms.push(arm);
            bits &= bits - 1;
        }
        arms
    }

    fn merge_sorted_vecs(left: &mut Vec<usize>, right: &[usize]) {
        if right.is_empty() {
            return;
        }
        if left.is_empty() {
            left.extend_from_slice(right);
            return;
        }
        if right.len() == 1 {
            let arm = right[0];
            if let Err(position) = left.binary_search(&arm) {
                if position == left.len() {
                    left.push(arm);
                } else {
                    left.insert(position, arm);
                }
            }
            return;
        }
        let mut merged = Vec::with_capacity(left.len() + right.len());
        let mut left_index = 0;
        let mut right_index = 0;
        while left_index < left.len() && right_index < right.len() {
            match left[left_index].cmp(&right[right_index]) {
                Ordering::Less => {
                    merged.push(left[left_index]);
                    left_index += 1;
                }
                Ordering::Greater => {
                    merged.push(right[right_index]);
                    right_index += 1;
                }
                Ordering::Equal => {
                    merged.push(left[left_index]);
                    left_index += 1;
                    right_index += 1;
                }
            }
        }
        merged.extend_from_slice(&left[left_index..]);
        merged.extend_from_slice(&right[right_index..]);
        *left = merged;
    }

    fn join(&mut self, other: Self) {
        match (self, other) {
            (Self::Inline(left), Self::Inline(right)) => *left |= right,
            (Self::Overflow(left), Self::Overflow(right)) => Self::merge_sorted_vecs(left, &right),
            (Self::Overflow(left), Self::Inline(right)) => {
                let expanded = Self::inline_to_sorted_vec(right);
                Self::merge_sorted_vecs(left, &expanded);
            }
            (slot @ Self::Inline(_), Self::Overflow(right)) => {
                let Self::Inline(left_bits) = *slot else {
                    unreachable!()
                };
                let mut expanded = Self::inline_to_sorted_vec(left_bits);
                Self::merge_sorted_vecs(&mut expanded, &right);
                *slot = Self::Overflow(expanded);
            }
        }
    }
}

/// Reaching a common successor from every arm restores its predecessor's
/// coverage, including a sum with more than two admitted cases.
#[derive(Clone, Default)]
pub(super) enum Coverage {
    #[default]
    All,
    Arms {
        fork: Rc<(Coverage, usize)>,
        returned: ReturnedArms,
    },
    Partial,
}

impl Coverage {
    fn join(&mut self, other: Self) {
        match (&mut *self, other) {
            (Self::All, _) | (_, Self::All) => *self = Self::All,
            (
                Self::Arms { fork, returned },
                Self::Arms {
                    fork: incoming,
                    returned: more,
                },
            ) if Rc::ptr_eq(fork, &incoming) => {
                returned.join(more);
                if returned.count() == fork.1 {
                    *self = fork.0.clone();
                }
            }
            _ => *self = Self::Partial,
        }
    }
}

#[derive(Clone)]
pub(super) struct Execution<'m> {
    pub stack: Vec<Rc<Frame<'m>>>, // Active call stack; caller frames stay shared via `Rc` across sibling forks.
    pub memory: Storage,           // Abstract cell and reference heap for this path.
    pub coverage: Coverage, // Tracks whether this path represents all arms or a subset of an open fork.
}

impl Execution<'_> {
    pub fn certain(&self) -> bool {
        matches!(self.coverage, Coverage::All)
    }

    pub fn fork(mut self, arms: &[usize], mut queue: impl FnMut(Self)) {
        let Some((&last_arm, init_arms)) = arms.split_last() else {
            return;
        };
        let coverage = Rc::new((std::mem::take(&mut self.coverage), arms.len()));
        for &arm in init_arms {
            let mut selected = self.clone();
            selected.coverage = Coverage::Arms {
                fork: coverage.clone(),
                returned: ReturnedArms::single(arm),
            };
            Rc::make_mut(selected.stack.last_mut().expect("a fork has a frame")).selected_arm =
                Some(arm);
            queue(selected);
        }
        self.coverage = Coverage::Arms {
            fork: coverage,
            returned: ReturnedArms::single(last_arm),
        };
        Rc::make_mut(self.stack.last_mut().expect("a fork has a frame")).selected_arm =
            Some(last_arm);
        queue(self);
    }

    fn join(&mut self, other: Self) {
        let previous = self.memory.clone();
        let mut arrivals = super::storage::Arrivals::new(&previous, &other.memory);
        // An owned block formal gets fresh storage on each arrival. At its
        // entry no operation could have taken a reference to that fresh
        // home. Join its contents even though the two allocations differ.
        let mut formals = Vec::new();
        if let (Some(active), Some(incoming)) = (self.stack.last(), other.stack.last())
            && active.position == 0
            && active.cleanup_cursor == 0
            && active.selected_arm.is_none()
        {
            for formal in &active.block.structural_parameters {
                if formal.access == terminal_psi::StructuralAccess::Owned
                    && let Some(left) = active.bindings.places.get(&formal.place)
                    && let Some(right) = incoming.bindings.places.get(&formal.place)
                    && left != right
                {
                    let mut value = self.memory.get(left);
                    arrivals.value(&mut value, &other.memory.get(right));
                    formals.push((formal.place, value));
                }
            }
        }
        for (frame, incoming) in self.stack.iter_mut().zip(other.stack) {
            // Siblings suspend the same caller until they return or bind a result.
            if Rc::ptr_eq(frame, &incoming) {
                continue;
            }
            let frame = Rc::make_mut(frame);
            frame.bindings.join(&incoming.bindings, &mut arrivals);
            let mut joined_forgotten = super::super::facts::BranchFacts::default();
            for (place, loc) in frame.forgotten_places.entries() {
                if incoming.forgotten_places.get(place) == Some(loc) {
                    joined_forgotten.insert(*place, loc.clone());
                }
            }
            frame.forgotten_places = joined_forgotten;
            let mut joined_forgotten_views = super::super::facts::BranchFacts::default();
            for (place, view) in frame.forgotten_views.entries() {
                if incoming
                    .forgotten_views
                    .get(place)
                    .is_some_and(|other_view| view.same_view(other_view))
                {
                    joined_forgotten_views.insert(*place, view.clone());
                }
            }
            frame.forgotten_views = joined_forgotten_views;
            frame
                .async_shared_places
                .retain(|p| incoming.async_shared_places.contains(p));
            if let (Some(captured), Some(other)) = (&mut frame.arrival, &incoming.arrival) {
                captured.bindings.join(&other.bindings, &mut arrivals);
                captured.join_sharing(other);
            }
        }
        self.memory.join(&other.memory, arrivals);
        if let Some(active) = self.stack.last_mut() {
            for (formal, value) in formals {
                Rc::make_mut(active)
                    .bindings
                    .places
                    .insert(formal, self.memory.allocate(value));
            }
        }
        self.coverage.join(other.coverage);
    }
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
struct FramePosition {
    machine: MachineId,
    block_rank: usize,
    operation: usize,
    cleanup: usize,
    arm: Option<usize>,
    arrival: Option<EdgeId>,
}

#[derive(PartialEq, Eq, Hash)]
struct Coordinate(Vec<FramePosition>, Rc<Vec<usize>>);

impl Ord for Coordinate {
    fn cmp(&self, other: &Self) -> Ordering {
        for (a, b) in self.0.iter().zip(&other.0) {
            let order = a.cmp(b);
            if !order.is_eq() {
                return order;
            }
        }
        other
            .0
            .len()
            .cmp(&self.0.len())
            .then_with(|| self.1.cmp(&other.1))
    }
}

impl PartialOrd for Coordinate {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

const MAX_LINEAR_BLOCK_VISITS: usize = 65_536;
const VISITED_COORDINATE_INLINE_LIMIT: usize = 16;
const EMPTY_VISITED_COORDINATE_SLOT: u32 = u32::MAX;

fn hash_coordinate(coordinate: &Coordinate) -> u64 {
    use std::hash::BuildHasher as _;
    arena::BuildIndexHasher.hash_one(coordinate)
}

#[derive(Default)]
struct VisitedCoordinateSet {
    entries: Vec<(u64, Coordinate)>,
    slots: Option<Box<[u32]>>,
}

impl VisitedCoordinateSet {
    fn encode_slot(entry_index: usize) -> u32 {
        u32::try_from(entry_index)
            .ok()
            .filter(|&slot| slot != EMPTY_VISITED_COORDINATE_SLOT)
            .expect("VisitedCoordinateSet entry index fits in u32 slot")
    }

    fn contains(&self, coordinate: &Coordinate) -> bool {
        let hash = hash_coordinate(coordinate);
        let Some(slots) = &self.slots else {
            return self
                .entries
                .iter()
                .any(|(entry_hash, entry)| *entry_hash == hash && entry == coordinate);
        };
        let mask = slots.len() - 1;
        let mut slot_position = (hash as usize) & mask;
        loop {
            let slot_value = slots[slot_position];
            if slot_value == EMPTY_VISITED_COORDINATE_SLOT {
                return false;
            }
            let (entry_hash, entry) = &self.entries[slot_value as usize];
            if *entry_hash == hash && entry == coordinate {
                return true;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn insert(&mut self, coordinate: Coordinate) -> bool {
        let hash = hash_coordinate(&coordinate);
        if self.slots.is_none() {
            if self
                .entries
                .iter()
                .any(|(entry_hash, entry)| *entry_hash == hash && entry == &coordinate)
            {
                return false;
            }
            self.entries.push((hash, coordinate));
            if self.entries.len() > VISITED_COORDINATE_INLINE_LIMIT {
                self.rebuild_slots((VISITED_COORDINATE_INLINE_LIMIT * 2).next_power_of_two() * 2);
            }
            return true;
        }
        if let Some(slots) = &self.slots
            && (self.entries.len() + 1) * 10 > slots.len() * 7
        {
            self.rebuild_slots(slots.len() * 2);
        }
        let slots = self.slots.as_mut().expect("promoted slots exist");
        let mask = slots.len() - 1;
        let mut slot_position = (hash as usize) & mask;
        loop {
            let slot_value = slots[slot_position];
            if slot_value == EMPTY_VISITED_COORDINATE_SLOT {
                let entry_index = self.entries.len();
                self.entries.push((hash, coordinate));
                slots[slot_position] = Self::encode_slot(entry_index);
                return true;
            }
            let (entry_hash, entry) = &self.entries[slot_value as usize];
            if *entry_hash == hash && entry == &coordinate {
                return false;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![EMPTY_VISITED_COORDINATE_SLOT; capacity].into_boxed_slice();
        let mask = capacity - 1;
        for (entry_index, (entry_hash, _)) in self.entries.iter().enumerate() {
            let mut slot_position = (*entry_hash as usize) & mask;
            while slots[slot_position] != EMPTY_VISITED_COORDINATE_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = Self::encode_slot(entry_index);
        }
        self.slots = Some(slots);
    }
}

/// Min-priority queue paired with an open-addressed join table keyed by
/// `Rc<Coordinate>`. Joins duplicate pending coordinates in O(1) and pops the
/// minimum `Coordinate` in O(log N) with tombstone-free backward-shift removal,
/// eliminating O(N^2) sorted-vector shifts of `Execution` states.
struct PendingFrontier<V> {
    heap: std::collections::BinaryHeap<std::cmp::Reverse<Rc<Coordinate>>>, // Min-heap ordering coordinates for RPO-first pops.
    slots: Vec<Option<(u64, Rc<Coordinate>, V)>>, // Open-addressed table keyed by `Coordinate`; power-of-two length.
    occupied: usize, // Live entry count in `slots` (equals `heap.len()`).
}

impl<V> Default for PendingFrontier<V> {
    fn default() -> Self {
        Self {
            heap: std::collections::BinaryHeap::new(),
            slots: Vec::new(),
            occupied: 0,
        }
    }
}

impl<V> PendingFrontier<V> {
    const INITIAL_SLOTS: usize = 16;

    #[inline]
    fn is_empty(&self) -> bool {
        self.occupied == 0
    }

    #[cold]
    fn grow_slots(&mut self) {
        let next_slot_count = if self.slots.is_empty() {
            Self::INITIAL_SLOTS
        } else {
            self.slots.len() * 2
        };
        let mask = next_slot_count - 1;
        let mut next_slots = Vec::with_capacity(next_slot_count);
        next_slots.resize_with(next_slot_count, || None);
        for entry in self.slots.drain(..).flatten() {
            let mut slot_index = (entry.0 as usize) & mask;
            while next_slots[slot_index].is_some() {
                slot_index = (slot_index + 1) & mask;
            }
            next_slots[slot_index] = Some(entry);
        }
        self.slots = next_slots;
    }

    fn queue_or_join(&mut self, key: Coordinate, value: V, join: impl FnOnce(&mut V, V)) {
        if (self.occupied + 1) * 4 > self.slots.len() * 3 {
            self.grow_slots();
        }
        let hash = hash_coordinate(&key);
        let mask = self.slots.len() - 1;
        let mut slot_index = (hash as usize) & mask;
        loop {
            match &mut self.slots[slot_index] {
                Some((existing_hash, existing_key, existing_value))
                    if *existing_hash == hash && **existing_key == key =>
                {
                    join(existing_value, value);
                    return;
                }
                Some(_) => slot_index = (slot_index + 1) & mask,
                slot @ None => {
                    let key_rc = Rc::new(key);
                    self.heap.push(std::cmp::Reverse(Rc::clone(&key_rc)));
                    *slot = Some((hash, key_rc, value));
                    self.occupied += 1;
                    return;
                }
            }
        }
    }

    fn pop_min(&mut self) -> Option<(Coordinate, V)> {
        let std::cmp::Reverse(key_rc) = self.heap.pop()?;
        let hash = hash_coordinate(&key_rc);
        let mask = self.slots.len() - 1;
        let mut slot_index = (hash as usize) & mask;
        let removed_value = loop {
            match &self.slots[slot_index] {
                Some((existing_hash, existing_key, _))
                    if *existing_hash == hash && *existing_key == key_rc =>
                {
                    let (_, stored_rc, value) =
                        self.slots[slot_index].take().expect("pending slot present");
                    drop(stored_rc);
                    self.occupied -= 1;
                    // Backward-shift deletion closes the probe chain without tombstones
                    // so repeated push/pop cycles never degrade lookup chains.
                    let mut hole_index = slot_index;
                    let mut probe_index = (hole_index + 1) & mask;
                    while let Some((moved_hash, _, _)) = &self.slots[probe_index] {
                        let home_index = (*moved_hash as usize) & mask;
                        let probe_distance = probe_index.wrapping_sub(home_index) & mask;
                        let hole_distance = hole_index.wrapping_sub(home_index) & mask;
                        if hole_distance < probe_distance {
                            self.slots[hole_index] = self.slots[probe_index].take();
                            hole_index = probe_index;
                        }
                        probe_index = (probe_index + 1) & mask;
                    }
                    break value;
                }
                Some(_) => slot_index = (slot_index + 1) & mask,
                None => unreachable!("heap coordinate missing from pending table"),
            }
        };
        let key = Rc::try_unwrap(key_rc)
            .ok()
            .expect("unique coordinate ownership after removal");
        Some((key, removed_value))
    }
}

#[derive(Default)]
pub(super) struct Frontier<'m> {
    linear: Option<Execution<'m>>, // Fast-path single active path when `pending` is empty and coverage is `All`.
    linear_steps: usize,           // Block-entry counter capped at `MAX_LINEAR_BLOCK_VISITS`.
    ranks: Facts<MachineId, Facts<BlockId, usize>>, // Lazily cached reverse-postorder block ranks per machine.
    pending: PendingFrontier<Execution<'m>>, // Queued forked states joined by identical `Coordinate`.
    visited: VisitedCoordinateSet, // Already-popped coordinates; re-queuing one signals a cycle.
}

impl<'m> Frontier<'m> {
    /// Queue `path` for exploration. Returns `Err(path)` when `path` is dropped
    /// because its control coordinate was already visited (a control-flow cycle)
    /// or a linear path exceeded the block-visit budget.
    pub fn queue(&mut self, path: Execution<'m>) -> Result<(), Execution<'m>> {
        if path.stack.is_empty() {
            return Ok(());
        }
        if path.certain() && self.pending.is_empty() {
            if path.stack.last().is_some_and(|frame| frame.position == 0) {
                if self.linear_steps >= MAX_LINEAR_BLOCK_VISITS {
                    return Err(path);
                }
                self.linear_steps += 1;
            }
            self.linear = Some(path);
            return Ok(());
        }
        let mut coordinates = Vec::with_capacity(path.stack.len());
        for frame in &path.stack {
            let ranks = self.ranks.get_or_insert_with(frame.machine.id, || {
                crate::control_graph::reverse_postorder(frame.machine)
                    .into_iter()
                    .enumerate()
                    .map(|(rank, block)| (block, rank))
                    .collect()
            });
            let Some(&block_rank) = ranks.get(&frame.block.id) else {
                return Err(path);
            };
            coordinates.push(FramePosition {
                machine: frame.machine.id,
                block_rank,
                operation: frame.position,
                cleanup: frame.cleanup_cursor,
                arm: frame.selected_arm,
                arrival: frame.arrival.as_ref().map(|arrival| arrival.edge),
            });
        }
        let key = Coordinate(coordinates, path.memory.step_alternatives.clone());
        if self.visited.contains(&key) {
            return Err(path);
        }
        self.pending
            .queue_or_join(key, path, |existing, incoming| existing.join(incoming));
        Ok(())
    }

    pub fn next(&mut self) -> Option<Execution<'m>> {
        if self.linear.is_some() {
            return self.linear.take();
        }
        let (key, path) = self.pending.pop_min()?;
        self.visited.insert(key);
        Some(path)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        Coordinate, Coverage, FramePosition, PendingFrontier, ReturnedArms, VisitedCoordinateSet,
    };
    use semantic_vocabulary::MachineId;
    use std::rc::Rc;

    #[test]
    fn coverage_join_inline_bitmask_and_overflow_merge() {
        let fork = Rc::new((Coverage::All, 3));
        let mut left = Coverage::Arms {
            fork: fork.clone(),
            returned: ReturnedArms::single(0),
        };
        left.join(Coverage::Arms {
            fork: fork.clone(),
            returned: ReturnedArms::single(2),
        });
        assert!(matches!(left, Coverage::Arms { .. }));
        left.join(Coverage::Arms {
            fork,
            returned: ReturnedArms::single(1),
        });
        assert!(matches!(left, Coverage::All));

        let large_fork = Rc::new((Coverage::All, 66));
        let mut combined = Coverage::Arms {
            fork: large_fork.clone(),
            returned: ReturnedArms::single(0),
        };
        for arm in 1..65 {
            combined.join(Coverage::Arms {
                fork: large_fork.clone(),
                returned: ReturnedArms::single(arm),
            });
            assert!(matches!(combined, Coverage::Arms { .. }));
        }
        combined.join(Coverage::Arms {
            fork: large_fork,
            returned: ReturnedArms::single(65),
        });
        assert!(matches!(combined, Coverage::All));
    }

    #[test]
    fn visited_coordinate_set_promotes_past_inline_threshold() {
        let mut visited = VisitedCoordinateSet::default();
        let make_coordinate = |step: usize| {
            Coordinate(
                vec![FramePosition {
                    machine: MachineId::new((step as u64 % 7) + 1).unwrap(),
                    block_rank: step % 5,
                    operation: step,
                    cleanup: 0,
                    arm: Some(step % 3),
                    arrival: None,
                }],
                Rc::new(vec![step % 4]),
            )
        };
        for step in 0..48 {
            let coordinate = make_coordinate(step);
            assert!(!visited.contains(&coordinate));
            assert!(visited.insert(coordinate));
            assert!(visited.contains(&make_coordinate(step)));
            assert!(!visited.insert(make_coordinate(step)));
        }
        assert!(visited.slots.is_some());
        for step in 0..48 {
            assert!(visited.contains(&make_coordinate(step)));
        }
        assert!(!visited.contains(&make_coordinate(999)));
    }

    #[test]
    fn pending_frontier_joins_duplicates_and_pops_in_canonical_order() {
        let mut pending: PendingFrontier<u64> = PendingFrontier::default();
        let make_coordinate = |op: usize| {
            Coordinate(
                vec![FramePosition {
                    machine: MachineId::new(1).unwrap(),
                    block_rank: op % 3,
                    operation: op,
                    cleanup: 0,
                    arm: None,
                    arrival: None,
                }],
                Rc::new(Vec::new()),
            )
        };
        for op in (0..32usize).rev() {
            pending.queue_or_join(make_coordinate(op), 1u64 << (op % 16), |acc, incoming| {
                *acc |= incoming;
            });
        }
        // Join into existing coordinates (must not create duplicate heap pops).
        for op in (0..32usize).step_by(2) {
            pending.queue_or_join(make_coordinate(op), 1u64 << 32, |acc, incoming| {
                *acc |= incoming;
            });
        }
        let mut popped = Vec::new();
        while let Some((coord, mask)) = pending.pop_min() {
            popped.push((coord, mask));
        }
        assert_eq!(popped.len(), 32);
        assert!(pending.is_empty());
        assert!(popped.windows(2).all(|pair| pair[0].0 < pair[1].0));
        for (coord, mask) in popped {
            let op = coord.0[0].operation;
            let expected = if op % 2 == 0 {
                (1u64 << (op % 16)) | (1u64 << 32)
            } else {
                1u64 << (op % 16)
            };
            assert_eq!(mask, expected);
        }
    }
}
