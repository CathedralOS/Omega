//! Join alternatives at their next common IR coordinate. Inside an acyclic
//! machine reverse postorder visits every predecessor before its successor.
//! A suspended caller resumes only after its selected callee returns.

use super::super::facts::Facts;
use super::activation::Frame;
use super::storage::Storage;
use semantic_vocabulary::{BlockId, EdgeId, MachineId};
use std::cmp::Ordering;
use std::rc::Rc;

/// Reaching a common successor from every arm restores its predecessor's
/// coverage, including a sum with more than two admitted cases.
#[derive(Clone, Default)]
pub(super) enum Coverage {
    #[default]
    All,
    Arms {
        fork: Rc<(Coverage, usize)>,
        returned: Vec<usize>,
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
                for arm in more {
                    if let Err(at) = find_sorted_slot(returned, &arm) {
                        if at == returned.len() {
                            returned.push(arm);
                        } else {
                            returned.insert(at, arm);
                        }
                    }
                }
                if returned.len() == fork.1 {
                    *self = fork.0.clone();
                }
            }
            _ => *self = Self::Partial,
        }
    }
}

#[derive(Clone)]
pub(super) struct Execution<'m> {
    pub stack: Vec<Rc<Frame<'m>>>,
    pub memory: Storage,
    pub coverage: Coverage,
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
                returned: vec![arm],
            };
            Rc::make_mut(selected.stack.last_mut().expect("a fork has a frame")).selected_arm =
                Some(arm);
            queue(selected);
        }
        self.coverage = Coverage::Arms {
            fork: coverage,
            returned: vec![last_arm],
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
            frame
                .async_shared_places
                .retain(|p| incoming.async_shared_places.contains(p));
            if let (Some(captured), Some(other)) = (&mut frame.arrival, &incoming.arrival) {
                captured.bindings.join(&other.bindings, &mut arrivals);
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

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct FramePosition {
    machine: MachineId,
    block_rank: usize,
    operation: usize,
    cleanup: usize,
    arm: Option<usize>,
    arrival: Option<EdgeId>,
}

#[derive(PartialEq, Eq)]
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

#[derive(Default)]
pub(super) struct Frontier<'m> {
    linear: Option<Execution<'m>>,
    linear_steps: usize,
    ranks: Facts<MachineId, Facts<BlockId, usize>>,
    /// Sorted descending by `Coordinate` so popping the smallest coordinate is O(1).
    pending: Vec<(Coordinate, Execution<'m>)>,
    visited: Vec<Coordinate>,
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
        if find_sorted_slot(&self.visited, &key).is_ok() {
            return Err(path);
        }
        match find_sorted_slot_by(&self.pending, |(existing, _)| key.cmp(existing)) {
            Ok(index) => self.pending[index].1.join(path),
            Err(index) if index == self.pending.len() => self.pending.push((key, path)),
            Err(index) => self.pending.insert(index, (key, path)),
        }
        Ok(())
    }

    pub fn next(&mut self) -> Option<Execution<'m>> {
        if self.linear.is_some() {
            return self.linear.take();
        }
        let (key, path) = self.pending.pop()?;
        if let Err(index) = find_sorted_slot(&self.visited, &key) {
            if index == self.visited.len() {
                self.visited.push(key);
            } else {
                self.visited.insert(index, key);
            }
        }
        Some(path)
    }
}

fn find_sorted_slot<T: Ord>(sorted: &[T], target: &T) -> Result<usize, usize> {
    find_sorted_slot_by(sorted, |existing| existing.cmp(target))
}

fn find_sorted_slot_by<T>(
    sorted: &[T],
    cmp: impl Fn(&T) -> std::cmp::Ordering,
) -> Result<usize, usize> {
    let Some(last) = sorted.last() else {
        return Err(0);
    };
    let last_index = sorted.len() - 1;
    match cmp(last) {
        std::cmp::Ordering::Less => return Err(sorted.len()),
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Greater => {}
    }
    match cmp(&sorted[0]) {
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Less => {}
    }
    if last_index <= 1 {
        return Err(1);
    }
    match sorted[1..last_index].binary_search_by(cmp) {
        Ok(offset) => Ok(1 + offset),
        Err(offset) => Err(1 + offset),
    }
}
