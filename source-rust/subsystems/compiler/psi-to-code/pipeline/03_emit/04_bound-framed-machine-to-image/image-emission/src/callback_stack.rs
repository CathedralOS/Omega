// Composes physical stack demands across reachable callback bodies in iterative post-order, preserving call order and first-failure precedence for both planning and object replay.

use function_identity::MachineFunctionIdentity;
use machine_code::physical_stack::{
    PhysicalStackProgram, StackDemand, StackDemandError, derive_cohort_physical_stack_demand,
    derive_physical_stack_demand,
};
use semantic_vocabulary::MachineId;

pub struct CallbackStackBody<'a> {
    pub program: &'a PhysicalStackProgram,
    pub entry: MachineId,
    pub callbacks: Vec<MachineFunctionIdentity>, // Deduplicated in-place preserving first-seen call order before traversal.
    pub entry_cost: u64, // Extra stack bytes charged by the callback entry bridge; ignored on the root body.
}

#[derive(Debug)]
pub enum Error {
    MissingBody,
    Cycle(MachineId),
    Body(StackDemandError),
    EntryCostOverflow(MachineFunctionIdentity),
}

#[derive(Clone, Copy)]
enum State {
    Unseen,
    Visiting(MachineId),
    Finished,
}

struct Frame<'a> {
    body: CallbackStackBody<'a>,
    row: Option<usize>, // `None` for the root body; `Some(roster_index)` for callback bodies.
    child_start: usize, // Slice start inside the flat `resolved_children` buffer.
    child_len: usize, // Number of children resolved so far; also the cursor into `body.callbacks`.
}

impl<'a> Frame<'a> {
    fn new(
        mut body: CallbackStackBody<'a>,
        row: Option<usize>,
        dedup_buckets: &mut Vec<usize>,
        resolved_children: &mut Vec<usize>,
    ) -> Self {
        dedup_preserve_order(&mut body.callbacks, dedup_buckets);
        let child_start = resolved_children.len();
        resolved_children.resize(child_start + body.callbacks.len(), 0);
        Self {
            body,
            row,
            child_start,
            child_len: 0,
        }
    }
}

fn hash_identity_bytes(bytes: &[u8]) -> usize {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for &byte in bytes {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    hash as usize
}

// Linear scan avoids hashing and bucket clears for small callback lists; larger lists
// reuse a single open-addressed FNV-1a table storing 1-based indices so 0 means empty.
fn dedup_preserve_order(values: &mut Vec<MachineFunctionIdentity>, buckets: &mut Vec<usize>) {
    if values.len() <= 1 {
        return;
    }
    if values.len() <= 16 {
        let mut write = 0;
        for read in 0..values.len() {
            let candidate = values[read];
            if !values[..write].contains(&candidate) {
                values[write] = candidate;
                write += 1;
            }
        }
        values.truncate(write);
        return;
    }
    let bucket_count = (values.len() * 2).next_power_of_two();
    let mask = bucket_count - 1;
    buckets.clear();
    buckets.resize(bucket_count, 0);
    let mut write = 0usize;
    for read in 0..values.len() {
        let candidate = values[read];
        let key = candidate.to_bytes();
        let mut slot = hash_identity_bytes(&key) & mask;
        let mut duplicate = false;
        loop {
            let entry = buckets[slot];
            if entry == 0 {
                buckets[slot] = write + 1;
                break;
            }
            if values[entry - 1] == candidate {
                duplicate = true;
                break;
            }
            slot = (slot + 1) & mask;
        }
        if !duplicate {
            values[write] = candidate;
            write += 1;
        }
    }
    values.truncate(write);
}

// Three-tier lookup avoids sorting/allocating when the roster is small (<= 8) or already
// sorted by encoded identity bytes, falling back to a sorted `(key, row)` index otherwise.
const ROSTER_LINEAR_THRESHOLD: usize = 8;

enum RosterLookup<'a, T> {
    Linear(&'a [T]),
    DirectSorted(&'a [T]),
    Indexed(Vec<([u8; function_identity::ENCODED_LEN], usize)>),
}

impl<'a, T> RosterLookup<'a, T> {
    fn new(roster: &'a [T], identity: &impl Fn(&T) -> MachineFunctionIdentity) -> Self {
        if roster.len() <= ROSTER_LINEAR_THRESHOLD {
            return Self::Linear(roster);
        }
        let mut is_sorted = true;
        let mut prev = identity(&roster[0]).to_bytes();
        for body in &roster[1..] {
            let next = identity(body).to_bytes();
            if next < prev {
                is_sorted = false;
                break;
            }
            prev = next;
        }
        if is_sorted {
            return Self::DirectSorted(roster);
        }
        // Include the row in the sort so duplicate identities resolve to their
        // first retained body, just as an ordered roster lookup does.
        let mut index: Vec<_> = roster
            .iter()
            .enumerate()
            .map(|(row, body)| (identity(body).to_bytes(), row))
            .collect();
        index.sort_unstable();
        Self::Indexed(index)
    }

    fn find(
        &self,
        key: [u8; function_identity::ENCODED_LEN],
        identity: &impl Fn(&T) -> MachineFunctionIdentity,
    ) -> Option<usize> {
        match self {
            Self::Linear(roster) => roster
                .iter()
                .position(|body| identity(body).to_bytes() == key),
            Self::DirectSorted(roster) => {
                let pos = roster.partition_point(|body| identity(body).to_bytes() < key);
                roster
                    .get(pos)
                    .filter(|body| identity(body).to_bytes() == key)
                    .map(|_| pos)
            }
            Self::Indexed(index) => {
                let pos = index.partition_point(|(candidate, _)| *candidate < key);
                index
                    .get(pos)
                    .filter(|(candidate, _)| *candidate == key)
                    .map(|&(_, row)| row)
            }
        }
    }
}

type ChildDemands = Vec<(MachineFunctionIdentity, StackDemand)>;

fn measure(
    body: &CallbackStackBody<'_>,
    callback: Option<MachineFunctionIdentity>,
    children: ChildDemands,
) -> Result<StackDemand, Error> {
    measure_inner(body, callback, children, false)
}

fn measure_cohort(
    body: &CallbackStackBody<'_>,
    callback: Option<MachineFunctionIdentity>,
    children: ChildDemands,
) -> Result<StackDemand, Error> {
    measure_inner(body, callback, children, true)
}

fn measure_inner(
    body: &CallbackStackBody<'_>,
    callback: Option<MachineFunctionIdentity>,
    children: ChildDemands,
    allow_cohort_entry: bool,
) -> Result<StackDemand, Error> {
    let demand = if allow_cohort_entry && callback.is_none() {
        derive_cohort_physical_stack_demand(body.program, body.entry, children)
    } else {
        derive_physical_stack_demand(body.program, body.entry, children)
    }
    .map_err(Error::Body)?;
    let Some(callback) = callback else {
        return Ok(demand);
    };
    let alignment = demand.stack_alignment();
    demand
        .with_entry_cost(body.entry_cost, alignment)
        .ok_or(Error::EntryCostOverflow(callback))
}

pub fn derive<'a, T>(
    root: CallbackStackBody<'a>,
    roster: &'a [T],
    identity: impl Fn(&T) -> MachineFunctionIdentity,
    describe: impl FnMut(&'a T) -> CallbackStackBody<'a>,
) -> Result<StackDemand, Error> {
    compose(root, roster, identity, describe, measure)
}

pub fn derive_cohort<'a, T>(
    root: CallbackStackBody<'a>,
    roster: &'a [T],
    identity: impl Fn(&T) -> MachineFunctionIdentity,
    describe: impl FnMut(&'a T) -> CallbackStackBody<'a>,
) -> Result<StackDemand, Error> {
    compose(root, roster, identity, describe, measure_cohort)
}

fn compose<'a, T>(
    root: CallbackStackBody<'a>,
    roster: &'a [T],
    identity: impl Fn(&T) -> MachineFunctionIdentity,
    mut describe: impl FnMut(&'a T) -> CallbackStackBody<'a>,
    mut measure: impl FnMut(
        &CallbackStackBody<'_>,
        Option<MachineFunctionIdentity>,
        ChildDemands,
    ) -> Result<StackDemand, Error>,
) -> Result<StackDemand, Error> {
    if root.callbacks.is_empty() {
        return measure(&root, None, Vec::new());
    }
    let lookup = RosterLookup::new(roster, &identity);
    let mut states = vec![State::Unseen; roster.len()];
    let mut callers = vec![0usize; roster.len()];
    let mut order = Vec::new();
    let mut dedup_buckets = Vec::new();
    let mut resolved_children = Vec::with_capacity(root.callbacks.len());
    let mut pending = vec![Frame::new(
        root,
        None,
        &mut dedup_buckets,
        &mut resolved_children,
    )];
    // Keep the successful prefix even on a bad edge. An earlier child's
    // physical stack or bridge may be the first refusal in call order.
    let graph_result: Result<(), Error> = loop {
        let Some(frame) = pending.last_mut() else {
            break Ok(());
        };
        let Some(callback) = frame.body.callbacks.get(frame.child_len) else {
            let finished = pending.pop().expect("current body");
            if let Some(row) = finished.row {
                states[row] = State::Finished;
            }
            order.push(finished);
            continue;
        };
        let key = callback.to_bytes();
        let Some(row) = lookup.find(key, &identity) else {
            break Err(Error::MissingBody);
        };
        resolved_children[frame.child_start + frame.child_len] = row;
        frame.child_len += 1;
        callers[row] += 1;
        match states[row] {
            State::Visiting(entry) => break Err(Error::Cycle(entry)),
            State::Unseen => {
                let body = describe(&roster[row]);
                states[row] = State::Visiting(body.entry);
                pending.push(Frame::new(
                    body,
                    Some(row),
                    &mut dedup_buckets,
                    &mut resolved_children,
                ));
            }
            State::Finished => {}
        }
    };

    let mut completed: Vec<Option<StackDemand>> = vec![None; roster.len()];
    for frame in order {
        let children_slice =
            &resolved_children[frame.child_start..frame.child_start + frame.child_len];
        let mut demands = Vec::with_capacity(children_slice.len());
        for &row in children_slice {
            callers[row] -= 1;
            // Move a child's owned evidence to its last caller. Only callers
            // that share a child need a copy in the returned demand tree.
            let demand = if callers[row] == 0 {
                completed[row]
                    .take()
                    .expect("child completed before caller")
            } else {
                completed[row]
                    .as_ref()
                    .expect("child completed before caller")
                    .clone()
            };
            demands.push((identity(&roster[row]), demand));
        }
        let demand = measure(
            &frame.body,
            frame.row.map(|row| identity(&roster[row])),
            demands,
        )?;
        let Some(row) = frame.row else {
            return Ok(demand);
        };
        completed[row] = Some(demand);
    }
    Err(graph_result.expect_err("a complete traversal evaluates the root"))
}

#[cfg(test)]
mod tests;
