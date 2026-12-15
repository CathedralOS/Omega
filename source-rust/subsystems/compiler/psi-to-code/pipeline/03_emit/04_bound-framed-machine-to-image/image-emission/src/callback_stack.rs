//! Compose reachable callback bodies in call order. Planning supplies physical
//! call edges and object replay supplies its independently retained addresses.
use function_identity::MachineFunctionIdentity;
use machine_code::physical_stack::{
    PhysicalStackProgram, StackDemand, StackDemandError, derive_cohort_physical_stack_demand,
    derive_physical_stack_demand,
};
use semantic_vocabulary::MachineId;

pub struct CallbackStackBody<'a> {
    pub program: &'a PhysicalStackProgram,
    pub entry: MachineId,
    pub callbacks: Vec<MachineFunctionIdentity>,
    pub entry_cost: u64,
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
    row: Option<usize>,
    children: Vec<usize>,
}

impl<'a> Frame<'a> {
    fn new(mut body: CallbackStackBody<'a>, row: Option<usize>) -> Self {
        dedup_preserve_order(&mut body.callbacks);
        Self {
            body,
            row,
            children: Vec::new(),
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

fn dedup_preserve_order(values: &mut Vec<MachineFunctionIdentity>) {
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
    let mut buckets = vec![0usize; bucket_count];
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
    // Include the row in the sort so duplicate identities resolve to their
    // first retained body, just as an ordered roster lookup does.
    let mut index: Vec<_> = roster
        .iter()
        .enumerate()
        .map(|(row, body)| (identity(body).to_bytes(), row))
        .collect();
    if !index.is_sorted() {
        index.sort_unstable();
    }
    let mut states = vec![State::Unseen; roster.len()];
    let mut callers = vec![0usize; roster.len()];
    let mut order = Vec::new();
    let mut pending = vec![Frame::new(root, None)];
    // Keep the successful prefix even on a bad edge. An earlier child's
    // physical stack or bridge may be the first refusal in call order.
    let graph_result: Result<(), Error> = loop {
        let Some(frame) = pending.last_mut() else {
            break Ok(());
        };
        let Some(callback) = frame.body.callbacks.get(frame.children.len()) else {
            let finished = pending.pop().expect("current body");
            if let Some(row) = finished.row {
                states[row] = State::Finished;
            }
            order.push(finished);
            continue;
        };
        let key = callback.to_bytes();
        let position = index.partition_point(|(candidate, _)| *candidate < key);
        let Some(&(_, row)) = index
            .get(position)
            .filter(|(candidate, _)| *candidate == key)
        else {
            break Err(Error::MissingBody);
        };
        frame.children.push(row);
        callers[row] += 1;
        match states[row] {
            State::Visiting(entry) => break Err(Error::Cycle(entry)),
            State::Unseen => {
                let body = describe(&roster[row]);
                states[row] = State::Visiting(body.entry);
                pending.push(Frame::new(body, Some(row)));
            }
            State::Finished => {}
        }
    };

    let mut completed: Vec<Option<StackDemand>> = vec![None; roster.len()];
    for frame in order {
        let demands = frame
            .children
            .into_iter()
            .map(|row| {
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
                (identity(&roster[row]), demand)
            })
            .collect();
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
