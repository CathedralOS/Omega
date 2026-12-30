// Role: indexes requested `(MachineId, OperationId)` registrar sites in one sorted pass so placement and import settlement can enforce exact multiplicity 1.

use semantic_vocabulary::{MachineId, OperationId};
use terminal_psi::Operation;

struct RequestedCallbackOperation<'terminal> {
    identity: (MachineId, OperationId), // Keyed by both machine and local op ID because `OperationId` is only unique per machine.
    first_match: Option<&'terminal Operation>, // Retained first matching operation; returned only when `match_count == 1`.
    match_count: usize, // Exact number of matching operations observed; != 1 causes `find()` to fail closed.
}

pub struct CallbackTerminalOperations<'terminal> {
    requested: Vec<RequestedCallbackOperation<'terminal>>, // Sorted and deduplicated by `identity` for binary search.
}

impl<'terminal> CallbackTerminalOperations<'terminal> {
    pub fn new(
        operation_ids: impl Iterator<Item = (MachineId, OperationId)>,
        operations: impl Iterator<Item = (MachineId, &'terminal Operation)>,
    ) -> Self {
        let mut requested = operation_ids
            .map(|identity| RequestedCallbackOperation {
                identity,
                first_match: None,
                match_count: 0,
            })
            .collect::<Vec<_>>();
        if requested.len() > 1 {
            requested.sort_unstable_by_key(|entry| entry.identity);
            requested.dedup_by_key(|entry| entry.identity);
        }
        if !requested.is_empty() {
            for (machine, operation) in operations {
                if let Ok(position) =
                    requested.binary_search_by_key(&(machine, operation.id), |entry| entry.identity)
                {
                    let entry = &mut requested[position];
                    entry.first_match.get_or_insert(operation);
                    entry.match_count += 1;
                }
            }
        }
        Self { requested }
    }

    pub fn from_module(
        operation_ids: impl Iterator<Item = (MachineId, OperationId)>,
        module: &'terminal terminal_psi::TerminalModule,
    ) -> Self {
        let mut requested = operation_ids
            .map(|identity| RequestedCallbackOperation {
                identity,
                first_match: None,
                match_count: 0,
            })
            .collect::<Vec<_>>();
        if requested.len() > 1 {
            requested.sort_unstable_by_key(|entry| entry.identity);
            requested.dedup_by_key(|entry| entry.identity);
        }
        if requested.is_empty() {
            return Self { requested };
        }
        let machines = &module.machines;
        let machines_sorted = machines.windows(2).all(|pair| pair[0].id <= pair[1].id);
        let mut index = 0usize;
        while index < requested.len() {
            let target_machine = requested[index].identity.0;
            let group_end = index
                + requested[index..].partition_point(|entry| entry.identity.0 == target_machine);
            let group = &mut requested[index..group_end];
            if machines_sorted {
                // Check dense direct slot first when machine IDs are dense and unique.
                let direct_slot = target_machine
                    .get()
                    .checked_sub(1)
                    .and_then(|raw| usize::try_from(raw).ok())
                    .filter(|&slot| {
                        machines
                            .get(slot)
                            .is_some_and(|machine| machine.id == target_machine)
                            && slot
                                .checked_sub(1)
                                .is_none_or(|prev| machines[prev].id != target_machine)
                            && machines
                                .get(slot + 1)
                                .is_none_or(|next| next.id != target_machine)
                    });
                let matching_slice = if let Some(slot) = direct_slot {
                    &machines[slot..=slot]
                } else {
                    let start = machines.partition_point(|machine| machine.id < target_machine);
                    let end = start
                        + machines[start..].partition_point(|machine| machine.id == target_machine);
                    &machines[start..end]
                };
                for machine in matching_slice {
                    for operation in machine.operations() {
                        if let Ok(position) =
                            group.binary_search_by_key(&operation.id, |entry| entry.identity.1)
                        {
                            let entry = &mut group[position];
                            entry.first_match.get_or_insert(operation);
                            entry.match_count += 1;
                        }
                    }
                }
            } else {
                for machine in machines
                    .iter()
                    .filter(|machine| machine.id == target_machine)
                {
                    for operation in machine.operations() {
                        if let Ok(position) =
                            group.binary_search_by_key(&operation.id, |entry| entry.identity.1)
                        {
                            let entry = &mut group[position];
                            entry.first_match.get_or_insert(operation);
                            entry.match_count += 1;
                        }
                    }
                }
            }
            index = group_end;
        }
        Self { requested }
    }

    pub fn find(&self, operation: (MachineId, OperationId)) -> Result<&'terminal Operation, usize> {
        let position = self
            .requested
            .binary_search_by_key(&operation, |entry| entry.identity)
            .map_err(|_| 0usize)?;
        let entry = &self.requested[position];
        match (entry.match_count, entry.first_match) {
            (1, Some(operation)) => Ok(operation),
            (match_count, _) => Err(match_count),
        }
    }
}

#[cfg(test)]
mod tests;
