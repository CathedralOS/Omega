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
