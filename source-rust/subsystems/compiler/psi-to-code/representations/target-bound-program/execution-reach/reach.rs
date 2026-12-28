//! Machines, boundary calls and callback occurrences reached from one selected native entry.

#![deny(clippy::wildcard_enum_match_arm)]
// We store the exact set of machines, boundary machines, and callback
// occurrences reachable from a single native entry. `ExecutionReach::new`
// sorts `machines` and `boundaries` by ID; membership queries first probe the
// 1-based dense index (`id - 1`) in O(1) so contiguous ID tables avoid binary
// search entirely, then fall back to `binary_search` for sparse reaches.

// This crate is a pure data carrier for reachability results; it does not
// traverse Psi graphs or validate provider bindings.
#![forbid(unsafe_code)]

use semantic_vocabulary::{BoundaryMachineId, MachineId, OperationId};

/// Exact native reach used to check an emitted object's boundary calls and
/// callback registrations after the checked target selection has been released.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExecutionReach {
    machines: Vec<MachineId>, // Sorted ascending for O(1) dense-index probe + O(log n) binary search.
    boundaries: Vec<BoundaryMachineId>, // Sorted ascending for O(1) dense-index probe + O(log n) binary search.
    callbacks: Vec<ReachedCallback>,    // Reached callback occurrences in traversal order.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ReachedCallback {
    pub application_index: u32,
    pub terminal_operation: OperationId,
}

impl ExecutionReach {
    pub fn new(
        mut machines: Vec<MachineId>,
        mut boundaries: Vec<BoundaryMachineId>,
        callbacks: Vec<ReachedCallback>,
    ) -> Self {
        if machines.len() > 1 && !machines.is_sorted() {
            machines.sort_unstable();
        }
        if boundaries.len() > 1 && !boundaries.is_sorted() {
            boundaries.sort_unstable();
        }
        Self {
            machines,
            boundaries,
            callbacks,
        }
    }

    pub fn machines(&self) -> &[MachineId] {
        &self.machines
    }

    // IDs are 1-based (`NonZeroU64`), so when a reach is dense from 1..=N,
    // slot `id - 1` holds `id` directly and skips the log2(N) binary search.
    #[inline]
    pub fn contains_machine(&self, machine: MachineId) -> bool {
        if let Some(direct) = usize::try_from(machine.get() - 1).ok()
            && self.machines.get(direct) == Some(&machine)
        {
            return true;
        }
        self.machines.binary_search(&machine).is_ok()
    }

    #[inline]
    pub fn contains_boundary(&self, boundary: BoundaryMachineId) -> bool {
        if let Some(direct) = usize::try_from(boundary.get() - 1).ok()
            && self.boundaries.get(direct) == Some(&boundary)
        {
            return true;
        }
        self.boundaries.binary_search(&boundary).is_ok()
    }

    pub fn boundaries(&self) -> &[BoundaryMachineId] {
        &self.boundaries
    }

    pub fn callbacks(&self) -> &[ReachedCallback] {
        &self.callbacks
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn execution_reach_sorts_identities_for_binary_search() {
        let machine_id = |id| MachineId::new(id).unwrap();
        let boundary_id = |id| BoundaryMachineId::new(id).unwrap();
        let cb = ReachedCallback {
            application_index: 1,
            terminal_operation: OperationId::new(100).unwrap(),
        };
        let reach = ExecutionReach::new(
            vec![machine_id(30), machine_id(10), machine_id(20)],
            vec![boundary_id(9), boundary_id(3)],
            vec![cb],
        );
        assert_eq!(
            reach.machines(),
            &[machine_id(10), machine_id(20), machine_id(30)]
        );
        assert!(reach.contains_machine(machine_id(20)));
        assert!(!reach.contains_machine(machine_id(25)));
        assert_eq!(reach.boundaries(), &[boundary_id(3), boundary_id(9)]);
        assert!(reach.contains_boundary(boundary_id(9)));
        assert!(!reach.contains_boundary(boundary_id(6)));
        assert_eq!(reach.callbacks(), &[cb]);

        let empty = ExecutionReach::new(Vec::new(), Vec::new(), Vec::new());
        assert!(!empty.contains_machine(machine_id(10)));
        assert!(!empty.contains_boundary(boundary_id(3)));
    }

    #[test]
    fn execution_reach_handles_dense_sorted_and_large_sparse_tables() {
        let dense_machines: Vec<MachineId> =
            (1..=160u64).map(|id| MachineId::new(id).unwrap()).collect();
        let dense_boundaries: Vec<BoundaryMachineId> = (1..=160u64)
            .map(|id| BoundaryMachineId::new(id).unwrap())
            .collect();
        let callbacks: Vec<ReachedCallback> = (0..80u32)
            .map(|index| ReachedCallback {
                application_index: index,
                terminal_operation: OperationId::new(u64::from(index) + 1).unwrap(),
            })
            .collect();
        let dense = ExecutionReach::new(dense_machines, dense_boundaries, callbacks);
        assert_eq!(dense.machines().len(), 160);
        assert_eq!(dense.boundaries().len(), 160);
        assert_eq!(dense.callbacks().len(), 80);
        assert!(dense.contains_machine(MachineId::new(1).unwrap()));
        assert!(dense.contains_machine(MachineId::new(160).unwrap()));
        assert!(!dense.contains_machine(MachineId::new(161).unwrap()));
        assert!(dense.contains_boundary(BoundaryMachineId::new(80).unwrap()));
        assert!(!dense.contains_boundary(BoundaryMachineId::new(161).unwrap()));

        let sparse_machines: Vec<MachineId> = (0..160u64)
            .rev()
            .map(|index| MachineId::new(index * 3 + 5).unwrap())
            .collect();
        let sparse = ExecutionReach::new(sparse_machines, Vec::new(), Vec::new());
        assert!(sparse.contains_machine(MachineId::new(5).unwrap()));
        assert!(sparse.contains_machine(MachineId::new(159 * 3 + 5).unwrap()));
        assert!(!sparse.contains_machine(MachineId::new(6).unwrap()));
    }
}
