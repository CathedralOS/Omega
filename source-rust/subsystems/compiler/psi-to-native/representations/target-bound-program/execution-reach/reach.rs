//! Machines, boundary calls and callback occurrences reached from one selected native entry.
#![forbid(unsafe_code)]

use semantic_vocabulary::{BoundaryMachineId, MachineId, OperationId};

/// Exact native reach used to check an emitted object's boundary calls and
/// callback registrations after the checked target selection has been released.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExecutionReach {
    machines: Vec<MachineId>,
    boundaries: Vec<BoundaryMachineId>,
    callbacks: Vec<ReachedCallback>,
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
        if machines.len() > 1 {
            machines.sort_unstable();
        }
        if boundaries.len() > 1 {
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

    pub fn contains_machine(&self, machine: MachineId) -> bool {
        self.machines.binary_search(&machine).is_ok()
    }

    pub fn contains_boundary(&self, boundary: BoundaryMachineId) -> bool {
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
        let m = |id| MachineId::new(id).unwrap();
        let b = |id| BoundaryMachineId::new(id).unwrap();
        let cb = ReachedCallback {
            application_index: 1,
            terminal_operation: OperationId::new(100).unwrap(),
        };
        let reach = ExecutionReach::new(vec![m(30), m(10), m(20)], vec![b(9), b(3)], vec![cb]);
        assert_eq!(reach.machines(), &[m(10), m(20), m(30)]);
        assert!(reach.contains_machine(m(20)));
        assert!(!reach.contains_machine(m(25)));
        assert_eq!(reach.boundaries(), &[b(3), b(9)]);
        assert!(reach.contains_boundary(b(9)));
        assert!(!reach.contains_boundary(b(6)));
        assert_eq!(reach.callbacks(), &[cb]);

        let empty = ExecutionReach::new(Vec::new(), Vec::new(), Vec::new());
        assert!(!empty.contains_machine(m(10)));
        assert!(!empty.contains_boundary(b(3)));
    }
}
