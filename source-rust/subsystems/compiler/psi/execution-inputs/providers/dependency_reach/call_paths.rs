// Records BFS predecessor tables (`Predecessors`) and reconstructs dependency/call diagnostic paths for `dependency_reach` refusal and audit reports.

use super::{CallGraph, CallableHeaders, name};
use diagnostics::Diagnostic;
use semantic_vocabulary::{
    PackageKeyIdentity, TargetMachineCallable as Callable, dependency_reach::ExecutionReachPolicy,
};
use std::collections::VecDeque;
use terminal_psi::TerminalModule;

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct AdmittedUnsafeCall {
    pub dependency: Option<AdmittingDependency>,
    pub calls: Vec<Callable>,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct AdmittingDependency {
    pub requester: Option<PackageKeyIdentity>,
    pub target: PackageKeyIdentity,
    pub alias: Box<str>,
}

#[derive(Clone, Copy)]
pub(super) enum Via {
    Import(Option<Callable>),
    Call(Callable),
}

/// Dense O(1) direct-indexed predecessor table keyed by `Callable`
/// (`MachineId` / `BoundaryMachineId`), eliminating O(N^2) sorted `Vec::insert`
/// shifts during dependency-reach BFS across policy gates.
#[derive(Default)]
pub(super) struct Predecessors {
    machines: Vec<Option<Via>>, // Direct-indexed by `MachineId::get()`; `None` means unreached.
    boundaries: Vec<Option<Via>>, // Direct-indexed by `BoundaryMachineId::get()`; `None` means unreached.
    populated: usize, // Count of occupied slots across both tables so `clear()` is a no-op when empty.
}

impl Predecessors {
    pub(super) fn new() -> Self {
        Self::default()
    }

    pub(super) fn is_empty(&self) -> bool {
        self.populated == 0
    }

    pub(super) fn clear(&mut self) {
        if self.populated != 0 {
            self.machines.fill(None);
            self.boundaries.fill(None);
            self.populated = 0;
        }
    }

    pub(super) fn clear_reached(&mut self, reached: &[Callable]) {
        for &callable in reached {
            let slot = match callable {
                Callable::Machine(id) => self.machines.get_mut(id.get() as usize),
                Callable::Boundary(id) => self.boundaries.get_mut(id.get() as usize),
            };
            if let Some(entry) = slot
                && entry.take().is_some()
            {
                self.populated -= 1;
            }
        }
        if self.populated != 0 {
            self.clear();
        }
    }

    fn slot_mut(&mut self, callable: Callable) -> &mut Option<Via> {
        let (table, slot_index) = match callable {
            Callable::Machine(id) => (&mut self.machines, id.get() as usize),
            Callable::Boundary(id) => (&mut self.boundaries, id.get() as usize),
        };
        if slot_index >= table.len() {
            table.resize(slot_index + 1, None);
        }
        &mut table[slot_index]
    }

    pub(super) fn insert_if_vacant(&mut self, callable: Callable, via: Via) -> bool {
        let slot = self.slot_mut(callable);
        if slot.is_some() {
            return false;
        }
        *slot = Some(via);
        self.populated += 1;
        true
    }

    pub(super) fn upsert(&mut self, callable: Callable, via: Via) {
        if self.slot_mut(callable).replace(via).is_none() {
            self.populated += 1;
        }
    }

    fn get(&self, callable: Callable) -> &Via {
        let found = match callable {
            Callable::Machine(id) => self
                .machines
                .get(id.get() as usize)
                .and_then(Option::as_ref),
            Callable::Boundary(id) => self
                .boundaries
                .get(id.get() as usize)
                .and_then(Option::as_ref),
        };
        found.expect("reached callable has a recorded predecessor")
    }
}

pub(super) fn complete_paths_into(
    calls: &CallGraph<'_>,
    paths: &mut Predecessors,
    pending: &mut VecDeque<Callable>,
    reached: &mut Vec<Callable>,
) {
    reached.clear();
    while let Some(current) = pending.pop_front() {
        reached.push(current);
        if let Some(callees) = calls.targets(current) {
            for &(callee, _) in callees {
                if paths.insert_if_vacant(callee, Via::Call(current)) {
                    pending.push_back(callee);
                }
            }
        }
    }
}

pub(super) fn call_path(
    paths: &Predecessors,
    roots: &Predecessors,
    current: Callable,
) -> Vec<Callable> {
    let mut path = Vec::new();
    let mut cursor = current;
    let mut predecessors = paths;
    loop {
        path.push(cursor);
        match *predecessors.get(cursor) {
            Via::Call(caller) => cursor = caller,
            Via::Import(Some(requester)) => {
                cursor = requester;
                if roots.is_empty() {
                    path.push(requester);
                    break;
                }
                predecessors = roots;
            }
            Via::Import(None) => break,
        }
    }
    path.reverse();
    path
}

pub(super) fn path_notes(
    module: &TerminalModule,
    policy: &ExecutionReachPolicy,
    headers: &CallableHeaders<'_>,
    paths: &Predecessors,
    roots: &Predecessors,
    current: Callable,
) -> Result<Vec<Diagnostic>, Vec<Diagnostic>> {
    let path = call_path(paths, roots, current);
    let mut packages = path
        .iter()
        .filter_map(|&callable| headers.get(callable).package)
        .collect::<Vec<_>>();
    packages.dedup();
    let packages = packages
        .iter()
        .filter_map(|package| policy.package_name(*package))
        .collect::<Vec<_>>();
    let calls = path
        .into_iter()
        .map(|callable| -> Result<_, Vec<Diagnostic>> {
            let identity = name(module, headers.get(callable))?;
            if let Callable::Machine(machine) = callable
                && let Some(declaration) = module
                    .machine(machine)
                    .and_then(|body| body.declaration.as_ref())
                && let Some(nominal) = module.identities.text(declaration.machine.identity())
                && nominal.starts_with("nominal(")
            {
                return Ok(std::borrow::Cow::Owned(
                    application_identity::type_identity::display_type(nominal),
                ));
            }
            Ok(application_identity::type_identity::callable_display_path(
                identity,
            ))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut notes = Vec::new();
    if !packages.is_empty() {
        notes.push(Diagnostic::note(format!(
            "dependency path: {}",
            packages.join(" -> ")
        )));
    }
    notes.push(Diagnostic::note(format!(
        "call path: {}",
        calls.join(" -> ")
    )));
    Ok(notes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{BoundaryMachineId, MachineId};

    #[test]
    fn denied_transitive_service_keeps_the_exact_witness() {
        let root = Callable::Machine(MachineId::new(1).unwrap());
        let boundary = Callable::Boundary(BoundaryMachineId::new(1).unwrap());
        let target = Callable::Machine(MachineId::new(2).unwrap());
        let mut calls = CallGraph::new();
        super::super::record_call(&mut calls, root, boundary, std::iter::empty());
        super::super::record_call(&mut calls, boundary, target, std::iter::empty());
        calls.finalize();
        let mut callers = terminal_semantics::body_services::ServiceCallers::new(3);
        callers.record(0, 1);
        callers.record(1, 2);
        let mut bits = [0, 0, 0, 0, 0, 4];
        callers.propagate_bitsets(&mut bits, 2);
        assert!(super::super::services_allowed(&bits[..2], &[0, 4]));
        assert!(!super::super::services_allowed(&bits[..2], &[0, 0]));
        let mut paths = Predecessors::new();
        paths.upsert(root, Via::Import(None));
        complete_paths_into(
            &calls,
            &mut paths,
            &mut VecDeque::from([root]),
            &mut Vec::new(),
        );
        assert_eq!(
            call_path(&paths, &Predecessors::new(), target),
            vec![root, boundary, target]
        );
    }

    #[test]
    fn dense_predecessors_reconstruct_cross_table_paths_and_reuse_after_clear() {
        let first_machine = Callable::Machine(MachineId::new(1).unwrap());
        let second_machine = Callable::Machine(MachineId::new(2).unwrap());
        let boundary_machine = Callable::Boundary(BoundaryMachineId::new(1).unwrap());
        let third_machine = Callable::Machine(MachineId::new(3).unwrap());

        let mut roots = Predecessors::new();
        assert!(roots.is_empty());
        roots.upsert(first_machine, Via::Import(None));
        assert!(roots.insert_if_vacant(second_machine, Via::Call(first_machine)));
        assert!(!roots.insert_if_vacant(second_machine, Via::Import(None)));
        assert!(!roots.is_empty());

        let mut paths = Predecessors::new();
        assert!(paths.insert_if_vacant(boundary_machine, Via::Import(Some(second_machine))));
        assert!(paths.insert_if_vacant(third_machine, Via::Call(boundary_machine)));
        assert_eq!(
            call_path(&paths, &roots, third_machine),
            vec![
                first_machine,
                second_machine,
                boundary_machine,
                third_machine
            ]
        );

        paths.clear();
        assert!(paths.is_empty());
        assert!(paths.insert_if_vacant(boundary_machine, Via::Import(None)));
        assert_eq!(
            call_path(&paths, &roots, boundary_machine),
            vec![boundary_machine]
        );
    }
}
