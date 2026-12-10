//! The call path witnessed by Product admission, including the specific incoming
//! registration when a dependency ceiling was checked.
use super::{CallGraph, header_for, name};
use diagnostics::Diagnostic;
use semantic_vocabulary::{
    PackageKeyIdentity, TargetMachineCallable as Callable, dependency_reach::ExecutionReachPolicy,
};
use std::collections::VecDeque;
use terminal_psi::{ProofCallableHeader, TerminalModule};

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct AdmittedUnsafeCall {
    pub dependency: Option<AdmittingDependency>,
    pub calls: Vec<Callable>,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct AdmittingDependency {
    pub requester: Option<PackageKeyIdentity>,
    pub target: PackageKeyIdentity,
    pub alias: String,
}

pub(super) enum Via {
    Import(Option<Callable>),
    Call(Callable),
}

#[derive(Default)]
pub(super) struct Predecessors {
    entries: Vec<(Callable, Via)>,
}

impl Predecessors {
    pub(super) fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub(super) fn insert_if_vacant(&mut self, callable: Callable, via: Via) -> bool {
        match self
            .entries
            .binary_search_by_key(&callable, |(key, _)| *key)
        {
            Ok(_) => false,
            Err(slot) => {
                self.entries.insert(slot, (callable, via));
                true
            }
        }
    }

    pub(super) fn upsert(&mut self, callable: Callable, via: Via) {
        match self
            .entries
            .binary_search_by_key(&callable, |(key, _)| *key)
        {
            Ok(slot) => self.entries[slot].1 = via,
            Err(slot) => self.entries.insert(slot, (callable, via)),
        }
    }

    fn get(&self, callable: Callable) -> &Via {
        let slot = self
            .entries
            .binary_search_by_key(&callable, |(key, _)| *key)
            .expect("reached callable has a recorded predecessor");
        &self.entries[slot].1
    }
}

pub(super) fn complete_paths(
    calls: &CallGraph<'_>,
    paths: &mut Predecessors,
    mut pending: VecDeque<Callable>,
) -> Vec<Callable> {
    let mut reached = Vec::new();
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
    reached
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
    headers: &[(Callable, &ProofCallableHeader)],
    paths: &Predecessors,
    roots: &Predecessors,
    current: Callable,
) -> Result<Vec<Diagnostic>, Vec<Diagnostic>> {
    let path = call_path(paths, roots, current);
    let mut packages = path
        .iter()
        .filter_map(|&callable| header_for(headers, callable).package)
        .collect::<Vec<_>>();
    packages.dedup();
    let packages = packages
        .iter()
        .filter_map(|package| policy.package_names.get(package).map(String::as_str))
        .collect::<Vec<_>>();
    let calls = path
        .into_iter()
        .map(|callable| {
            name(module, header_for(headers, callable))
                .map(application_identity::type_identity::callable_display_path)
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
