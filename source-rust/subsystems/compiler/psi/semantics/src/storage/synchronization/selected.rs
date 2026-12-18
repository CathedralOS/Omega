// Resolves boundary invocations to `SelectedCall` targets and memoizes forwarded
// `SpinWait` and leading-retry summaries across local wrapper chains.

use super::facts::Facts;
use super::spin::{ForwardedWait, SpinWait, forwarded_wait, spin_wait};
use semantic_vocabulary::{BoundaryMachineId, MachineId};
use terminal_psi::{TargetMachineCallable, TerminalModule};

/// Only the provider lookup varies between callers. Borrow it for the analysis
/// so each caller uses the same compiled synchronization walks and keeps its
/// own selections. A missing selection still reaches the caller as None.
pub(super) type BoundaryResolver<'a> = &'a dyn Fn(BoundaryMachineId) -> Option<SelectedCall>;

/// Body reached by a concrete invocation after its provider choices are bound.
pub enum SelectedCall {
    Local(MachineId),
    /// Source judgment precedes target-specific provider installation.
    PendingProvider,
    ImportedWait(SpinWait),
    ImportedEffects(
        std::sync::Arc<super::NormalEffects>,
        Option<std::sync::Arc<super::LockOrderSummary>>,
    ),
    ImportedLockOrder(std::sync::Arc<super::LockOrderSummary>),
    /// The supplier has an input obligation that has no checked caller-side projection.
    UnresolvedImport,
}

impl SelectedCall {
    pub(super) fn owes_import_progress(&self) -> bool {
        match self {
            Self::ImportedEffects(effects, lock_order) => {
                effects.requires_progress()
                    || lock_order
                        .as_ref()
                        .is_some_and(|s| s.has_progress_obligation())
            }
            Self::ImportedLockOrder(summary) => summary.has_progress_obligation(),
            Self::ImportedWait(_) | Self::UnresolvedImport => true,
            Self::Local(_) | Self::PendingProvider => false,
        }
    }

    pub(super) fn resolve(
        callee: TargetMachineCallable,
        boundary: BoundaryResolver<'_>,
    ) -> Option<Self> {
        match callee {
            TargetMachineCallable::Machine(id) => Some(Self::Local(id)),
            TargetMachineCallable::Boundary(slot) => boundary(slot),
        }
    }
}

#[derive(Default)]
pub(super) struct Summaries {
    complete: Facts<MachineId, Option<SpinWait>>, // Whole-machine wait summaries (including forwarded wrappers).
    leading: Facts<MachineId, Option<(semantic_vocabulary::OperationId, SpinWait)>>, // Entry-cycle retry summaries.
}

impl Summaries {
    pub fn leading_retry(
        &mut self,
        module: &TerminalModule,
        machine: &terminal_psi::TerminalMachine,
    ) -> Option<&(semantic_vocabulary::OperationId, SpinWait)> {
        self.leading
            .get_or_insert_with(machine.id, || super::spin::leading_retry(module, machine))
            .as_ref()
    }

    pub fn get(
        &mut self,
        module: &TerminalModule,
        entry: MachineId,
        boundary: BoundaryResolver<'_>,
    ) -> Option<SpinWait> {
        if let Some(known) = self.complete.get(&entry) {
            return known.clone();
        }
        let mut chain = Vec::<(MachineId, ForwardedWait)>::new();
        let mut visiting = Facts::default();
        let mut current = entry;
        let mut summary = loop {
            if !chain.is_empty()
                && let Some(known) = self.complete.get(&current)
            {
                break known.clone();
            }

            let machine = module.machine(current)?;
            let leaf = spin_wait(module, machine);
            if leaf.is_some() {
                self.complete.insert(current, leaf.clone());
                break leaf;
            }
            let Some(forward) = forwarded_wait(module, machine) else {
                self.complete.insert(current, None);
                break None;
            };
            let callee = forward.callee;
            chain.push((current, forward));
            match SelectedCall::resolve(callee, boundary) {
                Some(SelectedCall::Local(id)) => {
                    if id == current || visiting.get(&id).is_some() {
                        break None;
                    }
                    visiting.insert(current, ());
                    current = id;
                }
                Some(SelectedCall::ImportedWait(wait)) => break Some(wait),
                Some(
                    SelectedCall::ImportedEffects(_, _)
                    | SelectedCall::ImportedLockOrder(_)
                    | SelectedCall::UnresolvedImport
                    | SelectedCall::PendingProvider,
                )
                | None => {
                    break None;
                }
            }
        };
        // Unwind the forwarding chain backward so every wrapper gets the leaf
        // predicate projected onto its own formals and memoized in `complete`.
        for (caller, forward) in chain.into_iter().rev() {
            summary = summary.and_then(|wait| forward.apply(wait));
            self.complete.insert(caller, summary.clone());
        }
        summary
    }
}

/// Recover a predicate for a selected module machine, including checked
/// forwarding through local machines or independently admitted suppliers.
pub fn selected_spin_wait(
    module: &TerminalModule,
    entry: MachineId,
    boundary: impl Fn(BoundaryMachineId) -> Option<SelectedCall>,
) -> Option<SpinWait> {
    Summaries::default().get(module, entry, &boundary)
}
