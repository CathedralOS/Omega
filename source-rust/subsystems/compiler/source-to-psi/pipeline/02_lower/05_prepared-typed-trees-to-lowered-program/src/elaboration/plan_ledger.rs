// Storage plans that already succeeded against the module as it now stands.
//
// Sum expansion, displaced-store expansion and roster planning all need the
// same ownership walk of a machine. Each pass deposits the plans it computed,
// each edit withdraws the plans that read the edited machines, and the next
// pass walks only the machines without a plan.

use arena::EpochMarks;
use terminal_psi::TerminalModule;
use terminal_semantics::plain_affine::Plan;

pub(crate) struct PlanLedger {
    // Sum disposal already returns boxed plans. Move each box between
    // passes without reserving an inline Plan for every vacant slot.
    plans: Vec<Option<Box<Plan>>>,
    edited: EpochMarks,
}

impl PlanLedger {
    pub(crate) fn new(machine_count: usize) -> Self {
        Self {
            plans: (0..machine_count).map(|_| None).collect(),
            edited: EpochMarks::new(machine_count),
        }
    }

    pub(crate) fn deposit(&mut self, slot: usize, plan: Box<Plan>) {
        // Never hoard heavyweight `ClaimsPlan`s across Stage 05 passes.
        if plan.claims.is_some() {
            return;
        }
        self.plans[slot] = Some(plan);
    }

    pub(crate) fn holds(&self, slot: usize) -> bool {
        self.plans[slot].is_some()
    }

    /// The plan of `slot`. A plan without claim rows cannot serve a caller
    /// that needs them, so it is dropped and the caller walks the machine.
    pub(crate) fn take(&mut self, slot: usize, with_claims: bool) -> Option<Box<Plan>> {
        self.plans[slot]
            .take()
            .filter(|plan| !with_claims || plan.claims.is_some())
    }

    /// Drops the plans of the edited machines and every plan whose descriptor
    /// graph read one of them. A read machine that the module does not declare
    /// counts as edited.
    pub(crate) fn withdraw(&mut self, module: &TerminalModule, edited_slots: &[usize]) {
        if edited_slots.is_empty() {
            return;
        }
        self.edited.clear();
        for &slot in edited_slots {
            self.edited.mark(slot as u32);
        }
        for (slot, held) in self.plans.iter_mut().enumerate() {
            let Some(plan) = held.as_ref() else {
                continue;
            };
            let stale = self.edited.is_marked(slot as u32)
                || plan.graphed_machines.iter().any(|&read| {
                    module
                        .machine_position(read)
                        .is_none_or(|read_slot| self.edited.is_marked(read_slot as u32))
                });
            if stale {
                *held = None;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::MachineId;

    fn module(count: u64) -> TerminalModule {
        let mut module = TerminalModule::declarations();
        for raw in 1..=count {
            module.machines.push(crate::references::empty_machine(
                MachineId::new(raw).unwrap(),
            ));
        }
        module
    }

    fn reading(machines: &[u64]) -> Box<Plan> {
        Box::new(Plan {
            graphed_machines: machines
                .iter()
                .map(|&raw| MachineId::new(raw).unwrap())
                .collect(),
            ..Plan::default()
        })
    }

    #[test]
    fn an_edit_withdraws_its_own_plan_and_every_plan_that_read_it() {
        let module = module(4);
        let mut ledger = PlanLedger::new(4);
        ledger.deposit(0, reading(&[2]));
        ledger.deposit(1, reading(&[]));
        ledger.deposit(2, reading(&[4]));
        ledger.deposit(3, reading(&[9]));
        ledger.withdraw(&module, &[]);
        assert!((0..4).all(|slot| ledger.holds(slot)));
        ledger.withdraw(&module, &[1]);
        assert_eq!(
            [0, 1, 2, 3].map(|slot| ledger.holds(slot)),
            [false, false, true, false]
        );
        // Marks of an earlier withdrawal do not reach the next one.
        ledger.deposit(1, reading(&[]));
        ledger.withdraw(&module, &[0]);
        assert!(ledger.holds(1) && ledger.holds(2));
    }

    #[test]
    fn a_plan_without_claim_rows_does_not_serve_a_claim_walk() {
        let mut ledger = PlanLedger::new(2);
        ledger.deposit(0, reading(&[]));
        ledger.deposit(1, reading(&[]));
        assert!(ledger.take(0, true).is_none());
        assert!(!ledger.holds(0));
        assert!(ledger.take(1, false).is_some());
    }
}
