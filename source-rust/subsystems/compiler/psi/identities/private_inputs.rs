//! Facts inferred from private callers belong to the invocation whose calls proved them.
use semantic_vocabulary::{InvocationSite, MachineId, ObligationId, Proposition};

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct InvocationPrivateInputs {
    clauses: Vec<(MachineId, u32, Proposition)>,
    calls: Vec<(MachineId, InvocationSite, MachineId, u32, ObligationId)>,
}

impl InvocationPrivateInputs {
    #[doc(hidden)]
    pub fn from_checked(
        mut clauses: Vec<(MachineId, u32, Proposition)>,
        mut calls: Vec<(MachineId, InvocationSite, MachineId, u32, ObligationId)>,
    ) -> Result<Self, &'static str> {
        if clauses.len() > 1
            && !clauses
                .windows(2)
                .all(|pair| (pair[0].0, pair[0].1) < (pair[1].0, pair[1].1))
        {
            if !clauses.is_sorted_by_key(|row| (row.0, row.1)) {
                clauses.sort_unstable_by_key(|row| (row.0, row.1));
            }
            if clauses
                .windows(2)
                .any(|pair| (pair[0].0, pair[0].1) == (pair[1].0, pair[1].1))
            {
                return Err("a private input has competing checked origins");
            }
        }
        if calls.len() > 1 && !calls.is_sorted() {
            calls.sort_unstable();
        }
        if calls.windows(2).any(|pair| {
            let (caller, site, _, clause, _) = pair[0];
            let (next, at, _, ordinal, _) = pair[1];
            caller == next && site == at && clause == ordinal
        }) {
            return Err("a private call input was recorded twice");
        }
        Ok(Self { clauses, calls })
    }

    pub(super) fn is_empty(&self) -> bool {
        self.clauses.is_empty() && self.calls.is_empty()
    }

    pub(super) fn clause(&self, callee: MachineId, clause: usize) -> Option<&Proposition> {
        let ordinal = u32::try_from(clause).ok()?;
        let first = self.clauses.first()?;
        let key = (callee, ordinal);
        let first_key = (first.0, first.1);
        if key < first_key {
            return None;
        }
        if key == first_key {
            return Some(&first.2);
        }
        let last_index = self.clauses.len() - 1;
        let last = &self.clauses[last_index];
        let last_key = (last.0, last.1);
        if key > last_key {
            return None;
        }
        if key == last_key {
            return Some(&last.2);
        }
        if last_index <= 1 {
            return None;
        }
        let offset = self.clauses[1..last_index]
            .binary_search_by_key(&key, |row| (row.0, row.1))
            .ok()?;
        Some(&self.clauses[1 + offset].2)
    }

    pub(super) fn proved(
        &self,
        caller: MachineId,
        site: InvocationSite,
        callee: MachineId,
        clause: usize,
        obligation: ObligationId,
    ) -> bool {
        let Ok(ordinal) = u32::try_from(clause) else {
            return false;
        };
        let Some(&first) = self.calls.first() else {
            return false;
        };
        let key = (caller, site, callee, ordinal, obligation);
        if key < first {
            return false;
        }
        if key == first {
            return true;
        }
        let last_index = self.calls.len() - 1;
        let last = self.calls[last_index];
        if key > last {
            return false;
        }
        if key == last {
            return true;
        }
        if last_index <= 1 {
            return false;
        }
        self.calls[1..last_index].binary_search(&key).is_ok()
    }
}
