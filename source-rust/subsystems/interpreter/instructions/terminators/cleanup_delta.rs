// Non-mutating overlay tables (`CleanupHomes`, `CleanupFrontier`, `ProjectedTransfers`) used to preflight terminator cleanup schedules before charging the work meter.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::TerminalStructuralValue;
use crate::engine::custody::{AffineFrontier, StructuralHomes};
use crate::engine::execution::TerminalExecution;
use crate::storage::runtime_rows::RuntimeRows;
use semantic_vocabulary::{ClaimId, PlaceId};
use terminal_psi::StructuralAffineDiscard;

/// Homes only disappear during cleanup. Keep the two kinds of removal distinct:
/// an owned call can transfer the structural value before a packed home retires.
pub(super) struct CleanupHomes<'a, 'program> {
    execution: &'a TerminalExecution<'program>, // Live frame state read through the delta without mutating it.
    removed: crate::storage::runtime_rows::DensePlaceRows<()>, // Structural or linear homes retired during preflight; charged against the invocation account.
    retired_arrays: crate::storage::runtime_rows::DensePlaceRows<()>, // Packed scalar-array homes retired during preflight, tracked separately from `removed`.
}

impl<'a, 'program> CleanupHomes<'a, 'program> {
    pub(super) fn new(
        execution: &'a TerminalExecution<'program>,
    ) -> Result<Self, TerminalInterpretError> {
        if !execution.linear_homes.is_empty() && !execution.structural_values.is_empty() {
            let mut linear_keys = execution.linear_homes.keys();
            let mut structural_keys = execution.structural_values.keys();
            let mut next_linear = linear_keys.next();
            let mut next_structural = structural_keys.next();
            while let (Some(linear_place), Some(structural_place)) = (next_linear, next_structural)
            {
                match linear_place.cmp(structural_place) {
                    std::cmp::Ordering::Less => next_linear = linear_keys.next(),
                    std::cmp::Ordering::Greater => next_structural = structural_keys.next(),
                    std::cmp::Ordering::Equal => return Err(malformed()),
                }
            }
        }
        Ok(Self {
            execution,
            removed: crate::storage::runtime_rows::DensePlaceRows::new_local(
                execution.local_account.as_ref(),
            ),
            retired_arrays: crate::storage::runtime_rows::DensePlaceRows::new_local(
                execution.local_account.as_ref(),
            ),
        })
    }

    pub(super) fn remove(&mut self, place: PlaceId) -> Result<(), TerminalInterpretError> {
        self.removed.insert(place, ())?;
        Ok(())
    }

    pub(super) fn retire(&mut self, place: PlaceId) -> Result<(), TerminalInterpretError> {
        let packed = self.execution.scalar_array_values.contains_key(&place)
            && !self.retired_arrays.contains_key(&place);
        let structural = !self.removed.contains_key(&place)
            && (self.execution.structural_values.contains_key(&place)
                || self.execution.linear_homes.contains_key(&place));
        if crate::engine::custody::retiring_structural_home(place, structural, packed)? {
            self.removed.insert(place, ())?;
        } else {
            self.retired_arrays.insert(place, ())?;
        }
        Ok(())
    }
}

impl StructuralHomes for CleanupHomes<'_, '_> {
    fn home(&self, place: PlaceId) -> Option<&TerminalStructuralValue> {
        if self.removed.contains_key(&place) {
            return None;
        }
        self.execution.structural_values.get(&place)
    }
}

pub(super) struct CleanupFrontier<'a, F> {
    pub(super) base: &'a F, // Underlying frontier (`live_affine_frontier` or an outer `CleanupFrontier`).
    pub(super) changes: RuntimeRows<StructuralAffineDiscard, bool>, // `true` = added above `base`, `false` = discarded from `base`; absent = inherited.
}

impl<F: AffineFrontier> AffineFrontier for CleanupFrontier<'_, F> {
    fn entries(&self) -> impl Iterator<Item = &StructuralAffineDiscard> {
        let mut kept = self
            .base
            .entries()
            .filter(|entry| !self.changes.contains_key(entry))
            .peekable();
        let mut added = self
            .changes
            .iter()
            .filter_map(|(entry, added)| added.then_some(entry))
            .peekable();
        // Both inputs are ordered and disjoint. Custody comparisons and the
        // choice of a containing projection use the live set's canonical order.
        std::iter::from_fn(move || match (kept.peek(), added.peek()) {
            (Some(left), Some(right)) if left <= right => kept.next(),
            (_, Some(_)) => added.next(),
            _ => kept.next(),
        })
    }

    fn contains_entry(&self, entry: &StructuralAffineDiscard) -> bool {
        self.changes
            .get(entry)
            .copied()
            .unwrap_or_else(|| self.base.contains_entry(entry))
    }

    fn add(&mut self, entry: StructuralAffineDiscard) -> Result<bool, TerminalInterpretError> {
        match self.changes.get(&entry).copied() {
            Some(true) => Ok(false),
            Some(false) => {
                self.changes.remove(&entry);
                Ok(true)
            }
            None => {
                if self.base.contains_entry(&entry) {
                    return Ok(false);
                }
                self.changes.insert(entry, true)?;
                Ok(true)
            }
        }
    }

    fn discard(&mut self, entry: &StructuralAffineDiscard) -> Result<(), TerminalInterpretError> {
        match self.changes.get(entry).copied() {
            Some(true) => {
                self.changes.remove(entry);
            }
            Some(false) => {}
            None => {
                if self.base.contains_entry(entry) {
                    self.changes.insert(entry.clone(), false)?;
                }
            }
        }
        Ok(())
    }

    fn discard_matching(
        &mut self,
        matches: impl Fn(&StructuralAffineDiscard) -> bool,
    ) -> Result<(), TerminalInterpretError> {
        if !self.changes.is_empty() {
            self.changes
                .retain(|entry, added| !*added || !matches(entry));
        }
        for entry in self.base.entries().filter(|entry| matches(entry)) {
            if !self.changes.contains_key(entry) {
                self.changes.insert(entry.clone(), false)?;
            }
        }
        Ok(())
    }
}

/// Projected edge operands transfer before the first cleanup call. Their
/// validated edits survive preflight and become visible only after edge charge.
pub(crate) struct ProjectedTransfers {
    pub(super) frontier: RuntimeRows<StructuralAffineDiscard, bool>, // Frontier additions/removals from projected edge operands, applied once the edge is charged.
    pub(super) claims: RuntimeRows<ClaimId, ()>, // Claim IDs transferred out by projected operands, removed from `live_claims` on commit.
}

impl ProjectedTransfers {
    pub(super) fn commit(mut self, execution: &mut TerminalExecution) {
        while let Some((entry, added)) = self.frontier.pop_first() {
            if added {
                execution.live_affine_frontier.insert(entry);
            } else {
                execution.live_affine_frontier.remove(&entry);
            }
        }
        if !self.claims.is_empty() {
            for id in self.claims.keys() {
                execution.live_claims.remove(id);
            }
        }
    }
}
