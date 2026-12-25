// Bounded two-view Kempe-style exchange around missed copies and retirement of
// singly occupied callee-saved views, committing only complete moves with
// positive loop-weighted gain, breaking ties by static copies removed.

use super::super::{PreparedAffinities, PreservationPreference};
use super::{AllocationDomain, PreparedConflicts, RegisterViewId, assign, candidates};
use crate::register_mask::RegisterMask;

#[cfg(test)]
mod groups;
#[cfg(test)]
pub(in crate::allocation::home_assignment::compute) use groups::refine;

// Bound scratch independently of the visit budget while covering large
// functions (such as codec kernels) that exceed 1024 allocation domains.
pub(in crate::allocation::home_assignment::compute::placement) const MAX_DOMAINS: usize = 4096;

/// Reusable scratch buffers for `improve_reusing` so repeated coloring calls
/// avoid reallocating `colors`, `changes`, `membership_epoch`, and `missed`.
#[derive(Default)]
pub(in crate::allocation::home_assignment::compute::placement) struct ExchangeScratch {
    colors: Vec<RegisterViewId>,
    changes: Vec<(usize, RegisterViewId)>,
    membership_epoch: Vec<u32>,
    current_epoch: u32,
    missed: Vec<(u16, usize, usize)>,
}

struct Trial<'data, 'rows, 'scratch> {
    domains: &'data [AllocationDomain<'rows>],
    conflicts: &'data PreparedConflicts,
    copies: &'data PreparedAffinities,
    colors: &'scratch mut Vec<RegisterViewId>, // Working color per domain; rolled back via `changes` on rejection or budget exhaustion.
    changes: &'scratch mut Vec<(usize, RegisterViewId)>, // Undo stack of `(domain, previous_view)` for the active trial.
    membership_epoch: &'scratch mut Vec<u32>, // Epoch-stamped visited markers so each exchange starts in O(1) without zeroing.
    current_epoch: &'scratch mut u32,
    missed: &'scratch mut Vec<(u16, usize, usize)>,
    remaining: usize, // Shared step budget across all coalescing scans and view retirements.
}

impl Trial<'_, '_, '_> {
    fn advance_epoch(&mut self) -> u32 {
        *self.current_epoch = self.current_epoch.wrapping_add(1);
        if *self.current_epoch == 0 {
            self.membership_epoch.fill(0);
            *self.current_epoch = 1;
        }
        *self.current_epoch
    }

    fn charge(&mut self) -> Option<()> {
        self.remaining = self.remaining.checked_sub(1)?;
        Some(())
    }

    fn accepts(&self, index: usize, view: RegisterViewId) -> bool {
        let domain = &self.domains[index];
        domain.candidates_mask.contains(usize::from(view.0)) || domain.candidates.contains(&view)
    }

    fn change(&mut self, index: usize, view: RegisterViewId) {
        self.changes
            .push((index, std::mem::replace(&mut self.colors[index], view)));
    }

    fn undo(&mut self, start: usize) {
        while self.changes.len() > start {
            let (index, old) = self.changes.pop().unwrap();
            self.colors[index] = old;
        }
    }

    // Debit/credit an affinity when either endpoint moves. If both move,
    // the intermediate terms cancel, including on repeated edges.
    fn votes(&mut self, index: usize, view: RegisterViewId) -> Option<(i32, i32)> {
        let mut matches = 0;
        let mut weighted = 0;
        for row in self.copies.get_domain_affinities(index) {
            self.charge()?;
            if let Some(peer) = row.partner_domain_index()
                && peer != index
                && self.colors[peer] == view
            {
                matches += 1;
                weighted += i32::from(row.weight);
            }
        }
        Some((matches, weighted))
    }

    fn move_to(&mut self, index: usize, view: RegisterViewId, gain: &mut (i32, i32)) -> Option<()> {
        let before = self.votes(index, self.colors[index])?;
        let after = self.votes(index, view)?;
        gain.0 += after.0 - before.0;
        gain.1 += after.1 - before.1;
        self.change(index, view);
        Some(())
    }

    fn blocked(&self, pair: super::DomainPair, view: RegisterViewId, peer: usize) -> bool {
        let other = self.colors[peer];
        if self.conflicts.uses_bitmasks() {
            self.conflicts
                .conflict_mask(pair, other)
                .contains(usize::from(view.0))
        } else {
            self.conflicts.conflicts_with_pair(pair, view, other)
        }
    }

    fn exchange(&mut self, seed: usize, wanted: RegisterViewId, follow: bool) -> Option<()> {
        let start = self.changes.len();
        let exchange_epoch = self.advance_epoch();
        let mut gain = (0, 0);
        self.move_to(seed, wanted, &mut gain)?;
        self.membership_epoch[seed] = exchange_epoch;
        let mut cursor = start;
        while cursor < self.changes.len() {
            let (index, old) = self.changes[cursor];
            cursor += 1;
            let view = self.colors[index];
            for (peer, pair) in self.conflicts.get_constrained_neighbors_with_pair(index) {
                self.charge()?;
                if self.blocked(pair, view, peer) {
                    // A third alias or a conflict with an already moved peer
                    // cannot be resolved by this two-view permutation.
                    if self.colors[peer] != view
                        || !self.accepts(peer, old)
                        || self.membership_epoch[peer] == exchange_epoch
                    {
                        return None;
                    }
                    self.move_to(peer, old, &mut gain)?;
                    self.membership_epoch[peer] = exchange_epoch;
                }
            }
            for row in self.copies.get_domain_affinities(index) {
                self.charge()?;
                if let Some(peer) = row.partner_domain_index()
                    && self.colors[peer] == old
                    && self.accepts(peer, view)
                    && self.membership_epoch[peer] != exchange_epoch
                {
                    self.move_to(peer, view, &mut gain)?;
                    self.membership_epoch[peer] = exchange_epoch;
                }
            }
        }
        if (gain.1, gain.0) > (0, 0) {
            return Some(());
        }
        // Moving a fixed-register copy break along a chain may expose
        // a second exchange. Never publish a neutral intermediate state.
        if follow && gain == (0, 0) {
            let end = self.changes.len();
            for position in start..end {
                let index = self.changes[position].0;
                let target = self.colors[index];
                for row in self.copies.get_domain_affinities(index) {
                    self.charge()?;
                    if let Some(peer) = row.partner_domain_index()
                        && self.colors[peer] != target
                        && self.accepts(peer, target)
                    {
                        if self.exchange(peer, target, false).is_some() {
                            return Some(());
                        }
                        self.undo(end);
                    }
                }
            }
        }
        None
    }

    fn coalesce(&mut self) -> Option<bool> {
        // Prioritize highest loop-weighted missed copies first so hot loop
        // and base-pointer copies are coalesced before cold outer-block moves.
        self.missed.clear();
        for index in 0..self.domains.len() {
            for row in self.copies.get_domain_affinities(index) {
                self.charge()?;
                let Some(peer) = row.partner_domain_index() else {
                    continue;
                };
                let wanted = self.colors[peer];
                if wanted == self.colors[index] || !self.accepts(index, wanted) {
                    continue;
                }
                self.missed.push((row.weight, index, peer));
            }
        }
        if self.missed.is_empty() {
            return Some(false);
        }
        if self.missed.len() > 1 {
            self.missed.sort_unstable_by(|left, right| {
                right
                    .0
                    .cmp(&left.0)
                    .then_with(|| left.1.cmp(&right.1))
                    .then_with(|| left.2.cmp(&right.2))
            });
        }
        let mut changed = false;
        let missed_len = self.missed.len();
        for entry_position in 0..missed_len {
            let (_, index, peer) = self.missed[entry_position];
            let wanted = self.colors[peer];
            if wanted == self.colors[index] || !self.accepts(index, wanted) {
                continue;
            }
            if self.exchange(index, wanted, true).is_none() {
                self.undo(0);
            } else {
                self.changes.clear();
                changed = true;
            }
        }
        Some(changed)
    }

    fn improve(&mut self, preference: &PreservationPreference) -> Option<()> {
        // An exchange can free a view for an earlier copy. Each completed
        // rescan either stops or strictly decreases (weighted misses, static misses).
        // All scans share one budget.
        while self.coalesce()? {}

        // Retire a singly occupied preserved view into unused caller-clobbered
        // capacity. No existing match may be split and no new save is introduced.
        let mut counts = [0u16; RegisterMask::CAPACITY];
        for &view in self.colors.iter() {
            if let Some(count) = counts.get_mut(usize::from(view.0)) {
                *count += 1;
            }
        }
        for (index, domain) in self.domains.iter().enumerate() {
            let old = self.colors[index];
            if counts.get(usize::from(old.0)) != Some(&1) || preference.slice_cost(old, &[]) < 3 {
                continue;
            }
            'choices: for view in candidates(domain) {
                self.charge()?;
                if preference.slice_cost(view, &[]) != 0 {
                    continue;
                }
                for (peer, pair) in self.conflicts.get_constrained_neighbors_with_pair(index) {
                    self.charge()?;
                    if self.blocked(pair, view, peer) {
                        continue 'choices;
                    }
                }
                self.colors[index] = view;
                break;
            }
        }
        Some(())
    }
}

pub(in crate::allocation::home_assignment::compute) fn improve(
    domains: &[AllocationDomain<'_>],
    conflicts: &PreparedConflicts,
    homes: &mut [Option<RegisterViewId>],
    copies: &PreparedAffinities,
    preference: &PreservationPreference,
) {
    let mut scratch = ExchangeScratch::default();
    improve_reusing(domains, conflicts, homes, copies, preference, &mut scratch);
}

pub(in crate::allocation::home_assignment::compute::placement) fn improve_reusing(
    domains: &[AllocationDomain<'_>],
    conflicts: &PreparedConflicts,
    homes: &mut [Option<RegisterViewId>],
    copies: &PreparedAffinities,
    preference: &PreservationPreference,
    scratch: &mut ExchangeScratch,
) {
    if domains.len() > MAX_DOMAINS || !super::super::exchanges_enabled() {
        return;
    }
    scratch.colors.clear();
    scratch.colors.extend(
        domains
            .iter()
            .map(|domain| homes[domain.leader().0 as usize].unwrap()),
    );
    scratch.changes.clear();
    if scratch.membership_epoch.len() < domains.len() {
        scratch.membership_epoch.resize(domains.len(), 0);
    }
    let mut trial = Trial {
        domains,
        conflicts,
        copies,
        colors: &mut scratch.colors,
        changes: &mut scratch.changes,
        membership_epoch: &mut scratch.membership_epoch,
        current_epoch: &mut scratch.current_epoch,
        missed: &mut scratch.missed,
        remaining: 8192.max(domains.len().saturating_mul(16)).min(65_536),
    };
    if trial.improve(preference).is_none() {
        trial.undo(0);
    }
    for (domain, &view) in domains.iter().zip(scratch.colors.iter()) {
        if homes[domain.leader().0 as usize] != Some(view) {
            assign(domain, view, homes);
        }
    }
}
