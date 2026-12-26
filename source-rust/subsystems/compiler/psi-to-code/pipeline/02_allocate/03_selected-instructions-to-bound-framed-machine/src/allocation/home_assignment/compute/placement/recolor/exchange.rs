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

use selected_instructions::scratch::StampSet;

/// Reusable scratch buffers for `improve_reusing` so repeated coloring calls
/// avoid reallocating `colors`, `changes`, and `membership`.
#[derive(Default)]
pub(in crate::allocation::home_assignment::compute::placement) struct ExchangeScratch {
    colors: Vec<RegisterViewId>,
    changes: Vec<(usize, RegisterViewId)>,
    membership: StampSet,
}

struct Trial<'data, 'rows, 'scratch> {
    domains: &'data [AllocationDomain<'rows>],
    conflicts: &'data PreparedConflicts,
    copies: &'data PreparedAffinities,
    scratch: &'scratch mut ExchangeScratch,
    remaining: usize, // Shared step budget across all coalescing scans and view retirements.
}

impl Trial<'_, '_, '_> {
    fn charge(&mut self) -> Option<()> {
        self.remaining = self.remaining.checked_sub(1)?;
        Some(())
    }

    fn accepts(&self, index: usize, view: RegisterViewId) -> bool {
        let domain = &self.domains[index];
        domain.candidates_mask.contains(usize::from(view.0)) || domain.candidates.contains(&view)
    }

    fn change(&mut self, index: usize, view: RegisterViewId) {
        let old = std::mem::replace(&mut self.scratch.colors[index], view);
        self.scratch.changes.push((index, old));
    }

    fn undo(&mut self, start: usize) {
        while self.scratch.changes.len() > start {
            let (index, old) = self.scratch.changes.pop().unwrap();
            self.scratch.colors[index] = old;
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
                && self.scratch.colors[peer] == view
            {
                matches += 1;
                weighted += i32::from(row.weight);
            }
        }
        Some((matches, weighted))
    }

    fn move_to(&mut self, index: usize, view: RegisterViewId, gain: &mut (i32, i32)) -> Option<()> {
        let before = self.votes(index, self.scratch.colors[index])?;
        let after = self.votes(index, view)?;
        gain.0 += after.0 - before.0;
        gain.1 += after.1 - before.1;
        self.change(index, view);
        Some(())
    }

    fn blocked(&self, pair: super::DomainPair, view: RegisterViewId, peer: usize) -> bool {
        let other = self.scratch.colors[peer];
        if self.conflicts.uses_bitmasks() {
            self.conflicts
                .conflict_mask(pair, other)
                .contains(usize::from(view.0))
        } else {
            self.conflicts.conflicts_with_pair(pair, view, other)
        }
    }

    fn exchange(&mut self, seed: usize, wanted: RegisterViewId, follow: bool) -> Option<()> {
        let start = self.scratch.changes.len();
        self.scratch.membership.clear();
        let mut gain = (0, 0);
        self.move_to(seed, wanted, &mut gain)?;
        self.scratch.membership.insert(seed as u32);
        let mut cursor = start;
        while cursor < self.scratch.changes.len() {
            let (index, old) = self.scratch.changes[cursor];
            cursor += 1;
            let view = self.scratch.colors[index];
            for (peer, pair) in self.conflicts.get_constrained_neighbors_with_pair(index) {
                self.charge()?;
                if self.blocked(pair, view, peer) {
                    // A third alias or a conflict with an already moved peer
                    // cannot be resolved by this two-view permutation.
                    if self.scratch.colors[peer] != view
                        || !self.accepts(peer, old)
                        || self.scratch.membership.contains(peer as u32)
                    {
                        return None;
                    }
                    self.move_to(peer, old, &mut gain)?;
                    self.scratch.membership.insert(peer as u32);
                }
            }
            for row in self.copies.get_domain_affinities(index) {
                self.charge()?;
                if let Some(peer) = row.partner_domain_index()
                    && self.scratch.colors[peer] == old
                    && self.accepts(peer, view)
                    && !self.scratch.membership.contains(peer as u32)
                {
                    self.move_to(peer, view, &mut gain)?;
                    self.scratch.membership.insert(peer as u32);
                }
            }
        }
        if (gain.1, gain.0) > (0, 0) {
            return Some(());
        }
        // Moving a fixed-register copy break along a chain may expose
        // a second exchange. Never publish a neutral intermediate state.
        if follow && gain == (0, 0) {
            let end = self.scratch.changes.len();
            for position in start..end {
                let index = self.scratch.changes[position].0;
                let target = self.scratch.colors[index];
                for row in self.copies.get_domain_affinities(index) {
                    self.charge()?;
                    if let Some(peer) = row.partner_domain_index()
                        && self.scratch.colors[peer] != target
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

    fn coalesce(&mut self, missed: &mut Vec<(u16, usize, usize)>) -> Option<bool> {
        // Prioritize highest loop-weighted missed copies first so hot loop
        // and base-pointer copies are coalesced before cold outer-block moves.
        missed.clear();
        for index in 0..self.domains.len() {
            for row in self.copies.get_domain_affinities(index) {
                self.charge()?;
                let Some(peer) = row.partner_domain_index() else {
                    continue;
                };
                let wanted = self.scratch.colors[peer];
                if wanted == self.scratch.colors[index] || !self.accepts(index, wanted) {
                    continue;
                }
                missed.push((row.weight, index, peer));
            }
        }
        if missed.is_empty() {
            return Some(false);
        }
        if missed.len() > 1 {
            missed.sort_unstable_by(|left, right| {
                right
                    .0
                    .cmp(&left.0)
                    .then_with(|| left.1.cmp(&right.1))
                    .then_with(|| left.2.cmp(&right.2))
            });
        }
        let mut changed = false;
        for &(_, index, peer) in missed.iter() {
            let wanted = self.scratch.colors[peer];
            if wanted == self.scratch.colors[index] || !self.accepts(index, wanted) {
                continue;
            }
            if self.exchange(index, wanted, true).is_none() {
                self.undo(0);
            } else {
                self.scratch.changes.clear();
                changed = true;
            }
        }
        Some(changed)
    }

    fn improve(&mut self, preference: &PreservationPreference) -> Option<()> {
        // An exchange can free a view for an earlier copy. Each completed
        // rescan either stops or strictly decreases (weighted misses, static misses).
        // All scans share one budget.
        let mut missed = Vec::new();
        while self.coalesce(&mut missed)? {}

        // Retire a singly occupied preserved view into unused caller-clobbered
        // capacity. No existing match may be split and no new save is introduced.
        let mut counts = [0u16; RegisterMask::CAPACITY];
        for &view in self.scratch.colors.iter() {
            if let Some(count) = counts.get_mut(usize::from(view.0)) {
                *count += 1;
            }
        }
        for (index, domain) in self.domains.iter().enumerate() {
            let old = self.scratch.colors[index];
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
                self.scratch.colors[index] = view;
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
    scratch.membership.prepare_len(domains.len());
    let mut trial = Trial {
        domains,
        conflicts,
        copies,
        scratch,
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
