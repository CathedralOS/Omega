// Research-only bounded group coalescing and whole-color preserved-view
// retirement operating directly on the allocator's constraint tables, always
// preserving a complete incumbent solution on rejection or budget exhaustion.

use super::*;
use crate::register_mask::RegisterMask;

const MAX_GROUP: usize = 64;

pub(in crate::allocation::home_assignment::compute) fn refine(
    domains: &[AllocationDomain<'_>],
    conflicts: &PreparedConflicts,
    copies: &PreparedAffinities,
    preference: &PreservationPreference,
    colors: &mut [RegisterViewId],
    budget: usize,
) {
    if domains.len() > MAX_DOMAINS
        || colors
            .iter()
            .any(|view| usize::from(view.0) >= RegisterMask::CAPACITY)
        || domains.iter().any(|domain| !domain.candidates.is_empty())
    {
        return;
    }
    let mut colors_buf = colors.to_vec();
    let mut changes_buf = Vec::with_capacity(MAX_GROUP + 2);
    let mut epoch_buf = vec![0; domains.len()];
    let mut current_epoch = 0u32;
    let mut missed_buf = Vec::new();
    let mut trial = Trial {
        domains,
        conflicts,
        copies,
        colors: &mut colors_buf,
        changes: &mut changes_buf,
        membership_epoch: &mut epoch_buf,
        current_epoch: &mut current_epoch,
        missed: &mut missed_buf,
        remaining: budget.min(8192),
    };
    if trial.groups(preference).is_none() {
        trial.undo(0);
    }
    colors.copy_from_slice(&colors_buf);
}

impl Trial<'_, '_, '_> {
    fn available(&mut self, index: usize, view: RegisterViewId) -> Option<bool> {
        for (peer, pair) in self.conflicts.get_constrained_neighbors_with_pair(index) {
            self.charge()?;
            if self.blocked(pair, view, peer) {
                return Some(false);
            }
        }
        Some(true)
    }

    // The blocker stays in its old register until all members have moved.
    // That lets it take a register released by a later member. Recheck every
    // one of its edges before publishing, including asymmetric clobbers.
    fn join(
        &mut self,
        index: usize,
        target: RegisterViewId,
        group_epoch: u32,
        displaced: &mut Option<usize>,
        gain: &mut (i32, i32),
    ) -> Option<bool> {
        if !self.accepts(index, target) || *displaced == Some(index) {
            return Some(false);
        }
        if self.colors[index] == target {
            return Some(true);
        }
        let mut blocker = *displaced;
        for (peer, pair) in self.conflicts.get_constrained_neighbors_with_pair(index) {
            self.charge()?;
            if self.blocked(pair, target, peer) {
                if self.membership_epoch[peer] == group_epoch
                    || blocker.is_some_and(|other| other != peer)
                {
                    return Some(false);
                }
                blocker = Some(peer);
            }
        }
        *displaced = blocker;
        self.move_to(index, target, gain)?;
        Some(true)
    }

    fn group(
        &mut self,
        endpoints: [usize; 2],
        target: RegisterViewId,
        preference: &PreservationPreference,
    ) -> Option<bool> {
        let mut gain = (0, 0);
        let mut displaced = None;
        let mut members = [0; MAX_GROUP];
        members[..2].copy_from_slice(&endpoints);
        let group_epoch = self.advance_epoch();
        self.membership_epoch[endpoints[0]] = group_epoch;
        self.membership_epoch[endpoints[1]] = group_epoch;
        let mut count = 2;
        for index in endpoints {
            if !self.join(index, target, group_epoch, &mut displaced, &mut gain)? {
                return Some(false);
            }
        }
        let mut cursor = 0;
        while cursor < count && count < MAX_GROUP {
            let index = members[cursor];
            cursor += 1;
            for edge in self.copies.get_domain_affinities(index) {
                self.charge()?;
                if let Some(peer) = edge.partner_domain_index()
                    && self.membership_epoch[peer] != group_epoch
                    && self.join(peer, target, group_epoch, &mut displaced, &mut gain)?
                {
                    members[count] = peer;
                    self.membership_epoch[peer] = group_epoch;
                    count += 1;
                    if count == MAX_GROUP {
                        break;
                    }
                }
            }
        }
        if let Some(blocker) = displaced {
            let mut replacement = None;
            for view in candidates(&self.domains[blocker]) {
                self.charge()?;
                if preference.slice_cost(view, &[]) == 0 && self.available(blocker, view)? {
                    replacement = Some(view);
                    break;
                }
            }
            let Some(view) = replacement else {
                return Some(false);
            };
            self.move_to(blocker, view, &mut gain)?;

            // A neutral rotation may have vacated a register needed by
            // another copy. Try one last move before accepting or undoing it.
            if gain.0 == 0 {
                let (seed, old) = self.changes[0];
                for peer in self.conflicts.get_constrained_neighbors(seed) {
                    self.charge()?;
                    if peer == blocker
                        || self.membership_epoch[peer] == group_epoch
                        || !self.accepts(peer, old)
                        || self.colors[peer] == old
                        || self.votes(peer, old)?.0 == 0
                        || !self.available(peer, old)?
                    {
                        continue;
                    }
                    let mut proposal = gain;
                    let before = self.changes.len();
                    self.move_to(peer, old, &mut proposal)?;
                    if proposal.0 > 0 && proposal.1 >= 0 {
                        return Some(true);
                    }
                    self.undo(before);
                }
            }
        }
        Some(gain.0 > 0 && gain.1 >= 0)
    }

    fn groups(&mut self, preference: &PreservationPreference) -> Option<()> {
        let mut used = self.occupied();
        for index in 0..self.domains.len() {
            for edge in self.copies.get_domain_affinities(index) {
                self.charge()?;
                let Some(peer) = edge.partner_domain_index() else {
                    continue;
                };
                let original = self.colors[index];
                let other = self.colors[peer];
                if original == other {
                    continue;
                }
                let common =
                    self.domains[index].candidates_mask & self.domains[peer].candidates_mask;
                let fresh = (common & !used)
                    .iter_ones()
                    .map(RegisterViewId)
                    .filter(|&view| preference.slice_cost(view, &[]) == 0);
                for target in [original, other].into_iter().chain(fresh.take(2)) {
                    self.charge()?;
                    if !common.contains(usize::from(target.0)) {
                        continue;
                    }
                    if self.group([index, peer], target, preference)? {
                        self.changes.clear();
                        used = self.occupied();
                        break;
                    }
                    self.undo(0);
                }
            }
        }
        // Moving every user of a preserved view cannot break a copy.
        // Check staged assignments against one another as well as outsiders.
        for old in used.iter_ones().map(RegisterViewId) {
            if preference.slice_cost(old, &[]) < 3 {
                continue;
            }
            let mut members = [0; MAX_GROUP];
            let mut count = 0;
            let mut common = RegisterMask::ALL;
            for (index, &color) in self.colors.iter().enumerate() {
                if color == old {
                    if count == MAX_GROUP {
                        common = RegisterMask::EMPTY;
                        break;
                    }
                    members[count] = index;
                    count += 1;
                    common &= self.domains[index].candidates_mask;
                }
            }
            'candidate: for view in common.iter_ones().map(RegisterViewId) {
                self.charge()?;
                if preference.slice_cost(view, &[]) != 0 {
                    continue;
                }
                for &index in &members[..count] {
                    self.charge()?;
                    if !self.available(index, view)? {
                        self.undo(0);
                        continue 'candidate;
                    }
                    self.change(index, view);
                }
                self.changes.clear();
                break;
            }
        }
        Some(())
    }

    fn occupied(&self) -> RegisterMask {
        self.colors.iter().fold(RegisterMask::EMPTY, |mask, view| {
            mask | RegisterMask::bit(usize::from(view.0))
        })
    }
}
