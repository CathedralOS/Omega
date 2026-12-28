// Consecutive register-tuple domain tracking and viable-view filtering.

use super::super::domain::AllocationDomain;
use super::super::preservation_preference::ViewChoice;
use super::{
    ConsecutiveTupleDomains, DomainConsecutiveRef, PreparedConsecutiveTuples, ViableViewPool,
};
use crate::register_mask::RegisterMask;
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{ConsecutiveRegisterTuple, VirtualRegisterId};

impl PreparedConsecutiveTuples {
    #[cfg_attr(not(test), allow(dead_code))]
    pub(super) fn new(
        domain_count: usize,
        domain_of: &[u32],
        raw_tuples: &[ConsecutiveRegisterTuple],
    ) -> Self {
        let mut prepared = Self::default();
        prepared.reset(domain_count, domain_of, raw_tuples);
        prepared
    }

    pub(super) fn reset(
        &mut self,
        domain_count: usize,
        domain_of: &[u32],
        raw_tuples: &[ConsecutiveRegisterTuple],
    ) {
        self.tuples.clear();
        self.offsets.clear();
        self.entries.clear();
        if raw_tuples.is_empty() {
            return;
        }
        let lookup = |id: VirtualRegisterId| -> Option<usize> {
            domain_of
                .get(id.0 as usize)
                .copied()
                .filter(|&d| d != u32::MAX)
                .map(|d| d as usize)
        };
        self.tuples.reserve(raw_tuples.len());
        self.offsets.resize(domain_count + 1, 0);
        for t in raw_tuples {
            let count = usize::from(t.count).min(4);
            let mut doms = [None; 4];
            let mut any_valid = false;
            for i in 0..count {
                doms[i] = lookup(t.registers[i]);
                if doms[i].is_some() {
                    any_valid = true;
                }
            }
            if !any_valid {
                continue;
            }
            for &d in &doms[..count] {
                if let Some(d) = d {
                    self.offsets[d + 1] += 1;
                }
            }
            self.tuples.push(ConsecutiveTupleDomains {
                count: count as u8,
                domains: doms,
                registers: t.registers,
            });
        }
        if self.tuples.is_empty() {
            self.offsets.clear();
            return;
        }
        for i in 0..domain_count {
            self.offsets[i + 1] += self.offsets[i];
        }
        self.entries.resize(
            self.offsets[domain_count] as usize,
            DomainConsecutiveRef {
                tuple_index: 0,
                slot: 0,
            },
        );
        for (ti, t) in self.tuples.iter().enumerate() {
            for (slot, &dom) in t.domains.iter().enumerate().take(usize::from(t.count)) {
                if let Some(d) = dom {
                    let cursor = &mut self.offsets[d];
                    self.entries[*cursor as usize] = DomainConsecutiveRef {
                        tuple_index: ti as u32,
                        slot: slot as u8,
                    };
                    *cursor += 1;
                }
            }
        }
        self.offsets.copy_within(0..domain_count, 1);
        self.offsets[0] = 0;
    }

    #[inline]
    pub(super) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    pub(super) fn get(&self, domain: usize) -> &[DomainConsecutiveRef] {
        if self.entries.is_empty() {
            return &[];
        }
        let start = self.offsets[domain] as usize;
        let end = self.offsets[domain + 1] as usize;
        &self.entries[start..end]
    }

    pub(super) fn pick_best_from_mask(
        &self,
        domain_index: usize,
        mask: RegisterMask,
        viable_masks: &[RegisterMask],
        homes: &[Option<RegisterViewId>],
        domains: &[AllocationDomain],
        physical: &ValidatedPhysicalRegisterModel,
        choice: ViewChoice<'_>,
    ) -> RegisterViewId {
        let default_view = choice.pick(mask);
        let refs = self.get(domain_index);
        if refs.is_empty() || mask.is_power_of_two() {
            return default_view;
        }
        let Some(class_views) = physical
            .model()
            .class(domains[domain_index].class)
            .map(|c| c.views.as_slice())
        else {
            return default_view;
        };
        let mut best_view = default_view;
        let mut best_score = (0usize, 0usize);
        for (pos, &view) in class_views.iter().enumerate() {
            if !mask.contains(usize::from(view.0)) {
                continue;
            }
            let mut matched = 0usize;
            let mut feasible = 0usize;
            for r in refs {
                let tuple = &self.tuples[r.tuple_index as usize];
                let my_slot = usize::from(r.slot);
                let mut all_ok = true;
                let mut tuple_matched = 0usize;
                for other_slot in 0..usize::from(tuple.count) {
                    if other_slot == my_slot {
                        continue;
                    }
                    let target_pos = pos as isize + (other_slot as isize - my_slot as isize);
                    let Some(&target_view) = usize::try_from(target_pos)
                        .ok()
                        .and_then(|tp| class_views.get(tp))
                    else {
                        all_ok = false;
                        continue;
                    };
                    let other_register = tuple.registers[other_slot];
                    if let Some(other_home) =
                        homes.get(other_register.0 as usize).copied().flatten()
                    {
                        if other_home == target_view {
                            tuple_matched += 1;
                        } else {
                            all_ok = false;
                        }
                    } else if let Some(other_dom) = tuple.domains[other_slot]
                        && !viable_masks[other_dom].contains(usize::from(target_view.0))
                    {
                        all_ok = false;
                    }
                }
                matched += tuple_matched;
                if all_ok {
                    feasible += 1;
                }
            }
            let score = (matched, feasible);
            if score > best_score || (score > (0, 0) && score == best_score && view < best_view) {
                best_score = score;
                best_view = view;
            }
        }
        best_view
    }

    pub(super) fn score_view_slice(
        &self,
        domain_index: usize,
        view: RegisterViewId,
        viable: &ViableViewPool,
        homes: &[Option<RegisterViewId>],
        domains: &[AllocationDomain],
        physical: &ValidatedPhysicalRegisterModel,
    ) -> (usize, usize) {
        let refs = self.get(domain_index);
        if refs.is_empty() {
            return (0, 0);
        }
        let Some(class_views) = physical
            .model()
            .class(domains[domain_index].class)
            .map(|c| c.views.as_slice())
        else {
            return (0, 0);
        };
        let Some(pos) = class_views.iter().position(|&v| v == view) else {
            return (0, 0);
        };
        let mut matched = 0usize;
        let mut feasible = 0usize;
        for r in refs {
            let tuple = &self.tuples[r.tuple_index as usize];
            let my_slot = usize::from(r.slot);
            let mut all_ok = true;
            let mut tuple_matched = 0usize;
            for other_slot in 0..usize::from(tuple.count) {
                if other_slot == my_slot {
                    continue;
                }
                let target_pos = pos as isize + (other_slot as isize - my_slot as isize);
                let Some(&target_view) = usize::try_from(target_pos)
                    .ok()
                    .and_then(|tp| class_views.get(tp))
                else {
                    all_ok = false;
                    continue;
                };
                let other_register = tuple.registers[other_slot];
                if let Some(other_home) = homes.get(other_register.0 as usize).copied().flatten() {
                    if other_home == target_view {
                        tuple_matched += 1;
                    } else {
                        all_ok = false;
                    }
                } else if let Some(other_dom) = tuple.domains[other_slot]
                    && viable.views(other_dom).binary_search(&target_view).is_err()
                {
                    all_ok = false;
                }
            }
            matched += tuple_matched;
            if all_ok {
                feasible += 1;
            }
        }
        (matched, feasible)
    }
}
