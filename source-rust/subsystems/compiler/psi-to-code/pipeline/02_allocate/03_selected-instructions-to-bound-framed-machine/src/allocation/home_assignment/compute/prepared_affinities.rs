// CSR table of loop-depth-weighted copy affinities per allocation domain, plus
// incoming register hints propagated along forward copies.

use super::{domain::AllocationDomain, prepared_conflicts::PreparedConflicts};
use crate::register_mask::RegisterMask;
use register_model::RegisterViewId;
use selected_instructions::{CopyAffinity, SelectedFunction, VirtualRegisterId};

pub(crate) const NO_DOMAIN: u32 = u32::MAX;

#[derive(Clone, Copy)]
pub(crate) struct DomainAffinity {
    pub(crate) partner: VirtualRegisterId,
    pub(crate) partner_domain: u32,
    /// Loop-depth weight (`1 << depth.min(4)`): `1` outside loops, `2`/`4`/`8`/`16`
    /// at deeper nesting levels so inner-loop copy coalescing takes priority over
    /// cold outer-loop copies.
    pub(crate) weight: u16,
    forward: bool,
}

impl DomainAffinity {
    #[inline]
    pub(crate) fn partner_domain_index(self) -> Option<usize> {
        (self.partner_domain != NO_DOMAIN).then_some(self.partner_domain as usize)
    }
}

#[derive(Default)]
pub(crate) struct PreparedAffinities {
    offsets: Vec<u32>, // CSR prefix sums indexed by domain (`len == domain_count + 1` when non-empty).
    entries: Vec<DomainAffinity>, // Flat directed affinity rows partitioned by `offsets`.
    entry_masks: Vec<RegisterMask>, // Reachable incoming views per domain.
    pending: Vec<usize>, // Reusable DFS worklist for `prefer_entry_arguments`.
}

impl PreparedAffinities {
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn new(domain_count: usize, domain_of: &[u32], affinities: &[CopyAffinity]) -> Self {
        Self::new_weighted(domain_count, domain_of, affinities, &[])
    }

    pub(crate) fn new_weighted(
        domain_count: usize,
        domain_of: &[u32],
        affinities: &[CopyAffinity],
        block_depths: &[u32],
    ) -> Self {
        let mut prepared = Self::default();
        prepared.reset_weighted(domain_count, domain_of, affinities, block_depths);
        prepared
    }

    pub(crate) fn reset_weighted(
        &mut self,
        domain_count: usize,
        domain_of: &[u32],
        affinities: &[CopyAffinity],
        block_depths: &[u32],
    ) {
        self.offsets.clear();
        self.entries.clear();
        self.entry_masks.clear();
        if affinities.is_empty() || domain_count == 0 {
            return;
        }
        let lookup = |id: VirtualRegisterId| -> u32 {
            domain_of.get(id.0 as usize).copied().unwrap_or(NO_DOMAIN)
        };
        self.offsets.resize(domain_count + 1, 0);
        for affinity in affinities {
            let source_domain = lookup(affinity.source);
            let destination_domain = lookup(affinity.destination);
            if source_domain != NO_DOMAIN {
                self.offsets[source_domain as usize + 1] += 1;
            }
            if destination_domain != NO_DOMAIN && destination_domain != source_domain {
                self.offsets[destination_domain as usize + 1] += 1;
            }
        }
        for domain_index in 0..domain_count {
            self.offsets[domain_index + 1] += self.offsets[domain_index];
        }
        let total = self.offsets[domain_count] as usize;
        if total == 0 {
            self.offsets.clear();
            return;
        }
        self.entries.resize(
            total,
            DomainAffinity {
                partner: VirtualRegisterId(0),
                partner_domain: NO_DOMAIN,
                weight: 1,
                forward: false,
            },
        );
        for affinity in affinities {
            let source_domain = lookup(affinity.source);
            let destination_domain = lookup(affinity.destination);
            let weight = copy_weight(affinity, block_depths);
            if source_domain != NO_DOMAIN {
                let write_pos = self.offsets[source_domain as usize] as usize;
                self.entries[write_pos] = DomainAffinity {
                    partner: affinity.destination,
                    partner_domain: destination_domain,
                    weight,
                    forward: true,
                };
                self.offsets[source_domain as usize] += 1;
            }
            if destination_domain != NO_DOMAIN && destination_domain != source_domain {
                let write_pos = self.offsets[destination_domain as usize] as usize;
                self.entries[write_pos] = DomainAffinity {
                    partner: affinity.source,
                    partner_domain: source_domain,
                    weight,
                    forward: false,
                };
                self.offsets[destination_domain as usize] += 1;
            }
        }
        self.offsets.copy_within(0..domain_count, 1);
        self.offsets[0] = 0;
    }

    // Entry transport can pass through several snapshots before reaching the
    // loop parameter selected first by degree. Follow only forward copy links
    // that can share the exact incoming view. The candidate masks already
    // account for register class, call clobbers and fixed operands.
    // Each (domain, argument view)
    // enters the worklist at most once, even across a backedge. These hints
    // never count as executed copies in post-coloring exchange scores.
    pub(super) fn prefer_entry_arguments(
        &mut self,
        function: &SelectedFunction,
        avoid_mask: RegisterMask,
        domains: &[AllocationDomain],
        domain_of: &[u32],
        conflicts: &PreparedConflicts,
    ) {
        if self.is_empty() {
            return;
        }
        for register in &function.virtual_registers {
            let Some(view) = register.entry_fixed_view else {
                continue;
            };
            let Some(&source) = domain_of.get(register.id.0 as usize) else {
                continue;
            };
            let source = source as usize;
            // IPRA counts even a coalesced copy definition as a write.
            // Do not steer later definitions into a caller's protected inputs.
            let view_index = usize::from(view.0);
            if source >= domains.len()
                || view_index >= RegisterMask::CAPACITY
                || avoid_mask.contains(view_index)
                || !domains[source].candidates_mask.contains(view_index)
            {
                continue;
            }
            let bit = RegisterMask::bit(view_index);
            if self.entry_masks.is_empty() {
                self.entry_masks.resize(domains.len(), RegisterMask::EMPTY);
            }
            if self.entry_masks[source] & bit != RegisterMask::EMPTY {
                continue;
            }
            self.entry_masks[source] |= bit;
            if self.offsets[source] == self.offsets[source + 1] {
                continue;
            }
            self.pending.push(source);
            while let Some(current) = self.pending.pop() {
                let start = self.offsets[current] as usize;
                let end = self.offsets[current + 1] as usize;
                for edge in &self.entries[start..end] {
                    if edge.forward
                        && let Some(next) = edge.partner_domain_index()
                        && self.entry_masks[next] & bit == RegisterMask::EMPTY
                        && domains[next].candidates_mask & bit != RegisterMask::EMPTY
                        && !conflicts.constrained(current, next)
                    {
                        self.entry_masks[next] |= bit;
                        self.pending.push(next);
                    }
                }
            }
        }
    }

    // At a join with different incoming registers let normal copy weights decide.
    #[inline]
    pub(super) fn entry_view(&self, domain: usize) -> Option<RegisterViewId> {
        let mask = *self.entry_masks.get(domain)?;
        mask.is_power_of_two()
            .then(|| RegisterViewId(mask.trailing_zeros() as u16))
    }

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub(super) fn covers_all_domains(&self) -> bool {
        !self.entries.is_empty() && self.offsets.windows(2).all(|pair| pair[0] < pair[1])
    }

    pub(crate) fn get_domain_affinities(&self, domain: usize) -> &[DomainAffinity] {
        if self.entries.is_empty() {
            return &[];
        }
        let start = self.offsets[domain] as usize;
        let end = self.offsets[domain + 1] as usize;
        &self.entries[start..end]
    }
}

pub(super) fn copy_weight(affinity: &CopyAffinity, depths: &[u32]) -> u16 {
    let depth = depths.get(affinity.block.0 as usize).copied().unwrap_or(0);
    1 << depth.min(4)
}

#[cfg(test)]
mod tests {
    use super::*;
    use selected_instructions::{SelectedBlockId, SelectedInstructionId};

    #[test]
    fn reset_weighted_sets_directional_forward_flags_and_entry_view_uniqueness() {
        let domain_of = [0u32, 1, 2];
        let affinities = [
            CopyAffinity {
                block: SelectedBlockId(0),
                instruction: SelectedInstructionId(0),
                source: VirtualRegisterId(0),
                destination: VirtualRegisterId(1),
            },
            CopyAffinity {
                block: SelectedBlockId(1),
                instruction: SelectedInstructionId(1),
                source: VirtualRegisterId(1),
                destination: VirtualRegisterId(2),
            },
        ];
        let depths = [0u32, 2];
        let mut prepared = PreparedAffinities::new_weighted(3, &domain_of, &affinities, &depths);

        // Domain 0 has a single forward link to 1 (weight 1).
        let first_domain_affinities = prepared.get_domain_affinities(0);
        assert_eq!(first_domain_affinities.len(), 1);
        assert_eq!(first_domain_affinities[0].partner_domain, 1);
        assert_eq!(first_domain_affinities[0].weight, 1);
        assert!(first_domain_affinities[0].forward);

        // Domain 1 has a reverse link to 0 (weight 1) and a forward link to 2 (weight 4).
        let second_domain_affinities = prepared.get_domain_affinities(1);
        assert_eq!(second_domain_affinities.len(), 2);
        assert_eq!(second_domain_affinities[0].partner_domain, 0);
        assert!(!second_domain_affinities[0].forward);
        assert_eq!(second_domain_affinities[1].partner_domain, 2);
        assert_eq!(second_domain_affinities[1].weight, 4);
        assert!(second_domain_affinities[1].forward);

        // `entry_view` yields Some only for single-bit masks and None for 0 or multi-bit joins.
        assert_eq!(prepared.entry_view(0), None);
        prepared.entry_masks = vec![
            RegisterMask::bit(3),
            RegisterMask::bit(3) | RegisterMask::bit(5),
            RegisterMask::EMPTY,
        ];
        assert_eq!(prepared.entry_view(0), Some(RegisterViewId(3)));
        assert_eq!(prepared.entry_view(1), None);
        assert_eq!(prepared.entry_view(2), None);
    }
}
