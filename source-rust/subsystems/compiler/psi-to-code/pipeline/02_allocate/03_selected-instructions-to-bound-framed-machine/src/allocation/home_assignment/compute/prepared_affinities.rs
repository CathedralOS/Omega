use super::{domain::AllocationDomain, prepared_conflicts::PreparedConflicts};
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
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
    offsets: Vec<u32>,
    entries: Vec<DomainAffinity>,
    entry_masks: Vec<u128>,
    pending: Vec<usize>,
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
        for i in 0..domain_count {
            self.offsets[i + 1] += self.offsets[i];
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
            let depth = block_depths
                .get(affinity.block.0 as usize)
                .copied()
                .unwrap_or(0);
            let weight = 1u16 << depth.min(4);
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
    // that can share the incoming X register. Each (domain, argument view)
    // enters the worklist at most once, even across a backedge. These hints
    // never count as executed copies in post-coloring exchange scores.
    pub(super) fn prefer_aarch64_arguments(
        &mut self,
        function: &SelectedFunction,
        physical: &ValidatedPhysicalRegisterModel,
        domains: &[AllocationDomain<'_>],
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
            if source >= domains.len()
                || target_aarch64::Aarch64RegisterBank::X
                    .encoding(physical, view)
                    .is_none()
            {
                continue;
            }
            let bit = 1u128 << view.0;
            self.entry_masks.resize(domains.len(), 0);
            if domains[source].candidates_mask & bit == 0 || self.entry_masks[source] & bit != 0 {
                continue;
            }
            self.entry_masks[source] |= bit;
            self.pending.push(source);
            while let Some(current) = self.pending.pop() {
                let start = self.offsets[current] as usize;
                let end = self.offsets[current + 1] as usize;
                for edge in &self.entries[start..end] {
                    if edge.forward
                        && let Some(next) = edge.partner_domain_index()
                        && self.entry_masks[next] & bit == 0
                        && domains[next].candidates_mask & bit != 0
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

    pub(crate) fn get_domain_affinities(&self, domain: usize) -> &[DomainAffinity] {
        if self.entries.is_empty() {
            return &[];
        }
        let start = self.offsets[domain] as usize;
        let end = self.offsets[domain + 1] as usize;
        &self.entries[start..end]
    }
}
