use selected_instructions::{CopyAffinity, VirtualRegisterId};

#[derive(Clone, Copy)]
pub(crate) struct DomainAffinity {
    pub(crate) partner: VirtualRegisterId,
    pub(crate) partner_domain: Option<usize>,
    /// Loop-depth weight (`1 << depth.min(4)`): `1` outside loops, `2`/`4`/`8`/`16`
    /// at deeper nesting levels so inner-loop copy coalescing takes priority over
    /// cold outer-loop copies.
    pub(crate) weight: u16,
}

pub(crate) struct PreparedAffinities {
    offsets: Vec<u32>,
    entries: Vec<DomainAffinity>,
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
        if affinities.is_empty() || domain_count == 0 {
            return Self {
                offsets: Vec::new(),
                entries: Vec::new(),
            };
        }
        let lookup = |id: VirtualRegisterId| -> Option<usize> {
            domain_of
                .get(id.0 as usize)
                .copied()
                .filter(|&d| d != u32::MAX)
                .map(|d| d as usize)
        };
        let mut offsets = vec![0u32; domain_count + 1];
        for affinity in affinities {
            let source_domain = lookup(affinity.source);
            let destination_domain = lookup(affinity.destination);
            if let Some(source_domain) = source_domain {
                offsets[source_domain + 1] += 1;
            }
            if let Some(destination_domain) = destination_domain
                && Some(destination_domain) != source_domain
            {
                offsets[destination_domain + 1] += 1;
            }
        }
        for i in 0..domain_count {
            offsets[i + 1] += offsets[i];
        }
        let total = offsets[domain_count] as usize;
        if total == 0 {
            return Self {
                offsets: Vec::new(),
                entries: Vec::new(),
            };
        }
        let mut entries = vec![
            DomainAffinity {
                partner: VirtualRegisterId(0),
                partner_domain: None,
                weight: 1,
            };
            total
        ];
        for affinity in affinities {
            let source_domain = lookup(affinity.source);
            let destination_domain = lookup(affinity.destination);
            let depth = block_depths
                .get(affinity.block.0 as usize)
                .copied()
                .unwrap_or(0);
            let weight = 1u16 << depth.min(4);
            if let Some(source_domain) = source_domain {
                let write_pos = offsets[source_domain] as usize;
                entries[write_pos] = DomainAffinity {
                    partner: affinity.destination,
                    partner_domain: destination_domain,
                    weight,
                };
                offsets[source_domain] += 1;
            }
            if let Some(destination_domain) = destination_domain
                && Some(destination_domain) != source_domain
            {
                let write_pos = offsets[destination_domain] as usize;
                entries[write_pos] = DomainAffinity {
                    partner: affinity.source,
                    partner_domain: source_domain,
                    weight,
                };
                offsets[destination_domain] += 1;
            }
        }
        offsets.copy_within(0..domain_count, 1);
        offsets[0] = 0;
        Self { offsets, entries }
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
