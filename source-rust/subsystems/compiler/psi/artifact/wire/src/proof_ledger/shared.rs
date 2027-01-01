//! A modular ledger is a delta against the publication, never the reverse.
//! Bit positions are Section 4 wire ordinals, not obligation numbers.
use super::*;
use crate::obligation_evidence::codec::SealColumns;
use std::sync::OnceLock;

pub(super) const SHARED: u8 = 2;

/// Locate the exact Section 4 tail in a contiguous envelope or its borrowed
/// sections. Never scan for magic inside arbitrary caller-supplied bytes.
pub(super) fn publication_rows<'a>(sections: &[&'a [u8]]) -> Option<&'a [u8]> {
    let header = *sections.first()?;
    if !header.starts_with(b"PSIART\0\0\x05\0") {
        return None;
    }
    let length = |offset: usize| {
        usize::try_from(u64::from_le_bytes(
            header.get(offset..offset + 8)?.try_into().ok()?,
        ))
        .ok()
    };
    let (field, debug) = match header.get(26)? {
        0 => (27, 0),
        1 => (35, length(27)?),
        _ => return None,
    };
    let size = length(field)?;
    let mut skip = (field + 16)
        .checked_add(length(10)?)?
        .checked_add(length(18)?)?
        .checked_add(debug)?;
    for section in sections {
        if skip >= section.len() {
            skip -= section.len();
            continue;
        }
        let publication = section.get(skip..)?.get(..size)?;
        let metadata =
            usize::try_from(u64::from_le_bytes(publication.get(..8)?.try_into().ok()?)).ok()?;
        let evidence = publication.get(8..)?.get(metadata..)?;
        return (!evidence.is_empty()).then_some(evidence);
    }
    None
}

#[derive(Debug)]
pub(super) struct PublicationIndex {
    columns: SealColumns,
    // Row ordinals sorted by machine, then obligation.
    order: Box<[u32]>,
}

impl PublicationIndex {
    pub(super) fn new(raw: &[u8], module: TerminalPsiIdentity, count: usize) -> Option<Self> {
        let rows = u32::from_le_bytes(raw.get(44..48)?.try_into().ok()?);
        let columns = index_seal_columns(None, rows, raw, module).ok()?;
        let mut order: Vec<_> = (0..rows).collect();
        let key = |row: u32| {
            (
                columns.machines[row as usize],
                columns.obligations[row as usize],
            )
        };
        order.sort_unstable_by_key(|&row| key(row));
        if order
            .last()
            .is_some_and(|&row| key(row).0.get() > count as u64)
            || order.windows(2).any(|pair| key(pair[0]) == key(pair[1]))
        {
            return None;
        }
        Some(Self {
            columns,
            order: order.into_boxed_slice(),
        })
    }

    fn machine_rows(&self, slot: usize) -> &[u32] {
        let machine = slot as u64 + 1;
        let owner = |row: u32| self.columns.machines[row as usize].get();
        let start = self.order.partition_point(|&row| owner(row) < machine);
        let end = self.order.partition_point(|&row| owner(row) <= machine);
        &self.order[start..end]
    }

    fn materialize(&self, slot: usize, mask: Option<&[u8]>) -> Option<Vec<ObligationEvidenceSeal>> {
        let columns = &self.columns;
        let rows = self.machine_rows(slot);
        let mut seals = Vec::with_capacity(rows.len());
        let mut cursor = 0;
        while cursor < rows.len() {
            let start = rows[cursor] as usize;
            cursor += 1;
            if mask.is_some_and(|bits| !selected(bits, start)) {
                continue;
            }
            let mut end = start + 1;
            while cursor < rows.len() && rows[cursor] as usize == end {
                if mask.is_some_and(|bits| !selected(bits, end)) {
                    break;
                }
                end += 1;
                cursor += 1;
            }
            seals.extend(
                materialize_modular_machine_seals(
                    columns.machines[start],
                    start..end,
                    &columns.unpacked,
                    &columns.pool_spans,
                    &columns.obligations,
                    &columns.identities,
                    &columns.markers,
                    &columns.bit_spans,
                    &columns.literal_spans,
                    &columns.goal_indices,
                    &columns.assumption_offsets,
                    &columns.assumption_indices,
                    &columns.axiom_offsets,
                    &columns.axiom_indices,
                    false,
                )
                .ok()?,
            );
        }
        Some(seals)
    }
}

fn selected(bits: &[u8], row: usize) -> bool {
    bits[row / 8] & (1 << (row % 8)) != 0
}

#[derive(Debug)]
pub(super) struct LazyPublicationEvidence {
    raw: Box<[u8]>,
    module: TerminalPsiIdentity,
    index: OnceLock<Option<PublicationIndex>>,
    machines: Box<[OnceLock<Option<Vec<ObligationEvidenceSeal>>>]>,
}

impl LazyPublicationEvidence {
    pub(super) fn new(raw: Box<[u8]>, module: TerminalPsiIdentity, count: usize) -> Self {
        Self {
            raw,
            module,
            index: OnceLock::new(),
            machines: (0..count).map(|_| OnceLock::new()).collect(),
        }
    }
    #[cfg(test)]
    pub(super) fn is_indexed(&self) -> bool {
        self.index.get().is_some()
    }
    pub(super) fn raw_bytes(&self) -> &[u8] {
        &self.raw
    }
    fn columns(&self) -> Option<&PublicationIndex> {
        self.index
            .get_or_init(|| PublicationIndex::new(&self.raw, self.module, self.machines.len()))
            .as_ref()
    }
    pub(super) fn machine_seals(&self, slot: usize) -> Option<&[ObligationEvidenceSeal]> {
        self.machines
            .get(slot)?
            .get_or_init(|| self.columns()?.materialize(slot, None))
            .as_deref()
    }
}

#[derive(Debug)]
pub(super) struct SharedRows {
    pub(super) publication: Arc<LazyPublicationEvidence>,
    pub(super) counts: Box<[u32]>,
    pub(super) bits: Box<[u8]>,
}

impl SharedRows {
    pub(super) fn read(
        reader: &mut Reader<'_>,
        raw: &[u8],
        module: TerminalPsiIdentity,
        count: usize,
    ) -> Option<Self> {
        let rows = u32::from_le_bytes(raw.get(44..48)?.try_into().ok()?);
        if !valid_psioevd_header(raw, rows, Some(module)) || rows == 0 {
            return None;
        }
        let bits = reader.take((rows as usize).div_ceil(8)).ok()?;
        if !rows.is_multiple_of(8) && *bits.last()? >> (rows % 8) != 0 {
            return None;
        }
        let mut remaining = bits.iter().map(|b| b.count_ones()).sum::<u32>();
        if remaining == 0 || count > reader.remaining() {
            return None;
        }
        let mut counts = Vec::with_capacity(count);
        for _ in 0..count {
            let added = u32::try_from(read_usize(reader).ok()?).ok()?;
            remaining = remaining.checked_sub(added)?;
            counts.push(added);
        }
        if remaining != 0 {
            return None;
        }
        Some(Self {
            publication: Arc::new(LazyPublicationEvidence::new(raw.into(), module, count)),
            counts: counts.into_boxed_slice(),
            bits: bits.into(),
        })
    }

    pub(super) fn valid_partition(
        &self,
        starts: &[u32],
        obligations: &[ObligationId],
    ) -> Option<()> {
        let index = self.publication.columns()?;
        for (slot, &count) in self.counts.iter().enumerate() {
            let local = obligations.get(starts[slot] as usize..starts[slot + 1] as usize)?;
            let mut found = 0;
            for &row in index.machine_rows(slot) {
                let ordinal = row as usize;
                if selected(&self.bits, ordinal) {
                    if local
                        .binary_search(&index.columns.obligations[ordinal])
                        .is_ok()
                    {
                        return None;
                    }
                    found += 1;
                }
            }
            if found != count {
                return None;
            }
        }
        Some(())
    }

    pub(super) fn append(&self, slot: usize, out: &mut Vec<ObligationEvidenceSeal>) -> Option<()> {
        let count = *self.counts.get(slot)? as usize;
        if count == 0 {
            return Some(());
        }
        let seals = self
            .publication
            .columns()?
            .materialize(slot, Some(&self.bits))?;
        if seals.len() != count {
            return None;
        }
        out.extend(seals);
        out.sort_unstable_by_key(|seal| seal.obligation);
        Some(())
    }
}

pub(super) struct Projection {
    publication: PublicationIndex,
    bits: Vec<u8>,
    counts: Vec<u32>,
}

impl Projection {
    pub(super) fn new(raw: &[u8], module: TerminalPsiIdentity, count: usize) -> Option<Self> {
        let publication = PublicationIndex::new(raw, module, count)?;
        Some(Self {
            bits: vec![0; publication.order.len().div_ceil(8)],
            counts: vec![0; count],
            publication,
        })
    }
    pub(super) fn take(
        &mut self,
        slot: usize,
        obligation: ObligationId,
        fingerprint: Digest,
    ) -> bool {
        let rows = self.publication.machine_rows(slot);
        let columns = &self.publication.columns;
        let Ok(position) =
            rows.binary_search_by_key(&obligation, |&row| columns.obligations[row as usize])
        else {
            return false;
        };
        let ordinal = rows[position] as usize;
        if columns.fingerprints[ordinal] != fingerprint {
            return false;
        }
        self.bits[ordinal / 8] |= 1 << (ordinal % 8);
        self.counts[slot] += 1;
        true
    }
    pub(super) fn write(&self, flags: &mut u8, writer: &mut Writer) -> Option<()> {
        if self.bits.iter().any(|&bits| bits != 0) {
            *flags |= SHARED;
            writer.bytes(&self.bits);
            for &count in &self.counts {
                write_usize(writer, count as usize).ok()?;
            }
        }
        Some(())
    }
}
