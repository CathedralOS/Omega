// Support module for `tables`: stores per-machine `KnowledgeRow`s in a
// two-tier split — an immutable wave-slab or `Arc`-shared body prefix plus a
// lazy per-phase mutable tail — so repeated inference phases keep stable dense
// `KnowledgeId`s without cloning static body facts.
use super::{KnowledgeId, MachineTables, NumericId, values::KnowledgeRow};
use arena::FlatFnvMap;
use std::sync::Arc;

#[derive(Debug)]
struct PackedKnowledgeSlab {
    entries: Box<[(u32, u32)]>,
    rows: Box<[KnowledgeRow]>,
}

#[derive(Debug, Clone)]
enum KnowledgeBody {
    /// `share_body()` has not been called yet; all rows live in `phase`.
    Unshared,
    /// `share_body()` has not been called yet, and wave packing consolidated
    /// the initial unshared rows into a shared wave slab. Calling `share_body()`
    /// promotes this directly to `Packed` without copying when `phase` is empty.
    UnsharedPacked {
        slab: Arc<PackedKnowledgeSlab>,
        entry: u32,
    },
    /// `share_body()` was called on an empty body.
    Empty,
    /// `share_body()` was called; body owns an `Arc<Vec<KnowledgeRow>>`.
    Owned(Arc<Vec<KnowledgeRow>>),
    /// `share_body()` was called and body rows are wave-packed.
    Packed {
        slab: Arc<PackedKnowledgeSlab>,
        entry: u32,
    },
}

#[derive(Debug, Clone, Default)]
struct PhaseKnowledge {
    rows: Vec<KnowledgeRow>,
}

#[derive(Debug, Clone)]
pub struct MachineKnowledge {
    body: KnowledgeBody,
    phase: Option<Box<PhaseKnowledge>>,
}

const _: () = assert!(std::mem::size_of::<MachineKnowledge>() == 24);

impl Default for MachineKnowledge {
    fn default() -> Self {
        Self {
            body: KnowledgeBody::Unshared,
            phase: None,
        }
    }
}

impl std::hash::Hash for MachineKnowledge {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.len().hash(state);
        for row in self.values() {
            row.hash(state);
        }
    }
}

fn compact_knowledge_row(row: &mut KnowledgeRow) {
    if row.premises.is_empty() {
        if row.premises.capacity() != 0 {
            row.premises = Vec::new();
        }
    } else {
        let mut moved = Vec::with_capacity(row.premises.len());
        moved.append(&mut row.premises);
        row.premises = moved;
    }
}

impl MachineKnowledge {
    #[inline]
    fn is_shared(&self) -> bool {
        match &self.body {
            KnowledgeBody::Unshared | KnowledgeBody::UnsharedPacked { .. } => false,
            KnowledgeBody::Empty | KnowledgeBody::Owned(_) | KnowledgeBody::Packed { .. } => true,
        }
    }

    #[inline]
    fn body(&self) -> &[KnowledgeRow] {
        match &self.body {
            KnowledgeBody::Unshared | KnowledgeBody::Empty => &[],
            KnowledgeBody::Owned(rows) => rows.as_slice(),
            KnowledgeBody::UnsharedPacked { slab, entry }
            | KnowledgeBody::Packed { slab, entry } => {
                let (start, len) = slab.entries[*entry as usize];
                let start = start as usize;
                &slab.rows[start..start + len as usize]
            }
        }
    }

    #[inline]
    fn phase_slice(&self) -> &[KnowledgeRow] {
        self.phase
            .as_deref()
            .map_or(&[], |phase| phase.rows.as_slice())
    }

    pub fn is_packed(&self) -> bool {
        self.phase.is_none()
            && match &self.body {
                KnowledgeBody::Unshared
                | KnowledgeBody::UnsharedPacked { .. }
                | KnowledgeBody::Empty
                | KnowledgeBody::Packed { .. } => true,
                KnowledgeBody::Owned(rows) => rows.is_empty() && rows.capacity() == 0,
            }
    }

    pub fn share_body(&mut self) {
        assert!(!self.is_shared(), "machine body facts already published");
        let phase = self
            .phase
            .take()
            .map(|boxed| boxed.rows)
            .unwrap_or_default();
        match &mut self.body {
            KnowledgeBody::Unshared => {
                if phase.is_empty() {
                    self.body = KnowledgeBody::Empty;
                } else {
                    let mut body = phase;
                    let body_row_count = body.len();
                    let cap = body.capacity();
                    if cap >= 16 && cap > body_row_count + body_row_count / 8 {
                        body.shrink_to_fit();
                    }
                    self.body = KnowledgeBody::Owned(Arc::new(body));
                }
            }
            KnowledgeBody::UnsharedPacked { slab, entry } => {
                if phase.is_empty() {
                    self.body = KnowledgeBody::Packed {
                        slab: Arc::clone(slab),
                        entry: *entry,
                    };
                } else {
                    let (start, len) = slab.entries[*entry as usize];
                    let prefix = &slab.rows[start as usize..start as usize + len as usize];
                    let mut merged = Vec::with_capacity(prefix.len() + phase.len());
                    merged.extend_from_slice(prefix);
                    merged.extend(phase);
                    self.body = KnowledgeBody::Owned(Arc::new(merged));
                }
            }
            KnowledgeBody::Empty | KnowledgeBody::Owned(_) | KnowledgeBody::Packed { .. } => {
                unreachable!("asserted unshared above")
            }
        }
    }

    /// Wave-packs all unpacked `MachineKnowledge` rows in `machines` into a
    /// single contiguous `PackedKnowledgeSlab`, preserving both `Unshared` and
    /// `Shared` body lifecycles and deduplicating shared `Arc` bodies.
    pub(super) fn pack_wave(machines: &mut [MachineTables]) {
        if machines.iter().all(|machine| machine.knowledge.is_packed()) {
            return;
        }
        let mut entries: Vec<(u32, u32)> = Vec::new();
        let mut slab_rows: Vec<KnowledgeRow> = Vec::new();
        let mut shared_bodies: FlatFnvMap<usize, u32> = FlatFnvMap::default();
        let mut pending: Vec<(usize, u32, bool)> = Vec::new();

        for (machine_index, machine) in machines.iter_mut().enumerate() {
            let knowledge = &mut machine.knowledge;
            if knowledge.is_packed() {
                continue;
            }
            if !knowledge.is_shared() {
                let total = knowledge.len();
                if total == 0 {
                    knowledge.body = KnowledgeBody::Unshared;
                    knowledge.phase = None;
                    continue;
                }
                let start =
                    u32::try_from(slab_rows.len()).expect("knowledge wave slab offset fits in u32");
                let len = u32::try_from(total).expect("knowledge wave slab row count fits in u32");
                let entry_index =
                    u32::try_from(entries.len()).expect("knowledge wave slab entries fit in u32");
                if let KnowledgeBody::UnsharedPacked { slab, entry } = &knowledge.body {
                    let (old_start, old_len) = slab.entries[*entry as usize];
                    for row in &slab.rows[old_start as usize..old_start as usize + old_len as usize]
                    {
                        let mut cloned = row.clone();
                        compact_knowledge_row(&mut cloned);
                        slab_rows.push(cloned);
                    }
                }
                if let Some(phase_box) = knowledge.phase.take() {
                    for mut row in phase_box.rows {
                        compact_knowledge_row(&mut row);
                        slab_rows.push(row);
                    }
                }
                knowledge.body = KnowledgeBody::Unshared;
                entries.push((start, len));
                pending.push((machine_index, entry_index, false));
                continue;
            }

            // Shared body: compact or drop `phase`, and wave-pack any `Owned` body.
            if let Some(phase_box) = &mut knowledge.phase {
                if phase_box.rows.is_empty() {
                    knowledge.phase = None;
                } else {
                    let mut moved = Vec::with_capacity(phase_box.rows.len());
                    for mut row in phase_box.rows.drain(..) {
                        compact_knowledge_row(&mut row);
                        moved.push(row);
                    }
                    phase_box.rows = moved;
                }
            }

            if let KnowledgeBody::Owned(arc) = &mut knowledge.body {
                if arc.is_empty() {
                    knowledge.body = KnowledgeBody::Empty;
                    continue;
                }
                let source_ptr = Arc::as_ptr(arc) as usize;
                let is_shared_arc = Arc::strong_count(arc) > 1;
                if let Some(&existing_entry) = shared_bodies.get(source_ptr) {
                    knowledge.body = KnowledgeBody::Empty;
                    pending.push((machine_index, existing_entry, true));
                    continue;
                }
                let start =
                    u32::try_from(slab_rows.len()).expect("knowledge wave slab offset fits in u32");
                let len =
                    u32::try_from(arc.len()).expect("knowledge wave slab row count fits in u32");
                let entry_index =
                    u32::try_from(entries.len()).expect("knowledge wave slab entries fit in u32");
                let taken = std::mem::replace(&mut knowledge.body, KnowledgeBody::Empty);
                if let KnowledgeBody::Owned(arc) = taken {
                    match Arc::try_unwrap(arc) {
                        Ok(owned_rows) => {
                            for mut row in owned_rows {
                                compact_knowledge_row(&mut row);
                                slab_rows.push(row);
                            }
                        }
                        Err(still_shared) => {
                            for row in still_shared.iter() {
                                let mut cloned = row.clone();
                                compact_knowledge_row(&mut cloned);
                                slab_rows.push(cloned);
                            }
                        }
                    }
                }
                entries.push((start, len));
                if is_shared_arc {
                    shared_bodies.insert(source_ptr, entry_index);
                }
                pending.push((machine_index, entry_index, true));
            }
        }

        if pending.is_empty() {
            return;
        }
        let slab = Arc::new(PackedKnowledgeSlab {
            entries: entries.into_boxed_slice(),
            rows: slab_rows.into_boxed_slice(),
        });
        for (machine_index, entry, is_shared) in pending {
            machines[machine_index].knowledge.body = if is_shared {
                KnowledgeBody::Packed {
                    slab: Arc::clone(&slab),
                    entry,
                }
            } else {
                KnowledgeBody::UnsharedPacked {
                    slab: Arc::clone(&slab),
                    entry,
                }
            };
        }
    }

    /// Facts added since this machine's immutable body facts were shared.
    pub fn contract_and_join_rows(&self) -> Option<&[KnowledgeRow]> {
        self.is_shared().then(|| self.phase_slice())
    }

    pub fn len(&self) -> usize {
        self.body().len() + self.phase_slice().len()
    }

    pub fn is_empty(&self) -> bool {
        self.body().is_empty() && self.phase_slice().is_empty()
    }

    pub fn push(&mut self, row: KnowledgeRow) -> KnowledgeId {
        self.phase
            .get_or_insert_with(|| Box::new(PhaseKnowledge::default()))
            .rows
            .push(row);
        KnowledgeId::new(self.len() as u64).expect("issued row identities are nonzero")
    }

    pub fn truncate(&mut self, len: usize) {
        let prefix = self.body().len();
        if len >= prefix {
            if let Some(phase) = &mut self.phase {
                phase.rows.truncate(len - prefix);
                if phase.rows.is_empty() {
                    self.phase = None;
                }
            }
            return;
        }
        // Only an unshared packed prefix can be truncated below `prefix`.
        if let KnowledgeBody::UnsharedPacked { slab, entry } = &self.body {
            let (start, _) = slab.entries[*entry as usize];
            let truncated = slab.rows[start as usize..start as usize + len].to_vec();
            self.body = KnowledgeBody::Unshared;
            self.phase =
                (!truncated.is_empty()).then(|| Box::new(PhaseKnowledge { rows: truncated }));
        }
    }

    pub fn values(&self) -> impl DoubleEndedIterator<Item = &KnowledgeRow> {
        self.body().iter().chain(self.phase_slice())
    }

    pub fn iter(&self) -> impl Iterator<Item = (KnowledgeId, &KnowledgeRow)> {
        self.values().enumerate().map(|(row_index, row)| {
            (
                KnowledgeId::new(row_index as u64 + 1).expect("dense row"),
                row,
            )
        })
    }

    pub fn get(&self, id: KnowledgeId) -> Option<&KnowledgeRow> {
        let position = usize::try_from(id.get() - 1).ok()?;
        let base = self.body();
        if position < base.len() {
            base.get(position)
        } else {
            self.phase_slice().get(position - base.len())
        }
    }

    pub fn get_mut(&mut self, id: KnowledgeId) -> Option<&mut KnowledgeRow> {
        let position = usize::try_from(id.get() - 1).ok()?;
        let prefix = self.body().len();
        if position < prefix {
            match &self.body {
                KnowledgeBody::Owned(_) | KnowledgeBody::Unshared | KnowledgeBody::Empty => {}
                KnowledgeBody::Packed { slab, entry } => {
                    let (start, len) = slab.entries[*entry as usize];
                    let owned = slab.rows[start as usize..start as usize + len as usize].to_vec();
                    self.body = KnowledgeBody::Owned(Arc::new(owned));
                }
                KnowledgeBody::UnsharedPacked { slab, entry } => {
                    let (start, len) = slab.entries[*entry as usize];
                    let mut merged =
                        slab.rows[start as usize..start as usize + len as usize].to_vec();
                    if let Some(phase_box) = self.phase.take() {
                        merged.extend(phase_box.rows);
                    }
                    self.body = KnowledgeBody::Unshared;
                    self.phase = Some(Box::new(PhaseKnowledge { rows: merged }));
                    return self.phase.as_deref_mut()?.rows.get_mut(position);
                }
            }
            match &mut self.body {
                KnowledgeBody::Owned(rows) => Arc::make_mut(rows).get_mut(position),
                KnowledgeBody::Unshared
                | KnowledgeBody::Empty
                | KnowledgeBody::Packed { .. }
                | KnowledgeBody::UnsharedPacked { .. } => None,
            }
        } else {
            self.phase.as_deref_mut()?.rows.get_mut(position - prefix)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::values::{Justification, KnowledgeRow};
    use crate::{MachinePropositions, ProgramPoint};
    use semantic_vocabulary::{BlockId, Proposition};
    use std::hash::BuildHasher;

    fn sample_row(clause: u32) -> KnowledgeRow {
        let proposition = MachinePropositions::default().intern(Proposition::Truth);
        KnowledgeRow {
            proposition,
            available_from: ProgramPoint::BlockEntry(BlockId::new(1).unwrap()),
            justification: Justification::EntryRequirement { clause },
            premises: Vec::new(),
        }
    }

    #[test]
    fn empty_shared_bodies_use_zero_alloc_variant_and_phase_appends_keep_dense_ids() {
        let mut a = MachineKnowledge::default();
        let mut b = MachineKnowledge::default();
        a.share_body();
        b.share_body();
        assert!(matches!(a.body, KnowledgeBody::Empty));
        assert!(matches!(b.body, KnowledgeBody::Empty));
        let row = sample_row(0);
        let id = a.push(row.clone());
        assert_eq!(id.get(), 1);
        assert_eq!(a.contract_and_join_rows().map(<[_]>::len), Some(1));
        assert_eq!(a.get(id), Some(&row));
    }

    #[test]
    fn wave_packed_knowledge_preserves_unshared_promotion_shared_dedup_cow_and_hashes() {
        let row0 = sample_row(0);
        let row1 = sample_row(1);
        let row2 = sample_row(2);

        let mut unshared = MachineKnowledge::default();
        let id0 = unshared.push(row0.clone());
        let id1 = unshared.push(row1.clone());
        let unshared_hash = arena::BuildIndexHasher.hash_one(&unshared);

        let mut shared_a = MachineKnowledge::default();
        shared_a.push(row0.clone());
        shared_a.share_body();
        let shared_b = shared_a.clone();
        let shared_hash = arena::BuildIndexHasher.hash_one(&shared_a);

        let mut machines = vec![
            MachineTables {
                knowledge: unshared,
                ..MachineTables::default()
            },
            MachineTables {
                knowledge: shared_a,
                ..MachineTables::default()
            },
            MachineTables {
                knowledge: shared_b,
                ..MachineTables::default()
            },
            MachineTables::default(),
        ];

        MachineKnowledge::pack_wave(&mut machines);
        assert!(machines.iter().all(|m| m.knowledge.is_packed()));
        assert!(matches!(
            machines[0].knowledge.body,
            KnowledgeBody::UnsharedPacked { .. }
        ));
        assert_eq!(machines[0].knowledge.contract_and_join_rows(), None);
        assert_eq!(
            arena::BuildIndexHasher.hash_one(&machines[0].knowledge),
            unshared_hash
        );
        assert_eq!(
            arena::BuildIndexHasher.hash_one(&machines[1].knowledge),
            shared_hash
        );
        assert_eq!(
            arena::BuildIndexHasher.hash_one(&machines[2].knowledge),
            shared_hash
        );

        // Shared Arc bodies deduplicated to the exact same wave-slab entry.
        match (&machines[1].knowledge.body, &machines[2].knowledge.body) {
            (
                KnowledgeBody::Packed {
                    slab: left_slab,
                    entry: left_entry,
                },
                KnowledgeBody::Packed {
                    slab: right_slab,
                    entry: right_entry,
                },
            ) => {
                assert!(Arc::ptr_eq(left_slab, right_slab));
                assert_eq!(left_entry, right_entry);
            }
            other => panic!("expected packed shared bodies, got {other:?}"),
        }

        // UnsharedPacked promotes to Packed in O(1) on `share_body()`.
        machines[0].knowledge.share_body();
        assert!(matches!(
            machines[0].knowledge.body,
            KnowledgeBody::Packed { .. }
        ));
        assert_eq!(
            machines[0].knowledge.contract_and_join_rows(),
            Some(&[] as &[KnowledgeRow])
        );
        let id2 = machines[0].knowledge.push(row2.clone());
        assert_eq!(id2.get(), 3);
        assert_eq!(machines[0].knowledge.get(id0), Some(&row0));
        assert_eq!(machines[0].knowledge.get(id1), Some(&row1));
        assert_eq!(machines[0].knowledge.get(id2), Some(&row2));

        // COW detach on packed shared body preserves sibling.
        let mut cloned = machines[0].knowledge.clone();
        cloned.get_mut(id0).unwrap().justification = Justification::EntryRequirement { clause: 99 };
        assert_eq!(
            cloned.get(id0).unwrap().justification,
            Justification::EntryRequirement { clause: 99 }
        );
        assert_eq!(
            machines[0].knowledge.get(id0).unwrap().justification,
            Justification::EntryRequirement { clause: 0 }
        );

        // Truncate removes only phase rows once shared.
        machines[0].knowledge.truncate(2);
        assert_eq!(machines[0].knowledge.len(), 2);
        assert!(machines[0].knowledge.phase.is_none());
        machines[0].knowledge.truncate(1);
        assert_eq!(machines[0].knowledge.len(), 2);
    }
}
