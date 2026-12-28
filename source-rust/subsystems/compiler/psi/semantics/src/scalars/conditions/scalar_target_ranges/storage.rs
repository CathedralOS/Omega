// Traces loaded scalar values back through borrowed-storage writes and whole-aggregate copies for `scalar_target_ranges`.

use std::cell::{OnceCell, RefCell};

use semantic_vocabulary::{ScalarTerm, ScalarType, ValueId};
use terminal_psi::TerminalMachine;

use crate::descriptor_lifetimes::{DescriptorLocation, DescriptorPosition};
use crate::descriptor_results::{
    DescriptorAnalysis, DescriptorSlotKind, ResidentValueCapture, TerminalScalarCaptures,
    projected_stored_sources_in, terminal_resident_value_transfers,
};
use crate::descriptors::row_source::DescriptorRowSource;
use crate::module_analyses::DescriptorRows;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Stored {
    Scalar(DescriptorPosition, ScalarTerm),
    Copy(DescriptorPosition, DescriptorLocation),
}

fn hash_write_position(at: DescriptorPosition) -> u64 {
    use std::hash::BuildHasher as _;
    arena::BuildIndexHasher.hash_one(at)
}

#[derive(Default)]
struct StorageWriteTable {
    entries: arena::InlineProbeTable<(DescriptorPosition, Vec<(DescriptorLocation, Stored)>)>,
}

impl StorageWriteTable {
    fn with_capacity(capacity: usize) -> Self {
        Self {
            entries: arena::InlineProbeTable::with_capacity(capacity),
        }
    }

    fn get(&self, at: DescriptorPosition) -> Option<&[(DescriptorLocation, Stored)]> {
        let hash = hash_write_position(at);
        self.entries
            .get(hash, |(entry_at, _)| *entry_at == at)
            .map(|(_, rows)| rows.as_slice())
    }

    fn extend_at(
        &mut self,
        at: DescriptorPosition,
        rows: impl IntoIterator<Item = (DescriptorLocation, Stored)>,
    ) {
        let hash = hash_write_position(at);
        if let Some((_, existing)) = self.entries.get_mut(hash, |(entry_at, _)| *entry_at == at) {
            existing.extend(rows);
        } else {
            let _ = self
                .entries
                .push_unchecked(hash, (at, rows.into_iter().collect()));
        }
    }
}

fn hash_visited_read(at: DescriptorPosition, location: &DescriptorLocation) -> u64 {
    use std::hash::BuildHasher as _;
    arena::BuildIndexHasher.hash_one((at, location))
}

#[derive(Default)]
struct VisitedReadSet {
    entries: arena::InlineProbeTable<(DescriptorPosition, DescriptorLocation)>,
}

impl VisitedReadSet {
    fn len(&self) -> usize {
        self.entries.len()
    }

    fn insert(&mut self, at: DescriptorPosition, location: DescriptorLocation) -> bool {
        let hash = hash_visited_read(at, &location);
        if self.entries.contains(hash, |(entry_at, entry_loc)| {
            *entry_at == at && *entry_loc == location
        }) {
            return false;
        }
        let _ = self.entries.push_unchecked(hash, (at, location));
        true
    }
}

pub(super) struct StorageValues<'r> {
    graph: DescriptorRows<'r>,
    writes: StorageWriteTable,
}

impl<'r> StorageValues<'r> {
    pub(super) fn new(
        rows: &'r DescriptorRowSource<'_, '_>,
        machine: &TerminalMachine,
    ) -> Option<Self> {
        let scalar_writes = TerminalScalarCaptures::new_indexed(rows.type_index(), machine)
            .ok()?
            .writes;
        // Copies can only forward an existing scalar write. Without one,
        // every source walk ends in None, even through a cycle of copies.
        if !scalar_writes
            .iter()
            .any(|(_, write)| write.as_ref().is_ok_and(|values| !values.is_empty()))
        {
            return None;
        }
        let graph = rows
            .closure(DescriptorSlotKind::BorrowedStorage, [machine.id])
            .ok()?;
        let row = graph.machine(machine.id)?;
        let mut writes = StorageWriteTable::with_capacity(scalar_writes.len());
        for (at, captured) in scalar_writes {
            if let Ok(values) = captured {
                writes.extend_at(
                    at,
                    values
                        .into_iter()
                        .map(|(place, term)| (place, Stored::Scalar(at, term))),
                );
            }
        }
        for (at, captured) in terminal_resident_value_transfers(machine, row).ok()? {
            if let ResidentValueCapture::Complete(values) = captured {
                writes.extend_at(
                    at,
                    values
                        .into_iter()
                        .map(|value| (value.destination, Stored::Copy(at, value.source))),
                );
            }
        }
        Some(Self { graph, writes })
    }
}

// Each pass owns the rows separately so the analysis can borrow them for
// every read of this machine. Only descriptor states are shared. Each read
// still starts at its own cut with a fresh path set and traversal budget.
pub(super) struct StorageQueries<'rows> {
    values: &'rows OnceCell<Option<StorageValues<'rows>>>,
    analysis: OnceCell<RefCell<DescriptorAnalysis<'rows>>>,
}

impl<'rows> StorageQueries<'rows> {
    pub(super) fn new(values: &'rows OnceCell<Option<StorageValues<'rows>>>) -> Self {
        Self {
            values,
            analysis: OnceCell::new(),
        }
    }

    pub(super) fn sources(
        &self,
        rows: &'rows DescriptorRowSource<'_, '_>,
        machine: &TerminalMachine,
        at: DescriptorPosition,
        value: ValueId,
        value_type: ScalarType,
    ) -> Option<Vec<(DescriptorPosition, ScalarTerm)>> {
        let storage = self
            .values
            .get_or_init(|| StorageValues::new(rows, machine))
            .as_ref()?;
        let row = storage.graph.machine(machine.id)?;
        let mut reads = row
            .scalar_payload_reads
            .get(&at)?
            .iter()
            .filter(|(_, term)| *term == ScalarTerm::value(value, value_type));
        let (location, _) = reads.next()?;
        if reads.next().is_some() {
            return None;
        }
        let types = &rows.module().types.structural_types;
        let mut analysis = self
            .analysis
            .get_or_init(|| {
                let inner = if let Ok(analyses) = rows.analyses() {
                    analyses.analysis(
                        crate::descriptor_results::DescriptorSlotKind::BorrowedStorage,
                        &storage.graph,
                    )
                } else {
                    DescriptorAnalysis::with_borrowed_storage_slots_indexed(
                        types,
                        rows.type_index(),
                        &storage.graph,
                    )
                };
                RefCell::new(inner)
            })
            .borrow_mut();
        let mut pending = vec![(at, location.clone())];
        let mut visited = VisitedReadSet::default();
        let mut values = Vec::new();
        while let Some((at, location)) = pending.pop() {
            if !visited.insert(at, location.clone()) {
                // A loop-carried storage value needs an inductive proof.
                return None;
            }
            if visited.len() > 64 {
                return None;
            }
            let sources = projected_stored_sources_in(
                types,
                &storage.graph,
                &mut analysis,
                machine.id,
                at,
                &location,
                |at| {
                    storage
                        .writes
                        .get(at)
                        .map(<[_]>::to_vec)
                        .unwrap_or_default()
                },
                |source, suffix| match source {
                    Stored::Copy(at, mut from) => {
                        from.path.extend_from_slice(suffix);
                        Some(Stored::Copy(at, from))
                    }
                    Stored::Scalar(..) if suffix.is_empty() => Some(source),
                    _ => None,
                },
            )?;
            for source in sources {
                match source {
                    Stored::Scalar(at, term) => values.push((at, term)),
                    Stored::Copy(at, from) => pending.push((at, from)),
                }
            }
        }
        if values.len() > 1 {
            if !values.is_sorted() {
                values.sort_unstable();
            }
            values.dedup();
        }
        (!values.is_empty()).then_some(values)
    }
}

#[cfg(test)]
mod tests {
    use super::{StorageWriteTable, Stored, VisitedReadSet};
    use crate::descriptor_lifetimes::DescriptorLocation;
    use semantic_vocabulary::{BlockId, PlaceId};

    #[test]
    fn storage_write_table_promotes_and_extends_entries() {
        let mut writes = StorageWriteTable::with_capacity(0);
        for step in (1..=36u32).rev() {
            let at = (BlockId::new(u64::from(step)).unwrap(), step);
            let loc = DescriptorLocation::whole(PlaceId::new(u64::from(step)).unwrap());
            writes.extend_at(at, [(loc.clone(), Stored::Copy(at, loc))]);
        }
        assert!(writes.entries.is_promoted());
        let repeat_at = (BlockId::new(5).unwrap(), 5);
        let extra = DescriptorLocation::whole(PlaceId::new(500).unwrap());
        writes.extend_at(repeat_at, [(extra.clone(), Stored::Copy(repeat_at, extra))]);
        assert_eq!(writes.get(repeat_at).map(<[_]>::len), Some(2));
        assert!(writes.get((BlockId::new(999).unwrap(), 0)).is_none());
    }

    #[test]
    fn visited_read_set_promotes_and_detects_cycles() {
        let mut visited = VisitedReadSet::default();
        for step in (1..=40u32).rev() {
            let at = (BlockId::new(u64::from(step)).unwrap(), step * 3);
            let loc = DescriptorLocation::whole(PlaceId::new(u64::from(step)).unwrap());
            assert!(visited.insert(at, loc.clone()));
            assert!(!visited.insert(at, loc));
        }
        assert!(visited.entries.is_promoted());
        assert_eq!(visited.len(), 40);
        let existing_at = (BlockId::new(1).unwrap(), 3);
        let existing_loc = DescriptorLocation::whole(PlaceId::new(1).unwrap());
        assert!(!visited.insert(existing_at, existing_loc));
    }
}
