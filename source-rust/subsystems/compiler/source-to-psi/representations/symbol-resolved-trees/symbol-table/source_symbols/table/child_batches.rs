// Append-only linked child batches (`SupplementalChildren`) attached beneath
// frozen hierarchy nodes so later additions never copy or relocate original
// child spans.

use crate::source_symbols::storage::SymbolRows;
use crate::source_symbols::{Symbol, SymbolHandle};
use arena::{Handle, HandleSpan};
use std::sync::Arc;

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
struct ChildBatch {
    children: HandleSpan<Symbol>, // Contiguous slice of children appended in one batch.
    next: Handle<ChildBatch>,     // Next batch in the parent's chain, or invalid at the tail.
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
struct ChildChain {
    first: Handle<ChildBatch>, // Head of the parent's batch list; invalid iff `last` is invalid.
    last: Handle<ChildBatch>,  // Tail of the parent's batch list for O(1) append.
}

#[derive(Debug, Clone, Default, Eq)]
pub(super) struct SupplementalChildren {
    batches: SymbolRows<ChildBatch>,
    parents: Arc<Vec<ChildChain>>, // Indexed by `parent.arena_index()`.
}

impl PartialEq for SupplementalChildren {
    fn eq(&self, other: &Self) -> bool {
        self.batches.eq_shared(&other.batches)
            && (Arc::ptr_eq(&self.parents, &other.parents) || self.parents == other.parents)
    }
}

impl record_storage::Record for SupplementalChildren {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            self.batches.write(output)?;
            self.parents.write(output)
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let batches = SymbolRows::<ChildBatch>::read(input)?;
            let parents = Arc::<Vec<ChildChain>>::read(input)?;

            // Restored links must not turn missing declarations into empty
            // lookup results, loop forever, or append through the dummy row.
            // Every retained batch belongs to exactly one terminating chain
            // whose recorded tail is its final batch. Zero denotes no chain.
            input.allocate(batches.len())?;
            let mut visited = vec![false; batches.len()];
            let mut visited_count = 0;
            for chain in parents.iter() {
                if chain.first.is_valid() != chain.last.is_valid() {
                    return Err(input.error("supplemental child chain has only one endpoint"));
                }
                let mut current = chain.first;
                let mut tail = Handle::invalid();
                while current.is_valid() {
                    let batch = batches.try_get(current).ok_or_else(|| {
                        input.error("supplemental child batch link does not name live storage")
                    })?;
                    let position = current.arena_index() as usize - 1;
                    if visited[position] {
                        return Err(input.error(
                            "supplemental child batch is cyclic or belongs to multiple chains",
                        ));
                    }
                    visited[position] = true;
                    visited_count += 1;
                    tail = current;
                    current = batch.next;
                }
                if tail != chain.last && chain.last.is_valid() {
                    return Err(
                        input.error("supplemental child chain tail does not match its links")
                    );
                }
            }
            if visited_count != batches.len() {
                return Err(input.error("supplemental child batch has no owning chain"));
            }
            Ok(Self { batches, parents })
        })
    }
}

impl SupplementalChildren {
    pub(super) fn append(&mut self, parent: SymbolHandle, children: HandleSpan<Symbol>) {
        if children.is_empty() {
            return;
        }
        let parent_index = parent.arena_index() as usize;
        if self.parents.len() <= parent_index {
            Arc::make_mut(&mut self.parents).resize(parent_index + 1, ChildChain::default());
        }
        let next = self.batches.insert(ChildBatch {
            children,
            next: Handle::invalid(),
        });
        let chain = &mut Arc::make_mut(&mut self.parents)[parent_index];
        if chain.last.is_valid() {
            self.batches.get_mut(chain.last).next = next;
        } else {
            chain.first = next;
        }
        chain.last = next;
    }

    pub(super) fn children(&self, parent: SymbolHandle) -> SupplementalChildHandles<'_> {
        SupplementalChildHandles {
            batches: &self.batches,
            next_batch: self
                .parents
                .get(parent.arena_index() as usize)
                .map(|chain| chain.first)
                .unwrap_or_default(),
            children: HandleSpan::empty(),
        }
    }
}

pub(super) struct SupplementalChildHandles<'table> {
    batches: &'table SymbolRows<ChildBatch>,
    next_batch: Handle<ChildBatch>,
    children: HandleSpan<Symbol>,
}

impl Iterator for SupplementalChildHandles<'_> {
    type Item = SymbolHandle;

    fn next(&mut self) -> Option<Self::Item> {
        self.nth(0)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let current = self.children.len();
        if self.next_batch.is_valid() {
            (current, None)
        } else {
            (current, Some(current))
        }
    }

    fn nth(&mut self, mut ordinal: usize) -> Option<Self::Item> {
        loop {
            if ordinal < self.children.len() {
                let selected = self.children.handle_at(ordinal as u32);
                self.children = self.children.suffix(ordinal as u32 + 1);
                return Some(selected);
            }
            ordinal -= self.children.len();
            self.children = HandleSpan::empty();
            if !self.next_batch.is_valid() {
                return None;
            }
            let batch = self.batches.get(self.next_batch);
            self.next_batch = batch.next;
            self.children = batch.children;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_symbols::{SymbolKind, SymbolNameRef, SymbolTable, SymbolTableBuilder};
    use record_storage::{RecordLimits, decode, encode};

    fn table_with_batches() -> SymbolTable {
        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let original = builder.insert_children(
            root,
            [(SymbolKind::Data, SymbolNameRef::Static("original"))],
        );
        let mut table = builder.finish();
        for name in ["first", "second"] {
            table.append_children(root, [(SymbolKind::Data, SymbolNameRef::Static(name))]);
        }
        table.append_children(
            original.start(),
            [(SymbolKind::Field, SymbolNameRef::Static("nested"))],
        );
        table
    }

    fn restore(table: &SymbolTable) -> Result<SymbolTable, record_storage::RecordError> {
        let limits = RecordLimits::default();
        decode(&encode(table, limits).expect("encode candidate"), limits)
    }

    fn root_chain(table: &SymbolTable) -> ChildChain {
        table.supplemental_children.parents[table.root().arena_index() as usize]
    }

    #[test]
    fn supplemental_storage_preserves_lookup_and_append() {
        let original = table_with_batches();
        let table = original.clone();
        let mut restored = restore(&table).expect("valid child chains");
        assert_eq!(restored, original);
        restored.append_children(
            restored.root(),
            [(SymbolKind::Data, SymbolNameRef::Static("third"))],
        );
        let names = restored
            .child_handles(restored.root())
            .expect("root children")
            .map(|child| restored.name(child).to_owned())
            .collect::<Vec<_>>();
        assert_eq!(names, ["original", "first", "second", "third"]);
        assert!(restore(&restored).is_ok());
        assert!(restore(&SymbolTable::default()).is_ok());
    }

    #[test]
    fn supplemental_storage_rejects_missing_batch_links() {
        for broken in [Handle::from_parts(2, 9), Handle::from_parts(99, 1)] {
            let mut table = table_with_batches();
            let first = root_chain(&table).first;
            table.supplemental_children.batches.get_mut(first).next = broken;
            let error = restore(&table).expect_err("stale or out-of-range batch");
            assert!(
                error
                    .reason
                    .contains("batch link does not name live storage")
            );
        }
    }

    #[test]
    fn supplemental_storage_rejects_cycles_and_shared_chains() {
        let mut cyclic = table_with_batches();
        let chain = root_chain(&cyclic);
        cyclic
            .supplemental_children
            .batches
            .get_mut(chain.last)
            .next = chain.first;
        let error = restore(&cyclic).expect_err("cyclic chain");
        assert!(
            error
                .reason
                .contains("cyclic or belongs to multiple chains")
        );

        let mut shared = table_with_batches();
        let chain = root_chain(&shared);
        Arc::make_mut(&mut shared.supplemental_children.parents).push(chain);
        let error = restore(&shared).expect_err("shared chain");
        assert!(
            error
                .reason
                .contains("cyclic or belongs to multiple chains")
        );
    }

    #[test]
    fn supplemental_storage_rejects_inexact_tails() {
        for tail in [
            Handle::invalid(),
            Handle::from_parts(1, 1),
            Handle::from_parts(2, 9),
        ] {
            let mut table = table_with_batches();
            let parent = table.root().arena_index() as usize;
            Arc::make_mut(&mut table.supplemental_children.parents)[parent].last = tail;
            let error = restore(&table).expect_err("missing, early or stale tail");
            assert!(
                error.reason.contains("only one endpoint")
                    || error.reason.contains("tail does not match")
            );
        }
    }

    #[test]
    fn supplemental_storage_rejects_unowned_batches() {
        let mut table = table_with_batches();
        let parent = table.root().arena_index() as usize;
        Arc::make_mut(&mut table.supplemental_children.parents)[parent] = ChildChain::default();
        let error = restore(&table).expect_err("unowned batch storage");
        assert!(error.reason.contains("batch has no owning chain"));
    }

    #[test]
    fn supplemental_storage_charges_chain_validation_scratch() {
        #[derive(record_storage::Record)]
        struct UncheckedChildren {
            batches: SymbolRows<ChildBatch>,
            parents: Arc<Vec<ChildChain>>,
        }
        let children = table_with_batches().supplemental_children;
        let bytes = encode(&children, RecordLimits::default()).unwrap();
        let prior_shape = UncheckedChildren {
            batches: children.batches.clone(),
            parents: children.parents.clone(),
        };
        assert_eq!(
            bytes,
            encode(&prior_shape, RecordLimits::default()).unwrap()
        );
        let mut low = 0;
        let mut high = RecordLimits::default().allocation;
        while low < high {
            let middle = low + (high - low) / 2;
            let limits = RecordLimits {
                allocation: middle,
                ..Default::default()
            };
            if decode::<UncheckedChildren>(&bytes, limits).is_ok() {
                high = middle;
            } else {
                low = middle + 1;
            }
        }
        let scratch = children.batches.len();
        let tight = RecordLimits {
            allocation: low + scratch - 1,
            ..Default::default()
        };
        let error = decode::<SupplementalChildren>(&bytes, tight).unwrap_err();
        assert!(error.reason.contains("allocation limit"));
        let exact = RecordLimits {
            allocation: low + scratch,
            ..Default::default()
        };
        assert_eq!(
            decode::<SupplementalChildren>(&bytes, exact).unwrap(),
            children
        );
    }
}
