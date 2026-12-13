/*
    Read views onto the carrier's table storages.

    `program.tables.bodies.expressions` is four links deep, so every read of a
    body expression — and every read of its statements — is emitted vertically
    with each link on its own line. These free functions name the table they
    return: one call root and one link stay on the site's line.

    They are free functions and not methods for that reason alone. A method
    would keep the receiver a field chain, which `rustfmt` measures against
    `chain_width` and splits; a call root is measured against `max_width` and
    keeps the short chain inline.

    These are read views. A `&mut` table method — `insert`, `expression_mut`,
    `set_source_span`, `attach_authored_selection_occurrences`, … — cannot go
    through one, so write sites keep the raw field.
*/

use crate::source_resolved::SymbolResolvedDeclarationStorage;
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_resolved::expression::ExpressionTable;
use crate::source_resolved::statement::StatementTable;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::ExpressionTable as SyntaxExpressionTable;
use syntax_trees::item::ItemTable;
use syntax_trees::types::TypeReferenceTable;

/* The expressions of every resolved body. */
pub(crate) fn body_expressions(program: &SymbolResolvedTrees) -> &ExpressionTable {
    &program.tables.bodies.expressions
}

/* The statements of every resolved body. */
pub(crate) fn body_statements(program: &SymbolResolvedTrees) -> &StatementTable {
    &program.tables.bodies.statements
}

/* The type references a syntax forest parses. */
pub(crate) fn syntax_type_references(syntax: &SyntaxTrees) -> &TypeReferenceTable {
    &syntax.tables.type_references
}

/* The items a syntax forest parses. */
pub(crate) fn syntax_items(syntax: &SyntaxTrees) -> &ItemTable {
    &syntax.tables.items
}

/* The declarations a resolved forest owns. */
pub(crate) fn resolved_declarations(
    program: &SymbolResolvedTrees,
) -> &SymbolResolvedDeclarationStorage {
    &program.tables.declarations
}

/* The expressions a syntax forest parses. */
pub(crate) fn syntax_expressions(syntax: &SyntaxTrees) -> &SyntaxExpressionTable {
    &syntax.tables.expressions
}

pub(crate) use arena::HandleSet;

const HANDLE_MAP_INLINE_LIMIT: usize = 16;

#[inline]
fn handle_key<T>(handle: arena::Handle<T>) -> (u32, u32) {
    (handle.arena_index(), handle.generation())
}

#[inline]
fn handle_key_hash<T>(handle: arena::Handle<T>) -> u64 {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one(handle_key(handle))
}

/// Flat inline-16-to-open-addressed map keyed by `(arena_index, generation)` handle coordinates.
pub(crate) struct HandleMap<T, V> {
    rows: Vec<(arena::Handle<T>, V)>,
    slots: Option<Box<[Option<usize>]>>,
}

impl<T, V> Default for HandleMap<T, V> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<T, V> HandleMap<T, V> {
    #[inline]
    pub(crate) const fn new() -> Self {
        Self {
            rows: Vec::new(),
            slots: None,
        }
    }

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    #[inline]
    fn find_row_position(&self, handle: arena::Handle<T>) -> Option<usize> {
        if let Some(slots) = &self.slots {
            let mask = slots.len() - 1;
            let mut slot_position = (handle_key_hash(handle) as usize) & mask;
            loop {
                let row_position = slots[slot_position]?;
                if self.rows[row_position].0 == handle {
                    return Some(row_position);
                }
                slot_position = (slot_position + 1) & mask;
            }
        } else {
            self.rows
                .iter()
                .position(|(candidate, _)| *candidate == handle)
        }
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![None; slot_count].into_boxed_slice();
        let mask = slot_count - 1;
        for (row_position, (candidate, _)) in self.rows.iter().enumerate() {
            let mut slot_position = (handle_key_hash(*candidate) as usize) & mask;
            while slots[slot_position].is_some() {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = Some(row_position);
        }
        self.slots = Some(slots);
    }

    fn index_new_row(&mut self, row_position: usize) {
        if let Some(slots) = &mut self.slots {
            if self.rows.len() * 2 >= slots.len() {
                let next_slot_count = slots.len() * 2;
                self.rebuild_slots(next_slot_count);
                return;
            }
            let mask = slots.len() - 1;
            let mut slot_position = (handle_key_hash(self.rows[row_position].0) as usize) & mask;
            while slots[slot_position].is_some() {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = Some(row_position);
        } else if self.rows.len() > HANDLE_MAP_INLINE_LIMIT {
            let initial_slot_count = (self.rows.len() * 2).next_power_of_two().max(64);
            self.rebuild_slots(initial_slot_count);
        }
    }

    #[inline]
    pub(crate) fn get(&self, handle: &arena::Handle<T>) -> Option<&V> {
        let row_position = self.find_row_position(*handle)?;
        Some(&self.rows[row_position].1)
    }

    #[inline]
    pub(crate) fn insert(&mut self, handle: arena::Handle<T>, value: V) -> Option<V> {
        if let Some(row_position) = self.find_row_position(handle) {
            return Some(std::mem::replace(&mut self.rows[row_position].1, value));
        }
        let row_position = self.rows.len();
        self.rows.push((handle, value));
        self.index_new_row(row_position);
        None
    }

    #[inline]
    pub(crate) fn entry_or_default(&mut self, handle: arena::Handle<T>) -> &mut V
    where
        V: Default,
    {
        let row_position = if let Some(existing_position) = self.find_row_position(handle) {
            existing_position
        } else {
            let next_position = self.rows.len();
            self.rows.push((handle, V::default()));
            self.index_new_row(next_position);
            next_position
        };
        &mut self.rows[row_position].1
    }
}

impl<T, V> std::ops::Index<&arena::Handle<T>> for HandleMap<T, V> {
    type Output = V;

    fn index(&self, handle: &arena::Handle<T>) -> &Self::Output {
        self.get(handle).expect("handle absent from HandleMap")
    }
}

impl<T, V> FromIterator<(arena::Handle<T>, V)> for HandleMap<T, V> {
    fn from_iter<I: IntoIterator<Item = (arena::Handle<T>, V)>>(iter: I) -> Self {
        let iter = iter.into_iter();
        let (lower_bound, _) = iter.size_hint();
        let mut map = Self {
            rows: Vec::with_capacity(lower_bound),
            slots: None,
        };
        for (handle, value) in iter {
            map.insert(handle, value);
        }
        map
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn handle_map_tail_fast_path_and_in_place_compaction_keep_last_value() {
        let h = |idx, generation| arena::Handle::<()>::from_parts(idx, generation);
        let mut map = HandleMap::new();
        assert_eq!(map.insert(h(1, 1), 10), None);
        assert_eq!(map.insert(h(3, 1), 30), None);
        assert_eq!(map.insert(h(3, 1), 31), Some(30));
        assert_eq!(map.insert(h(2, 1), 20), None);
        assert_eq!(map.get(&h(1, 1)), Some(&10));
        assert_eq!(map.get(&h(2, 1)), Some(&20));
        assert_eq!(map.get(&h(3, 1)), Some(&31));
        *map.entry_or_default(h(4, 1)) = 40;
        *map.entry_or_default(h(4, 1)) = 41;
        assert_eq!(map.get(&h(4, 1)), Some(&41));

        let compacted: HandleMap<(), u64> =
            [(h(3, 1), 100), (h(1, 1), 10), (h(3, 1), 200), (h(1, 1), 11)]
                .into_iter()
                .collect();
        assert_eq!(compacted.get(&h(1, 1)), Some(&11));
        assert_eq!(compacted.get(&h(3, 1)), Some(&200));
        assert_eq!(compacted.get(&h(2, 1)), None);
    }

    #[test]
    fn handle_map_promotes_to_open_table_past_inline_threshold() {
        let h = |idx, generation| arena::Handle::<()>::from_parts(idx, generation);
        let mut map = HandleMap::new();
        for idx in (0u32..40u32).rev() {
            assert_eq!(map.insert(h(idx, 1), u64::from(idx) * 10), None);
        }
        assert!(map.slots.is_some());
        for idx in 0u32..40u32 {
            assert_eq!(map.get(&h(idx, 1)), Some(&(u64::from(idx) * 10)));
            assert_eq!(map.get(&h(idx, 2)), None);
        }
        assert_eq!(map.insert(h(7, 1), 777), Some(70));
        assert_eq!(map.insert(h(7, 2), 778), None);
        *map.entry_or_default(h(50, 3)) = 503;
        *map.entry_or_default(h(7, 1)) = 779;
        assert_eq!(map.get(&h(7, 1)), Some(&779));
        assert_eq!(map.get(&h(7, 2)), Some(&778));
        assert_eq!(map.get(&h(50, 3)), Some(&503));

        let collected: HandleMap<(), u64> = (0u32..25u32)
            .map(|idx| (h(idx, 1), u64::from(idx)))
            .chain((0u32..25u32).map(|idx| (h(idx, 1), u64::from(idx) + 1000)))
            .collect();
        assert!(collected.slots.is_some());
        for idx in 0u32..25u32 {
            assert_eq!(collected.get(&h(idx, 1)), Some(&(u64::from(idx) + 1000)));
        }
    }
}
