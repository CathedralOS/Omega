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

#[inline]
fn handle_key<T>(handle: arena::Handle<T>) -> (u32, u32) {
    (handle.arena_index(), handle.generation())
}

/// Flat sorted map keyed by `(arena_index, generation)` handle coordinates.
pub(crate) struct HandleMap<T, V> {
    rows: Vec<(arena::Handle<T>, V)>,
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
        Self { rows: Vec::new() }
    }

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    #[inline]
    pub(crate) fn get(&self, handle: &arena::Handle<T>) -> Option<&V> {
        let target = handle_key(*handle);
        self.rows
            .binary_search_by_key(&target, |(candidate, _)| handle_key(*candidate))
            .ok()
            .map(|position| &self.rows[position].1)
    }

    #[inline]
    pub(crate) fn insert(&mut self, handle: arena::Handle<T>, value: V) -> Option<V> {
        let target = handle_key(handle);
        if let Some(last) = self.rows.last_mut() {
            let last_key = handle_key(last.0);
            if target > last_key {
                self.rows.push((handle, value));
                return None;
            }
            if target == last_key {
                return Some(std::mem::replace(&mut last.1, value));
            }
        } else {
            self.rows.push((handle, value));
            return None;
        }
        match self
            .rows
            .binary_search_by_key(&target, |(candidate, _)| handle_key(*candidate))
        {
            Ok(position) => Some(std::mem::replace(&mut self.rows[position].1, value)),
            Err(position) => {
                self.rows.insert(position, (handle, value));
                None
            }
        }
    }

    #[inline]
    pub(crate) fn entry_or_default(&mut self, handle: arena::Handle<T>) -> &mut V
    where
        V: Default,
    {
        let target = handle_key(handle);
        let at_tail = match self.rows.last() {
            None => Some(None),
            Some((last, _)) => match target.cmp(&handle_key(*last)) {
                std::cmp::Ordering::Greater => Some(None),
                std::cmp::Ordering::Equal => Some(Some(self.rows.len() - 1)),
                std::cmp::Ordering::Less => None,
            },
        };
        let position = match at_tail {
            Some(Some(last)) => last,
            Some(None) => {
                self.rows.push((handle, V::default()));
                self.rows.len() - 1
            }
            None => match self
                .rows
                .binary_search_by_key(&target, |(candidate, _)| handle_key(*candidate))
            {
                Ok(position) => position,
                Err(position) => {
                    self.rows.insert(position, (handle, V::default()));
                    position
                }
            },
        };
        &mut self.rows[position].1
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
        let mut rows: Vec<(arena::Handle<T>, V)> = iter.into_iter().collect();
        if rows.len() <= 1
            || rows
                .windows(2)
                .all(|pair| handle_key(pair[0].0) < handle_key(pair[1].0))
        {
            return Self { rows };
        }
        rows.sort_by_key(|(handle, _)| handle_key(*handle));
        let mut write = 0usize;
        for read in 0..rows.len() {
            if write > 0 && rows[write - 1].0 == rows[read].0 {
                rows.swap(write - 1, read);
            } else {
                if write != read {
                    rows.swap(write, read);
                }
                write += 1;
            }
        }
        rows.truncate(write);
        Self { rows }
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
}
