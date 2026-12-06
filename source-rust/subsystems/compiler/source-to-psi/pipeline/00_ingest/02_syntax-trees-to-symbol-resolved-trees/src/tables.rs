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

const INLINE_HANDLE_SET_LIMIT: usize = 16;
const MAX_SPARSE_HANDLE_SLOT: u32 = 1 << 24;

#[inline]
fn handle_key<T>(handle: arena::Handle<T>) -> (u32, u32) {
    (handle.arena_index(), handle.generation())
}

/// Flat set of arena handles keyed by slot index. Small sets stay inline without
/// allocating a slot directory; larger sets promote to a sparse slot table with
/// generation-collision overflow.
pub(crate) struct HandleSet<T> {
    items: Vec<arena::Handle<T>>,
    slots: Vec<u32>,
    overflow: Vec<arena::Handle<T>>,
}

impl<T> Default for HandleSet<T> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<T> HandleSet<T> {
    #[inline]
    pub(crate) const fn new() -> Self {
        Self {
            items: Vec::new(),
            slots: Vec::new(),
            overflow: Vec::new(),
        }
    }

    #[inline]
    pub(crate) fn contains(&self, handle: &arena::Handle<T>) -> bool {
        if self.slots.is_empty() {
            return self.items.contains(handle);
        }
        let index = handle.arena_index();
        if index < MAX_SPARSE_HANDLE_SLOT {
            let Some(&entry) = self.slots.get(index as usize) else {
                return false;
            };
            if entry == 0 {
                return false;
            }
            if self.items[(entry - 1) as usize] == *handle {
                return true;
            }
        }
        !self.overflow.is_empty() && self.overflow.contains(handle)
    }

    #[inline]
    pub(crate) fn insert(&mut self, handle: arena::Handle<T>) -> bool {
        if self.slots.is_empty() {
            if self.items.contains(&handle) {
                return false;
            }
            if self.items.len() < INLINE_HANDLE_SET_LIMIT {
                self.items.push(handle);
                return true;
            }
            self.promote(handle.arena_index());
        }
        self.insert_sparse(handle)
    }

    #[inline]
    pub(crate) fn iter(
        &self,
    ) -> std::iter::Chain<
        std::slice::Iter<'_, arena::Handle<T>>,
        std::slice::Iter<'_, arena::Handle<T>>,
    > {
        self.items.iter().chain(self.overflow.iter())
    }

    pub(crate) fn retain(&mut self, mut predicate: impl FnMut(&arena::Handle<T>) -> bool) {
        if self.slots.is_empty() {
            self.items.retain(predicate);
            return;
        }
        for handle in &self.items {
            let slot = handle.arena_index() as usize;
            if slot < self.slots.len() {
                self.slots[slot] = 0;
            }
        }
        let items = std::mem::take(&mut self.items);
        let overflow = std::mem::take(&mut self.overflow);
        for handle in items.into_iter().chain(overflow) {
            if predicate(&handle) {
                self.insert_sparse(handle);
            }
        }
    }

    #[cold]
    fn promote(&mut self, incoming_index: u32) {
        let mut max_slot =
            (incoming_index < MAX_SPARSE_HANDLE_SLOT).then_some(incoming_index as usize);
        for handle in &self.items {
            let index = handle.arena_index();
            if index < MAX_SPARSE_HANDLE_SLOT {
                let slot = index as usize;
                max_slot = Some(max_slot.map_or(slot, |current| current.max(slot)));
            }
        }
        self.slots.resize(max_slot.map_or(1, |slot| slot + 1), 0);
        let existing = std::mem::take(&mut self.items);
        self.items.reserve(existing.len() + 1);
        for handle in existing {
            self.insert_sparse(handle);
        }
    }

    #[inline]
    fn insert_sparse(&mut self, handle: arena::Handle<T>) -> bool {
        let index = handle.arena_index();
        if index >= MAX_SPARSE_HANDLE_SLOT {
            if self.overflow.contains(&handle) {
                return false;
            }
            self.overflow.push(handle);
            return true;
        }
        let slot = index as usize;
        if slot >= self.slots.len() {
            self.slots.resize(slot + 1, 0);
        }
        let entry = self.slots[slot];
        if entry == 0 {
            self.items.push(handle);
            self.slots[slot] = self.items.len() as u32;
            return true;
        }
        if self.items[(entry - 1) as usize] == handle {
            return false;
        }
        if self.overflow.contains(&handle) {
            return false;
        }
        self.overflow.push(handle);
        true
    }
}

impl<T> FromIterator<arena::Handle<T>> for HandleSet<T> {
    fn from_iter<I: IntoIterator<Item = arena::Handle<T>>>(iter: I) -> Self {
        let mut set = Self::new();
        for handle in iter {
            set.insert(handle);
        }
        set
    }
}

impl<T> IntoIterator for HandleSet<T> {
    type Item = arena::Handle<T>;
    type IntoIter = std::iter::Chain<
        std::vec::IntoIter<arena::Handle<T>>,
        std::vec::IntoIter<arena::Handle<T>>,
    >;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.items.into_iter().chain(self.overflow)
    }
}

impl<'a, T> IntoIterator for &'a HandleSet<T> {
    type Item = &'a arena::Handle<T>;
    type IntoIter = std::iter::Chain<
        std::slice::Iter<'a, arena::Handle<T>>,
        std::slice::Iter<'a, arena::Handle<T>>,
    >;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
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
        let position = match self
            .rows
            .binary_search_by_key(&target, |(candidate, _)| handle_key(*candidate))
        {
            Ok(position) => position,
            Err(position) => {
                self.rows.insert(position, (handle, V::default()));
                position
            }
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
        rows.sort_by_key(|(handle, _)| handle_key(*handle));
        let mut compacted: Vec<(arena::Handle<T>, V)> = Vec::with_capacity(rows.len());
        for (handle, value) in rows {
            if let Some(last) = compacted.last_mut()
                && last.0 == handle
            {
                last.1 = value;
            } else {
                compacted.push((handle, value));
            }
        }
        Self { rows: compacted }
    }
}
