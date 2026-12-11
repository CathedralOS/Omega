use super::spelled_declarations::{insert_handle_ordered, remove_handle_ordered, roster_offset};
use crate::source_state::{mathematical, proposition, trait_definition};
use arena::{Arena, Handle, HandleKeyMap, HandleSpan, RootedArena};
use std::ops::{Deref, DerefMut};
use std::sync::Arc;
use symbols::SymbolHandle;

/// A declaration row stored in a [`SymbolDeclarationTable`] that exposes its
/// primary declaration symbol for O(1) lookup by symbol handle.
pub trait SymbolKeyed {
    fn declaration_symbol(&self) -> SymbolHandle;
}

impl SymbolKeyed for trait_definition::Conformance {
    fn declaration_symbol(&self) -> SymbolHandle {
        self.symbol
    }
}

impl SymbolKeyed for proposition::PropositionDefinition {
    fn declaration_symbol(&self) -> SymbolHandle {
        self.symbol
    }
}

impl SymbolKeyed for mathematical::MathematicalDefinition {
    fn declaration_symbol(&self) -> SymbolHandle {
        self.symbol
    }
}

/// Rooted declaration arena accompanied by a copy-on-write `SymbolHandle`
/// index so `*_by_symbol` queries stay O(1) instead of scanning every row.
#[derive(Clone)]
pub struct SymbolDeclarationTable<T: SymbolKeyed> {
    arena: RootedArena<T>,
    by_symbol: Arc<HandleKeyMap<SymbolHandle, Vec<Handle<T>>>>,
}

impl<T: SymbolKeyed + Default> Default for SymbolDeclarationTable<T> {
    fn default() -> Self {
        Self::from_rooted_arena(RootedArena::default())
    }
}

impl<T: SymbolKeyed> From<Arena<T>> for SymbolDeclarationTable<T> {
    fn from(arena: Arena<T>) -> Self {
        Self::from_rooted_arena(arena.into())
    }
}

impl<T: SymbolKeyed> From<RootedArena<T>> for SymbolDeclarationTable<T> {
    fn from(arena: RootedArena<T>) -> Self {
        Self::from_rooted_arena(arena)
    }
}

impl<T: SymbolKeyed + PartialEq> PartialEq for SymbolDeclarationTable<T> {
    fn eq(&self, other: &Self) -> bool {
        self.arena == other.arena
    }
}

impl<T: SymbolKeyed + Eq> Eq for SymbolDeclarationTable<T> {}

impl<T: SymbolKeyed + std::fmt::Debug> std::fmt::Debug for SymbolDeclarationTable<T> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.arena, formatter)
    }
}

impl<T: SymbolKeyed> Deref for SymbolDeclarationTable<T> {
    type Target = RootedArena<T>;

    fn deref(&self) -> &Self::Target {
        &self.arena
    }
}

impl<T: SymbolKeyed + record_storage::Record> record_storage::Record for SymbolDeclarationTable<T> {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        record_storage::Record::write(&self.arena, output)
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        <RootedArena<T> as record_storage::Record>::read(input).map(Self::from_rooted_arena)
    }
}

/// Mutable handle guard for a row in [`SymbolDeclarationTable`]. Reindexes
/// `by_symbol` on drop only if the row's declaration symbol changed.
pub struct SymbolDeclarationMut<'a, T: SymbolKeyed> {
    table: &'a mut SymbolDeclarationTable<T>,
    handle: Handle<T>,
    old_symbol: SymbolHandle,
}

impl<T: SymbolKeyed> Deref for SymbolDeclarationMut<'_, T> {
    type Target = T;

    fn deref(&self) -> &Self::Target {
        self.table.arena.get(self.handle)
    }
}

impl<T: SymbolKeyed + Clone> DerefMut for SymbolDeclarationMut<'_, T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.table.arena.get_mut(self.handle)
    }
}

impl<T: SymbolKeyed> Drop for SymbolDeclarationMut<'_, T> {
    fn drop(&mut self) {
        let new_symbol = self.table.arena.get(self.handle).declaration_symbol();
        if self.old_symbol != new_symbol {
            self.table
                .reindex_symbol_change(self.handle, self.old_symbol, new_symbol);
        }
    }
}

impl<T: SymbolKeyed> SymbolDeclarationTable<T> {
    pub fn reserve(&mut self, additional: usize) {
        if additional == 0 {
            return;
        }
        self.arena.reserve(additional);
        Arc::make_mut(&mut self.by_symbol).reserve(additional);
    }

    pub fn from_rooted_arena(arena: RootedArena<T>) -> Self {
        let mut by_symbol: HandleKeyMap<SymbolHandle, Vec<Handle<T>>> = HandleKeyMap::default();
        if !arena.is_empty() {
            by_symbol.reserve(arena.len());
        }
        for (handle, row) in arena.iter() {
            let symbol = row.declaration_symbol();
            if symbol.is_valid() {
                by_symbol.entry(symbol).or_default().push(handle);
            }
        }
        Self {
            arena,
            by_symbol: Arc::new(by_symbol),
        }
    }

    pub fn insert(&mut self, value: T) -> Handle<T> {
        let handle = self.arena.insert(value);
        self.record_handle(handle);
        handle
    }

    pub fn insert_many(&mut self, values: impl IntoIterator<Item = T>) -> HandleSpan<T> {
        let span = self.arena.insert_many(values);
        self.record_span(span);
        span
    }

    pub fn append_to_span(&mut self, span: &mut HandleSpan<T>, value: T) -> Handle<T>
    where
        T: Clone,
    {
        let before_len = self.arena.len();
        let handle = self.arena.append_to_span(span, value);
        let added = self.arena.len().saturating_sub(before_len);
        if added == 1 {
            self.record_handle(handle);
        } else if added > 1 {
            self.record_span(*span);
        }
        handle
    }

    pub fn project(&mut self, span: HandleSpan<T>, keep: impl FnMut(&T) -> bool) -> HandleSpan<T>
    where
        T: Clone,
    {
        let before_len = self.arena.len();
        let projected = self.arena.project(span, keep);
        if self.arena.len() > before_len {
            self.record_span(projected);
        }
        projected
    }

    pub fn get_mut(&mut self, handle: Handle<T>) -> SymbolDeclarationMut<'_, T> {
        let old_symbol = self.arena.get(handle).declaration_symbol();
        SymbolDeclarationMut {
            table: self,
            handle,
            old_symbol,
        }
    }

    pub(crate) fn first_position_for_symbol(
        &self,
        roster: HandleSpan<T>,
        symbol: SymbolHandle,
    ) -> Option<usize> {
        if !symbol.is_valid() {
            return None;
        }
        let live_len = self.arena.span_or_empty(roster).len() as u32;
        if live_len == 0 {
            return None;
        }
        self.by_symbol
            .get(&symbol)?
            .iter()
            .find_map(|&handle| roster_offset(roster, live_len, handle))
            .map(|position| position as usize)
    }

    fn record_handle(&mut self, handle: Handle<T>) {
        let symbol = self.arena.get(handle).declaration_symbol();
        if symbol.is_valid() {
            insert_handle_ordered(
                Arc::make_mut(&mut self.by_symbol)
                    .entry(symbol)
                    .or_default(),
                handle,
            );
        }
    }

    fn record_span(&mut self, span: HandleSpan<T>) {
        if span.is_empty() {
            return;
        }
        for (offset, row) in self.arena.span_or_empty(span).iter().enumerate() {
            let symbol = row.declaration_symbol();
            if symbol.is_valid() {
                insert_handle_ordered(
                    Arc::make_mut(&mut self.by_symbol)
                        .entry(symbol)
                        .or_default(),
                    span.handle_at(offset as u32),
                );
            }
        }
    }

    fn reindex_symbol_change(
        &mut self,
        handle: Handle<T>,
        old_symbol: SymbolHandle,
        new_symbol: SymbolHandle,
    ) {
        let map = Arc::make_mut(&mut self.by_symbol);
        if old_symbol.is_valid()
            && let Some(rows) = map.get_mut(&old_symbol)
        {
            remove_handle_ordered(rows, handle);
            if rows.is_empty() {
                map.remove(&old_symbol);
            }
        }
        if new_symbol.is_valid() {
            insert_handle_ordered(map.entry(new_symbol).or_default(), handle);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::trait_definition::Conformance;

    fn conformance(symbol: SymbolHandle) -> Conformance {
        Conformance {
            symbol,
            ..Default::default()
        }
    }

    #[test]
    fn symbol_declaration_table_indexes_and_reindexes_on_mutation() {
        let first = SymbolHandle::from_parts(10, 1);
        let second = SymbolHandle::from_parts(20, 1);
        let moved = SymbolHandle::from_parts(30, 1);
        let mut table = SymbolDeclarationTable::default();
        let mut roster = HandleSpan::empty();
        let h0 = table.append_to_span(&mut roster, conformance(first));
        let _h1 = table.append_to_span(&mut roster, conformance(second));

        assert_eq!(table.first_position_for_symbol(roster, first), Some(0));
        assert_eq!(table.first_position_for_symbol(roster, second), Some(1));
        assert_eq!(
            table.first_position_for_symbol(roster, SymbolHandle::invalid()),
            None
        );

        table.get_mut(h0).symbol = moved;
        assert_eq!(table.first_position_for_symbol(roster, first), None);
        assert_eq!(table.first_position_for_symbol(roster, moved), Some(0));
        assert_eq!(table.first_position_for_symbol(roster, second), Some(1));
    }

    #[test]
    fn symbol_declaration_table_survives_record_roundtrip_and_projection() {
        let first = SymbolHandle::from_parts(11, 1);
        let second = SymbolHandle::from_parts(22, 1);
        let mut table = SymbolDeclarationTable::default();
        let roster = table.insert_many([conformance(first), conformance(second)]);
        let projected = table.project(roster, |row| row.symbol == second);
        assert_eq!(table.first_position_for_symbol(projected, first), None);
        assert_eq!(table.first_position_for_symbol(projected, second), Some(0));

        let limits = record_storage::RecordLimits::default();
        let bytes = record_storage::encode(&table, limits).expect("encode table");
        let recovered: SymbolDeclarationTable<Conformance> =
            record_storage::decode(&bytes, limits).expect("decode table");
        assert_eq!(
            recovered.first_position_for_symbol(projected, second),
            Some(0)
        );
        assert_eq!(recovered.first_position_for_symbol(roster, first), Some(0));
    }
}
