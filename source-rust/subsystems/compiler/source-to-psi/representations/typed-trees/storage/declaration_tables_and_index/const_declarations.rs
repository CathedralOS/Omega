use super::spelled_declarations::{insert_handle_ordered, remove_handle_ordered, roster_offset};
use crate::source_state::constant::ConstDeclaration;
use crate::source_state::machine::Machine;
use arena::{Arena, Handle, HandleKeyMap, HandleSpan, RootedArena};
use std::ops::{Deref, DerefMut};
use std::sync::Arc;
use symbols::SymbolHandle;

#[derive(Clone)]
pub struct ConstDeclarationTable {
    arena: RootedArena<ConstDeclaration>,
    by_symbol: Arc<HandleKeyMap<SymbolHandle, Vec<Handle<ConstDeclaration>>>>,
    by_evaluation_entry: Arc<HandleKeyMap<Handle<Machine>, Vec<Handle<ConstDeclaration>>>>,
}

impl Default for ConstDeclarationTable {
    fn default() -> Self {
        Self::from_rooted_arena(RootedArena::default())
    }
}

impl From<Arena<ConstDeclaration>> for ConstDeclarationTable {
    fn from(arena: Arena<ConstDeclaration>) -> Self {
        Self::from_rooted_arena(arena.into())
    }
}

impl From<RootedArena<ConstDeclaration>> for ConstDeclarationTable {
    fn from(arena: RootedArena<ConstDeclaration>) -> Self {
        Self::from_rooted_arena(arena)
    }
}

impl PartialEq for ConstDeclarationTable {
    fn eq(&self, other: &Self) -> bool {
        self.arena == other.arena
    }
}

impl Eq for ConstDeclarationTable {}

impl std::fmt::Debug for ConstDeclarationTable {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.arena, formatter)
    }
}

impl Deref for ConstDeclarationTable {
    type Target = RootedArena<ConstDeclaration>;

    fn deref(&self) -> &Self::Target {
        &self.arena
    }
}

impl record_storage::Record for ConstDeclarationTable {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        record_storage::Record::write(&self.arena, output)
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        <RootedArena<ConstDeclaration> as record_storage::Record>::read(input)
            .map(Self::from_rooted_arena)
    }
}

/// Mutable handle guard for a row in [`ConstDeclarationTable`]. Reindexes
/// `by_symbol` and `by_evaluation_entry` on drop only if those keys changed.
pub struct ConstDeclarationMut<'a> {
    table: &'a mut ConstDeclarationTable,
    handle: Handle<ConstDeclaration>,
    old_symbol: SymbolHandle,
    old_evaluation_entry: Handle<Machine>,
}

impl Deref for ConstDeclarationMut<'_> {
    type Target = ConstDeclaration;

    fn deref(&self) -> &Self::Target {
        self.table.arena.get(self.handle)
    }
}

impl DerefMut for ConstDeclarationMut<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.table.arena.get_mut(self.handle)
    }
}

impl Drop for ConstDeclarationMut<'_> {
    fn drop(&mut self) {
        let (new_symbol, new_evaluation_entry) = {
            let row = self.table.arena.get(self.handle);
            (row.symbol, row.evaluation_entry)
        };
        if self.old_symbol != new_symbol {
            self.table
                .reindex_symbol_change(self.handle, self.old_symbol, new_symbol);
        }
        if self.old_evaluation_entry != new_evaluation_entry {
            self.table.reindex_evaluation_entry_change(
                self.handle,
                self.old_evaluation_entry,
                new_evaluation_entry,
            );
        }
    }
}

impl ConstDeclarationTable {
    pub fn reserve(&mut self, additional: usize) {
        if additional == 0 {
            return;
        }
        self.arena.reserve(additional);
        Arc::make_mut(&mut self.by_symbol).reserve(additional);
    }

    pub fn from_rooted_arena(arena: RootedArena<ConstDeclaration>) -> Self {
        let mut by_symbol: HandleKeyMap<SymbolHandle, Vec<Handle<ConstDeclaration>>> =
            HandleKeyMap::default();
        if !arena.is_empty() {
            by_symbol.reserve(arena.len());
        }
        let mut by_evaluation_entry: HandleKeyMap<Handle<Machine>, Vec<Handle<ConstDeclaration>>> =
            HandleKeyMap::default();
        for (handle, declaration) in arena.iter() {
            by_symbol
                .entry(declaration.symbol)
                .or_default()
                .push(handle);
            if declaration.evaluation_entry.is_valid() {
                by_evaluation_entry
                    .entry(declaration.evaluation_entry)
                    .or_default()
                    .push(handle);
            }
        }
        Self {
            arena,
            by_symbol: Arc::new(by_symbol),
            by_evaluation_entry: Arc::new(by_evaluation_entry),
        }
    }

    pub fn insert(&mut self, value: ConstDeclaration) -> Handle<ConstDeclaration> {
        let handle = self.arena.insert(value);
        self.record_handle(handle);
        handle
    }

    pub fn insert_many(
        &mut self,
        values: impl IntoIterator<Item = ConstDeclaration>,
    ) -> HandleSpan<ConstDeclaration> {
        let span = self.arena.insert_many(values);
        self.record_span(span);
        span
    }

    pub fn append_to_span(
        &mut self,
        span: &mut HandleSpan<ConstDeclaration>,
        value: ConstDeclaration,
    ) -> Handle<ConstDeclaration> {
        let before_len = self.arena.len();
        let handle = self.arena.append_to_span(span, value);
        let added = self.arena.len().saturating_sub(before_len);
        if added == 1 {
            self.record_handle(handle);
        } else {
            self.record_span(*span);
        }
        handle
    }

    pub fn get_mut(&mut self, handle: Handle<ConstDeclaration>) -> ConstDeclarationMut<'_> {
        let (old_symbol, old_evaluation_entry) = {
            let row = self.arena.get(handle);
            (row.symbol, row.evaluation_entry)
        };
        ConstDeclarationMut {
            table: self,
            handle,
            old_symbol,
            old_evaluation_entry,
        }
    }

    pub fn project(
        &mut self,
        span: HandleSpan<ConstDeclaration>,
        keep: impl FnMut(&ConstDeclaration) -> bool,
    ) -> HandleSpan<ConstDeclaration> {
        let projected = self.arena.project(span, keep);
        if projected != span {
            self.record_span(projected);
        }
        projected
    }

    pub fn free(&mut self, handle: Handle<ConstDeclaration>) -> bool {
        let removed = self
            .arena
            .try_get(handle)
            .map(|row| (row.symbol, row.evaluation_entry));
        let freed = self.arena.free(handle);
        if freed && let Some((symbol, evaluation_entry)) = removed {
            let by_symbol = Arc::make_mut(&mut self.by_symbol);
            if let Some(rows) = by_symbol.get_mut(&symbol) {
                remove_handle_ordered(rows, handle);
                if rows.is_empty() {
                    by_symbol.remove(&symbol);
                }
            }
            if evaluation_entry.is_valid() {
                let by_entry = Arc::make_mut(&mut self.by_evaluation_entry);
                if let Some(rows) = by_entry.get_mut(&evaluation_entry) {
                    remove_handle_ordered(rows, handle);
                    if rows.is_empty() {
                        by_entry.remove(&evaluation_entry);
                    }
                }
            }
        }
        freed
    }

    pub fn replace_arena(&mut self, arena: impl Into<RootedArena<ConstDeclaration>>) {
        *self = Self::from_rooted_arena(arena.into());
    }

    pub(crate) fn first_position_for_symbol(
        &self,
        roster: HandleSpan<ConstDeclaration>,
        symbol: SymbolHandle,
    ) -> Option<usize> {
        let live_len = self.arena.span_or_empty(roster).len() as u32;
        if live_len == 0 {
            return None;
        }
        self.by_symbol
            .get(&symbol)?
            .iter()
            .find_map(|&handle| roster_offset(roster, live_len, handle))
            .map(|offset| offset as usize)
    }

    pub(crate) fn handles_for_evaluation_entry(
        &self,
        entry: Handle<Machine>,
    ) -> &[Handle<ConstDeclaration>] {
        self.by_evaluation_entry
            .get(&entry)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    fn record_handle(&mut self, handle: Handle<ConstDeclaration>) {
        let (symbol, evaluation_entry) = {
            let row = self.arena.get(handle);
            (row.symbol, row.evaluation_entry)
        };
        insert_handle_ordered(
            Arc::make_mut(&mut self.by_symbol)
                .entry(symbol)
                .or_default(),
            handle,
        );
        if evaluation_entry.is_valid() {
            insert_handle_ordered(
                Arc::make_mut(&mut self.by_evaluation_entry)
                    .entry(evaluation_entry)
                    .or_default(),
                handle,
            );
        }
    }

    fn record_span(&mut self, span: HandleSpan<ConstDeclaration>) {
        for handle in span.handles() {
            if self.arena.try_get(handle).is_some() {
                self.record_handle(handle);
            }
        }
    }

    fn reindex_symbol_change(
        &mut self,
        handle: Handle<ConstDeclaration>,
        old_symbol: SymbolHandle,
        new_symbol: SymbolHandle,
    ) {
        let by_symbol = Arc::make_mut(&mut self.by_symbol);
        if let Some(rows) = by_symbol.get_mut(&old_symbol) {
            remove_handle_ordered(rows, handle);
            if rows.is_empty() {
                by_symbol.remove(&old_symbol);
            }
        }
        insert_handle_ordered(by_symbol.entry(new_symbol).or_default(), handle);
    }

    fn reindex_evaluation_entry_change(
        &mut self,
        handle: Handle<ConstDeclaration>,
        old_entry: Handle<Machine>,
        new_entry: Handle<Machine>,
    ) {
        let by_entry = Arc::make_mut(&mut self.by_evaluation_entry);
        if old_entry.is_valid()
            && let Some(rows) = by_entry.get_mut(&old_entry)
        {
            remove_handle_ordered(rows, handle);
            if rows.is_empty() {
                by_entry.remove(&old_entry);
            }
        }
        if new_entry.is_valid() {
            insert_handle_ordered(by_entry.entry(new_entry).or_default(), handle);
        }
    }
}
