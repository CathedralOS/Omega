use super::spelled_declarations::{insert_handle_ordered, remove_handle_ordered, roster_offset};
use crate::source_state::signature::StateSignature;
use crate::source_state::trait_definition::TraitDefinition;
use arena::{Arena, Handle, HandleKeyMap, HandleSpan, RootedArena};
use std::ops::{Deref, DerefMut};
use std::sync::Arc;
use symbols::SymbolHandle;

#[derive(Clone)]
pub struct TraitDeclarationTable {
    arena: RootedArena<TraitDefinition>,
    by_symbol: Arc<HandleKeyMap<SymbolHandle, Vec<Handle<TraitDefinition>>>>,
    by_signature: Arc<HandleKeyMap<Handle<StateSignature>, Vec<Handle<TraitDefinition>>>>,
}

impl Default for TraitDeclarationTable {
    fn default() -> Self {
        Self::from_rooted_arena(RootedArena::default())
    }
}

impl From<Arena<TraitDefinition>> for TraitDeclarationTable {
    fn from(arena: Arena<TraitDefinition>) -> Self {
        Self::from_rooted_arena(arena.into())
    }
}

impl From<RootedArena<TraitDefinition>> for TraitDeclarationTable {
    fn from(arena: RootedArena<TraitDefinition>) -> Self {
        Self::from_rooted_arena(arena)
    }
}

impl PartialEq for TraitDeclarationTable {
    fn eq(&self, other: &Self) -> bool {
        self.arena == other.arena
    }
}

impl Eq for TraitDeclarationTable {}

impl std::fmt::Debug for TraitDeclarationTable {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.arena, formatter)
    }
}

impl Deref for TraitDeclarationTable {
    type Target = RootedArena<TraitDefinition>;

    fn deref(&self) -> &Self::Target {
        &self.arena
    }
}

impl record_storage::Record for TraitDeclarationTable {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        record_storage::Record::write(&self.arena, output)
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        <RootedArena<TraitDefinition> as record_storage::Record>::read(input)
            .map(Self::from_rooted_arena)
    }
}

/// Mutable handle guard for a row in [`TraitDeclarationTable`]. Reindexes
/// `by_symbol` and `by_signature` on drop only if those keys changed.
pub struct TraitMut<'a> {
    table: &'a mut TraitDeclarationTable,
    handle: Handle<TraitDefinition>,
    old_symbol: SymbolHandle,
    old_machines: HandleSpan<StateSignature>,
}

impl Deref for TraitMut<'_> {
    type Target = TraitDefinition;

    fn deref(&self) -> &Self::Target {
        self.table.arena.get(self.handle)
    }
}

impl DerefMut for TraitMut<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.table.arena.get_mut(self.handle)
    }
}

impl Drop for TraitMut<'_> {
    fn drop(&mut self) {
        let (new_symbol, new_machines) = {
            let row = self.table.arena.get(self.handle);
            (row.symbol, row.machines)
        };
        if self.old_symbol != new_symbol {
            self.table
                .reindex_symbol_change(self.handle, self.old_symbol, new_symbol);
        }
        if self.old_machines != new_machines {
            self.table
                .reindex_machines_change(self.handle, self.old_machines, new_machines);
        }
    }
}

impl TraitDeclarationTable {
    pub fn reserve(&mut self, additional: usize) {
        if additional == 0 {
            return;
        }
        self.arena.reserve(additional);
        Arc::make_mut(&mut self.by_symbol).reserve(additional);
    }

    pub fn from_rooted_arena(arena: RootedArena<TraitDefinition>) -> Self {
        let mut by_symbol: HandleKeyMap<SymbolHandle, Vec<Handle<TraitDefinition>>> =
            HandleKeyMap::default();
        if !arena.is_empty() {
            by_symbol.reserve(arena.len());
        }
        let mut by_signature: HandleKeyMap<Handle<StateSignature>, Vec<Handle<TraitDefinition>>> =
            HandleKeyMap::default();
        for (handle, trait_definition) in arena.iter() {
            if trait_definition.symbol.is_valid() {
                by_symbol
                    .entry(trait_definition.symbol)
                    .or_default()
                    .push(handle);
            }
            for signature in trait_definition.machines.handles() {
                by_signature.entry(signature).or_default().push(handle);
            }
        }
        Self {
            arena,
            by_symbol: Arc::new(by_symbol),
            by_signature: Arc::new(by_signature),
        }
    }

    pub fn insert(&mut self, value: TraitDefinition) -> Handle<TraitDefinition> {
        let handle = self.arena.insert(value);
        self.record_handle(handle);
        handle
    }

    pub fn insert_many(
        &mut self,
        values: impl IntoIterator<Item = TraitDefinition>,
    ) -> HandleSpan<TraitDefinition> {
        let span = self.arena.insert_many(values);
        self.record_span(span);
        span
    }

    pub fn append_to_span(
        &mut self,
        span: &mut HandleSpan<TraitDefinition>,
        value: TraitDefinition,
    ) -> Handle<TraitDefinition> {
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

    pub fn project(
        &mut self,
        span: HandleSpan<TraitDefinition>,
        keep: impl FnMut(&TraitDefinition) -> bool,
    ) -> HandleSpan<TraitDefinition> {
        let before_len = self.arena.len();
        let projected = self.arena.project(span, keep);
        if self.arena.len() > before_len {
            self.record_span(projected);
        }
        projected
    }

    pub fn get_mut(&mut self, handle: Handle<TraitDefinition>) -> TraitMut<'_> {
        let (old_symbol, old_machines) = {
            let row = self.arena.get(handle);
            (row.symbol, row.machines)
        };
        TraitMut {
            table: self,
            handle,
            old_symbol,
            old_machines,
        }
    }

    pub(crate) fn first_position_for_symbol(
        &self,
        roster: HandleSpan<TraitDefinition>,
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

    pub(crate) fn traits_owning_signature(
        &self,
        signature: Handle<StateSignature>,
    ) -> &[Handle<TraitDefinition>] {
        self.by_signature
            .get(&signature)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    fn record_handle(&mut self, handle: Handle<TraitDefinition>) {
        let (symbol, machines) = {
            let row = self.arena.get(handle);
            (row.symbol, row.machines)
        };
        if symbol.is_valid() {
            insert_handle_ordered(
                Arc::make_mut(&mut self.by_symbol)
                    .entry(symbol)
                    .or_default(),
                handle,
            );
        }
        if !machines.is_empty() {
            let by_signature = Arc::make_mut(&mut self.by_signature);
            for signature in machines.handles() {
                insert_handle_ordered(by_signature.entry(signature).or_default(), handle);
            }
        }
    }

    fn record_span(&mut self, span: HandleSpan<TraitDefinition>) {
        if span.is_empty() {
            return;
        }
        for (offset, row) in self.arena.span_or_empty(span).iter().enumerate() {
            let handle = span.handle_at(offset as u32);
            if row.symbol.is_valid() {
                insert_handle_ordered(
                    Arc::make_mut(&mut self.by_symbol)
                        .entry(row.symbol)
                        .or_default(),
                    handle,
                );
            }
            if !row.machines.is_empty() {
                let map = Arc::make_mut(&mut self.by_signature);
                for signature in row.machines.handles() {
                    insert_handle_ordered(map.entry(signature).or_default(), handle);
                }
            }
        }
    }

    fn reindex_symbol_change(
        &mut self,
        handle: Handle<TraitDefinition>,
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

    fn reindex_machines_change(
        &mut self,
        handle: Handle<TraitDefinition>,
        old_machines: HandleSpan<StateSignature>,
        new_machines: HandleSpan<StateSignature>,
    ) {
        let map = Arc::make_mut(&mut self.by_signature);
        for signature in old_machines.handles() {
            if let Some(rows) = map.get_mut(&signature) {
                remove_handle_ordered(rows, handle);
                if rows.is_empty() {
                    map.remove(&signature);
                }
            }
        }
        for signature in new_machines.handles() {
            insert_handle_ordered(map.entry(signature).or_default(), handle);
        }
    }
}

#[derive(Clone)]
pub struct TraitSignatureTable {
    arena: RootedArena<StateSignature>,
    by_symbol: Arc<HandleKeyMap<SymbolHandle, Vec<Handle<StateSignature>>>>,
}

impl Default for TraitSignatureTable {
    fn default() -> Self {
        Self::from_rooted_arena(RootedArena::default())
    }
}

impl From<Arena<StateSignature>> for TraitSignatureTable {
    fn from(arena: Arena<StateSignature>) -> Self {
        Self::from_rooted_arena(arena.into())
    }
}

impl From<RootedArena<StateSignature>> for TraitSignatureTable {
    fn from(arena: RootedArena<StateSignature>) -> Self {
        Self::from_rooted_arena(arena)
    }
}

impl PartialEq for TraitSignatureTable {
    fn eq(&self, other: &Self) -> bool {
        self.arena == other.arena
    }
}

impl Eq for TraitSignatureTable {}

impl std::fmt::Debug for TraitSignatureTable {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.arena, formatter)
    }
}

impl Deref for TraitSignatureTable {
    type Target = RootedArena<StateSignature>;

    fn deref(&self) -> &Self::Target {
        &self.arena
    }
}

impl record_storage::Record for TraitSignatureTable {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        record_storage::Record::write(&self.arena, output)
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        <RootedArena<StateSignature> as record_storage::Record>::read(input)
            .map(Self::from_rooted_arena)
    }
}

/// Mutable handle guard for a row in [`TraitSignatureTable`]. Reindexes
/// `by_symbol` on drop only if the signature's `symbol` changed.
pub struct TraitSignatureMut<'a> {
    table: &'a mut TraitSignatureTable,
    handle: Handle<StateSignature>,
    old_symbol: SymbolHandle,
}

impl Deref for TraitSignatureMut<'_> {
    type Target = StateSignature;

    fn deref(&self) -> &Self::Target {
        self.table.arena.get(self.handle)
    }
}

impl DerefMut for TraitSignatureMut<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.table.arena.get_mut(self.handle)
    }
}

impl Drop for TraitSignatureMut<'_> {
    fn drop(&mut self) {
        let new_symbol = self.table.arena.get(self.handle).symbol;
        if self.old_symbol != new_symbol {
            self.table
                .reindex_symbol_change(self.handle, self.old_symbol, new_symbol);
        }
    }
}

impl TraitSignatureTable {
    pub fn reserve(&mut self, additional: usize) {
        if additional == 0 {
            return;
        }
        self.arena.reserve(additional);
        Arc::make_mut(&mut self.by_symbol).reserve(additional);
    }

    pub fn from_rooted_arena(arena: RootedArena<StateSignature>) -> Self {
        let mut by_symbol: HandleKeyMap<SymbolHandle, Vec<Handle<StateSignature>>> =
            HandleKeyMap::default();
        if !arena.is_empty() {
            by_symbol.reserve(arena.len());
        }
        for (handle, signature) in arena.iter() {
            if signature.symbol.is_valid() {
                by_symbol.entry(signature.symbol).or_default().push(handle);
            }
        }
        Self {
            arena,
            by_symbol: Arc::new(by_symbol),
        }
    }

    pub fn insert(&mut self, value: StateSignature) -> Handle<StateSignature> {
        let handle = self.arena.insert(value);
        self.record_handle(handle);
        handle
    }

    pub fn insert_many(
        &mut self,
        values: impl IntoIterator<Item = StateSignature>,
    ) -> HandleSpan<StateSignature> {
        let span = self.arena.insert_many(values);
        self.record_span(span);
        span
    }

    pub fn append_to_span(
        &mut self,
        span: &mut HandleSpan<StateSignature>,
        value: StateSignature,
    ) -> Handle<StateSignature> {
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

    pub fn project(
        &mut self,
        span: HandleSpan<StateSignature>,
        keep: impl FnMut(&StateSignature) -> bool,
    ) -> HandleSpan<StateSignature> {
        let before_len = self.arena.len();
        let projected = self.arena.project(span, keep);
        if self.arena.len() > before_len {
            self.record_span(projected);
        }
        projected
    }

    pub fn get_mut(&mut self, handle: Handle<StateSignature>) -> TraitSignatureMut<'_> {
        let old_symbol = self.arena.get(handle).symbol;
        TraitSignatureMut {
            table: self,
            handle,
            old_symbol,
        }
    }

    pub(crate) fn handles_for_symbol(&self, symbol: SymbolHandle) -> &[Handle<StateSignature>] {
        if !symbol.is_valid() {
            return &[];
        }
        self.by_symbol
            .get(&symbol)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    fn record_handle(&mut self, handle: Handle<StateSignature>) {
        let symbol = self.arena.get(handle).symbol;
        if symbol.is_valid() {
            insert_handle_ordered(
                Arc::make_mut(&mut self.by_symbol)
                    .entry(symbol)
                    .or_default(),
                handle,
            );
        }
    }

    fn record_span(&mut self, span: HandleSpan<StateSignature>) {
        if span.is_empty() {
            return;
        }
        for (offset, signature) in self.arena.span_or_empty(span).iter().enumerate() {
            if signature.symbol.is_valid() {
                insert_handle_ordered(
                    Arc::make_mut(&mut self.by_symbol)
                        .entry(signature.symbol)
                        .or_default(),
                    span.handle_at(offset as u32),
                );
            }
        }
    }

    fn reindex_symbol_change(
        &mut self,
        handle: Handle<StateSignature>,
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
