use super::flat_handle_index::{
    FlatHandleIndex, shared_index_get, shared_index_mut, shared_index_remove,
};
use super::spelled_declarations::roster_offset;
use crate::source_state::signature::StateSignature;
use crate::source_state::trait_definition::TraitDefinition;
use arena::{Arena, Handle, HandleSpan, RootedArena};
use std::ops::{Deref, DerefMut};
use std::sync::Arc;
use symbols::SymbolHandle;

#[derive(Clone)]
pub struct TraitDeclarationTable {
    arena: RootedArena<TraitDefinition>,
    by_symbol: Option<Arc<FlatHandleIndex<SymbolHandle, TraitDefinition>>>,
    by_signature: Option<Arc<FlatHandleIndex<Handle<StateSignature>, TraitDefinition>>>,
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
        shared_index_mut(&mut self.by_symbol).reserve(additional);
    }

    pub fn from_rooted_arena(arena: RootedArena<TraitDefinition>) -> Self {
        if arena.is_empty() {
            return Self {
                arena,
                by_symbol: None,
                by_signature: None,
            };
        }
        let mut by_symbol = FlatHandleIndex::new();
        by_symbol.reserve(arena.len());
        let mut by_signature = FlatHandleIndex::new();
        for (handle, trait_definition) in arena.iter() {
            if trait_definition.symbol.is_valid() {
                by_symbol.insert_ordered(trait_definition.symbol, handle);
            }
            for signature in trait_definition.machines.handles() {
                by_signature.insert_ordered(signature, handle);
            }
        }
        Self {
            arena,
            by_symbol: (!by_symbol.is_empty()).then(|| Arc::new(by_symbol)),
            by_signature: (!by_signature.is_empty()).then(|| Arc::new(by_signature)),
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

    pub(crate) fn handles_for_symbol(&self, symbol: SymbolHandle) -> &[Handle<TraitDefinition>] {
        if !symbol.is_valid() {
            return &[];
        }
        shared_index_get(&self.by_symbol, &symbol)
    }

    pub(crate) fn positions_for_symbol(
        &self,
        roster: HandleSpan<TraitDefinition>,
        symbol: SymbolHandle,
    ) -> impl Iterator<Item = usize> + '_ {
        let live_len = self.arena.span_or_empty(roster).len() as u32;
        let handles = if !symbol.is_valid() || live_len == 0 {
            &[][..]
        } else {
            shared_index_get(&self.by_symbol, &symbol)
        };
        handles
            .iter()
            .filter_map(move |&handle| roster_offset(roster, live_len, handle))
            .map(|position| position as usize)
    }

    pub(crate) fn first_position_for_symbol(
        &self,
        roster: HandleSpan<TraitDefinition>,
        symbol: SymbolHandle,
    ) -> Option<usize> {
        self.positions_for_symbol(roster, symbol).next()
    }

    pub(crate) fn traits_owning_signature(
        &self,
        signature: Handle<StateSignature>,
    ) -> &[Handle<TraitDefinition>] {
        shared_index_get(&self.by_signature, &signature)
    }

    fn record_handle(&mut self, handle: Handle<TraitDefinition>) {
        let (symbol, machines) = {
            let row = self.arena.get(handle);
            (row.symbol, row.machines)
        };
        if symbol.is_valid() {
            shared_index_mut(&mut self.by_symbol).insert_ordered(symbol, handle);
        }
        if !machines.is_empty() {
            let by_signature = shared_index_mut(&mut self.by_signature);
            for signature in machines.handles() {
                by_signature.insert_ordered(signature, handle);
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
                shared_index_mut(&mut self.by_symbol).insert_ordered(row.symbol, handle);
            }
            if !row.machines.is_empty() {
                let by_signature = shared_index_mut(&mut self.by_signature);
                for signature in row.machines.handles() {
                    by_signature.insert_ordered(signature, handle);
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
        if old_symbol.is_valid() {
            shared_index_remove(&mut self.by_symbol, &old_symbol, handle);
        }
        if new_symbol.is_valid() {
            shared_index_mut(&mut self.by_symbol).insert_ordered(new_symbol, handle);
        }
    }

    fn reindex_machines_change(
        &mut self,
        handle: Handle<TraitDefinition>,
        old_machines: HandleSpan<StateSignature>,
        new_machines: HandleSpan<StateSignature>,
    ) {
        for signature in old_machines.handles() {
            shared_index_remove(&mut self.by_signature, &signature, handle);
        }
        if !new_machines.is_empty() {
            let by_signature = shared_index_mut(&mut self.by_signature);
            for signature in new_machines.handles() {
                by_signature.insert_ordered(signature, handle);
            }
        }
    }
}

#[derive(Clone)]
pub struct TraitSignatureTable {
    arena: RootedArena<StateSignature>,
    by_symbol: Option<Arc<FlatHandleIndex<SymbolHandle, StateSignature>>>,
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
        shared_index_mut(&mut self.by_symbol).reserve(additional);
    }

    pub fn from_rooted_arena(arena: RootedArena<StateSignature>) -> Self {
        let by_symbol = if arena.is_empty() {
            None
        } else {
            let mut index = FlatHandleIndex::new();
            index.reserve(arena.len());
            for (handle, signature) in arena.iter() {
                if signature.symbol.is_valid() {
                    index.insert_ordered(signature.symbol, handle);
                }
            }
            (!index.is_empty()).then(|| Arc::new(index))
        };
        Self { arena, by_symbol }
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
        shared_index_get(&self.by_symbol, &symbol)
    }

    fn record_handle(&mut self, handle: Handle<StateSignature>) {
        let symbol = self.arena.get(handle).symbol;
        if symbol.is_valid() {
            shared_index_mut(&mut self.by_symbol).insert_ordered(symbol, handle);
        }
    }

    fn record_span(&mut self, span: HandleSpan<StateSignature>) {
        if span.is_empty() {
            return;
        }
        for (offset, signature) in self.arena.span_or_empty(span).iter().enumerate() {
            if signature.symbol.is_valid() {
                shared_index_mut(&mut self.by_symbol)
                    .insert_ordered(signature.symbol, span.handle_at(offset as u32));
            }
        }
    }

    fn reindex_symbol_change(
        &mut self,
        handle: Handle<StateSignature>,
        old_symbol: SymbolHandle,
        new_symbol: SymbolHandle,
    ) {
        if old_symbol.is_valid() {
            shared_index_remove(&mut self.by_symbol, &old_symbol, handle);
        }
        if new_symbol.is_valid() {
            shared_index_mut(&mut self.by_symbol).insert_ordered(new_symbol, handle);
        }
    }
}
