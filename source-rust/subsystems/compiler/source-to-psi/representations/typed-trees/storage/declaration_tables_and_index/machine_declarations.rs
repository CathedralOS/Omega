use super::spelled_declarations::{insert_handle_ordered, roster_offset};
use crate::source_state::machine::Machine;
use crate::source_state::state::State;
use arena::{Arena, Handle, HandleKeyMap, HandleSpan, RootedArena};
use std::ops::{Deref, DerefMut};
use std::sync::Arc;
use symbols::SymbolHandle;

#[derive(Clone, Default)]
pub struct MachineDeclarationTable {
    arena: RootedArena<Machine>,
    by_symbol: Arc<HandleKeyMap<SymbolHandle, Vec<Handle<Machine>>>>,
    by_state: Arc<HandleKeyMap<Handle<State>, Vec<Handle<Machine>>>>,
}

impl PartialEq for MachineDeclarationTable {
    fn eq(&self, other: &Self) -> bool {
        self.arena == other.arena
    }
}

impl Eq for MachineDeclarationTable {}

impl record_storage::Record for MachineDeclarationTable {
    fn write(
        &self,
        writer: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        self.arena.write(writer)
    }

    fn read<Context>(
        reader: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let arena = RootedArena::<Machine>::read(reader)?;
        Ok(Self::from_rooted_arena(arena))
    }
}

impl From<Arena<Machine>> for MachineDeclarationTable {
    fn from(arena: Arena<Machine>) -> Self {
        Self::from_rooted_arena(arena.into())
    }
}

impl From<RootedArena<Machine>> for MachineDeclarationTable {
    fn from(arena: RootedArena<Machine>) -> Self {
        Self::from_rooted_arena(arena)
    }
}

impl std::fmt::Debug for MachineDeclarationTable {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.arena, formatter)
    }
}

impl Deref for MachineDeclarationTable {
    type Target = RootedArena<Machine>;

    fn deref(&self) -> &Self::Target {
        &self.arena
    }
}

/// Mutable handle guard for a row in [`MachineDeclarationTable`]. Reindexes
/// `by_symbol` and `by_state` on drop only if `symbol` or `states` changed.
pub struct MachineMut<'a> {
    table: &'a mut MachineDeclarationTable,
    handle: Handle<Machine>,
    old_symbol: SymbolHandle,
    old_states: HandleSpan<State>,
}

impl Deref for MachineMut<'_> {
    type Target = Machine;

    fn deref(&self) -> &Self::Target {
        self.table.arena.get(self.handle)
    }
}

impl DerefMut for MachineMut<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.table.arena.get_mut(self.handle)
    }
}

impl Drop for MachineMut<'_> {
    fn drop(&mut self) {
        let (new_symbol, new_states) = {
            let machine = self.table.arena.get(self.handle);
            (machine.symbol, machine.states)
        };
        if self.old_symbol != new_symbol {
            self.table
                .reindex_symbol_change(self.handle, self.old_symbol, new_symbol);
        }
        if self.old_states != new_states {
            self.table
                .reindex_states_change(self.handle, self.old_states, new_states);
        }
    }
}

impl MachineDeclarationTable {
    pub fn from_rooted_arena(arena: RootedArena<Machine>) -> Self {
        let mut by_symbol: HandleKeyMap<SymbolHandle, Vec<Handle<Machine>>> =
            HandleKeyMap::default();
        let mut by_state: HandleKeyMap<Handle<State>, Vec<Handle<Machine>>> =
            HandleKeyMap::default();
        for (handle, machine) in arena.iter() {
            by_symbol.entry(machine.symbol).or_default().push(handle);
            for state in machine.states.handles() {
                by_state.entry(state).or_default().push(handle);
            }
        }
        Self {
            arena,
            by_symbol: Arc::new(by_symbol),
            by_state: Arc::new(by_state),
        }
    }

    pub fn insert(&mut self, machine: Machine) -> Handle<Machine> {
        let handle = self.arena.insert(machine);
        self.record_handle(handle);
        handle
    }

    pub fn append_to_span(
        &mut self,
        span: &mut HandleSpan<Machine>,
        machine: Machine,
    ) -> Handle<Machine> {
        let before_len = self.arena.len();
        let handle = self.arena.append_to_span(span, machine);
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
        span: HandleSpan<Machine>,
        keep: impl FnMut(&Machine) -> bool,
    ) -> HandleSpan<Machine> {
        let before_len = self.arena.len();
        let projected = self.arena.project(span, keep);
        if self.arena.len() > before_len {
            self.record_span(projected);
        }
        projected
    }

    pub fn get_mut(&mut self, handle: Handle<Machine>) -> MachineMut<'_> {
        let (old_symbol, old_states) = {
            let machine = self.arena.get(handle);
            (machine.symbol, machine.states)
        };
        MachineMut {
            table: self,
            handle,
            old_symbol,
            old_states,
        }
    }

    pub fn set(&mut self, handle: Handle<Machine>, machine: Machine) {
        let (old_symbol, old_states) = {
            let existing = self.arena.get(handle);
            (existing.symbol, existing.states)
        };
        let new_symbol = machine.symbol;
        let new_states = machine.states;
        self.arena.set(handle, machine);
        if old_symbol != new_symbol {
            self.reindex_symbol_change(handle, old_symbol, new_symbol);
        }
        if old_states != new_states {
            self.reindex_states_change(handle, old_states, new_states);
        }
    }

    pub fn free(&mut self, handle: Handle<Machine>) -> bool {
        if !self.arena.is_valid(handle) {
            return false;
        }
        let (old_symbol, old_states) = {
            let existing = self.arena.get(handle);
            (existing.symbol, existing.states)
        };
        let freed = self.arena.free(handle);
        if freed {
            let map = Arc::make_mut(&mut self.by_symbol);
            if let Some(rows) = map.get_mut(&old_symbol) {
                rows.retain(|&existing| existing != handle);
                if rows.is_empty() {
                    map.remove(&old_symbol);
                }
            }
            if !old_states.is_empty() {
                let by_state = Arc::make_mut(&mut self.by_state);
                for state in old_states.handles() {
                    if let Some(rows) = by_state.get_mut(&state) {
                        rows.retain(|&existing| existing != handle);
                        if rows.is_empty() {
                            by_state.remove(&state);
                        }
                    }
                }
            }
        }
        freed
    }

    pub fn replace_arena(&mut self, arena: impl Into<RootedArena<Machine>>) {
        *self = Self::from_rooted_arena(arena.into());
    }

    pub(crate) fn first_position_for_symbol(
        &self,
        roster: HandleSpan<Machine>,
        symbol: SymbolHandle,
    ) -> Option<u32> {
        let live_len = self.arena.span_or_empty(roster).len() as u32;
        if live_len == 0 {
            return None;
        }
        self.by_symbol
            .get(&symbol)?
            .iter()
            .find_map(|&handle| roster_offset(roster, live_len, handle))
    }

    pub(crate) fn positions_for_symbol(
        &self,
        roster: HandleSpan<Machine>,
        symbol: SymbolHandle,
    ) -> Vec<u32> {
        let live_len = self.arena.span_or_empty(roster).len() as u32;
        if live_len == 0 {
            return Vec::new();
        }
        self.by_symbol
            .get(&symbol)
            .map(|handles| {
                handles
                    .iter()
                    .filter_map(|&handle| roster_offset(roster, live_len, handle))
                    .collect()
            })
            .unwrap_or_default()
    }

    pub(crate) fn retained_declaration(&self, symbol: SymbolHandle) -> Option<&Machine> {
        let handles = self.by_symbol.get(&symbol)?;
        let (&first, rest) = handles.split_first()?;
        let machine = self.arena.get(first);
        rest.iter()
            .all(|&other| self.arena.get(other) == machine)
            .then_some(machine)
    }

    pub(crate) fn machines_owning_state(&self, state: Handle<State>) -> &[Handle<Machine>] {
        self.by_state.get(&state).map(Vec::as_slice).unwrap_or(&[])
    }

    pub(crate) fn handles_for_symbol(&self, symbol: SymbolHandle) -> &[Handle<Machine>] {
        self.by_symbol
            .get(&symbol)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    fn record_handle(&mut self, handle: Handle<Machine>) {
        let (symbol, states) = {
            let machine = self.arena.get(handle);
            (machine.symbol, machine.states)
        };
        insert_handle_ordered(
            Arc::make_mut(&mut self.by_symbol)
                .entry(symbol)
                .or_default(),
            handle,
        );
        if !states.is_empty() {
            let by_state = Arc::make_mut(&mut self.by_state);
            for state in states.handles() {
                insert_handle_ordered(by_state.entry(state).or_default(), handle);
            }
        }
    }

    fn reindex_symbol_change(
        &mut self,
        handle: Handle<Machine>,
        old_symbol: SymbolHandle,
        new_symbol: SymbolHandle,
    ) {
        let map = Arc::make_mut(&mut self.by_symbol);
        if let Some(rows) = map.get_mut(&old_symbol) {
            rows.retain(|&existing| existing != handle);
            if rows.is_empty() {
                map.remove(&old_symbol);
            }
        }
        insert_handle_ordered(map.entry(new_symbol).or_default(), handle);
    }

    fn reindex_states_change(
        &mut self,
        handle: Handle<Machine>,
        old_states: HandleSpan<State>,
        new_states: HandleSpan<State>,
    ) {
        let map = Arc::make_mut(&mut self.by_state);
        for state in old_states.handles() {
            if let Some(rows) = map.get_mut(&state) {
                rows.retain(|&existing| existing != handle);
                if rows.is_empty() {
                    map.remove(&state);
                }
            }
        }
        for state in new_states.handles() {
            insert_handle_ordered(map.entry(state).or_default(), handle);
        }
    }

    fn record_span(&mut self, span: HandleSpan<Machine>) {
        if span.is_empty() {
            return;
        }
        let by_symbol = Arc::make_mut(&mut self.by_symbol);
        let by_state = Arc::make_mut(&mut self.by_state);
        for (offset, machine) in self.arena.span_or_empty(span).iter().enumerate() {
            let handle = span.handle_at(offset as u32);
            insert_handle_ordered(by_symbol.entry(machine.symbol).or_default(), handle);
            for state in machine.states.handles() {
                insert_handle_ordered(by_state.entry(state).or_default(), handle);
            }
        }
    }
}

#[derive(Clone, Default)]
pub struct MachineStateTable {
    arena: RootedArena<State>,
    by_symbol: Arc<HandleKeyMap<SymbolHandle, Vec<Handle<State>>>>,
}

impl PartialEq for MachineStateTable {
    fn eq(&self, other: &Self) -> bool {
        self.arena == other.arena
    }
}

impl Eq for MachineStateTable {}

impl record_storage::Record for MachineStateTable {
    fn write(
        &self,
        writer: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        self.arena.write(writer)
    }

    fn read<Context>(
        reader: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let arena = RootedArena::<State>::read(reader)?;
        Ok(Self::from_rooted_arena(arena))
    }
}

impl From<Arena<State>> for MachineStateTable {
    fn from(arena: Arena<State>) -> Self {
        Self::from_rooted_arena(arena.into())
    }
}

impl From<RootedArena<State>> for MachineStateTable {
    fn from(arena: RootedArena<State>) -> Self {
        Self::from_rooted_arena(arena)
    }
}

impl std::fmt::Debug for MachineStateTable {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.arena, formatter)
    }
}

impl Deref for MachineStateTable {
    type Target = RootedArena<State>;

    fn deref(&self) -> &Self::Target {
        &self.arena
    }
}

/// Mutable handle guard for a row in [`MachineStateTable`]. Reindexes
/// `by_symbol` on drop only if the state's `symbol` changed.
pub struct StateMut<'a> {
    table: &'a mut MachineStateTable,
    handle: Handle<State>,
    old_symbol: SymbolHandle,
}

impl Deref for StateMut<'_> {
    type Target = State;

    fn deref(&self) -> &Self::Target {
        self.table.arena.get(self.handle)
    }
}

impl DerefMut for StateMut<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.table.arena.get_mut(self.handle)
    }
}

impl Drop for StateMut<'_> {
    fn drop(&mut self) {
        let new_symbol = self.table.arena.get(self.handle).symbol;
        if self.old_symbol != new_symbol {
            self.table
                .reindex_symbol_change(self.handle, self.old_symbol, new_symbol);
        }
    }
}

impl MachineStateTable {
    pub fn from_rooted_arena(arena: RootedArena<State>) -> Self {
        let mut by_symbol: HandleKeyMap<SymbolHandle, Vec<Handle<State>>> = HandleKeyMap::default();
        for (handle, state) in arena.iter() {
            by_symbol.entry(state.symbol).or_default().push(handle);
        }
        Self {
            arena,
            by_symbol: Arc::new(by_symbol),
        }
    }

    pub fn insert(&mut self, state: State) -> Handle<State> {
        let symbol = state.symbol;
        let handle = self.arena.insert(state);
        insert_handle_ordered(
            Arc::make_mut(&mut self.by_symbol)
                .entry(symbol)
                .or_default(),
            handle,
        );
        handle
    }

    pub fn insert_many(&mut self, values: impl IntoIterator<Item = State>) -> HandleSpan<State> {
        let span = self.arena.insert_many(values);
        self.record_span(span);
        span
    }

    pub fn append_to_span(&mut self, span: &mut HandleSpan<State>, state: State) -> Handle<State> {
        let before_len = self.arena.len();
        let handle = self.arena.append_to_span(span, state);
        let added = self.arena.len().saturating_sub(before_len);
        if added == 1 {
            let symbol = self.arena.get(handle).symbol;
            insert_handle_ordered(
                Arc::make_mut(&mut self.by_symbol)
                    .entry(symbol)
                    .or_default(),
                handle,
            );
        } else if added > 1 {
            self.record_span(*span);
        }
        handle
    }

    pub fn project(
        &mut self,
        span: HandleSpan<State>,
        keep: impl FnMut(&State) -> bool,
    ) -> HandleSpan<State> {
        let before_len = self.arena.len();
        let projected = self.arena.project(span, keep);
        if self.arena.len() > before_len {
            self.record_span(projected);
        }
        projected
    }

    pub fn get_mut(&mut self, handle: Handle<State>) -> StateMut<'_> {
        let old_symbol = self.arena.get(handle).symbol;
        StateMut {
            table: self,
            handle,
            old_symbol,
        }
    }

    pub fn set(&mut self, handle: Handle<State>, state: State) {
        let old_symbol = self.arena.get(handle).symbol;
        let new_symbol = state.symbol;
        self.arena.set(handle, state);
        if old_symbol != new_symbol {
            self.reindex_symbol_change(handle, old_symbol, new_symbol);
        }
    }

    pub fn free(&mut self, handle: Handle<State>) -> bool {
        if !self.arena.is_valid(handle) {
            return false;
        }
        let old_symbol = self.arena.get(handle).symbol;
        let freed = self.arena.free(handle);
        if freed {
            let map = Arc::make_mut(&mut self.by_symbol);
            if let Some(rows) = map.get_mut(&old_symbol) {
                rows.retain(|&existing| existing != handle);
                if rows.is_empty() {
                    map.remove(&old_symbol);
                }
            }
        }
        freed
    }

    pub fn replace_arena(&mut self, arena: impl Into<RootedArena<State>>) {
        *self = Self::from_rooted_arena(arena.into());
    }

    pub(crate) fn handles_for_symbol(&self, symbol: SymbolHandle) -> &[Handle<State>] {
        self.by_symbol
            .get(&symbol)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    fn reindex_symbol_change(
        &mut self,
        handle: Handle<State>,
        old_symbol: SymbolHandle,
        new_symbol: SymbolHandle,
    ) {
        let map = Arc::make_mut(&mut self.by_symbol);
        if let Some(rows) = map.get_mut(&old_symbol) {
            rows.retain(|&existing| existing != handle);
            if rows.is_empty() {
                map.remove(&old_symbol);
            }
        }
        insert_handle_ordered(map.entry(new_symbol).or_default(), handle);
    }

    fn record_span(&mut self, span: HandleSpan<State>) {
        if span.is_empty() {
            return;
        }
        let map = Arc::make_mut(&mut self.by_symbol);
        for (offset, state) in self.arena.span_or_empty(span).iter().enumerate() {
            insert_handle_ordered(
                map.entry(state.symbol).or_default(),
                span.handle_at(offset as u32),
            );
        }
    }
}
