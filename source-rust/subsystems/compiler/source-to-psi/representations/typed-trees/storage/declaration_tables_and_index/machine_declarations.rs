use crate::source_state::machine::Machine;
use arena::{Arena, Handle, HandleKeyMap, HandleSpan, RootedArena};
use std::ops::{Deref, DerefMut};
use std::sync::Arc;
use symbols::SymbolHandle;

#[derive(Clone, Default)]
pub struct MachineDeclarationTable {
    arena: RootedArena<Machine>,
    by_symbol: Arc<HandleKeyMap<SymbolHandle, Vec<Handle<Machine>>>>,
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
/// `by_symbol` on drop only if the machine's `symbol` changed.
pub struct MachineMut<'a> {
    table: &'a mut MachineDeclarationTable,
    handle: Handle<Machine>,
    old_symbol: SymbolHandle,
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
        let new_symbol = self.table.arena.get(self.handle).symbol;
        if self.old_symbol != new_symbol {
            self.table
                .reindex_symbol_change(self.handle, self.old_symbol, new_symbol);
        }
    }
}

impl MachineDeclarationTable {
    pub fn from_rooted_arena(arena: RootedArena<Machine>) -> Self {
        let mut by_symbol: HandleKeyMap<SymbolHandle, Vec<Handle<Machine>>> =
            HandleKeyMap::default();
        for (handle, machine) in arena.iter() {
            by_symbol.entry(machine.symbol).or_default().push(handle);
        }
        Self {
            arena,
            by_symbol: Arc::new(by_symbol),
        }
    }

    pub fn insert(&mut self, machine: Machine) -> Handle<Machine> {
        let symbol = machine.symbol;
        let handle = self.arena.insert(machine);
        let rows = Arc::make_mut(&mut self.by_symbol)
            .entry(symbol)
            .or_default();
        insert_handle_ordered(rows, handle);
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
            let symbol = self.arena.get(handle).symbol;
            let rows = Arc::make_mut(&mut self.by_symbol)
                .entry(symbol)
                .or_default();
            insert_handle_ordered(rows, handle);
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
        let old_symbol = self.arena.get(handle).symbol;
        MachineMut {
            table: self,
            handle,
            old_symbol,
        }
    }

    pub fn set(&mut self, handle: Handle<Machine>, machine: Machine) {
        let old_symbol = self.arena.get(handle).symbol;
        let new_symbol = machine.symbol;
        self.arena.set(handle, machine);
        if old_symbol != new_symbol {
            self.reindex_symbol_change(handle, old_symbol, new_symbol);
        }
    }

    pub fn free(&mut self, handle: Handle<Machine>) -> bool {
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

    fn record_span(&mut self, span: HandleSpan<Machine>) {
        if span.is_empty() {
            return;
        }
        let map = Arc::make_mut(&mut self.by_symbol);
        for (offset, machine) in self.arena.span_or_empty(span).iter().enumerate() {
            insert_handle_ordered(
                map.entry(machine.symbol).or_default(),
                span.handle_at(offset as u32),
            );
        }
    }
}

fn roster_offset(
    roster: HandleSpan<Machine>,
    live_len: u32,
    handle: Handle<Machine>,
) -> Option<u32> {
    if handle.generation() != roster.start().generation() {
        return None;
    }
    let offset = handle
        .arena_index()
        .checked_sub(roster.start().arena_index())?;
    (offset < live_len).then_some(offset)
}

fn insert_handle_ordered(rows: &mut Vec<Handle<Machine>>, handle: Handle<Machine>) {
    match rows.last() {
        None => rows.push(handle),
        Some(last) if last.arena_index() < handle.arena_index() => rows.push(handle),
        Some(_) => {
            let pos =
                rows.partition_point(|existing| existing.arena_index() < handle.arena_index());
            if rows.get(pos) != Some(&handle) {
                rows.insert(pos, handle);
            }
        }
    }
}
