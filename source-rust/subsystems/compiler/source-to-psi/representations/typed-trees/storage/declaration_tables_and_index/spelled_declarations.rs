use arena::Arena;
use std::ops::{Deref, DerefMut};
use std::sync::Arc;

#[derive(Clone, Default)]
pub(crate) struct DeclarationStorageIdentity(Arc<()>);

impl PartialEq for DeclarationStorageIdentity {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}
impl Eq for DeclarationStorageIdentity {}

#[derive(Clone)]
pub struct SpelledDeclarationTable<T> {
    arena: arena::RootedArena<T>,
    identity: DeclarationStorageIdentity,
}

impl<T: Default> Default for SpelledDeclarationTable<T> {
    fn default() -> Self {
        Arena::default().into()
    }
}
impl<T> From<Arena<T>> for SpelledDeclarationTable<T> {
    fn from(arena: Arena<T>) -> Self {
        Self::from(arena::RootedArena::from(arena))
    }
}
impl<T> From<arena::RootedArena<T>> for SpelledDeclarationTable<T> {
    fn from(arena: arena::RootedArena<T>) -> Self {
        Self {
            arena,
            identity: DeclarationStorageIdentity::default(),
        }
    }
}
impl<T> Deref for SpelledDeclarationTable<T> {
    type Target = arena::RootedArena<T>;
    fn deref(&self) -> &Self::Target {
        &self.arena
    }
}
impl<T> DerefMut for SpelledDeclarationTable<T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.identity = DeclarationStorageIdentity::default();
        &mut self.arena
    }
}
impl<T> SpelledDeclarationTable<T> {
    pub(crate) fn storage_identity(&self) -> DeclarationStorageIdentity {
        self.identity.clone()
    }
}
impl<T: PartialEq> PartialEq for SpelledDeclarationTable<T> {
    fn eq(&self, other: &Self) -> bool {
        self.arena == other.arena
    }
}
impl<T: Eq> Eq for SpelledDeclarationTable<T> {}
impl<T: std::fmt::Debug> std::fmt::Debug for SpelledDeclarationTable<T> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.arena, formatter)
    }
}

impl<T: record_storage::Record> record_storage::Record for SpelledDeclarationTable<T> {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        record_storage::Record::write(&self.arena, output)
    }
    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let identity_allocation =
            record_storage::shared_allocation_bytes(std::alloc::Layout::new::<()>())
                .ok_or_else(|| input.error("declaration storage identity allocation overflow"))?;
        input.allocate(identity_allocation)?;
        <arena::RootedArena<T> as record_storage::Record>::read(input).map(Self::from)
    }
}

use crate::source_state::domain::DomainDefinition;
use arena::{Handle, HandleKeyMap, HandleSpan, RootedArena};
use symbols::SymbolHandle;

#[derive(Clone)]
pub struct DomainDeclarationTable {
    arena: RootedArena<DomainDefinition>,
    identity: DeclarationStorageIdentity,
    by_symbol: Arc<HandleKeyMap<SymbolHandle, Vec<Handle<DomainDefinition>>>>,
}

impl Default for DomainDeclarationTable {
    fn default() -> Self {
        Self::from_rooted_arena(RootedArena::default())
    }
}

impl From<Arena<DomainDefinition>> for DomainDeclarationTable {
    fn from(arena: Arena<DomainDefinition>) -> Self {
        Self::from_rooted_arena(arena.into())
    }
}

impl From<RootedArena<DomainDefinition>> for DomainDeclarationTable {
    fn from(arena: RootedArena<DomainDefinition>) -> Self {
        Self::from_rooted_arena(arena)
    }
}

impl PartialEq for DomainDeclarationTable {
    fn eq(&self, other: &Self) -> bool {
        self.arena == other.arena
    }
}

impl Eq for DomainDeclarationTable {}

impl std::fmt::Debug for DomainDeclarationTable {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.arena, formatter)
    }
}

impl Deref for DomainDeclarationTable {
    type Target = RootedArena<DomainDefinition>;

    fn deref(&self) -> &Self::Target {
        &self.arena
    }
}

impl record_storage::Record for DomainDeclarationTable {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        record_storage::Record::write(&self.arena, output)
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let identity_allocation =
            record_storage::shared_allocation_bytes(std::alloc::Layout::new::<()>())
                .ok_or_else(|| input.error("declaration storage identity allocation overflow"))?;
        input.allocate(identity_allocation)?;
        <RootedArena<DomainDefinition> as record_storage::Record>::read(input)
            .map(Self::from_rooted_arena)
    }
}

/// Mutable handle guard for a row in [`DomainDeclarationTable`]. Reindexes
/// `by_symbol` on drop only if the domain's `symbol` changed.
pub struct DomainMut<'a> {
    table: &'a mut DomainDeclarationTable,
    handle: Handle<DomainDefinition>,
    old_symbol: SymbolHandle,
}

impl Deref for DomainMut<'_> {
    type Target = DomainDefinition;

    fn deref(&self) -> &Self::Target {
        self.table.arena.get(self.handle)
    }
}

impl DerefMut for DomainMut<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.table.arena.get_mut(self.handle)
    }
}

impl Drop for DomainMut<'_> {
    fn drop(&mut self) {
        let new_symbol = self.table.arena.get(self.handle).symbol;
        if self.old_symbol != new_symbol {
            self.table
                .reindex_symbol_change(self.handle, self.old_symbol, new_symbol);
        }
    }
}

impl DomainDeclarationTable {
    pub fn from_rooted_arena(arena: RootedArena<DomainDefinition>) -> Self {
        let mut by_symbol: HandleKeyMap<SymbolHandle, Vec<Handle<DomainDefinition>>> =
            HandleKeyMap::default();
        for (handle, domain) in arena.iter() {
            if domain.symbol.is_valid() {
                by_symbol.entry(domain.symbol).or_default().push(handle);
            }
        }
        Self {
            arena,
            identity: DeclarationStorageIdentity::default(),
            by_symbol: Arc::new(by_symbol),
        }
    }

    pub(crate) fn storage_identity(&self) -> DeclarationStorageIdentity {
        self.identity.clone()
    }

    pub fn append_to_span(
        &mut self,
        span: &mut HandleSpan<DomainDefinition>,
        domain: DomainDefinition,
    ) -> Handle<DomainDefinition> {
        self.identity = DeclarationStorageIdentity::default();
        let before_len = self.arena.len();
        let handle = self.arena.append_to_span(span, domain);
        let added = self.arena.len().saturating_sub(before_len);
        if added == 1 {
            let symbol = self.arena.get(handle).symbol;
            if symbol.is_valid() {
                let rows = Arc::make_mut(&mut self.by_symbol)
                    .entry(symbol)
                    .or_default();
                insert_domain_handle_ordered(rows, handle);
            }
        } else if added > 1 {
            self.record_span(*span);
        }
        handle
    }

    pub fn project(
        &mut self,
        span: HandleSpan<DomainDefinition>,
        keep: impl FnMut(&DomainDefinition) -> bool,
    ) -> HandleSpan<DomainDefinition> {
        self.identity = DeclarationStorageIdentity::default();
        let before_len = self.arena.len();
        let projected = self.arena.project(span, keep);
        if self.arena.len() > before_len {
            self.record_span(projected);
        }
        projected
    }

    pub fn get_mut(&mut self, handle: Handle<DomainDefinition>) -> DomainMut<'_> {
        self.identity = DeclarationStorageIdentity::default();
        let old_symbol = self.arena.get(handle).symbol;
        DomainMut {
            table: self,
            handle,
            old_symbol,
        }
    }

    pub(crate) fn first_position_for_symbol(
        &self,
        roster: HandleSpan<DomainDefinition>,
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
            .find_map(|&handle| domain_roster_offset(roster, live_len, handle))
            .map(|position| position as usize)
    }

    fn reindex_symbol_change(
        &mut self,
        handle: Handle<DomainDefinition>,
        old_symbol: SymbolHandle,
        new_symbol: SymbolHandle,
    ) {
        let map = Arc::make_mut(&mut self.by_symbol);
        if old_symbol.is_valid()
            && let Some(rows) = map.get_mut(&old_symbol)
        {
            rows.retain(|&existing| existing != handle);
            if rows.is_empty() {
                map.remove(&old_symbol);
            }
        }
        if new_symbol.is_valid() {
            insert_domain_handle_ordered(map.entry(new_symbol).or_default(), handle);
        }
    }

    fn record_span(&mut self, span: HandleSpan<DomainDefinition>) {
        if span.is_empty() {
            return;
        }
        let map = Arc::make_mut(&mut self.by_symbol);
        for (offset, domain) in self.arena.span_or_empty(span).iter().enumerate() {
            if domain.symbol.is_valid() {
                insert_domain_handle_ordered(
                    map.entry(domain.symbol).or_default(),
                    span.handle_at(offset as u32),
                );
            }
        }
    }
}

fn domain_roster_offset(
    roster: HandleSpan<DomainDefinition>,
    live_len: u32,
    handle: Handle<DomainDefinition>,
) -> Option<u32> {
    if handle.generation() != roster.start().generation() {
        return None;
    }
    let offset = handle
        .arena_index()
        .checked_sub(roster.start().arena_index())?;
    (offset < live_len).then_some(offset)
}

fn insert_domain_handle_ordered(
    rows: &mut Vec<Handle<DomainDefinition>>,
    handle: Handle<DomainDefinition>,
) {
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

#[cfg(test)]
mod tests {
    use super::*;
    use record_storage::{RecordLimits, decode, encode, shared_allocation_bytes};
    use std::alloc::Layout;

    #[test]
    fn record_recovery_charges_rooted_storage_and_its_fresh_identity() {
        let original = SpelledDeclarationTable::<u32>::default();
        let limits = RecordLimits::default();
        let bytes = encode(&original, limits).unwrap();
        assert_eq!(bytes, encode(&Arena::<u32>::new(), limits).unwrap());
        let identity = shared_allocation_bytes(Layout::new::<()>()).unwrap();
        let rooted = shared_allocation_bytes(Layout::new::<u32>()).unwrap()
            + shared_allocation_bytes(Layout::new::<Vec<u32>>()).unwrap()
            + std::mem::size_of::<Arc<Vec<u32>>>();
        assert!(
            decode::<arena::RootedArena<u32>>(
                &bytes,
                RecordLimits {
                    allocation: rooted,
                    ..limits
                }
            )
            .is_ok()
        );
        for allocation in [identity, rooted, rooted + identity - 1] {
            assert!(
                decode::<SpelledDeclarationTable<u32>>(
                    &bytes,
                    RecordLimits {
                        allocation,
                        ..limits
                    }
                )
                .is_err()
            );
        }
        let recovered: SpelledDeclarationTable<u32> = decode(
            &bytes,
            RecordLimits {
                allocation: rooted + identity,
                ..limits
            },
        )
        .unwrap();
        assert_eq!(recovered, original);
        assert!(recovered.storage_identity() != original.storage_identity());
    }
}
