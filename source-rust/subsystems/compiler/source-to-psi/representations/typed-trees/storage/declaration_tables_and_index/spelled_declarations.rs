use crate::name::Identifier;
use crate::source_state::domain::DomainDefinition;
use crate::source_state::operator::OperatorDefinition;
use arena::{Arena, Handle, HandleKeyMap, HandleSpan, RootedArena};
use language_core::OperatorSpelling;
use std::collections::HashMap;
use std::ops::{Deref, DerefMut};
use std::sync::Arc;
use symbols::SymbolHandle;

fn domain_relative_spellings(name: &str) -> Vec<&str> {
    let mut spellings = vec![name];
    if let Some((_, members)) = name.split_once("::") {
        spellings.push(members);
    }
    let leaf = name.rsplit("::").next().unwrap_or(name);
    if leaf != name {
        spellings.push(leaf);
    }
    spellings.sort_unstable();
    spellings.dedup();
    spellings
}

#[derive(Clone)]
pub struct DomainDeclarationTable {
    arena: RootedArena<DomainDefinition>,
    by_symbol: Arc<HandleKeyMap<SymbolHandle, Vec<Handle<DomainDefinition>>>>,
    by_operator: Arc<HandleKeyMap<Handle<OperatorDefinition>, Vec<Handle<DomainDefinition>>>>,
    by_relative_spelling: Arc<HashMap<Box<str>, Vec<Handle<DomainDefinition>>>>,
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
        <RootedArena<DomainDefinition> as record_storage::Record>::read(input)
            .map(Self::from_rooted_arena)
    }
}

/// Mutable handle guard for a row in [`DomainDeclarationTable`]. Reindexes
/// `by_symbol`, `by_operator`, and `by_relative_spelling` on drop only if
/// those keys changed.
pub struct DomainMut<'a> {
    table: &'a mut DomainDeclarationTable,
    handle: Handle<DomainDefinition>,
    old_symbol: SymbolHandle,
    old_operators: HandleSpan<OperatorDefinition>,
    old_name: Identifier,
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
        let (new_symbol, new_operators, new_name) = {
            let domain = self.table.arena.get(self.handle);
            (domain.symbol, domain.operators, domain.name.clone())
        };
        if self.old_symbol != new_symbol {
            self.table
                .reindex_symbol_change(self.handle, self.old_symbol, new_symbol);
        }
        if self.old_operators != new_operators {
            self.table
                .reindex_operators_change(self.handle, self.old_operators, new_operators);
        }
        if self.old_name != new_name {
            self.table
                .reindex_name_change(self.handle, self.old_name.as_str(), new_name.as_str());
        }
    }
}

impl DomainDeclarationTable {
    pub fn from_rooted_arena(arena: RootedArena<DomainDefinition>) -> Self {
        let mut by_symbol: HandleKeyMap<SymbolHandle, Vec<Handle<DomainDefinition>>> =
            HandleKeyMap::default();
        let mut by_operator: HandleKeyMap<
            Handle<OperatorDefinition>,
            Vec<Handle<DomainDefinition>>,
        > = HandleKeyMap::default();
        let mut by_relative_spelling: HashMap<Box<str>, Vec<Handle<DomainDefinition>>> =
            HashMap::new();
        for (handle, domain) in arena.iter() {
            if domain.symbol.is_valid() {
                by_symbol.entry(domain.symbol).or_default().push(handle);
            }
            for operator in domain.operators.handles() {
                by_operator.entry(operator).or_default().push(handle);
            }
            for spelling in domain_relative_spellings(domain.name.as_str()) {
                by_relative_spelling
                    .entry(spelling.into())
                    .or_default()
                    .push(handle);
            }
        }
        Self {
            arena,
            by_symbol: Arc::new(by_symbol),
            by_operator: Arc::new(by_operator),
            by_relative_spelling: Arc::new(by_relative_spelling),
        }
    }

    pub fn append_to_span(
        &mut self,
        span: &mut HandleSpan<DomainDefinition>,
        domain: DomainDefinition,
    ) -> Handle<DomainDefinition> {
        let before_len = self.arena.len();
        let handle = self.arena.append_to_span(span, domain);
        let added = self.arena.len().saturating_sub(before_len);
        if added == 1 {
            let (symbol, operators, name) = {
                let row = self.arena.get(handle);
                (row.symbol, row.operators, row.name.clone())
            };
            if symbol.is_valid() {
                let rows = Arc::make_mut(&mut self.by_symbol)
                    .entry(symbol)
                    .or_default();
                insert_handle_ordered(rows, handle);
            }
            if !operators.is_empty() {
                let by_operator = Arc::make_mut(&mut self.by_operator);
                for operator in operators.handles() {
                    insert_handle_ordered(by_operator.entry(operator).or_default(), handle);
                }
            }
            let by_relative_spelling = Arc::make_mut(&mut self.by_relative_spelling);
            for spelling in domain_relative_spellings(name.as_str()) {
                insert_handle_ordered(
                    by_relative_spelling.entry(spelling.into()).or_default(),
                    handle,
                );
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
        let before_len = self.arena.len();
        let projected = self.arena.project(span, keep);
        if self.arena.len() > before_len {
            self.record_span(projected);
        }
        projected
    }

    pub fn get_mut(&mut self, handle: Handle<DomainDefinition>) -> DomainMut<'_> {
        let (old_symbol, old_operators, old_name) = {
            let domain = self.arena.get(handle);
            (domain.symbol, domain.operators, domain.name.clone())
        };
        DomainMut {
            table: self,
            handle,
            old_symbol,
            old_operators,
            old_name,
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
            .find_map(|&handle| roster_offset(roster, live_len, handle))
            .map(|position| position as usize)
    }

    pub(crate) fn positions_for_relative_spelling(
        &self,
        roster: HandleSpan<DomainDefinition>,
        spelling: &str,
    ) -> Vec<u32> {
        let live_len = self.arena.span_or_empty(roster).len() as u32;
        if live_len == 0 {
            return Vec::new();
        }
        let Some(handles) = self.by_relative_spelling.get(spelling) else {
            return Vec::new();
        };
        handles
            .iter()
            .filter_map(|&handle| roster_offset(roster, live_len, handle))
            .collect()
    }

    pub(crate) fn domains_owning_operator(
        &self,
        operator: Handle<OperatorDefinition>,
    ) -> &[Handle<DomainDefinition>] {
        self.by_operator
            .get(&operator)
            .map(Vec::as_slice)
            .unwrap_or(&[])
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
            insert_handle_ordered(map.entry(new_symbol).or_default(), handle);
        }
    }

    fn reindex_operators_change(
        &mut self,
        handle: Handle<DomainDefinition>,
        old_operators: HandleSpan<OperatorDefinition>,
        new_operators: HandleSpan<OperatorDefinition>,
    ) {
        let map = Arc::make_mut(&mut self.by_operator);
        for operator in old_operators.handles() {
            if let Some(rows) = map.get_mut(&operator) {
                rows.retain(|&existing| existing != handle);
                if rows.is_empty() {
                    map.remove(&operator);
                }
            }
        }
        for operator in new_operators.handles() {
            insert_handle_ordered(map.entry(operator).or_default(), handle);
        }
    }

    fn reindex_name_change(
        &mut self,
        handle: Handle<DomainDefinition>,
        old_name: &str,
        new_name: &str,
    ) {
        let map = Arc::make_mut(&mut self.by_relative_spelling);
        for spelling in domain_relative_spellings(old_name) {
            if let Some(rows) = map.get_mut(spelling) {
                rows.retain(|&existing| existing != handle);
                if rows.is_empty() {
                    map.remove(spelling);
                }
            }
        }
        for spelling in domain_relative_spellings(new_name) {
            insert_handle_ordered(map.entry(spelling.into()).or_default(), handle);
        }
    }

    fn record_span(&mut self, span: HandleSpan<DomainDefinition>) {
        if span.is_empty() {
            return;
        }
        let by_symbol = Arc::make_mut(&mut self.by_symbol);
        let by_operator = Arc::make_mut(&mut self.by_operator);
        let by_relative_spelling = Arc::make_mut(&mut self.by_relative_spelling);
        for (offset, domain) in self.arena.span_or_empty(span).iter().enumerate() {
            let handle = span.handle_at(offset as u32);
            if domain.symbol.is_valid() {
                insert_handle_ordered(by_symbol.entry(domain.symbol).or_default(), handle);
            }
            for operator in domain.operators.handles() {
                insert_handle_ordered(by_operator.entry(operator).or_default(), handle);
            }
            for spelling in domain_relative_spellings(domain.name.as_str()) {
                insert_handle_ordered(
                    by_relative_spelling.entry(spelling.into()).or_default(),
                    handle,
                );
            }
        }
    }
}

#[derive(Clone)]
pub struct OperatorDeclarationTable {
    arena: RootedArena<OperatorDefinition>,
    by_spelling: Arc<HandleKeyMap<OperatorSpelling, Vec<Handle<OperatorDefinition>>>>,
}

impl Default for OperatorDeclarationTable {
    fn default() -> Self {
        Self::from_rooted_arena(RootedArena::default())
    }
}

impl From<Arena<OperatorDefinition>> for OperatorDeclarationTable {
    fn from(arena: Arena<OperatorDefinition>) -> Self {
        Self::from_rooted_arena(arena.into())
    }
}

impl From<RootedArena<OperatorDefinition>> for OperatorDeclarationTable {
    fn from(arena: RootedArena<OperatorDefinition>) -> Self {
        Self::from_rooted_arena(arena)
    }
}

impl PartialEq for OperatorDeclarationTable {
    fn eq(&self, other: &Self) -> bool {
        self.arena == other.arena
    }
}

impl Eq for OperatorDeclarationTable {}

impl std::fmt::Debug for OperatorDeclarationTable {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.arena, formatter)
    }
}

impl Deref for OperatorDeclarationTable {
    type Target = RootedArena<OperatorDefinition>;

    fn deref(&self) -> &Self::Target {
        &self.arena
    }
}

impl record_storage::Record for OperatorDeclarationTable {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        record_storage::Record::write(&self.arena, output)
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        <RootedArena<OperatorDefinition> as record_storage::Record>::read(input)
            .map(Self::from_rooted_arena)
    }
}

/// Mutable handle guard for a row in [`OperatorDeclarationTable`]. Reindexes
/// `by_spelling` on drop only if the operator's `spelling` changed.
pub struct OperatorMut<'a> {
    table: &'a mut OperatorDeclarationTable,
    handle: Handle<OperatorDefinition>,
    old_spelling: Option<OperatorSpelling>,
}

impl Deref for OperatorMut<'_> {
    type Target = OperatorDefinition;

    fn deref(&self) -> &Self::Target {
        self.table.arena.get(self.handle)
    }
}

impl DerefMut for OperatorMut<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.table.arena.get_mut(self.handle)
    }
}

impl Drop for OperatorMut<'_> {
    fn drop(&mut self) {
        let new_spelling = self.table.arena.get(self.handle).spelling;
        if self.old_spelling != new_spelling {
            self.table
                .reindex_spelling_change(self.handle, self.old_spelling, new_spelling);
        }
    }
}

impl OperatorDeclarationTable {
    pub fn from_rooted_arena(arena: RootedArena<OperatorDefinition>) -> Self {
        let mut by_spelling: HandleKeyMap<OperatorSpelling, Vec<Handle<OperatorDefinition>>> =
            HandleKeyMap::default();
        for (handle, operator) in arena.iter() {
            if let Some(spelling) = operator.spelling {
                by_spelling.entry(spelling).or_default().push(handle);
            }
        }
        Self {
            arena,
            by_spelling: Arc::new(by_spelling),
        }
    }

    pub fn append_to_span(
        &mut self,
        span: &mut HandleSpan<OperatorDefinition>,
        operator: OperatorDefinition,
    ) -> Handle<OperatorDefinition> {
        let before_len = self.arena.len();
        let handle = self.arena.append_to_span(span, operator);
        let added = self.arena.len().saturating_sub(before_len);
        if added == 1 {
            if let Some(spelling) = self.arena.get(handle).spelling {
                let rows = Arc::make_mut(&mut self.by_spelling)
                    .entry(spelling)
                    .or_default();
                insert_handle_ordered(rows, handle);
            }
        } else if added > 1 {
            self.record_span(*span);
        }
        handle
    }

    pub fn project(
        &mut self,
        span: HandleSpan<OperatorDefinition>,
        keep: impl FnMut(&OperatorDefinition) -> bool,
    ) -> HandleSpan<OperatorDefinition> {
        let before_len = self.arena.len();
        let projected = self.arena.project(span, keep);
        if self.arena.len() > before_len {
            self.record_span(projected);
        }
        projected
    }

    pub fn get_mut(&mut self, handle: Handle<OperatorDefinition>) -> OperatorMut<'_> {
        let old_spelling = self.arena.get(handle).spelling;
        OperatorMut {
            table: self,
            handle,
            old_spelling,
        }
    }

    pub(crate) fn handles_for_spelling(
        &self,
        spelling: OperatorSpelling,
    ) -> &[Handle<OperatorDefinition>] {
        self.by_spelling
            .get(&spelling)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    fn reindex_spelling_change(
        &mut self,
        handle: Handle<OperatorDefinition>,
        old_spelling: Option<OperatorSpelling>,
        new_spelling: Option<OperatorSpelling>,
    ) {
        let map = Arc::make_mut(&mut self.by_spelling);
        if let Some(spelling) = old_spelling
            && let Some(rows) = map.get_mut(&spelling)
        {
            rows.retain(|&existing| existing != handle);
            if rows.is_empty() {
                map.remove(&spelling);
            }
        }
        if let Some(spelling) = new_spelling {
            insert_handle_ordered(map.entry(spelling).or_default(), handle);
        }
    }

    fn record_span(&mut self, span: HandleSpan<OperatorDefinition>) {
        if span.is_empty() {
            return;
        }
        let by_spelling = Arc::make_mut(&mut self.by_spelling);
        for (offset, operator) in self.arena.span_or_empty(span).iter().enumerate() {
            if let Some(spelling) = operator.spelling {
                insert_handle_ordered(
                    by_spelling.entry(spelling).or_default(),
                    span.handle_at(offset as u32),
                );
            }
        }
    }
}

pub(crate) fn roster_offset<T>(
    roster: HandleSpan<T>,
    live_len: u32,
    handle: Handle<T>,
) -> Option<u32> {
    if live_len == 0 || handle.generation() != roster.start().generation() {
        return None;
    }
    let offset = handle
        .arena_index()
        .checked_sub(roster.start().arena_index())?;
    (offset < live_len).then_some(offset)
}

fn insert_handle_ordered<T>(rows: &mut Vec<Handle<T>>, handle: Handle<T>) {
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
    fn domain_record_recovery_rebuilds_relative_spelling_index() {
        let mut original = DomainDeclarationTable::default();
        let mut roster = HandleSpan::default();
        original.append_to_span(
            &mut roster,
            DomainDefinition {
                name: Identifier::from("pkg::inner::Positive"),
                ..DomainDefinition::default()
            },
        );
        original.append_to_span(
            &mut roster,
            DomainDefinition {
                name: Identifier::from("Positive"),
                ..DomainDefinition::default()
            },
        );
        let limits = RecordLimits::default();
        let bytes = encode(&original, limits).unwrap();
        assert_eq!(bytes, encode(&original.arena, limits).unwrap());
        let recovered: DomainDeclarationTable = decode(&bytes, limits).unwrap();
        assert_eq!(recovered, original);
        assert_eq!(
            recovered.positions_for_relative_spelling(roster, "pkg::inner::Positive"),
            vec![0]
        );
        assert_eq!(
            recovered.positions_for_relative_spelling(roster, "inner::Positive"),
            vec![0]
        );
        assert_eq!(
            recovered.positions_for_relative_spelling(roster, "Positive"),
            vec![0, 1]
        );

        let empty = DomainDeclarationTable::default();
        let empty_bytes = encode(&empty, limits).unwrap();
        let rooted = shared_allocation_bytes(Layout::new::<DomainDefinition>()).unwrap()
            + shared_allocation_bytes(Layout::new::<Vec<DomainDefinition>>()).unwrap()
            + std::mem::size_of::<Arc<Vec<DomainDefinition>>>();
        let decoded_empty: DomainDeclarationTable = decode(
            &empty_bytes,
            RecordLimits {
                allocation: rooted,
                ..limits
            },
        )
        .unwrap();
        assert_eq!(decoded_empty, empty);
    }

    #[test]
    fn domain_relative_spelling_index_updates_on_domain_mut_rename() {
        let mut table = DomainDeclarationTable::default();
        let mut roster = HandleSpan::default();
        let handle = table.append_to_span(
            &mut roster,
            DomainDefinition {
                name: Identifier::from("math::NonZero"),
                ..DomainDefinition::default()
            },
        );
        assert_eq!(
            table.positions_for_relative_spelling(roster, "math::NonZero"),
            vec![0]
        );
        assert_eq!(
            table.positions_for_relative_spelling(roster, "NonZero"),
            vec![0]
        );

        {
            let mut domain = table.get_mut(handle);
            domain.name = Identifier::from("bounds::Positive");
        }
        assert!(
            table
                .positions_for_relative_spelling(roster, "math::NonZero")
                .is_empty()
        );
        assert!(
            table
                .positions_for_relative_spelling(roster, "NonZero")
                .is_empty()
        );
        assert_eq!(
            table.positions_for_relative_spelling(roster, "bounds::Positive"),
            vec![0]
        );
        assert_eq!(
            table.positions_for_relative_spelling(roster, "Positive"),
            vec![0]
        );
    }
}
