use crate::source_state::data::DataDefinition;
use arena::{Arena, Handle, HandleKeyMap, HandleSpan, RootedArena};
use std::sync::Arc;
use symbols::SymbolHandle;

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::source_state::name::Identifier;
    use crate::source_state::{FrozenTypedTrees, TypedTrees};

    fn definition(symbol: SymbolHandle, name: &str) -> DataDefinition {
        DataDefinition {
            symbol,
            name: Identifier::generated(name),
            ..DataDefinition::default()
        }
    }

    fn assert_fresh_rows(program: &TypedTrees, symbols: &[SymbolHandle], names: &[&str]) {
        let definitions = program.data_definitions();
        for &symbol in symbols {
            let positions: Vec<_> = definitions
                .iter()
                .enumerate()
                .filter(|(_, definition)| symbol.is_valid() && definition.symbol == symbol)
                .map(|(position, _)| position as u32)
                .collect();
            let first = positions.first().map(|position| *position as usize);
            let unique = match positions.as_slice() {
                [position] => Some(&definitions[*position as usize]),
                _ => None,
            };
            assert_eq!(
                program.data_definition_positions_for_symbol(symbol),
                positions
            );
            assert_eq!(program.data_definition_position_by_symbol(symbol), first);
            assert_eq!(
                program.data_definition_by_symbol(symbol),
                first.map(|position| &definitions[position])
            );
            assert_eq!(program.unique_data_definition_by_symbol(symbol), unique);
        }
        for &name in names {
            let positions: Vec<_> = definitions
                .iter()
                .enumerate()
                .filter(|(_, definition)| definition.name.as_str() == name)
                .map(|(position, _)| position as u32)
                .collect();
            assert_eq!(program.data_definition_positions_for_name(name), positions);
        }
    }

    #[test]
    fn data_definition_rows_preserve_unique_and_first_match_queries() {
        let original = SymbolHandle::from_parts(1, 1);
        let next_generation = SymbolHandle::from_parts(1, 2);
        let other = SymbolHandle::from_parts(2, 1);
        let missing = SymbolHandle::from_parts(1, 3);
        let invalid = SymbolHandle::invalid();
        let symbols = [original, next_generation, other, missing, invalid];
        let names = ["Shared", "Replacement", "Duplicate", "Distinct", "Missing"];
        let mut program = TypedTrees::default();
        assert_fresh_rows(&program, &symbols, &names);
        for (symbol, name) in [
            (original, "Shared"),
            (next_generation, "Replacement"),
            (original, "Duplicate"),
            (invalid, "Shared"),
            (other, "Distinct"),
        ] {
            program.push_data_definition(definition(symbol, name));
            assert_fresh_rows(&program, &symbols, &names);
        }
        assert_eq!(
            program.data_definition_positions_for_symbol(original),
            [0, 2]
        );
        assert_eq!(program.data_definition_positions_for_name("Shared"), [0, 3]);
        assert_eq!(
            program
                .data_definition_by_symbol(original)
                .unwrap()
                .name
                .as_str(),
            "Shared"
        );
        assert!(program.unique_data_definition_by_symbol(original).is_none());
        assert!(
            program
                .unique_data_definition_by_symbol(next_generation)
                .is_some()
        );
    }

    #[test]
    fn data_definition_rows_follow_storage_and_roster_changes() {
        let original = SymbolHandle::from_parts(1, 1);
        let replacement = SymbolHandle::from_parts(2, 1);
        let other = SymbolHandle::from_parts(3, 1);
        let symbols = [original, replacement, other, SymbolHandle::invalid()];
        let names = ["First", "Second", "Replacement"];
        let mut program = TypedTrees::default();
        program.push_data_definition(definition(original, "First"));
        program.push_data_definition(definition(other, "Second"));
        let roster = program.roots.data_definitions;
        assert_fresh_rows(&program, &symbols, &names);

        let revision = program.tables.data_definitions.revision();
        program
            .tables
            .data_definitions
            .mutate_handle(roster.start(), |definition| {
                definition.symbol = replacement;
            });
        assert_ne!(program.tables.data_definitions.revision(), revision);
        program.roots.data_definitions = HandleSpan::from_parts(roster.start(), 1);
        assert_fresh_rows(&program, &symbols, &names);
        program.roots.data_definitions = roster;
        assert_fresh_rows(&program, &symbols, &names);

        let mut snapshot = program.clone();
        snapshot
            .tables
            .data_definitions
            .mutate_handle(roster.start(), |definition| {
                definition.symbol = original;
            });
        assert_fresh_rows(&snapshot, &symbols, &names);
        assert_fresh_rows(&program, &symbols, &names);
        assert!(program.unique_data_definition_by_symbol(original).is_none());
        assert!(
            snapshot
                .unique_data_definition_by_symbol(original)
                .is_some()
        );

        let frozen = FrozenTypedTrees::from(program);
        assert_fresh_rows(&frozen, &symbols, &names);
        let mut program = frozen.into_inner();
        program
            .tables
            .data_definitions
            .mutate_handle(roster.start(), |definition| {
                definition.symbol = original;
            });
        assert_fresh_rows(&program, &symbols, &names);
        assert_fresh_rows(&FrozenTypedTrees::from(program), &symbols, &names);

        let mut program = TypedTrees::default();
        program.push_data_definition(definition(original, "First"));
        assert_fresh_rows(&program, &symbols, &names);
        let mut incoming = Arena::default();
        let mut incoming_roster = HandleSpan::empty();
        let incoming_handle =
            incoming.append_to_span(&mut incoming_roster, definition(replacement, "Replacement"));
        assert_ne!(
            incoming.revision(),
            program.tables.data_definitions.revision()
        );
        assert_eq!(incoming_handle, program.roots.data_definitions.start());
        program.tables.data_definitions.replace_arena(incoming);
        assert_fresh_rows(&program, &symbols, &names);

        // Interleaving an unindexed application view forces the next root push to relocate
        // the roster span; queries must still match the relocated roster positions.
        program
            .tables
            .data_definitions
            .insert_application_view(definition(replacement, "Replacement"));
        program.push_data_definition(definition(other, "Second"));
        assert_fresh_rows(&program, &symbols, &names);

        let mut source = TypedTrees::default();
        source.push_data_definition(definition(other, "Second"));
        assert_fresh_rows(&source, &symbols, &names);
        program.tables.data_definitions = source.tables.data_definitions.clone();
        program.roots.data_definitions = source.roots.data_definitions;
        assert_fresh_rows(&program, &symbols, &names);
        program.tables = snapshot.tables.clone();
        program.roots = snapshot.roots.clone();
        assert_fresh_rows(&program, &symbols, &names);
        assert_fresh_rows(&source, &symbols, &names);
    }
}

#[derive(Clone, Default)]
pub struct DataDefinitionTable {
    arena: RootedArena<DataDefinition>,
    by_symbol: Arc<HandleKeyMap<SymbolHandle, Vec<Handle<DataDefinition>>>>,
    by_name: Arc<HandleKeyMap<Box<str>, Vec<Handle<DataDefinition>>>>,
}

impl PartialEq for DataDefinitionTable {
    fn eq(&self, other: &Self) -> bool {
        self.arena == other.arena
    }
}

impl Eq for DataDefinitionTable {}

impl record_storage::Record for DataDefinitionTable {
    fn write(
        &self,
        writer: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        self.arena.write(writer)
    }

    fn read<Context>(
        reader: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let arena = RootedArena::<DataDefinition>::read(reader)?;
        Ok(Self::from_rooted_arena(arena))
    }
}

impl From<Arena<DataDefinition>> for DataDefinitionTable {
    fn from(arena: Arena<DataDefinition>) -> Self {
        Self::from_rooted_arena(arena.into())
    }
}

impl From<RootedArena<DataDefinition>> for DataDefinitionTable {
    fn from(arena: RootedArena<DataDefinition>) -> Self {
        Self::from_rooted_arena(arena)
    }
}

impl std::fmt::Debug for DataDefinitionTable {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.arena, formatter)
    }
}

impl std::ops::Deref for DataDefinitionTable {
    type Target = RootedArena<DataDefinition>;

    fn deref(&self) -> &Self::Target {
        &self.arena
    }
}

impl DataDefinitionTable {
    pub fn from_rooted_arena(arena: RootedArena<DataDefinition>) -> Self {
        let mut by_symbol: HandleKeyMap<SymbolHandle, Vec<Handle<DataDefinition>>> =
            HandleKeyMap::default();
        let mut by_name: HandleKeyMap<Box<str>, Vec<Handle<DataDefinition>>> =
            HandleKeyMap::default();
        for (handle, definition) in arena.iter() {
            if definition.symbol.is_valid() {
                by_symbol.entry(definition.symbol).or_default().push(handle);
            }
            by_name
                .entry(definition.name.as_str().into())
                .or_default()
                .push(handle);
        }
        Self {
            arena,
            by_symbol: Arc::new(by_symbol),
            by_name: Arc::new(by_name),
        }
    }

    /// Store an instantiated data-application view outside the root declaration
    /// roster. Root queries filter by the roster span, so skipping index
    /// insertion avoids retaining non-root handles in the root lookup maps.
    pub fn insert_application_view(
        &mut self,
        definition: DataDefinition,
    ) -> Handle<DataDefinition> {
        self.arena.insert(definition)
    }

    pub fn project(
        &mut self,
        span: HandleSpan<DataDefinition>,
        keep: impl FnMut(&DataDefinition) -> bool,
    ) -> HandleSpan<DataDefinition> {
        let before_len = self.arena.len();
        let projected = self.arena.project(span, keep);
        if self.arena.len() > before_len {
            self.record_span(projected);
        }
        projected
    }

    pub fn append_to_span(
        &mut self,
        span: &mut HandleSpan<DataDefinition>,
        definition: DataDefinition,
    ) -> Handle<DataDefinition> {
        let before_len = self.arena.len();
        let handle = self.arena.append_to_span(span, definition);
        let added = self.arena.len().saturating_sub(before_len);
        if added == 1 {
            let symbol = self.arena.get(handle).symbol;
            let name = self.arena.get(handle).name.as_str();
            if symbol.is_valid() {
                let rows = Arc::make_mut(&mut self.by_symbol)
                    .entry(symbol)
                    .or_default();
                insert_handle_ordered(rows, handle);
            }
            let by_name = Arc::make_mut(&mut self.by_name);
            if let Some(rows) = by_name.get_mut(name) {
                insert_handle_ordered(rows, handle);
            } else {
                by_name.insert(name.into(), vec![handle]);
            }
        } else if added > 1 {
            self.record_span(*span);
        }
        handle
    }

    pub fn mutate_handle<R>(
        &mut self,
        handle: Handle<DataDefinition>,
        edit: impl FnOnce(&mut DataDefinition) -> R,
    ) -> R {
        let old_symbol = self.arena.get(handle).symbol;
        let old_name = self.arena.get(handle).name.clone();
        let result = edit(self.arena.get_mut(handle));
        let new_symbol = self.arena.get(handle).symbol;
        let new_name = self.arena.get(handle).name.as_str();
        if old_symbol != new_symbol {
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
        if old_name.as_str() != new_name {
            let map = Arc::make_mut(&mut self.by_name);
            if let Some(rows) = map.get_mut(old_name.as_str()) {
                rows.retain(|&existing| existing != handle);
                if rows.is_empty() {
                    map.remove(old_name.as_str());
                }
            }
            if let Some(rows) = map.get_mut(new_name) {
                insert_handle_ordered(rows, handle);
            } else {
                map.insert(new_name.into(), vec![handle]);
            }
        }
        result
    }

    pub fn replace_arena(&mut self, arena: impl Into<RootedArena<DataDefinition>>) {
        *self = Self::from_rooted_arena(arena.into());
    }

    pub(crate) fn first_position_for_symbol(
        &self,
        roster: HandleSpan<DataDefinition>,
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

    pub(crate) fn unique_position_for_symbol(
        &self,
        roster: HandleSpan<DataDefinition>,
        symbol: SymbolHandle,
    ) -> Option<usize> {
        if !symbol.is_valid() {
            return None;
        }
        let live_len = self.arena.span_or_empty(roster).len() as u32;
        if live_len == 0 {
            return None;
        }
        let mut matches = self
            .by_symbol
            .get(&symbol)?
            .iter()
            .filter_map(|&handle| roster_offset(roster, live_len, handle));
        let first = matches.next()?;
        matches.next().is_none().then_some(first as usize)
    }

    pub(crate) fn positions_for_symbol(
        &self,
        roster: HandleSpan<DataDefinition>,
        symbol: SymbolHandle,
    ) -> Vec<u32> {
        if !symbol.is_valid() {
            return Vec::new();
        }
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

    pub(crate) fn positions_for_name(
        &self,
        roster: HandleSpan<DataDefinition>,
        name: &str,
    ) -> Vec<u32> {
        let live_len = self.arena.span_or_empty(roster).len() as u32;
        if live_len == 0 {
            return Vec::new();
        }
        self.by_name
            .get(name)
            .map(|handles| {
                handles
                    .iter()
                    .filter_map(|&handle| roster_offset(roster, live_len, handle))
                    .collect()
            })
            .unwrap_or_default()
    }

    fn record_span(&mut self, span: HandleSpan<DataDefinition>) {
        if span.is_empty() {
            return;
        }
        let by_symbol = Arc::make_mut(&mut self.by_symbol);
        let by_name = Arc::make_mut(&mut self.by_name);
        for (offset, definition) in self.arena.span_or_empty(span).iter().enumerate() {
            let handle = span.handle_at(offset as u32);
            if definition.symbol.is_valid() {
                insert_handle_ordered(by_symbol.entry(definition.symbol).or_default(), handle);
            }
            let name = definition.name.as_str();
            if let Some(rows) = by_name.get_mut(name) {
                insert_handle_ordered(rows, handle);
            } else {
                by_name.insert(name.into(), vec![handle]);
            }
        }
    }
}

fn roster_offset(
    roster: HandleSpan<DataDefinition>,
    live_len: u32,
    handle: Handle<DataDefinition>,
) -> Option<u32> {
    if handle.generation() != roster.start().generation() {
        return None;
    }
    let offset = handle
        .arena_index()
        .checked_sub(roster.start().arena_index())?;
    (offset < live_len).then_some(offset)
}

fn insert_handle_ordered(rows: &mut Vec<Handle<DataDefinition>>, handle: Handle<DataDefinition>) {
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
