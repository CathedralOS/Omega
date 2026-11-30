use crate::source_state::data::DataDefinition;
use crate::source_state::declaration_index::SymbolRows;
use arena::{Arena, Handle, HandleSpan, OwnedIndex};
use symbols::SymbolHandle;

use arena::HandleKeyMap as HashMap;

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
            program.with_data_definition_index(|index| {
                assert_eq!(index.positions_for_symbol(symbol), positions.as_slice());
            });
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
            .get_mut(roster.start())
            .symbol = replacement;
        assert_ne!(program.tables.data_definitions.revision(), revision);
        program.roots.data_definitions = HandleSpan::from_parts(roster.start(), 1);
        assert_fresh_rows(&program, &symbols, &names);
        program.roots.data_definitions = roster;
        assert_fresh_rows(&program, &symbols, &names);

        let mut snapshot = program.clone();
        snapshot
            .tables
            .data_definitions
            .get_mut(roster.start())
            .symbol = original;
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
            .get_mut(roster.start())
            .symbol = original;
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
        *program.tables.data_definitions = incoming.into();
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
pub struct DataDefinitionIndex {
    by_symbol: SymbolRows<u32>,
    by_name: HashMap<Box<str>, Vec<u32>>,
}

impl DataDefinitionIndex {
    pub fn positions_for_symbol(&self, symbol: SymbolHandle) -> &[u32] {
        self.by_symbol.get(symbol)
    }

    pub(crate) fn first_position(&self, symbol: SymbolHandle) -> Option<usize> {
        self.by_symbol
            .first(symbol)
            .map(|position| *position as usize)
    }

    pub(crate) fn positions_for_name(&self, name: &str) -> &[u32] {
        self.by_name.get(name).map(Vec::as_slice).unwrap_or(&[])
    }

    fn build(definitions: arena::RootRows<'_, DataDefinition>) -> Self {
        let mut by_symbol = Vec::with_capacity(definitions.len());
        let mut by_name: HashMap<Box<str>, Vec<u32>> = HashMap::default();
        for (position, definition) in definitions.iter().enumerate() {
            let position = position as u32;
            if definition.symbol.is_valid() {
                by_symbol.push((definition.symbol, position));
            }
            by_name
                .entry(definition.name.as_str().into())
                .or_default()
                .push(position);
        }
        Self {
            by_symbol: SymbolRows::new(by_symbol),
            by_name,
        }
    }
}

#[derive(Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct DataDefinitionTable {
    arena: arena::RootedArena<DataDefinition>,
    index: OwnedIndex<DataDefinitionIndex, (HandleSpan<DataDefinition>, usize)>,
}

impl From<Arena<DataDefinition>> for DataDefinitionTable {
    fn from(arena: Arena<DataDefinition>) -> Self {
        Self {
            arena: arena.into(),
            index: OwnedIndex::default(),
        }
    }
}

impl std::fmt::Debug for DataDefinitionTable {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.arena, formatter)
    }
}

impl std::ops::Deref for DataDefinitionTable {
    type Target = arena::RootedArena<DataDefinition>;

    fn deref(&self) -> &Self::Target {
        &self.arena
    }
}

impl std::ops::DerefMut for DataDefinitionTable {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.index.clear();
        &mut self.arena
    }
}

impl DataDefinitionTable {
    pub fn insert(&mut self, definition: DataDefinition) -> Handle<DataDefinition> {
        let before = self.arena.append_epoch();
        let handle = self.arena.insert(definition);
        let appended = before.zip(self.arena.append_epoch()).is_some_and(
            |((before_epoch, before_len), (after_epoch, after_len))| {
                before_epoch == after_epoch && before_len.checked_add(1) == Some(after_len)
            },
        );
        if !appended {
            self.index.clear();
        }
        handle
    }

    pub(crate) fn with_index<Result>(
        &self,
        roster: HandleSpan<DataDefinition>,
        read: impl FnOnce(&DataDefinitionIndex) -> Result,
    ) -> Result {
        let definitions = self.arena.span_or_empty(roster);
        self.index.with(
            (roster, definitions.len()),
            || DataDefinitionIndex::build(definitions),
            read,
        )
    }

    pub(crate) fn seal(&mut self) {
        self.index.seal_with(|index| index.by_symbol.densify());
    }

    pub(crate) fn unseal(&mut self) {
        self.index.unseal();
    }
}
