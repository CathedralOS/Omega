/* Symbol-resolved data declaration storage. */

use crate::source_resolved::data::DataDefinition;
use arena::{Handle, HandleKeyMap, OrderedRootArena};
use record_storage::{Record, RecordError, RecordReader, RecordWriter};
use std::ops::Deref;
use std::sync::Arc;
use symbols::SymbolHandle;

#[derive(Clone, Default)]
pub struct DataDefinitions {
    arena: OrderedRootArena<DataDefinition>,
    // Maps each valid data symbol to `(first_position, has_duplicate)`.
    positions: Arc<HandleKeyMap<SymbolHandle, (u32, bool)>>,
}

impl PartialEq for DataDefinitions {
    fn eq(&self, other: &Self) -> bool {
        self.arena == other.arena
    }
}

impl Eq for DataDefinitions {}

impl Record for DataDefinitions {
    fn write(&self, writer: &mut RecordWriter) -> Result<(), RecordError> {
        self.arena.write(writer)
    }

    fn read<Context>(reader: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        OrderedRootArena::<DataDefinition>::read(reader).map(Self::from)
    }
}

impl From<OrderedRootArena<DataDefinition>> for DataDefinitions {
    fn from(arena: OrderedRootArena<DataDefinition>) -> Self {
        let mut definitions = Self {
            arena,
            positions: Arc::default(),
        };
        definitions.rebuild_positions();
        definitions
    }
}

impl std::fmt::Debug for DataDefinitions {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.arena, formatter)
    }
}

impl Deref for DataDefinitions {
    type Target = OrderedRootArena<DataDefinition>;

    fn deref(&self) -> &Self::Target {
        &self.arena
    }
}

impl<'arena> IntoIterator for &'arena DataDefinitions {
    type Item = &'arena DataDefinition;
    type IntoIter = <&'arena OrderedRootArena<DataDefinition> as IntoIterator>::IntoIter;

    fn into_iter(self) -> Self::IntoIter {
        self.arena.iter()
    }
}

impl DataDefinitions {
    pub fn push(&mut self, definition: DataDefinition) -> Handle<DataDefinition> {
        let position = self.arena.len() as u32;
        let symbol = definition.symbol;
        let handle = self.arena.push(definition);
        if symbol.is_valid() {
            Self::record_position(Arc::make_mut(&mut self.positions), symbol, position);
        }
        handle
    }

    pub fn retain(&mut self, keep: impl FnMut(&DataDefinition) -> bool) {
        let before_len = self.arena.len();
        self.arena.retain(keep);
        if self.arena.len() != before_len {
            self.rebuild_positions();
        }
    }

    pub fn for_each_mut(&mut self, mut visit: impl FnMut(&mut DataDefinition)) {
        let mut symbols_changed = false;
        self.arena.for_each_mut(|definition| {
            let before = definition.symbol;
            visit(definition);
            if definition.symbol != before {
                symbols_changed = true;
            }
        });
        if symbols_changed {
            self.rebuild_positions();
        }
    }

    pub fn mutate_at(&mut self, position: usize, visit: impl FnOnce(&mut DataDefinition)) {
        let before = self.arena[position].symbol;
        visit(&mut self.arena[position]);
        let after = self.arena[position].symbol;
        if after != before {
            self.update_symbol_at(position as u32, before, after);
        }
    }

    pub fn set_symbol(&mut self, position: usize, symbol: SymbolHandle) {
        self.mutate_at(position, |definition| definition.symbol = symbol);
    }

    pub fn mutate_handle(
        &mut self,
        handle: Handle<DataDefinition>,
        visit: impl FnOnce(&mut DataDefinition),
    ) {
        let before = self.arena.get(handle).symbol;
        visit(self.arena.get_mut(handle));
        if self.arena.get(handle).symbol != before {
            self.rebuild_positions();
        }
    }

    pub fn replace_arena(&mut self, arena: OrderedRootArena<DataDefinition>) {
        self.arena = arena;
        self.rebuild_positions();
    }

    pub fn position_by_symbol(&self, symbol: SymbolHandle) -> Option<u32> {
        self.symbol_position(symbol).map(|(position, _)| position)
    }

    pub fn symbol_position(&self, symbol: SymbolHandle) -> Option<(u32, bool)> {
        if !symbol.is_valid() {
            return None;
        }
        self.positions.get(&symbol).copied()
    }

    pub fn by_symbol(&self, symbol: SymbolHandle) -> Option<&DataDefinition> {
        self.position_by_symbol(symbol)
            .map(|position| &self.arena[position as usize])
    }

    /// Returns the first declaration and the first generic declaration for a valid symbol.
    pub fn by_symbol_with_generic(
        &self,
        symbol: SymbolHandle,
    ) -> (Option<&DataDefinition>, Option<&DataDefinition>) {
        let Some((position, has_duplicate)) = self.symbol_position(symbol) else {
            return (None, None);
        };
        let position = position as usize;
        let first = &self.arena[position];
        let generic = if !first.type_parameters.is_empty() {
            Some(first)
        } else if has_duplicate {
            // A later declaration can be the first generic match.
            ((position + 1)..self.arena.len())
                .map(|position| &self.arena[position])
                .find(|data| data.symbol == symbol && !data.type_parameters.is_empty())
        } else {
            None
        };
        (Some(first), generic)
    }

    pub fn unique_by_symbol(&self, symbol: SymbolHandle) -> Option<&DataDefinition> {
        self.symbol_position(symbol)
            .filter(|(_, duplicate)| !duplicate)
            .map(|(position, _)| &self.arena[position as usize])
    }

    fn record_position(
        positions: &mut HandleKeyMap<SymbolHandle, (u32, bool)>,
        symbol: SymbolHandle,
        position: u32,
    ) {
        if !symbol.is_valid() {
            return;
        }
        positions
            .entry(symbol)
            .and_modify(|entry| {
                entry.0 = entry.0.min(position);
                entry.1 = true;
            })
            .or_insert((position, false));
    }

    fn rebuild_positions(&mut self) {
        if let Some(positions) = Arc::get_mut(&mut self.positions) {
            positions.clear();
            for (position, definition) in self.arena.iter().enumerate() {
                Self::record_position(positions, definition.symbol, position as u32);
            }
        } else {
            let mut positions = HandleKeyMap::default();
            for (position, definition) in self.arena.iter().enumerate() {
                Self::record_position(&mut positions, definition.symbol, position as u32);
            }
            self.positions = Arc::new(positions);
        }
    }

    fn update_symbol_at(&mut self, position: u32, before: SymbolHandle, after: SymbolHandle) {
        if before == after {
            return;
        }
        if before.is_valid() {
            let needs_rebuild = match self.positions.get(&before).copied() {
                Some((recorded, false)) if recorded == position => {
                    Arc::make_mut(&mut self.positions).remove(&before);
                    false
                }
                Some(_) => true,
                None => false,
            };
            if needs_rebuild {
                self.rebuild_positions();
                return;
            }
        }
        if after.is_valid() {
            Self::record_position(Arc::make_mut(&mut self.positions), after, position);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::DataDefinitions;
    use crate::source_resolved::data::DataDefinition;
    use arena::{Handle, HandleSpan, OrderedRootArena};
    use symbols::SymbolHandle;

    fn definition(symbol: SymbolHandle, is_public: bool) -> DataDefinition {
        DataDefinition {
            symbol,
            is_public,
            ..DataDefinition::default()
        }
    }

    fn generic_definition(symbol: SymbolHandle, parameter_index: u32) -> DataDefinition {
        let mut data = definition(symbol, false);
        data.type_parameters = HandleSpan::from_parts(Handle::from_parts(parameter_index, 1), 1);
        data
    }

    #[test]
    fn attached_generic_owner_is_both_matches() {
        let symbol = SymbolHandle::from_parts(3, 1);
        let mut definitions = DataDefinitions::default();
        definitions.push(generic_definition(symbol, 0));

        let (owner, generic_owner) = definitions.by_symbol_with_generic(symbol);
        assert_eq!(owner, Some(&definitions[0]));
        assert_eq!(generic_owner, owner);
    }

    #[test]
    fn unattached_machine_has_no_owner() {
        let mut definitions = DataDefinitions::default();
        definitions.push(generic_definition(SymbolHandle::from_parts(3, 1), 0));

        assert_eq!(
            definitions.by_symbol_with_generic(SymbolHandle::invalid()),
            (None, None)
        );
    }

    #[test]
    fn first_generic_owner_can_follow_the_first_declaration() {
        let symbol = SymbolHandle::from_parts(3, 1);
        let mut definitions = DataDefinitions::default();
        definitions.push(definition(symbol, false));
        definitions.push(generic_definition(SymbolHandle::from_parts(3, 2), 0));
        definitions.push(generic_definition(symbol, 1));
        definitions.push(generic_definition(symbol, 2));

        let (owner, generic_owner) = definitions.by_symbol_with_generic(symbol);
        assert_eq!(owner, Some(&definitions[0]));
        assert_eq!(generic_owner, Some(&definitions[2]));
    }

    #[test]
    fn invalid_declaration_cannot_be_an_owner() {
        let invalid = SymbolHandle::invalid();
        let mut definitions = DataDefinitions::default();
        definitions.push(generic_definition(invalid, 0));

        assert_eq!(definitions.by_symbol_with_generic(invalid), (None, None));
        assert!(definitions.by_symbol(invalid).is_none());
    }

    #[test]
    fn positions_track_duplicates_generations_and_out_of_order_updates() {
        let first = SymbolHandle::from_parts(3, 1);
        let next_generation = SymbolHandle::from_parts(3, 2);
        let mut definitions = DataDefinitions::default();
        definitions.push(definition(SymbolHandle::invalid(), false));
        definitions.push(definition(first, false));
        definitions.push(definition(next_generation, true));
        assert!(
            definitions
                .position_by_symbol(SymbolHandle::invalid())
                .is_none()
        );
        assert_eq!(definitions.symbol_position(first), Some((1, false)));
        assert_eq!(
            definitions.symbol_position(next_generation),
            Some((2, false))
        );

        definitions.set_symbol(0, first);
        assert_eq!(definitions.symbol_position(first), Some((0, true)));
        assert!(definitions.unique_by_symbol(first).is_none());

        definitions.retain(|data| data.symbol == next_generation);
        assert!(definitions.position_by_symbol(first).is_none());
        assert_eq!(definitions.position_by_symbol(next_generation), Some(0));

        let mut arena = OrderedRootArena::default();
        arena.push(definition(first, true));
        definitions.replace_arena(arena);
        assert!(definitions.unique_by_symbol(first).unwrap().is_public);
        assert!(definitions.position_by_symbol(next_generation).is_none());
    }
}
