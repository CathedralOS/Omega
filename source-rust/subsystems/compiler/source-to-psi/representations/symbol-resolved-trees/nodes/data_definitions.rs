/* Symbol-resolved data declaration storage. */

use super::flat_symbol_position_map::FlatSymbolPositionMap;
use crate::source_resolved::data::DataDefinition;
use arena::{Handle, OrderedRootArena};
use record_storage::{Record, RecordError, RecordReader, RecordWriter};
use std::ops::Deref;
use std::sync::Arc;
use symbols::SymbolHandle;

#[derive(Clone, Default)]
pub struct DataDefinitions {
    arena: OrderedRootArena<DataDefinition>,
    positions: Option<Arc<FlatSymbolPositionMap<DeclarationPositions>>>,
}

#[derive(Clone, Copy)]
struct DeclarationPositions {
    first: u32,
    first_generic: Option<u32>,
    has_duplicate: bool,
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
            positions: None,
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
        let is_generic = !definition.type_parameters.is_empty();
        let handle = self.arena.push(definition);
        if symbol.is_valid() {
            Self::record_position(
                Arc::make_mut(
                    self.positions
                        .get_or_insert_with(|| Arc::new(FlatSymbolPositionMap::new())),
                ),
                symbol,
                position,
                is_generic,
            );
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
        let mut positions_changed = false;
        self.arena.for_each_mut(|definition| {
            let before = Self::index_key(definition);
            visit(definition);
            positions_changed |= Self::index_key(definition) != before;
        });
        if positions_changed {
            self.rebuild_positions();
        }
    }

    pub fn for_each_mut_from(&mut self, start: usize, mut visit: impl FnMut(&mut DataDefinition)) {
        if start == 0 {
            self.for_each_mut(visit);
            return;
        }
        let len = self.arena.len();
        if start >= len {
            return;
        }
        let mut positions_changed = false;
        for index in start..len {
            let definition = &mut self.arena[index];
            let before = Self::index_key(definition);
            visit(definition);
            positions_changed |= Self::index_key(definition) != before;
        }
        if positions_changed {
            self.rebuild_positions();
        }
    }

    pub fn mutate_at(&mut self, position: usize, visit: impl FnOnce(&mut DataDefinition)) {
        let before = Self::index_key(&self.arena[position]);
        visit(&mut self.arena[position]);
        let after = Self::index_key(&self.arena[position]);
        if after != before {
            self.update_position(position as u32, before.0, after.0, after.1);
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
        let before = Self::index_key(self.arena.get(handle));
        visit(self.arena.get_mut(handle));
        if Self::index_key(self.arena.get(handle)) != before {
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
        self.declaration_positions(symbol)
            .map(|positions| (positions.first, positions.has_duplicate))
    }

    pub fn by_symbol(&self, symbol: SymbolHandle) -> Option<&DataDefinition> {
        self.position_by_symbol(symbol)
            .map(|position| &self.arena[position as usize])
    }

    /// Returns the first declaration and the first declaration with type parameters
    /// in arena order. The two positions can differ for duplicate symbols.
    pub fn by_symbol_with_first_generic(
        &self,
        symbol: SymbolHandle,
    ) -> Option<(&DataDefinition, Option<&DataDefinition>)> {
        let positions = self.declaration_positions(symbol)?;
        Some((
            &self.arena[positions.first as usize],
            positions
                .first_generic
                .map(|position| &self.arena[position as usize]),
        ))
    }

    pub fn unique_by_symbol(&self, symbol: SymbolHandle) -> Option<&DataDefinition> {
        self.symbol_position(symbol)
            .filter(|(_, duplicate)| !duplicate)
            .map(|(position, _)| &self.arena[position as usize])
    }

    fn declaration_positions(&self, symbol: SymbolHandle) -> Option<&DeclarationPositions> {
        if !symbol.is_valid() {
            return None;
        }
        self.positions.as_ref()?.get(symbol)
    }

    fn index_key(definition: &DataDefinition) -> (SymbolHandle, bool) {
        (
            definition.symbol,
            definition.symbol.is_valid() && !definition.type_parameters.is_empty(),
        )
    }

    fn record_position(
        positions: &mut FlatSymbolPositionMap<DeclarationPositions>,
        symbol: SymbolHandle,
        position: u32,
        is_generic: bool,
    ) {
        if !symbol.is_valid() {
            return;
        }
        if let Some(entry) = positions.get_mut(symbol) {
            entry.first = entry.first.min(position);
            entry.has_duplicate = true;
            if is_generic {
                entry.first_generic = Some(
                    entry
                        .first_generic
                        .map_or(position, |first| first.min(position)),
                );
            }
        } else {
            positions.insert(
                symbol,
                DeclarationPositions {
                    first: position,
                    first_generic: is_generic.then_some(position),
                    has_duplicate: false,
                },
            );
        }
    }

    fn rebuild_positions(&mut self) {
        if self.arena.is_empty() {
            self.positions = None;
            return;
        }
        if let Some(arc) = self.positions.as_mut()
            && let Some(positions) = Arc::get_mut(arc)
        {
            positions.clear();
            positions.reserve(self.arena.len());
            for (position, definition) in self.arena.iter().enumerate() {
                let (symbol, is_generic) = Self::index_key(definition);
                Self::record_position(positions, symbol, position as u32, is_generic);
            }
            if positions.is_empty() {
                self.positions = None;
            }
        } else {
            let mut positions = FlatSymbolPositionMap::new();
            positions.reserve(self.arena.len());
            for (position, definition) in self.arena.iter().enumerate() {
                let (symbol, is_generic) = Self::index_key(definition);
                Self::record_position(&mut positions, symbol, position as u32, is_generic);
            }
            self.positions = (!positions.is_empty()).then(|| Arc::new(positions));
        }
    }

    fn update_position(
        &mut self,
        position: u32,
        before: SymbolHandle,
        after: SymbolHandle,
        is_generic: bool,
    ) {
        if before.is_valid() {
            let needs_rebuild = match self
                .positions
                .as_ref()
                .and_then(|map| map.get(before))
                .copied()
            {
                Some(entry) if !entry.has_duplicate && entry.first == position => {
                    if let Some(arc) = self.positions.as_mut() {
                        let map = Arc::make_mut(arc);
                        map.remove(before);
                        if map.is_empty() {
                            self.positions = None;
                        }
                    }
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
            Self::record_position(
                Arc::make_mut(
                    self.positions
                        .get_or_insert_with(|| Arc::new(FlatSymbolPositionMap::new())),
                ),
                after,
                position,
                is_generic,
            );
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

    #[test]
    fn generic_positions_follow_parameter_edits_and_retention() {
        let symbol = SymbolHandle::from_parts(3, 1);
        let generic_span = HandleSpan::from_parts(Handle::from_parts(1, 1), 1);
        let mut definitions = DataDefinitions::default();
        let first = definitions.push(definition(symbol, false));
        definitions.push(definition(symbol, true));

        definitions.mutate_at(1, |data| data.type_parameters = generic_span);
        let (first_data, first_generic) = definitions.by_symbol_with_first_generic(symbol).unwrap();
        assert!(!first_data.is_public);
        assert!(first_generic.unwrap().is_public);

        definitions.mutate_handle(first, |data| data.type_parameters = generic_span);
        let (_, first_generic) = definitions.by_symbol_with_first_generic(symbol).unwrap();
        assert!(!first_generic.unwrap().is_public);

        definitions.retain(|data| data.is_public);
        let (first_data, first_generic) = definitions.by_symbol_with_first_generic(symbol).unwrap();
        assert!(std::ptr::eq(first_data, first_generic.unwrap()));

        definitions.for_each_mut(|data| data.type_parameters = HandleSpan::empty());
        let (_, first_generic) = definitions.by_symbol_with_first_generic(symbol).unwrap();
        assert!(first_generic.is_none());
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
