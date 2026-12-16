/* Symbol-resolved machine declaration storage. */

use super::flat_symbol_position_map::FlatSymbolPositionMap;
use crate::source_resolved::machine::Machine;
use arena::{Handle, OrderedRootArena};
use record_storage::{Record, RecordError, RecordReader, RecordWriter};
use std::ops::Deref;
use std::sync::Arc;
use symbols::SymbolHandle;

#[derive(Clone, Default)]
pub struct MachineDeclarations {
    arena: OrderedRootArena<Machine>,
    // Maps each valid machine symbol to `(first_position, has_duplicate)`.
    positions: Option<Arc<FlatSymbolPositionMap<(usize, bool)>>>,
}

impl PartialEq for MachineDeclarations {
    fn eq(&self, other: &Self) -> bool {
        self.arena == other.arena
    }
}

impl Eq for MachineDeclarations {}

impl Record for MachineDeclarations {
    fn write(&self, writer: &mut RecordWriter) -> Result<(), RecordError> {
        self.arena.write(writer)
    }

    fn read<Context>(reader: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        OrderedRootArena::<Machine>::read(reader).map(Self::from)
    }
}

impl From<OrderedRootArena<Machine>> for MachineDeclarations {
    fn from(arena: OrderedRootArena<Machine>) -> Self {
        let mut declarations = Self {
            arena,
            positions: None,
        };
        declarations.rebuild_positions();
        declarations
    }
}

impl std::fmt::Debug for MachineDeclarations {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.arena, formatter)
    }
}

impl Deref for MachineDeclarations {
    type Target = OrderedRootArena<Machine>;

    fn deref(&self) -> &Self::Target {
        &self.arena
    }
}

impl<'arena> IntoIterator for &'arena MachineDeclarations {
    type Item = &'arena Machine;
    type IntoIter = <&'arena OrderedRootArena<Machine> as IntoIterator>::IntoIter;

    fn into_iter(self) -> Self::IntoIter {
        self.arena.iter()
    }
}

impl MachineDeclarations {
    pub fn push(&mut self, machine: Machine) -> Handle<Machine> {
        let position = self.arena.len();
        let symbol = machine.symbol;
        let handle = self.arena.push(machine);
        if symbol.is_valid() {
            Self::record_position(
                Arc::make_mut(
                    self.positions
                        .get_or_insert_with(|| Arc::new(FlatSymbolPositionMap::new())),
                ),
                symbol,
                position,
            );
        }
        handle
    }

    pub fn retain(&mut self, keep: impl FnMut(&Machine) -> bool) {
        let before_len = self.arena.len();
        self.arena.retain(keep);
        if self.arena.len() != before_len {
            self.rebuild_positions();
        }
    }

    pub fn for_each_mut(&mut self, mut visit: impl FnMut(&mut Machine)) {
        let mut symbols_changed = false;
        self.arena.for_each_mut(|machine| {
            let before = machine.symbol;
            visit(machine);
            if machine.symbol != before {
                symbols_changed = true;
            }
        });
        if symbols_changed {
            self.rebuild_positions();
        }
    }

    pub fn for_each_mut_from(&mut self, start: usize, mut visit: impl FnMut(&mut Machine)) {
        if start == 0 {
            self.for_each_mut(visit);
            return;
        }
        let len = self.arena.len();
        if start >= len {
            return;
        }
        let mut symbols_changed = false;
        for index in start..len {
            let machine = &mut self.arena[index];
            let before = machine.symbol;
            visit(machine);
            if machine.symbol != before {
                symbols_changed = true;
            }
        }
        if symbols_changed {
            self.rebuild_positions();
        }
    }

    pub fn mutate_at(&mut self, position: usize, visit: impl FnOnce(&mut Machine)) {
        let before = self.arena[position].symbol;
        visit(&mut self.arena[position]);
        let after = self.arena[position].symbol;
        if after != before {
            self.update_symbol_at(position, before, after);
        }
    }

    pub fn set_symbol(&mut self, position: usize, symbol: SymbolHandle) {
        self.mutate_at(position, |machine| machine.symbol = symbol);
    }

    pub fn mutate_handle(&mut self, handle: Handle<Machine>, visit: impl FnOnce(&mut Machine)) {
        let before = self.arena.get(handle).symbol;
        visit(self.arena.get_mut(handle));
        if self.arena.get(handle).symbol != before {
            self.rebuild_positions();
        }
    }

    pub fn replace_arena(&mut self, arena: OrderedRootArena<Machine>) {
        self.arena = arena;
        self.rebuild_positions();
    }

    pub fn by_symbol(&self, symbol: SymbolHandle) -> Option<&Machine> {
        self.symbol_position(symbol)
            .map(|(position, _)| &self.arena[position])
    }

    pub fn unique_by_symbol(&self, symbol: SymbolHandle) -> Option<&Machine> {
        self.symbol_position(symbol)
            .filter(|(_, duplicate)| !duplicate)
            .map(|(position, _)| &self.arena[position])
    }

    pub fn symbol_position(&self, symbol: SymbolHandle) -> Option<(usize, bool)> {
        if !symbol.is_valid() {
            return None;
        }
        self.positions.as_ref()?.get(symbol).copied()
    }

    fn record_position(
        positions: &mut FlatSymbolPositionMap<(usize, bool)>,
        symbol: SymbolHandle,
        position: usize,
    ) {
        if !symbol.is_valid() {
            return;
        }
        if let Some(entry) = positions.get_mut(symbol) {
            entry.0 = entry.0.min(position);
            entry.1 = true;
        } else {
            positions.insert(symbol, (position, false));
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
            for (position, machine) in self.arena.iter().enumerate() {
                Self::record_position(positions, machine.symbol, position);
            }
            if positions.is_empty() {
                self.positions = None;
            }
        } else {
            let mut positions = FlatSymbolPositionMap::new();
            positions.reserve(self.arena.len());
            for (position, machine) in self.arena.iter().enumerate() {
                Self::record_position(&mut positions, machine.symbol, position);
            }
            self.positions = (!positions.is_empty()).then(|| Arc::new(positions));
        }
    }

    fn update_symbol_at(&mut self, position: usize, before: SymbolHandle, after: SymbolHandle) {
        if before == after {
            return;
        }
        if before.is_valid() {
            let needs_rebuild = match self
                .positions
                .as_ref()
                .and_then(|map| map.get(before))
                .copied()
            {
                Some((recorded, false)) if recorded == position => {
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
            );
        }
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::MachineDeclarations;
    use crate::source_resolved::machine::Machine;
    use arena::OrderedRootArena;
    use symbols::SymbolHandle;

    fn machine(symbol: SymbolHandle, is_public: bool) -> Machine {
        Machine {
            symbol,
            is_public,
            ..Machine::default()
        }
    }

    #[test]
    fn selection_keeps_first_duplicate_and_exact_symbol_generation() {
        let symbol = SymbolHandle::from_parts(3, 1);
        let next_generation = SymbolHandle::from_parts(3, 2);
        let mut declarations = MachineDeclarations::default();
        let hidden = declarations.push(machine(symbol, false));
        declarations.push(machine(next_generation, false));
        declarations.push(machine(symbol, true));
        assert!(!declarations.by_symbol(symbol).unwrap().is_public);
        assert!(declarations.unique_by_symbol(symbol).is_none());
        assert!(!declarations.by_symbol(next_generation).unwrap().is_public);
        assert!(declarations.unique_by_symbol(next_generation).is_some());
        declarations.retain(|machine| machine.symbol != symbol || machine.is_public);
        assert!(declarations.by_symbol(symbol).unwrap().is_public);
        assert!(declarations.unique_by_symbol(symbol).is_some());
        assert!(!declarations.contains(hidden));
        assert!(!declarations.get(hidden).is_public);
        declarations.retain(|machine| machine.symbol == symbol);
        assert!(declarations.by_symbol(next_generation).is_none());
    }

    #[test]
    fn mutable_storage_and_clones_cannot_share_stale_positions() {
        let original = SymbolHandle::from_parts(1, 1);
        let replacement = SymbolHandle::from_parts(2, 1);
        let mut declarations = MachineDeclarations::default();
        let handle = declarations.push(machine(original, false));
        assert!(declarations.by_symbol(original).is_some());
        let clone = declarations.clone();
        declarations.mutate_handle(handle, |machine| machine.symbol = replacement);
        assert!(declarations.by_symbol(original).is_none());
        assert!(declarations.by_symbol(replacement).is_some());
        assert!(clone.by_symbol(original).is_some());
        assert!(clone.by_symbol(replacement).is_none());
        declarations.set_symbol(0, original);
        assert!(declarations.by_symbol(replacement).is_none());
        declarations.for_each_mut(|machine| machine.symbol = replacement);
        assert!(declarations.by_symbol(original).is_none());
        declarations.push(machine(original, true));
        assert!(declarations.by_symbol(original).unwrap().is_public);
    }

    #[test]
    fn replacing_arena_storage_replaces_derived_relationships() {
        let original = SymbolHandle::from_parts(1, 1);
        let replacement = SymbolHandle::from_parts(2, 1);
        let mut declarations = MachineDeclarations::default();
        declarations.push(machine(original, false));
        assert!(declarations.by_symbol(original).is_some());
        let mut unrelated = OrderedRootArena::default();
        unrelated.push(machine(replacement, true));
        assert_ne!(declarations.revision(), unrelated.revision());
        declarations.replace_arena(unrelated);
        assert!(declarations.by_symbol(original).is_none());
        assert!(declarations.by_symbol(replacement).unwrap().is_public);
        let mut unrelated = OrderedRootArena::default();
        unrelated.push(machine(original, false));
        declarations = unrelated.into();
        assert!(declarations.by_symbol(original).is_some());
        assert!(declarations.by_symbol(replacement).is_none());
    }

    #[test]
    fn out_of_order_symbol_assignment_preserves_earliest_position() {
        let first = SymbolHandle::from_parts(1, 1);
        let second = SymbolHandle::from_parts(2, 1);
        let mut declarations = MachineDeclarations::default();
        declarations.push(machine(SymbolHandle::invalid(), true));
        declarations.push(machine(second, false));
        assert!(declarations.by_symbol(SymbolHandle::invalid()).is_none());
        assert!(!declarations.by_symbol(second).unwrap().is_public);

        // Assigning `second` to slot 0 makes slot 0 the first duplicate.
        declarations.set_symbol(0, second);
        assert!(declarations.by_symbol(second).unwrap().is_public);
        assert!(declarations.unique_by_symbol(second).is_none());

        // Moving slot 0 to `first` restores slot 1 as unique for `second`.
        declarations.set_symbol(0, first);
        assert!(declarations.unique_by_symbol(first).unwrap().is_public);
        assert!(!declarations.unique_by_symbol(second).unwrap().is_public);
    }
}
