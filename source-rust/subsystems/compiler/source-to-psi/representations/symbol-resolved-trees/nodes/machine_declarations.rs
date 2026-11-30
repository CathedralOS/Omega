/* Symbol-resolved machine declaration storage. */

use crate::source_resolved::machine::Machine;
use arena::{OrderedRootArena, OwnedIndex};
use std::ops::{Deref, DerefMut};
use symbols::SymbolHandle;

#[derive(Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct MachineDeclarations {
    arena: OrderedRootArena<Machine>,
    positions: OwnedIndex<Vec<(SymbolHandle, usize)>, ()>,
}

impl From<OrderedRootArena<Machine>> for MachineDeclarations {
    fn from(arena: OrderedRootArena<Machine>) -> Self {
        Self {
            arena,
            positions: OwnedIndex::default(),
        }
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

impl DerefMut for MachineDeclarations {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.positions.clear();
        &mut self.arena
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
    pub fn by_symbol(&self, symbol: SymbolHandle) -> Option<&Machine> {
        self.symbol_position(symbol)
            .map(|(position, _)| &self.arena[position])
    }

    pub fn unique_by_symbol(&self, symbol: SymbolHandle) -> Option<&Machine> {
        self.symbol_position(symbol)
            .filter(|(_, duplicate)| !duplicate)
            .map(|(position, _)| &self.arena[position])
    }

    fn symbol_position(&self, symbol: SymbolHandle) -> Option<(usize, bool)> {
        self.positions.with(
            (),
            || {
                let mut positions = self
                    .arena
                    .iter()
                    .enumerate()
                    .map(|(position, machine)| (machine.symbol, position))
                    .collect::<Vec<_>>();
                positions.sort_by_key(|(symbol, _)| (symbol.arena_index(), symbol.generation()));
                positions
            },
            |positions| {
                let key = (symbol.arena_index(), symbol.generation());
                let first = positions.partition_point(|(candidate, _)| {
                    (candidate.arena_index(), candidate.generation()) < key
                });
                positions
                    .get(first)
                    .filter(|(candidate, _)| *candidate == symbol)
                    .map(|(_, position)| {
                        (
                            *position,
                            positions
                                .get(first + 1)
                                .is_some_and(|(candidate, _)| *candidate == symbol),
                        )
                    })
            },
        )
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
        declarations.get_mut(handle).symbol = replacement;
        assert!(declarations.by_symbol(original).is_none());
        assert!(declarations.by_symbol(replacement).is_some());
        assert!(clone.by_symbol(original).is_some());
        assert!(clone.by_symbol(replacement).is_none());
        declarations[0].symbol = original;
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
        *declarations = unrelated;
        assert!(declarations.by_symbol(original).is_none());
        assert!(declarations.by_symbol(replacement).unwrap().is_public);
        let mut unrelated = OrderedRootArena::default();
        unrelated.push(machine(original, false));
        declarations = unrelated.into();
        assert!(declarations.by_symbol(original).is_some());
        assert!(declarations.by_symbol(replacement).is_none());
    }
}
