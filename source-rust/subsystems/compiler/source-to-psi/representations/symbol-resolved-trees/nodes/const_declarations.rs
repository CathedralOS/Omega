/* Symbol-resolved constant declaration storage. */

use super::flat_symbol_position_map::FlatSymbolPositionMap;
use crate::source_resolved::constant::ConstDeclaration;
use arena::{Handle, OrderedRootArena};
use record_storage::{Record, RecordError, RecordReader, RecordWriter};
use std::ops::Deref;
use std::sync::Arc;
use symbols::SymbolHandle;

#[derive(Clone, Default)]
pub struct ConstDeclarations {
    arena: OrderedRootArena<ConstDeclaration>,
    positions: Option<Arc<FlatSymbolPositionMap<(usize, bool)>>>,
}

impl PartialEq for ConstDeclarations {
    fn eq(&self, other: &Self) -> bool {
        self.arena == other.arena
    }
}

impl Eq for ConstDeclarations {}

impl Record for ConstDeclarations {
    fn write(&self, writer: &mut RecordWriter) -> Result<(), RecordError> {
        self.arena.write(writer)
    }

    fn read<Context>(reader: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        OrderedRootArena::<ConstDeclaration>::read(reader).map(Self::from)
    }
}

impl From<OrderedRootArena<ConstDeclaration>> for ConstDeclarations {
    fn from(arena: OrderedRootArena<ConstDeclaration>) -> Self {
        let mut declarations = Self {
            arena,
            positions: None,
        };
        declarations.rebuild_positions();
        declarations
    }
}

impl std::fmt::Debug for ConstDeclarations {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.arena, formatter)
    }
}

impl Deref for ConstDeclarations {
    type Target = OrderedRootArena<ConstDeclaration>;

    fn deref(&self) -> &Self::Target {
        &self.arena
    }
}

impl<'arena> IntoIterator for &'arena ConstDeclarations {
    type Item = &'arena ConstDeclaration;
    type IntoIter = <&'arena OrderedRootArena<ConstDeclaration> as IntoIterator>::IntoIter;

    fn into_iter(self) -> Self::IntoIter {
        self.arena.iter()
    }
}

impl ConstDeclarations {
    pub fn push(&mut self, declaration: ConstDeclaration) -> Handle<ConstDeclaration> {
        let position = self.arena.len();
        let symbol = declaration.symbol;
        let handle = self.arena.push(declaration);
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

    pub fn retain(&mut self, keep: impl FnMut(&ConstDeclaration) -> bool) {
        let before_len = self.arena.len();
        self.arena.retain(keep);
        if self.arena.len() != before_len {
            self.rebuild_positions();
        }
    }

    pub fn for_each_mut(&mut self, mut visit: impl FnMut(&mut ConstDeclaration)) {
        let mut symbols_changed = false;
        self.arena.for_each_mut(|declaration| {
            let before = declaration.symbol;
            visit(declaration);
            if declaration.symbol != before {
                symbols_changed = true;
            }
        });
        if symbols_changed {
            self.rebuild_positions();
        }
    }

    pub fn for_each_mut_from(
        &mut self,
        start: usize,
        mut visit: impl FnMut(&mut ConstDeclaration),
    ) {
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
            let declaration = &mut self.arena[index];
            let before = declaration.symbol;
            visit(declaration);
            if declaration.symbol != before {
                symbols_changed = true;
            }
        }
        if symbols_changed {
            self.rebuild_positions();
        }
    }

    pub fn mutate_at(&mut self, position: usize, visit: impl FnOnce(&mut ConstDeclaration)) {
        let before = self.arena[position].symbol;
        visit(&mut self.arena[position]);
        let after = self.arena[position].symbol;
        if after != before {
            self.update_symbol_at(position, before, after);
        }
    }

    pub fn set_symbol(&mut self, position: usize, symbol: SymbolHandle) {
        self.mutate_at(position, |declaration| declaration.symbol = symbol);
    }

    pub fn mutate_handle(
        &mut self,
        handle: Handle<ConstDeclaration>,
        visit: impl FnOnce(&mut ConstDeclaration),
    ) {
        let before = self.arena.get(handle).symbol;
        visit(self.arena.get_mut(handle));
        if self.arena.get(handle).symbol != before {
            self.rebuild_positions();
        }
    }

    /// Batch-mutate entries by handle and refresh the symbol index once.
    pub fn update_handles(&mut self, visit: impl FnOnce(&mut OrderedRootArena<ConstDeclaration>)) {
        visit(&mut self.arena);
        self.rebuild_positions();
    }

    pub fn replace_arena(&mut self, arena: OrderedRootArena<ConstDeclaration>) {
        self.arena = arena;
        self.rebuild_positions();
    }

    pub fn by_symbol(&self, symbol: SymbolHandle) -> Option<&ConstDeclaration> {
        self.symbol_position(symbol)
            .map(|(position, _)| &self.arena[position])
    }

    pub fn unique_by_symbol(&self, symbol: SymbolHandle) -> Option<&ConstDeclaration> {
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
            for (position, declaration) in self.arena.iter().enumerate() {
                Self::record_position(positions, declaration.symbol, position);
            }
            if positions.is_empty() {
                self.positions = None;
            }
        } else {
            let mut positions = FlatSymbolPositionMap::new();
            positions.reserve(self.arena.len());
            for (position, declaration) in self.arena.iter().enumerate() {
                Self::record_position(&mut positions, declaration.symbol, position);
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
mod tests {
    use super::ConstDeclarations;
    use crate::source_resolved::constant::ConstDeclaration;
    use symbols::SymbolHandle;

    fn const_decl(symbol: SymbolHandle, is_public: bool) -> ConstDeclaration {
        ConstDeclaration {
            symbol,
            is_public,
            ..ConstDeclaration::default()
        }
    }

    #[test]
    fn const_declarations_index_tracks_duplicates_and_mutations() {
        let first = SymbolHandle::from_parts(3, 1);
        let next_gen = SymbolHandle::from_parts(3, 2);
        let other = SymbolHandle::from_parts(4, 1);
        let mut declarations = ConstDeclarations::default();
        let h0 = declarations.push(const_decl(first, false));
        declarations.push(const_decl(next_gen, true));
        declarations.push(const_decl(first, true));

        assert_eq!(declarations.symbol_position(first), Some((0, true)));
        assert_eq!(declarations.symbol_position(next_gen), Some((1, false)));
        assert!(!declarations.by_symbol(first).unwrap().is_public);
        assert!(declarations.unique_by_symbol(first).is_none());
        assert!(declarations.unique_by_symbol(next_gen).unwrap().is_public);

        declarations.update_handles(|arena| {
            arena.get_mut(h0).symbol = other;
        });
        assert_eq!(declarations.symbol_position(other), Some((0, false)));
        assert_eq!(declarations.symbol_position(first), Some((2, false)));
        assert!(declarations.unique_by_symbol(first).unwrap().is_public);
    }
}
