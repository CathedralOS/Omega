use crate::source_state::declaration_index::SymbolRows;
use crate::source_state::machine::Machine;
use arena::{Arena, Handle, HandleSpan, OwnedIndex};
use symbols::SymbolHandle;

pub(crate) type MachinePositionIndex = SymbolRows<u32>;

#[derive(Clone, Default)]
struct RetainedDeclarationIndex {
    rows: SymbolRows<Option<Handle<Machine>>>,
}

fn symbol_key(symbol: SymbolHandle) -> (u32, u32) {
    (symbol.arena_index(), symbol.generation())
}

impl RetainedDeclarationIndex {
    fn build(arena: &arena::RootedArena<Machine>) -> Self {
        let mut declarations = arena
            .iter()
            .map(|(handle, machine)| (machine.symbol, handle))
            .collect::<Vec<_>>();
        declarations.sort_by_key(|(symbol, _)| symbol_key(*symbol));
        let mut rows: Vec<(SymbolHandle, Option<Handle<Machine>>)> = Vec::new();
        for (symbol, handle) in declarations {
            if let Some((previous, selected)) = rows.last_mut()
                && *previous == symbol
            {
                if selected.is_some_and(|first| arena.get(first) != arena.get(handle)) {
                    *selected = None;
                }
            } else {
                rows.push((symbol, Some(handle)));
            }
        }
        Self {
            rows: SymbolRows::new(rows),
        }
    }

    fn declaration(&self, symbol: SymbolHandle) -> Option<Handle<Machine>> {
        *self.rows.first(symbol)?
    }
}

#[derive(Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct MachineDeclarationTable {
    arena: arena::RootedArena<Machine>,
    roots: OwnedIndex<MachinePositionIndex, HandleSpan<Machine>>,
    retained: OwnedIndex<RetainedDeclarationIndex, ()>,
}

impl From<Arena<Machine>> for MachineDeclarationTable {
    fn from(arena: Arena<Machine>) -> Self {
        Self {
            arena: arena.into(),
            roots: OwnedIndex::default(),
            retained: OwnedIndex::default(),
        }
    }
}

impl std::fmt::Debug for MachineDeclarationTable {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.arena, formatter)
    }
}

impl std::ops::Deref for MachineDeclarationTable {
    type Target = arena::RootedArena<Machine>;

    fn deref(&self) -> &Self::Target {
        &self.arena
    }
}

impl std::ops::DerefMut for MachineDeclarationTable {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.roots.clear();
        self.retained.clear();
        &mut self.arena
    }
}

impl MachineDeclarationTable {
    pub(crate) fn with_root_index<Result>(
        &self,
        roster: HandleSpan<Machine>,
        read: impl FnOnce(&MachinePositionIndex) -> Result,
    ) -> Result {
        self.roots.with(
            roster,
            || {
                SymbolRows::new(
                    self.arena
                        .span_or_empty(roster)
                        .iter()
                        .enumerate()
                        .map(|(position, machine)| (machine.symbol, position as u32))
                        .collect(),
                )
            },
            read,
        )
    }

    pub(crate) fn retained_declaration(&self, symbol: SymbolHandle) -> Option<&Machine> {
        let handle = self.retained.with(
            (),
            || RetainedDeclarationIndex::build(&self.arena),
            |index| index.declaration(symbol),
        )?;
        Some(self.arena.get(handle))
    }

    pub(crate) fn seal(&mut self) {
        self.retained
            .with((), || RetainedDeclarationIndex::build(&self.arena), |_| ());
        self.roots.seal_with(SymbolRows::densify);
        self.retained.seal_with(|index| index.rows.densify());
    }

    pub(crate) fn unseal(&mut self) {
        self.roots.unseal();
        self.retained.unseal();
    }
}
