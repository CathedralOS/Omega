use crate::source_state::data::TypeParameter;
use arena::{Arena, Handle, HandleKeyMap, HandleSpan, RootedArena};
use std::sync::Arc;
use symbols::SymbolHandle;

#[derive(Clone, Default)]
pub struct TypeParameterTable {
    arena: RootedArena<TypeParameter>,
    by_symbol: Arc<HandleKeyMap<SymbolHandle, Vec<Handle<TypeParameter>>>>,
}

impl PartialEq for TypeParameterTable {
    fn eq(&self, other: &Self) -> bool {
        self.arena == other.arena
    }
}

impl Eq for TypeParameterTable {}

impl record_storage::Record for TypeParameterTable {
    fn write(
        &self,
        writer: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        self.arena.write(writer)
    }

    fn read<Context>(
        reader: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let arena = RootedArena::<TypeParameter>::read(reader)?;
        Ok(Self::from_rooted_arena(arena))
    }
}

impl From<Arena<TypeParameter>> for TypeParameterTable {
    fn from(arena: Arena<TypeParameter>) -> Self {
        Self::from_rooted_arena(arena.into())
    }
}

impl From<RootedArena<TypeParameter>> for TypeParameterTable {
    fn from(arena: RootedArena<TypeParameter>) -> Self {
        Self::from_rooted_arena(arena)
    }
}

impl std::fmt::Debug for TypeParameterTable {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.arena.fmt(f)
    }
}

impl std::ops::Deref for TypeParameterTable {
    type Target = RootedArena<TypeParameter>;
    fn deref(&self) -> &Self::Target {
        &self.arena
    }
}

impl TypeParameterTable {
    pub fn reserve(&mut self, additional: usize) {
        if additional == 0 {
            return;
        }
        self.arena.reserve(additional);
        Arc::make_mut(&mut self.by_symbol).reserve(additional);
    }

    pub fn from_rooted_arena(arena: RootedArena<TypeParameter>) -> Self {
        let mut by_symbol: HandleKeyMap<SymbolHandle, Vec<Handle<TypeParameter>>> =
            HandleKeyMap::default();
        for (handle, parameter) in arena.iter() {
            if parameter.symbol.is_valid() {
                by_symbol.entry(parameter.symbol).or_default().push(handle);
            }
        }
        Self {
            arena,
            by_symbol: Arc::new(by_symbol),
        }
    }

    pub fn handles_for_symbol(&self, symbol: SymbolHandle) -> &[Handle<TypeParameter>] {
        if !symbol.is_valid() {
            return &[];
        }
        self.by_symbol
            .get(&symbol)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    pub fn insert(&mut self, parameter: TypeParameter) -> Handle<TypeParameter> {
        let symbol = parameter.symbol;
        let handle = self.arena.insert(parameter);
        if symbol.is_valid() {
            let rows = Arc::make_mut(&mut self.by_symbol)
                .entry(symbol)
                .or_default();
            insert_handle_ordered(rows, handle);
        }
        handle
    }

    pub fn insert_many(
        &mut self,
        parameters: impl IntoIterator<Item = TypeParameter>,
    ) -> HandleSpan<TypeParameter> {
        let span = self.arena.insert_many(parameters);
        self.record_span(span);
        span
    }

    pub fn append_to_span(
        &mut self,
        span: &mut HandleSpan<TypeParameter>,
        parameter: TypeParameter,
    ) -> Handle<TypeParameter> {
        let before_len = self.arena.len();
        let handle = self.arena.append_to_span(span, parameter);
        let added = self.arena.len().saturating_sub(before_len);
        if added == 1 {
            let symbol = self.arena.get(handle).symbol;
            if symbol.is_valid() {
                let rows = Arc::make_mut(&mut self.by_symbol)
                    .entry(symbol)
                    .or_default();
                insert_handle_ordered(rows, handle);
            }
        } else if added > 1 {
            self.record_span(*span);
        }
        handle
    }

    pub fn mutate_handle<R>(
        &mut self,
        handle: Handle<TypeParameter>,
        edit: impl FnOnce(&mut TypeParameter) -> R,
    ) -> R {
        let old_symbol = self.arena.get(handle).symbol;
        let result = edit(self.arena.get_mut(handle));
        let new_symbol = self.arena.get(handle).symbol;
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
        result
    }

    pub fn set(&mut self, handle: Handle<TypeParameter>, parameter: TypeParameter) {
        self.mutate_handle(handle, |slot| *slot = parameter);
    }

    pub fn free(&mut self, handle: Handle<TypeParameter>) -> bool {
        if !self.arena.is_valid(handle) {
            return false;
        }
        let old_symbol = self.arena.get(handle).symbol;
        let freed = self.arena.free(handle);
        if freed
            && old_symbol.is_valid()
            && let Some(rows) = Arc::make_mut(&mut self.by_symbol).get_mut(&old_symbol)
        {
            rows.retain(|&existing| existing != handle);
            if rows.is_empty() {
                Arc::make_mut(&mut self.by_symbol).remove(&old_symbol);
            }
        }
        freed
    }

    pub fn replace_arena(&mut self, arena: impl Into<RootedArena<TypeParameter>>) {
        *self = Self::from_rooted_arena(arena.into());
    }

    fn record_span(&mut self, span: HandleSpan<TypeParameter>) {
        if span.is_empty()
            || !self
                .arena
                .span_or_empty(span)
                .iter()
                .any(|parameter| parameter.symbol.is_valid())
        {
            return;
        }
        let map = Arc::make_mut(&mut self.by_symbol);
        for (offset, parameter) in self.arena.span_or_empty(span).iter().enumerate() {
            if parameter.symbol.is_valid() {
                insert_handle_ordered(
                    map.entry(parameter.symbol).or_default(),
                    span.handle_at(offset as u32),
                );
            }
        }
    }
}

fn insert_handle_ordered(rows: &mut Vec<Handle<TypeParameter>>, handle: Handle<TypeParameter>) {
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
pub(crate) mod tests {
    use super::*;
    use crate::source_state::data::{MachineParameterContract, TypeParameterKind};
    use crate::source_state::name::Identifier;
    use crate::source_state::signature::StateSignature;
    use crate::source_state::{FrozenTypedTrees, TypedTrees};
    use symbols::SymbolHandle;

    fn parameter(symbol: SymbolHandle, name: &str, kind: TypeParameterKind) -> TypeParameter {
        TypeParameter {
            symbol,
            name: Identifier::generated(name),
            kind,
            bounds: Default::default(),
        }
    }
    fn callable(symbol: SymbolHandle, name: &str) -> TypeParameter {
        parameter(
            symbol,
            name,
            TypeParameterKind::Machine {
                contract: MachineParameterContract::Structural(Box::new(StateSignature {
                    name: Identifier::generated(name),
                    ..Default::default()
                })),
            },
        )
    }
    fn assert_queries(program: &TypedTrees, symbols: &[SymbolHandle]) {
        for &symbol in symbols {
            let rows = program
                .data_type_parameters
                .iter()
                .filter(|(_, p)| p.symbol == symbol && symbol.is_valid())
                .map(|(_, p)| p)
                .collect::<Vec<_>>();
            assert_eq!(
                program.first_data_type_parameter_by_symbol(symbol),
                rows.first().copied()
            );
            assert_eq!(
                program.data_type_parameter_by_symbol(symbol),
                rows.last().copied()
            );
            let retained = rows.iter().find_map(|p| {
                let TypeParameterKind::Machine { contract } = &p.kind else {
                    return None;
                };
                program.machine_parameter_contract_view(contract)
            });
            assert_eq!(
                program
                    .retained_static_machine_contract(symbol)
                    .map(|v| v.signature()),
                retained.map(|v| v.signature())
            );
        }
    }

    #[test]
    fn contract_index_preserves_generations_duplicates_and_kind_selection() {
        let first = SymbolHandle::from_parts(7, 1);
        let next = SymbolHandle::from_parts(7, 2);
        let absent = SymbolHandle::from_parts(8, 1);
        let symbols = [first, next, absent, SymbolHandle::invalid()];
        let mut p = TypedTrees::default();
        assert_queries(&p, &symbols);
        for row in [
            parameter(first, "type", TypeParameterKind::Type),
            parameter(
                first,
                "identity",
                TypeParameterKind::Machine {
                    contract: MachineParameterContract::RequirementIdentity,
                },
            ),
            parameter(
                first,
                "unresolved",
                TypeParameterKind::Machine {
                    contract: MachineParameterContract::Nominal {
                        receiving_trait: SymbolHandle::invalid(),
                        receiving_arguments: vec![],
                        trait_definition: SymbolHandle::invalid(),
                        requirement: SymbolHandle::invalid(),
                        trait_arguments: vec![],
                        instantiated: None,
                    },
                },
            ),
            callable(next, "generation-two"),
            callable(first, "first-contract"),
            callable(first, "later-contract"),
        ] {
            p.tables.data_type_parameters.insert(row);
            assert_queries(&p, &symbols);
        }
        assert_eq!(
            p.retained_static_machine_contract(first)
                .unwrap()
                .signature()
                .name
                .as_str(),
            "first-contract"
        );
        assert_eq!(
            p.retained_static_machine_contract(next)
                .unwrap()
                .signature()
                .name
                .as_str(),
            "generation-two"
        );
        assert_queries(&FrozenTypedTrees::from(p), &symbols);
    }

    #[test]
    fn contract_index_follows_mutation_clone_and_storage_replacement() {
        let first = SymbolHandle::from_parts(11, 1);
        let other = SymbolHandle::from_parts(12, 1);
        let symbols = [first, other];
        let mut p = TypedTrees::default();
        let handle = p
            .tables
            .data_type_parameters
            .insert(callable(first, "original"));
        assert_queries(&p, &symbols);
        let mut cloned = p.clone();
        cloned
            .tables
            .data_type_parameters
            .mutate_handle(handle, |parameter| parameter.symbol = other);
        assert_queries(&cloned, &symbols);
        assert_queries(&p, &symbols);
        let mut replacement = Arena::default();
        replacement.insert(callable(other, "replacement"));
        assert_ne!(
            replacement.revision(),
            p.tables.data_type_parameters.revision()
        );
        p.tables.data_type_parameters.replace_arena(replacement);
        assert_queries(&p, &symbols);
        let frozen = FrozenTypedTrees::from(p);
        assert_queries(&frozen, &symbols);
        let mut p = frozen.into_inner();
        p.tables
            .data_type_parameters
            .mutate_handle(handle, |parameter| parameter.symbol = first);
        assert_queries(&p, &symbols);
        p.tables.data_type_parameters = cloned.tables.data_type_parameters.clone();
        assert_queries(&p, &symbols);
        assert_queries(&cloned, &symbols);
    }
}
