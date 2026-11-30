/*
We own the typed declaration storage tables (`declaration_tables`,
`trait_and_machine_tables`, `data_definitions`, `machine_declarations`,
`spelled_declarations`, `type_parameters`, `table_reads`), relationship indexes
(`declaration_index`), parameter signature queries (`machine_parameter_signatures`),
and type-reference queries (`type_reference_queries`) on `TypedTrees`.
*/

pub(crate) mod data_definitions {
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
            let incoming_handle = incoming
                .append_to_span(&mut incoming_roster, definition(replacement, "Replacement"));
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
}

pub mod declaration_index {
    use crate::source_state::declared_bindings::{BindingScope, StateDeclarationIndex};
    use crate::source_state::machine_declarations::MachinePositionIndex;
    use crate::source_state::type_parameters::TypeParameterIndex;
    use crate::source_state::{data, machine};
    use arena::{Handle, HandleSpan, OwnedIndex};
    use symbols::SymbolHandle;

    pub(crate) mod operator_spellings {
        use super::HashMap;
        use crate::source_state::TypedTrees;
        use crate::source_state::domain::DomainDefinition;
        use crate::source_state::operator::OperatorDefinition;
        use crate::source_state::spelled_declarations::DeclarationStorageIdentity;
        use arena::{Handle, HandleSpan};
        use language_core::OperatorSpelling;
        use std::sync::Arc;

        pub(crate) type DomainDeclarationScope =
            (DeclarationStorageIdentity, HandleSpan<DomainDefinition>);

        #[derive(Clone, PartialEq, Eq)]
        pub(crate) struct OperatorSpellingScope {
            operators: DeclarationStorageIdentity,
            domains: DeclarationStorageIdentity,
            root_operators: HandleSpan<OperatorDefinition>,
            machine_bindings: HandleSpan<OperatorDefinition>,
            root_domains: HandleSpan<DomainDefinition>,
        }

        #[derive(Clone, Copy)]
        pub(crate) enum OperatorSpellingRow {
            Root(Handle<OperatorDefinition>),
            Domain {
                operator: Handle<OperatorDefinition>,
                domain: Handle<DomainDefinition>,
            },
        }

        #[derive(Clone, Default)]
        pub(crate) struct OperatorSpellingIndex {
            rows: HashMap<OperatorSpelling, Arc<[OperatorSpellingRow]>>,
        }

        impl TypedTrees {
            pub(crate) fn domain_declaration_scope(&self) -> DomainDeclarationScope {
                (
                    self.tables.domain_definitions.storage_identity(),
                    self.roots.domain_definitions,
                )
            }

            pub(crate) fn with_operator_spelling_index<Result>(
                &self,
                read: impl FnOnce(&OperatorSpellingIndex) -> Result,
            ) -> Result {
                let scope = OperatorSpellingScope {
                    operators: self.tables.operators.storage_identity(),
                    domains: self.tables.domain_definitions.storage_identity(),
                    root_operators: self.roots.operators,
                    machine_bindings: self.roots.machine_token_bindings,
                    root_domains: self.roots.domain_definitions,
                };
                self.declaration_indexes.operator_spellings.with(
                    scope,
                    || {
                        let mut rows: HashMap<OperatorSpelling, Vec<OperatorSpellingRow>> =
                            HashMap::default();
                        for span in [self.roots.operators, self.roots.machine_token_bindings] {
                            for (position, operator) in
                                self.tables.operators.span_or_empty(span).iter().enumerate()
                            {
                                if let Some(spelling) = operator.spelling {
                                    rows.entry(spelling).or_default().push(
                                        OperatorSpellingRow::Root(span.handle_at(position as u32)),
                                    );
                                }
                            }
                        }
                        for (position, domain) in self.domain_definitions().iter().enumerate() {
                            let domain_handle =
                                self.roots.domain_definitions.handle_at(position as u32);
                            for (position, operator) in
                                self.domain_operators(domain).iter().enumerate()
                            {
                                if let Some(spelling) = operator.spelling {
                                    rows.entry(spelling).or_default().push(
                                        OperatorSpellingRow::Domain {
                                            operator: domain.operators.handle_at(position as u32),
                                            domain: domain_handle,
                                        },
                                    );
                                }
                            }
                        }
                        OperatorSpellingIndex {
                            rows: rows
                                .into_iter()
                                .map(|(spelling, rows)| (spelling, Arc::from(rows)))
                                .collect(),
                        }
                    },
                    read,
                )
            }

            pub(crate) fn operator_spelling_rows(
                &self,
                spelling: OperatorSpelling,
            ) -> Option<Arc<[OperatorSpellingRow]>> {
                self.with_operator_spelling_index(|index| index.rows.get(&spelling).cloned())
            }
        }
    }
    pub(crate) use operator_spellings::OperatorSpellingRow;
    use operator_spellings::{
        DomainDeclarationScope, OperatorSpellingIndex, OperatorSpellingScope,
    };
    pub(crate) mod relationships {

        use crate::source_state::data::DataMember;
        use symbols::SymbolHandle;

        /// The most direct offsets a relation may allocate per row it holds.
        const DENSE_OFFSETS_PER_ROW: usize = 4;

        #[derive(Clone)]
        pub(crate) struct SymbolRows<Position> {
            symbols: Vec<SymbolHandle>,
            positions: Vec<Position>,
            starts: Vec<u32>,
        }

        impl<Position> Default for SymbolRows<Position> {
            fn default() -> Self {
                Self {
                    symbols: Vec::new(),
                    positions: Vec::new(),
                    starts: Vec::new(),
                }
            }
        }

        impl<Position> SymbolRows<Position> {
            pub(crate) fn new(mut rows: Vec<(SymbolHandle, Position)>) -> Self {
                rows.sort_by_key(|(symbol, _)| (symbol.arena_index(), symbol.generation()));
                let (symbols, positions) = rows.into_iter().unzip();
                Self {
                    symbols,
                    positions,
                    starts: Vec::new(),
                }
            }

            /// Adds a direct offset table when the relation fills enough of its
            /// symbol range to pay for one. The table spans every ordinal up to the
            /// highest row's symbol, so a sparse relation over a few high-numbered
            /// symbols keeps the sorted rows and answers by binary search instead.
            pub(crate) fn densify(&mut self) {
                let Some(last) = self.symbols.last() else {
                    return;
                };
                let offsets = last.arena_index() as usize + 2;
                if offsets > self.symbols.len().saturating_mul(DENSE_OFFSETS_PER_ROW) {
                    return;
                }
                let mut starts = vec![0u32; offsets];
                for symbol in &self.symbols {
                    starts[symbol.arena_index() as usize + 1] += 1;
                }
                for index in 1..starts.len() {
                    starts[index] += starts[index - 1];
                }
                self.starts = starts;
            }

            pub(crate) fn get(&self, symbol: SymbolHandle) -> &[Position] {
                let index = symbol.arena_index();
                let (start, end) = if self.starts.is_empty() {
                    (
                        self.symbols
                            .partition_point(|row| row.arena_index() < index),
                        self.symbols
                            .partition_point(|row| row.arena_index() <= index),
                    )
                } else {
                    let index = index as usize;
                    let (Some(&start), Some(&end)) =
                        (self.starts.get(index), self.starts.get(index + 1))
                    else {
                        return &[];
                    };
                    (start as usize, end as usize)
                };
                let same_index = &self.symbols[start..end];
                let generation = symbol.generation();
                let low = start + same_index.partition_point(|row| row.generation() < generation);
                let high = start + same_index.partition_point(|row| row.generation() <= generation);
                &self.positions[low..high]
            }

            pub(crate) fn first(&self, symbol: SymbolHandle) -> Option<&Position> {
                self.get(symbol).first()
            }

            pub(crate) fn rows(&self) -> impl Iterator<Item = (SymbolHandle, &Position)> {
                self.symbols.iter().copied().zip(&self.positions)
            }

            #[cfg(test)]
            fn is_dense(&self) -> bool {
                !self.starts.is_empty()
            }
        }

        /// Every input the data-member index reads: each arena's freshness stamp and the
        /// complete root roster, generation included.
        pub(crate) type DataMemberScope = (
            u64,
            u64,
            u64,
            arena::HandleSpan<crate::source_state::data::DataDefinition>,
        );

        #[derive(Clone, Default)]
        pub(crate) struct DataMemberIndex {
            fields: SymbolRows<(u32, u32, u32)>,
            variants: SymbolRows<(u32, u32)>,
        }

        impl DataMemberIndex {
            pub(crate) fn densify(&mut self) {
                self.fields.densify();
                self.variants.densify();
            }
        }

        impl crate::source_state::TypedTrees {
            pub(crate) fn data_member_scope(&self) -> DataMemberScope {
                (
                    self.tables.data_definitions.revision(),
                    self.tables.data_members.revision(),
                    self.tables.data_payload_fields.revision(),
                    self.roots.data_definitions,
                )
            }

            pub(crate) fn with_data_members<R>(
                &self,
                run: impl FnOnce(&DataMemberIndex) -> R,
            ) -> R {
                self.declaration_indexes.data_members.with(
                    self.data_member_scope(),
                    || {
                        let (mut fields, mut variants) = (Vec::new(), Vec::new());
                        // A partial field relation cannot prove uniqueness;
                        // malformed storage refuses the complete query family.
                        let Some(definitions) = self
                            .tables
                            .data_definitions
                            .span(self.roots.data_definitions)
                        else {
                            return DataMemberIndex::default();
                        };
                        for (data_position, definition) in definitions.iter().enumerate() {
                            let Some(members) = self.tables.data_members.span(definition.members)
                            else {
                                return DataMemberIndex::default();
                            };
                            for (member_position, member) in members.iter().enumerate() {
                                let position = (data_position as u32, member_position as u32);
                                match member {
                                    DataMember::Field(field) => fields
                                        .push((field.symbol, (position.0, position.1, u32::MAX))),
                                    DataMember::Variant(variant) => {
                                        variants.push((variant.symbol, position));
                                        let Some(payload) =
                                            self.tables.data_payload_fields.span(variant.payload)
                                        else {
                                            return DataMemberIndex::default();
                                        };
                                        for (payload_position, field) in payload.iter().enumerate()
                                        {
                                            fields.push((
                                                field.symbol,
                                                (position.0, position.1, payload_position as u32),
                                            ));
                                        }
                                    }
                                }
                            }
                        }
                        DataMemberIndex {
                            fields: SymbolRows::new(fields),
                            variants: SymbolRows::new(variants),
                        }
                    },
                    run,
                )
            }

            /// An operation record's named field uses the requirement declaration
            /// itself, not another field with a coincident spelling.
            pub fn is_record_field_declaration(&self, symbol: SymbolHandle) -> bool {
                self.symbols.symbols().nodes().is_valid(symbol)
                    && match self.symbols.get(symbol).kind {
                        symbols::SymbolKind::Field => true,
                        symbols::SymbolKind::State => self
                            .trait_machine_signature(symbol)
                            .is_some_and(|(owner, _)| {
                                self.symbols.get(symbol).parent == owner.symbol
                                    && self.data_definition_by_symbol(owner.symbol).is_some()
                            }),
                        _ => false,
                    }
            }

            pub fn data_field_positions_for_symbol(
                &self,
                symbol: SymbolHandle,
            ) -> Vec<(u32, u32, u32)> {
                self.with_data_members(|index| index.fields.get(symbol).to_vec())
            }

            /// Borrow the sole declaration of an exact field, including case
            /// payloads. Duplicate rows cannot select a constructor's type.
            pub fn unique_declared_field_by_symbol(
                &self,
                symbol: SymbolHandle,
            ) -> Option<&crate::source_state::data::DataField> {
                if !self.is_record_field_declaration(symbol) {
                    return None;
                }
                let (data, member, payload) = self.with_data_members(|index| {
                    let [position] = index.fields.get(symbol) else {
                        return None;
                    };
                    Some(*position)
                })?;
                let definition = self
                    .tables
                    .data_definitions
                    .span(self.roots.data_definitions)?
                    .get(data as usize)?;
                let member = self
                    .tables
                    .data_members
                    .span(definition.members)?
                    .get(member as usize)?;
                if payload == u32::MAX {
                    member.as_field()
                } else {
                    self.tables
                        .data_payload_fields
                        .span(member.as_variant()?.payload)?
                        .get(payload as usize)
                }
            }

            pub fn data_variant_position_for_symbol(
                &self,
                symbol: SymbolHandle,
            ) -> Option<(u32, u32)> {
                self.with_data_members(|index| index.variants.first(symbol).copied())
            }
        }

        #[cfg(test)]
        mod tests {
            use super::SymbolRows;
            use symbols::SymbolHandle;

            #[test]
            fn symbol_rows_preserve_generations_and_duplicate_roster_order() {
                let positions = [0, 1, 2, 7, 8];
                let generations = [0, 1, 2, u32::MAX / 2, u32::MAX / 2 + 1, u32::MAX];
                let symbols = positions
                    .into_iter()
                    .flat_map(|position| {
                        generations
                            .into_iter()
                            .map(move |generation| SymbolHandle::from_parts(position, generation))
                    })
                    .collect::<Vec<_>>();
                let authored = symbols
                    .iter()
                    .rev()
                    .chain(symbols.iter())
                    .copied()
                    .enumerate()
                    .map(|(position, symbol)| (symbol, position))
                    .collect::<Vec<_>>();
                let sorted = SymbolRows::new(authored.clone());
                let mut dense = sorted.clone();
                dense.densify();
                for symbol in symbols.into_iter().chain([
                    SymbolHandle::from_parts(3, 4),
                    SymbolHandle::from_parts(1, 3),
                    SymbolHandle::from_parts(9, 0),
                    SymbolHandle::from_parts(u32::MAX, 0),
                ]) {
                    let expected = authored
                        .iter()
                        .filter(|(candidate, _)| *candidate == symbol)
                        .map(|(_, position)| *position)
                        .collect::<Vec<_>>();
                    for rows in [&sorted, &dense] {
                        assert_eq!(rows.get(symbol), expected);
                        assert_eq!(rows.first(symbol), expected.first());
                    }
                }
                assert!(dense.is_dense());
                let mut empty = SymbolRows::<usize>::new(Vec::new());
                empty.densify();
                assert!(empty.get(SymbolHandle::invalid()).is_empty());
                assert!(empty.first(SymbolHandle::invalid()).is_none());
            }

            #[test]
            fn sparse_relations_over_high_symbols_stay_sorted_rows() {
                // Three rows whose symbols climb towards the top of the ordinal
                // range: the relation's size stays fixed while its high-water mark
                // grows, so sealing must not allocate an offset per ordinal.
                for top in [64u32, 4_096, 1 << 20] {
                    let symbols = [top - 2, top - 1, top]
                        .map(|position| SymbolHandle::from_parts(position, 1));
                    let mut rows =
                        SymbolRows::new(symbols.iter().copied().zip(0usize..).collect::<Vec<_>>());
                    rows.densify();
                    assert!(!rows.is_dense(), "three rows below {top} densified");
                    for (position, symbol) in symbols.into_iter().enumerate() {
                        assert_eq!(rows.get(symbol), [position]);
                    }
                    assert!(rows.get(SymbolHandle::from_parts(top, 0)).is_empty());
                    assert!(rows.get(SymbolHandle::from_parts(top + 1, 1)).is_empty());
                }
                // A relation that fills its range keeps the direct offset table.
                let mut filled = SymbolRows::new(
                    (0..256u32)
                        .map(|position| (SymbolHandle::from_parts(position, 0), position))
                        .collect(),
                );
                filled.densify();
                assert!(filled.is_dense());
                assert_eq!(filled.get(SymbolHandle::from_parts(200, 0)), [200]);
            }
        }
    }
    pub(crate) use relationships::SymbolRows;
    pub(crate) mod requirement_applications {
        use super::relationships::SymbolRows;
        use crate::source_state::callable_applications::AppliedCallableSignature;
        use arena::Handle;
        use symbols::SymbolHandle;

        #[derive(Clone, Default)]
        pub(crate) struct RequirementApplicationIndex {
            rows: SymbolRows<Handle<AppliedCallableSignature>>,
            by_template: SymbolRows<Handle<AppliedCallableSignature>>,
        }

        impl RequirementApplicationIndex {
            pub(crate) fn densify(&mut self) {
                self.rows.densify();
                self.by_template.densify();
            }
        }

        impl crate::source_state::TypedTrees {
            pub(crate) fn with_requirement_application_index<R>(
                &self,
                run: impl FnOnce(&RequirementApplicationIndex) -> R,
            ) -> R {
                self.declaration_indexes.requirement_applications.with(
                    self.applied_callable_signatures.revision(),
                    || {
                        let mut rows = Vec::new();
                        let mut by_template = Vec::new();
                        for (handle, application) in self.applied_callable_signatures.iter() {
                            if let Some(symbol) = application.requirement_instance_symbol() {
                                rows.push((symbol, handle));
                            }
                            if let Some(template) = application.requirement_template_symbol() {
                                by_template.push((template, handle));
                            }
                        }
                        RequirementApplicationIndex {
                            rows: SymbolRows::new(rows),
                            by_template: SymbolRows::new(by_template),
                        }
                    },
                    run,
                )
            }

            pub(crate) fn closed_requirement_signature(
                &self,
                symbol: SymbolHandle,
            ) -> Option<&AppliedCallableSignature> {
                let handle = self.with_requirement_application_index(|index| {
                    index.rows.first(symbol).copied()
                })?;
                Some(self.applied_callable_signatures.get(handle))
            }
        }
    }
    use crate::source_state::types::TypeReferenceHandle;
    use relationships::{DataMemberIndex, DataMemberScope};
    use requirement_applications::RequirementApplicationIndex;

    #[cfg(test)]
    pub(crate) mod tests {
        use crate::source_state::TypedTrees;
        use crate::source_state::data::{TypeParameter, TypeParameterKind};
        use crate::source_state::types::TypeReferenceHandle;
        use symbols::SymbolHandle;

        fn parameter(symbol: SymbolHandle, kind: TypeParameterKind) -> TypeParameter {
            TypeParameter {
                symbol,
                kind,
                ..TypeParameter::default()
            }
        }

        /// The call-target index is keyed on every input it reads, so a warmed index
        /// agrees with a cold rebuild after its trait storage is replaced at the same
        /// row count, after a same-length symbol edit and after a roster generation
        /// change. Statement edits are not inputs, so they keep the warmed index.
        #[test]
        fn call_target_index_follows_storage_generation_and_same_length_edits() {
            use crate::source_state::trait_definition::TraitDefinition;
            let first = SymbolHandle::from_parts(21, 1);
            let second = SymbolHandle::from_parts(22, 1);
            let replaced = SymbolHandle::from_parts(23, 1);
            let trait_row = |symbol| TraitDefinition {
                symbol,
                ..TraitDefinition::default()
            };
            let agrees = |program: &TypedTrees, symbols: &[SymbolHandle]| {
                let cold = program.build_call_target_index();
                for symbol in symbols {
                    assert_eq!(
                        program.with_call_target_index(|index| {
                            index.trait_by_symbol.get(symbol).copied()
                        }),
                        cold.trait_by_symbol.get(symbol).copied()
                    );
                }
            };
            let symbols = [first, second, replaced];
            let mut program = TypedTrees::default();
            let mut roster = arena::HandleSpan::empty();
            program
                .tables
                .traits
                .append_to_span(&mut roster, trait_row(first));
            program
                .tables
                .traits
                .append_to_span(&mut roster, trait_row(second));
            program.roots.traits = roster;
            agrees(&program, &symbols);
            assert_eq!(
                program.with_call_target_index(|index| index.trait_by_symbol.get(&second).copied()),
                Some(1)
            );

            let warmed = program.call_target_scope();
            program
                .statement_table
                .insert(crate::source_state::statement::StatementNode::default());
            assert!(program.call_target_scope() == warmed);

            let mut replacement = arena::Arena::default();
            let mut replacement_roster = arena::HandleSpan::empty();
            replacement.append_to_span(&mut replacement_roster, trait_row(replaced));
            replacement.append_to_span(&mut replacement_roster, trait_row(second));
            assert_eq!(replacement_roster, roster);
            program.tables.traits = replacement.into();
            agrees(&program, &symbols);
            assert_eq!(
                program.with_call_target_index(|index| index.trait_by_symbol.get(&first).copied()),
                None
            );

            program.tables.traits.get_mut(roster.start()).symbol = first;
            agrees(&program, &symbols);
            assert_eq!(
                program.with_call_target_index(|index| index.trait_by_symbol.get(&first).copied()),
                Some(0)
            );

            program.roots.traits = arena::HandleSpan::from_parts(
                arena::Handle::from_parts(roster.start().arena_index(), 2),
                roster.count(),
            );
            assert!(program.call_target_scope() != warmed);
        }

        /// The data-member scope names the complete roster, so a roster at the same
        /// start and count but another generation is a different input.
        #[test]
        fn data_member_scope_distinguishes_roster_generation() {
            let mut program = TypedTrees::default();
            program.roots.data_definitions =
                arena::HandleSpan::from_parts(arena::Handle::from_parts(1, 1), 1);
            let warmed = program.data_member_scope();
            program.roots.data_definitions =
                arena::HandleSpan::from_parts(arena::Handle::from_parts(1, 2), 1);
            assert!(program.data_member_scope() != warmed);
        }

        #[test]
        fn lexical_machine_scope_retains_header_without_executable_root() {
            let symbol = SymbolHandle::from_parts(3, 1);
            let other_generation = SymbolHandle::from_parts(3, 2);
            let mut program = TypedTrees::default();
            let retained = program
                .tables
                .machines
                .insert(crate::source_state::machine::Machine {
                    symbol,
                    ..crate::source_state::machine::Machine::default()
                });
            assert!(program.machine_by_symbol(symbol).is_none());
            assert_eq!(
                program.machine_declaration_for_lexical_scope(symbol),
                Some(program.tables.machines.get(retained))
            );
            assert!(
                program
                    .machine_declaration_for_lexical_scope(other_generation)
                    .is_none()
            );
            assert!(
                program
                    .machine_declaration_for_lexical_scope(SymbolHandle::invalid())
                    .is_none()
            );

            let duplicate = program
                .tables
                .machines
                .insert(crate::source_state::machine::Machine {
                    symbol,
                    ..crate::source_state::machine::Machine::default()
                });
            assert_eq!(
                program.machine_declaration_for_lexical_scope(symbol),
                Some(program.tables.machines.get(retained))
            );
            program
                .tables
                .machines
                .get_mut(duplicate)
                .lifetime_parameters
                .push(crate::source_state::name::Identifier::from("conflicting"));
            assert!(
                program
                    .machine_declaration_for_lexical_scope(symbol)
                    .is_none()
            );
            assert!(program.tables.machines.free(duplicate));
            assert_eq!(
                program.machine_declaration_for_lexical_scope(symbol),
                Some(program.tables.machines.get(retained))
            );
            program.tables.machines.get_mut(retained).symbol = other_generation;
            assert!(
                program
                    .machine_declaration_for_lexical_scope(symbol)
                    .is_none()
            );
            assert_eq!(
                program.machine_declaration_for_lexical_scope(other_generation),
                Some(program.tables.machines.get(retained))
            );
        }

        #[test]
        fn lexical_machine_scope_distinguishes_span_relocation_from_conflicting_headers() {
            let owner = SymbolHandle::from_parts(7, 1);
            let unrelated = SymbolHandle::from_parts(8, 1);
            let next_root = SymbolHandle::from_parts(9, 1);
            let mut program = TypedTrees::default();
            program.push_machine(crate::source_state::machine::Machine {
                symbol: owner,
                lifetime_parameters: vec![crate::source_state::name::Identifier::from("declared")],
                ..crate::source_state::machine::Machine::default()
            });
            program
                .tables
                .machines
                .insert(crate::source_state::machine::Machine {
                    symbol: unrelated,
                    ..crate::source_state::machine::Machine::default()
                });
            program.push_machine(crate::source_state::machine::Machine {
                symbol: next_root,
                ..crate::source_state::machine::Machine::default()
            });
            assert_eq!(
                program
                    .tables
                    .machines
                    .iter()
                    .filter(|(_, machine)| machine.symbol == owner)
                    .count(),
                2
            );
            program.roots.machines = arena::HandleSpan::empty();
            assert!(program.machine_by_symbol(owner).is_none());
            let header = program
                .machine_declaration_for_lexical_scope(owner)
                .unwrap();
            assert_eq!(header.lifetime_parameters[0].as_str(), "declared");
            let mut conflicting = header.clone();
            conflicting.lifetime_parameters.clear();
            program.tables.machines.insert(conflicting);
            assert!(
                program
                    .machine_declaration_for_lexical_scope(owner)
                    .is_none()
            );
        }

        #[test]
        fn lexical_machine_scope_prefers_current_header_and_tracks_projection() {
            let symbol = SymbolHandle::from_parts(5, 1);
            let mut program = TypedTrees::default();
            let retained = program
                .tables
                .machines
                .insert(crate::source_state::machine::Machine {
                    symbol,
                    name: crate::source_state::name::Identifier::from("retained"),
                    ..crate::source_state::machine::Machine::default()
                });
            program.push_machine(crate::source_state::machine::Machine {
                symbol,
                name: crate::source_state::name::Identifier::from("current"),
                ..crate::source_state::machine::Machine::default()
            });
            assert_eq!(
                program.machine_declaration_for_lexical_scope(symbol),
                program.machine_by_symbol(symbol)
            );
            assert_eq!(
                program.machine_by_symbol(symbol).unwrap().name.as_str(),
                "current"
            );
            let mut projection = program.clone();
            projection.roots.machines = arena::HandleSpan::empty();
            assert!(projection.machine_by_symbol(symbol).is_none());
            assert!(
                projection
                    .machine_declaration_for_lexical_scope(symbol)
                    .is_none()
            );
            assert!(projection.tables.machines.free(retained));
            assert_eq!(
                projection
                    .machine_declaration_for_lexical_scope(symbol)
                    .unwrap()
                    .name
                    .as_str(),
                "current"
            );
            assert_eq!(
                program.machine_by_symbol(symbol).unwrap().name.as_str(),
                "current"
            );
        }

        #[test]
        fn parameter_occurrences_select_before_testing_binder_kind() {
            let symbol = SymbolHandle::from_parts(1, 1);
            let reference = TypeReferenceHandle::from_parts(1, 1);
            let mut program = TypedTrees::default();
            program
                .data_type_parameters
                .insert(parameter(symbol, TypeParameterKind::Type));
            program.data_type_parameters.insert(parameter(
                symbol,
                TypeParameterKind::Value {
                    type_reference: reference,
                },
            ));

            let first = program.first_data_type_parameter_by_symbol(symbol).unwrap();
            assert_eq!(first.kind, TypeParameterKind::Type);
            assert!(!first.kind.is_const_or_value());
            assert_eq!(
                program.data_type_parameter_by_symbol(symbol).unwrap().kind,
                TypeParameterKind::Value {
                    type_reference: reference,
                }
            );
        }

        #[test]
        fn parameter_occurrences_keep_complete_symbol_generations() {
            let original = SymbolHandle::from_parts(1, 1);
            let replacement = SymbolHandle::from_parts(1, 2);
            let mut program = TypedTrees::default();
            let first = program
                .data_type_parameters
                .insert(parameter(original, TypeParameterKind::Type));
            let other = program
                .data_type_parameters
                .insert(parameter(replacement, TypeParameterKind::Implementation));
            let last = program.data_type_parameters.insert(parameter(
                original,
                TypeParameterKind::Const {
                    type_reference: TypeReferenceHandle::from_parts(2, 1),
                },
            ));

            assert_eq!(
                program.first_data_type_parameter_by_symbol(original),
                Some(program.data_type_parameters.get(first))
            );
            assert_eq!(
                program.data_type_parameter_by_symbol(original),
                Some(program.data_type_parameters.get(last))
            );
            assert_eq!(
                program.first_data_type_parameter_by_symbol(replacement),
                Some(program.data_type_parameters.get(other))
            );
            assert_eq!(
                program.data_type_parameter_by_symbol(replacement),
                Some(program.data_type_parameters.get(other))
            );
            for absent in [SymbolHandle::from_parts(1, 3), SymbolHandle::invalid()] {
                assert!(
                    program
                        .first_data_type_parameter_by_symbol(absent)
                        .is_none()
                );
                assert!(program.data_type_parameter_by_symbol(absent).is_none());
            }
        }

        #[test]
        fn parameter_occurrences_refresh_mutation_reuse_and_cloned_owners() {
            let original = SymbolHandle::from_parts(1, 1);
            let replacement = SymbolHandle::from_parts(2, 1);
            let mut program = TypedTrees::default();
            assert!(
                program
                    .first_data_type_parameter_by_symbol(original)
                    .is_none()
            );
            assert!(program.data_type_parameter_by_symbol(original).is_none());
            let first = program
                .data_type_parameters
                .insert(parameter(original, TypeParameterKind::Type));
            assert_eq!(
                program.first_data_type_parameter_by_symbol(original),
                program.data_type_parameter_by_symbol(original)
            );
            let last = program.data_type_parameters.insert(parameter(
                original,
                TypeParameterKind::Value {
                    type_reference: TypeReferenceHandle::from_parts(1, 1),
                },
            ));
            assert_eq!(
                program.data_type_parameter_by_symbol(original),
                Some(program.data_type_parameters.get(last))
            );
            program.data_type_parameters.get_mut(first).symbol = replacement;
            assert_eq!(
                program.first_data_type_parameter_by_symbol(original),
                Some(program.data_type_parameters.get(last))
            );
            assert!(program.data_type_parameter_by_symbol(replacement).is_some());

            let mut snapshot = program.clone();
            snapshot.data_type_parameters.get_mut(first).kind = TypeParameterKind::Implementation;
            assert_eq!(
                snapshot
                    .first_data_type_parameter_by_symbol(replacement)
                    .unwrap()
                    .kind,
                TypeParameterKind::Implementation
            );
            assert_eq!(
                program
                    .first_data_type_parameter_by_symbol(replacement)
                    .unwrap()
                    .kind,
                TypeParameterKind::Type
            );

            assert!(program.data_type_parameters.free(first));
            assert!(
                program
                    .first_data_type_parameter_by_symbol(replacement)
                    .is_none()
            );
            let reused = program.data_type_parameters.insert(parameter(
                original,
                TypeParameterKind::Const {
                    type_reference: TypeReferenceHandle::from_parts(2, 1),
                },
            ));
            assert_eq!(first.arena_index(), reused.arena_index());
            assert_ne!(first.generation(), reused.generation());
            assert_eq!(
                program.first_data_type_parameter_by_symbol(original),
                Some(program.data_type_parameters.get(reused))
            );
            assert_eq!(
                program.data_type_parameter_by_symbol(original),
                Some(program.data_type_parameters.get(last))
            );
            assert!(
                snapshot
                    .first_data_type_parameter_by_symbol(replacement)
                    .is_some()
            );
        }

        #[test]
        fn named_value_types_refresh_after_parameter_storage_replacement() {
            let symbol = SymbolHandle::from_parts(7, 3);
            let first_type = TypeReferenceHandle::from_parts(1, 1);
            let replacement_type = TypeReferenceHandle::from_parts(2, 1);
            let parameter = |type_reference| crate::source_state::signature::StateParameter {
                symbol,
                type_reference,
                ..crate::source_state::signature::StateParameter::default()
            };
            let mut program = TypedTrees::default();
            let original_handle = program.state_parameters.insert(parameter(first_type));
            assert_eq!(
                program.first_named_value_declared_type(symbol, symbol),
                Some(first_type)
            );
            let snapshot = program.clone();

            let mut replacement = arena::Arena::default();
            let replacement_handle = replacement.insert(parameter(replacement_type));
            assert_eq!(original_handle, replacement_handle);
            assert_ne!(program.state_parameters.revision(), replacement.revision());

            program.state_parameters = replacement.into();
            assert_eq!(
                program.first_named_value_declared_type(symbol, symbol),
                Some(replacement_type)
            );
            assert_eq!(
                snapshot.first_named_value_declared_type(symbol, symbol),
                Some(first_type)
            );

            let frozen_replacement = crate::source_state::FrozenTypedTrees::from(program);
            let frozen_snapshot = crate::source_state::FrozenTypedTrees::from(snapshot);
            assert_eq!(
                frozen_replacement.first_named_value_declared_type(symbol, symbol),
                Some(replacement_type)
            );
            assert_eq!(
                frozen_snapshot.first_named_value_declared_type(symbol, symbol),
                Some(first_type)
            );
        }

        #[test]
        fn machine_scope_lookup_follows_storage_replacement_and_independent_clones() {
            use crate::source_state::machine::Machine;
            let root = SymbolHandle::from_parts(10, 1);
            let retained = SymbolHandle::from_parts(11, 1);
            let next_root = SymbolHandle::from_parts(12, 1);
            let next_retained = SymbolHandle::from_parts(13, 1);
            let mut program = TypedTrees::default();
            program.push_machine(Machine {
                symbol: root,
                ..Default::default()
            });
            let retained_handle = program.tables.machines.insert(Machine {
                symbol: retained,
                name: "original".into(),
                ..Default::default()
            });
            assert_eq!(program.machine_by_symbol(root).unwrap().symbol, root);
            assert_eq!(
                program
                    .machine_declaration_for_lexical_scope(retained)
                    .unwrap()
                    .name
                    .as_str(),
                "original"
            );
            let mut fork = program.clone();
            fork.tables.machines.get_mut(retained_handle).name = "fork".into();
            assert_eq!(
                fork.machine_declaration_for_lexical_scope(retained)
                    .unwrap()
                    .name
                    .as_str(),
                "fork"
            );
            assert_eq!(
                program
                    .machine_declaration_for_lexical_scope(retained)
                    .unwrap()
                    .name
                    .as_str(),
                "original"
            );
            let revision = program.tables.machines.revision();
            let mut replacement = arena::Arena::new();
            replacement.insert(Machine {
                symbol: next_root,
                ..Default::default()
            });
            replacement.insert(Machine {
                symbol: next_retained,
                ..Default::default()
            });
            assert_ne!(replacement.revision(), revision);
            program.tables.machines = replacement.into();
            assert!(program.machine_by_symbol(root).is_none());
            assert_eq!(
                program.machine_by_symbol(next_root).unwrap().symbol,
                next_root
            );
            assert!(
                program
                    .machine_declaration_for_lexical_scope(retained)
                    .is_none()
            );
            assert_eq!(
                program
                    .machine_declaration_for_lexical_scope(next_retained)
                    .unwrap()
                    .symbol,
                next_retained
            );
            assert!(
                program
                    .machine_declaration_for_lexical_scope(SymbolHandle::from_parts(13, 2))
                    .is_none()
            );
        }
    }

    use arena::HandleKeyMap as HashMap;

    type StatePositionIndex = SymbolRows<(u32, u32)>;

    pub use crate::source_state::data_definitions::DataDefinitionIndex;

    type DomainPositionIndex = SymbolRows<usize>;

    /// Every input the call-target index reads: each arena's freshness stamp and the
    /// complete machine and trait rosters, generation included. Statement and expression
    /// storage is absent, so body edits keep this signature-only index.
    pub(crate) type CallTargetScope = (
        u64,
        u64,
        u64,
        u64,
        u64,
        HandleSpan<machine::Machine>,
        HandleSpan<crate::source_state::trait_definition::TraitDefinition>,
    );

    #[derive(Clone, Default)]
    pub struct CallTargetIndex {
        pub boundary_machine_by_state: arena::HandleKeyMap<SymbolHandle, u32>,
        pub parameter_signature: arena::HandleKeyMap<SymbolHandle, (u32, u32)>,
        pub trait_by_symbol: arena::HandleKeyMap<SymbolHandle, u32>,
        pub trait_signature: arena::HandleKeyMap<SymbolHandle, (u32, u32)>,
        pub parameter_contract: arena::HandleKeyMap<SymbolHandle, Handle<data::TypeParameter>>,
    }

    #[derive(Clone, Default)]
    pub struct IsolationVerdicts {
        pub isolation: HashMap<
            (
                TypeReferenceHandle,
                bool,
                Vec<(SymbolHandle, TypeReferenceHandle)>,
            ),
            bool,
        >,
        pub storage_match: HashMap<(TypeReferenceHandle, TypeReferenceHandle), bool>,
        pub reference_free: HashMap<
            (
                TypeReferenceHandle,
                Vec<(SymbolHandle, TypeReferenceHandle)>,
            ),
            bool,
        >,
        pub carry_write: HashMap<
            (
                TypeReferenceHandle,
                Vec<(SymbolHandle, TypeReferenceHandle)>,
            ),
            bool,
        >,
    }

    #[derive(Clone, Default)]
    pub struct DomainCandidateIndex {
        pub by_qualified: HashMap<Box<str>, Vec<u32>>,
        pub by_relative: HashMap<Box<str>, Vec<u32>>,
    }

    #[derive(Clone, Default, record_storage::Record)]
    pub struct DeclarationIndexes {
        states: OwnedIndex<StatePositionIndex, (u64, u64, HandleSpan<machine::Machine>)>,
        pub(crate) state_declarations: OwnedIndex<StateDeclarationIndex, BindingScope>,
        data_members: OwnedIndex<DataMemberIndex, DataMemberScope>,
        domains: OwnedIndex<DomainPositionIndex, DomainDeclarationScope>,
        call_targets: OwnedIndex<CallTargetIndex, CallTargetScope>,
        requirement_applications: OwnedIndex<RequirementApplicationIndex>,
        domain_candidates: OwnedIndex<DomainCandidateIndex, DomainDeclarationScope>,
        operator_spellings: OwnedIndex<OperatorSpellingIndex, OperatorSpellingScope>,
        isolation: OwnedIndex<IsolationVerdicts>,
    }

    impl PartialEq for DeclarationIndexes {
        fn eq(&self, _: &Self) -> bool {
            true
        }
    }

    impl Eq for DeclarationIndexes {}

    impl std::fmt::Debug for DeclarationIndexes {
        fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            formatter.write_str("DeclarationIndexes")
        }
    }

    impl crate::source_state::TypedTrees {
        pub(crate) fn seal_declaration_indexes(&mut self) {
            self.declaration_indexes.state_declarations.unseal();
            self.declaration_indexes.states.clear();
            let any_symbol = self.symbols.root();
            self.with_machine_position_index(|_| ());
            self.with_state_position_index(|_| ());
            self.prepare_root_state_declarations();
            self.with_data_members(|_| ());
            self.with_data_definition_index(|_| ());
            self.data_type_parameter_by_symbol(any_symbol);
            self.domain_position_by_symbol(any_symbol);
            self.with_call_target_index(|_| ());
            self.with_requirement_application_index(|_| ());
            self.with_operator_spelling_index(|_| ());
            let indexes = &mut self.declaration_indexes;
            indexes
                .state_declarations
                .seal_with(StateDeclarationIndex::densify);
            self.tables.machines.seal();
            indexes.states.seal_with(SymbolRows::densify);
            indexes.data_members.seal_with(DataMemberIndex::densify);
            self.tables.data_definitions.seal();
            self.tables.data_type_parameters.seal();
            indexes.domains.seal_with(SymbolRows::densify);
            indexes.call_targets.seal();
            indexes
                .requirement_applications
                .seal_with(RequirementApplicationIndex::densify);
            indexes.operator_spellings.seal();
        }

        pub(crate) fn unseal_declaration_indexes(&mut self) {
            let indexes = &mut self.declaration_indexes;
            indexes.state_declarations.unseal();
            self.tables.machines.unseal();
            indexes.states.unseal();
            indexes.data_members.unseal();
            self.tables.data_definitions.unseal();
            self.tables.data_type_parameters.unseal();
            indexes.domains.unseal();
            indexes.call_targets.unseal();
            indexes.requirement_applications.unseal();
            indexes.operator_spellings.unseal();
        }

        pub fn machine_position_by_symbol(&self, symbol: SymbolHandle) -> Option<usize> {
            if !symbol.is_valid() {
                return None;
            }
            self.with_machine_position_index(|index| {
                index.first(symbol).map(|position| *position as usize)
            })
        }

        pub fn machine_positions_for_symbol(&self, symbol: SymbolHandle) -> Vec<u32> {
            self.with_machine_position_index(|index| index.get(symbol).to_vec())
        }

        fn with_machine_position_index<R>(
            &self,
            run: impl FnOnce(&MachinePositionIndex) -> R,
        ) -> R {
            self.tables
                .machines
                .with_root_index(self.roots.machines, run)
        }

        pub fn machine_by_symbol(&self, symbol: SymbolHandle) -> Option<&machine::Machine> {
            self.machine_position_by_symbol(symbol)
                .map(|position| self.machines().at(position))
        }

        pub fn machine_declaration_for_lexical_scope(
            &self,
            symbol: SymbolHandle,
        ) -> Option<&machine::Machine> {
            if !symbol.is_valid() {
                return None;
            }
            if let Some(machine) = self.machine_by_symbol(symbol) {
                return Some(machine);
            }
            self.tables.machines.retained_declaration(symbol)
        }

        /// Follow the authored machine nesting, including for a specialized body
        /// whose executable symbol lives outside its template's lexical scope.
        pub fn enclosing_machines(
            &self,
            caller: symbols::SymbolHandle,
        ) -> impl Iterator<Item = &machine::Machine> {
            let mut owner = caller;
            let mut visited = vec![owner];
            std::iter::from_fn(move || {
                owner = self.declaration_scope_parent(owner);
                if !owner.is_valid() || visited.contains(&owner) {
                    return None;
                }
                let declaration = self.machine_declaration_for_lexical_scope(owner)?;
                visited.push(owner);
                Some(declaration)
            })
            .fuse()
        }

        pub fn state_position_by_symbol(
            &self,
            machine: SymbolHandle,
            state: SymbolHandle,
        ) -> Option<usize> {
            if !machine.is_valid() || !state.is_valid() {
                return None;
            }
            self.with_state_position_index(|index| {
                index
                    .get(state)
                    .iter()
                    .find(|(machine_position, _)| {
                        self.machines()[*machine_position as usize].symbol == machine
                    })
                    .map(|(_, state_position)| *state_position as usize)
            })
        }

        fn with_state_position_index<R>(&self, run: impl FnOnce(&StatePositionIndex) -> R) -> R {
            self.declaration_indexes.states.with(
                (
                    self.tables.machines.revision(),
                    self.tables.machine_states.revision(),
                    self.roots.machines,
                ),
                || self.build_state_positions(),
                run,
            )
        }

        pub(crate) fn with_state_positions_for_symbol<R>(
            &self,
            symbol: SymbolHandle,
            read: impl FnOnce(&[(u32, u32)]) -> R,
        ) -> R {
            self.with_state_position_index(|index| read(index.get(symbol)))
        }

        pub(crate) fn state_positions_for_symbol(&self, symbol: SymbolHandle) -> Vec<(u32, u32)> {
            self.with_state_positions_for_symbol(symbol, |positions| positions.to_vec())
        }

        pub fn machine_by_own_or_state_symbol(
            &self,
            symbol: SymbolHandle,
        ) -> Option<&machine::Machine> {
            let direct = self.with_machine_position_index(|index| index.first(symbol).copied());
            let containing = self.with_state_position_index(|index| {
                index
                    .first(symbol)
                    .map(|(machine_position, _)| *machine_position)
            });
            let position = match (direct, containing) {
                (Some(direct), Some(containing)) => direct.min(containing),
                (direct, containing) => direct.or(containing)?,
            };
            Some(self.machines().at(position as usize))
        }

        pub fn machine_by_entry_state_symbol(
            &self,
            symbol: SymbolHandle,
        ) -> Option<(&machine::Machine, &crate::source_state::state::State)> {
            let machine_position = self.with_state_position_index(|index| {
                index
                    .get(symbol)
                    .iter()
                    .find(|(_, state_position)| *state_position == 0)
                    .map(|(machine_position, _)| *machine_position)
            })?;
            let machine = self.machines().at(machine_position as usize);
            Some((machine, self.machine_states(machine).at(0)))
        }

        pub fn unique_machine_by_entry_state_symbol(
            &self,
            symbol: SymbolHandle,
        ) -> Option<(&machine::Machine, &crate::source_state::state::State)> {
            let machine_position = self.with_state_position_index(|index| {
                let mut entries = index
                    .get(symbol)
                    .iter()
                    .filter(|(_, state_position)| *state_position == 0)
                    .map(|(machine_position, _)| *machine_position);
                let first = entries.next()?;
                entries.next().is_none().then_some(first)
            })?;
            let machine = self.machines().at(machine_position as usize);
            Some((machine, self.machine_states(machine).at(0)))
        }

        fn build_state_positions(&self) -> StatePositionIndex {
            let mut rows = Vec::new();
            for (machine_position, machine) in self.machines().iter().enumerate() {
                for (state_position, state) in self.machine_states(machine).iter().enumerate() {
                    rows.push((
                        state.symbol,
                        (machine_position as u32, state_position as u32),
                    ));
                }
            }
            SymbolRows::new(rows)
        }

        fn with_type_parameter_index<Result>(
            &self,
            run: impl FnOnce(&TypeParameterIndex) -> Result,
        ) -> Result {
            self.data_type_parameters.with_index(run)
        }

        pub(crate) fn with_type_parameter_declarations<R>(
            &self,
            symbol: SymbolHandle,
            read: impl FnOnce(&[Handle<data::TypeParameter>]) -> R,
        ) -> R {
            self.with_type_parameter_index(|index| read(index.get(symbol)))
        }

        pub fn data_type_parameter_by_symbol(
            &self,
            symbol: SymbolHandle,
        ) -> Option<&data::TypeParameter> {
            let handle = self.data_type_parameter_handle_by_symbol(symbol)?;
            Some(self.data_type_parameters.get(handle))
        }

        pub fn data_type_parameter_handle_by_symbol(
            &self,
            symbol: SymbolHandle,
        ) -> Option<arena::Handle<data::TypeParameter>> {
            if !symbol.is_valid() {
                return None;
            }
            self.with_type_parameter_index(|index| index.get(symbol).last().copied())
        }

        pub fn first_data_type_parameter_by_symbol(
            &self,
            symbol: SymbolHandle,
        ) -> Option<&data::TypeParameter> {
            if !symbol.is_valid() {
                return None;
            }
            let handle = self.with_type_parameter_index(|index| index.first(symbol).copied())?;
            Some(self.data_type_parameters.get(handle))
        }

        pub fn with_data_definition_index<R>(
            &self,
            run: impl FnOnce(&DataDefinitionIndex) -> R,
        ) -> R {
            self.tables
                .data_definitions
                .with_index(self.roots.data_definitions, run)
        }

        pub fn data_definition_position_by_symbol(&self, symbol: SymbolHandle) -> Option<usize> {
            if !symbol.is_valid() {
                return None;
            }
            self.with_data_definition_index(|index| index.first_position(symbol))
        }

        pub fn data_definition_by_symbol(
            &self,
            symbol: SymbolHandle,
        ) -> Option<&data::DataDefinition> {
            self.data_definition_position_by_symbol(symbol)
                .map(|position| self.data_definitions().at(position))
        }

        /// A toolchain Build declaration is identified by its resolved symbol and
        /// source owner. User declarations can have the same unqualified name.
        pub fn is_exact_toolchain_build_prelude_data(
            &self,
            symbol: SymbolHandle,
            expected_name: &str,
        ) -> bool {
            self.data_definition_by_symbol(symbol)
                .is_some_and(|definition| {
                    definition.name.as_str() == expected_name
                        && self.symbols.is_build_prelude_symbol(symbol)
                })
        }

        pub fn unique_data_definition_by_symbol(
            &self,
            symbol: SymbolHandle,
        ) -> Option<&data::DataDefinition> {
            if !symbol.is_valid() {
                return None;
            }
            let position = self.with_data_definition_index(|index| {
                let [position] = index.positions_for_symbol(symbol) else {
                    return None;
                };
                Some(*position as usize)
            })?;
            self.data_definitions().get(position)
        }

        pub fn data_definition_positions_for_symbol(&self, symbol: SymbolHandle) -> Vec<u32> {
            self.with_data_definition_index(|index| index.positions_for_symbol(symbol).to_vec())
        }

        pub fn data_definition_positions_for_name(&self, name: &str) -> Vec<u32> {
            self.with_data_definition_index(|index| index.positions_for_name(name).to_vec())
        }

        pub fn domain_position_by_symbol(&self, symbol: SymbolHandle) -> Option<usize> {
            if !symbol.is_valid() {
                return None;
            }
            self.declaration_indexes.domains.with(
                self.domain_declaration_scope(),
                || {
                    SymbolRows::new(
                        self.domain_definitions()
                            .iter()
                            .enumerate()
                            .map(|(position, domain)| (domain.symbol, position))
                            .collect(),
                    )
                },
                |index| index.first(symbol).copied(),
            )
        }

        pub fn with_call_target_index<R>(&self, run: impl FnOnce(&CallTargetIndex) -> R) -> R {
            self.declaration_indexes.call_targets.with(
                self.call_target_scope(),
                || self.build_call_target_index(),
                run,
            )
        }

        pub(crate) fn call_target_scope(&self) -> CallTargetScope {
            (
                self.tables.machines.revision(),
                self.tables.machine_states.revision(),
                self.tables.data_type_parameters.revision(),
                self.tables.traits.revision(),
                self.tables.trait_machine_signatures.revision(),
                self.roots.machines,
                self.roots.traits,
            )
        }

        fn build_call_target_index(&self) -> CallTargetIndex {
            let mut index = CallTargetIndex::default();
            for (machine_index, machine) in self.machines().iter().enumerate() {
                if machine.supply_mode.is_boundary_declaration() {
                    for state in self.machine_states(machine) {
                        index
                            .boundary_machine_by_state
                            .entry(state.symbol)
                            .or_insert(machine_index as u32);
                    }
                }
                for (parameter_index, parameter) in
                    self.machine_type_parameters(machine).iter().enumerate()
                {
                    if matches!(parameter.kind, data::TypeParameterKind::Machine { .. }) {
                        index
                            .parameter_signature
                            .entry(parameter.symbol)
                            .or_insert((machine_index as u32, parameter_index as u32));
                    }
                }
            }
            for (trait_index, trait_definition) in self.traits().iter().enumerate() {
                index
                    .trait_by_symbol
                    .entry(trait_definition.symbol)
                    .or_insert(trait_index as u32);
                for (signature_index, signature) in self
                    .trait_machine_signatures(trait_definition)
                    .iter()
                    .enumerate()
                {
                    index
                        .trait_signature
                        .entry(signature.symbol)
                        .or_insert((trait_index as u32, signature_index as u32));
                }
            }
            for (handle, parameter) in self.data_type_parameters.iter() {
                if matches!(parameter.kind, data::TypeParameterKind::Machine { .. }) {
                    index
                        .parameter_contract
                        .entry(parameter.symbol)
                        .or_insert(handle);
                }
            }
            index
        }

        pub fn with_domain_candidate_index<R>(
            &self,
            build: impl FnOnce(&mut DomainCandidateIndex),
            run: impl FnOnce(&DomainCandidateIndex) -> R,
        ) -> R {
            self.declaration_indexes.domain_candidates.with_mut(
                self.domain_declaration_scope(),
                || {
                    let mut index = DomainCandidateIndex::default();
                    build(&mut index);
                    index
                },
                |index| run(index),
            )
        }
    }
}

pub(crate) mod declaration_tables {
    use crate::source_state::ClosedConformanceApplicationSite::Occurrence;

    use crate::source_state::mathematical::MathematicalDefinition;
    use crate::source_state::name::Identifier;
    use crate::source_state::static_applications::StaticMachineApplicationHandle;
    use crate::source_state::static_applications::StaticMachineBindingValue;
    use crate::source_state::types::TypeReferenceHandle;
    use crate::source_state::{ClosedConformanceApplication, ClosedConformanceApplicationSite};
    use crate::source_state::{TypedTrees, proof_fact_source_span_index};
    use crate::source_state::{data, domain, measure, proposition, signature};
    use crate::source_symbols::JoinedPath;
    use arena::{Handle, HandleSpan};

    pub type ConformanceSite<'a> = (
        ClosedConformanceApplicationSite,
        symbols::SymbolHandle,
        StaticMachineApplicationHandle,
        &'a ClosedConformanceApplication,
    );

    #[derive(Clone, Copy, Default)]
    pub(crate) enum LifetimeTemplateCandidates {
        #[default]
        Absent,
        One(symbols::SymbolHandle),
        Ambiguous,
    }

    impl LifetimeTemplateCandidates {
        pub(crate) fn include(&mut self, template: symbols::SymbolHandle) {
            *self = match self {
                Self::Absent => Self::One(template),
                Self::One(_) | Self::Ambiguous => Self::Ambiguous,
            };
        }
    }

    impl TypedTrees {
        pub fn declaration_scope_parent(
            &self,
            owner: symbols::SymbolHandle,
        ) -> symbols::SymbolHandle {
            self.declaration_scope_parent_for_lifetime_owner(self.lifetime_declaration_owner(owner))
        }

        pub(crate) fn declaration_scope_parent_for_lifetime_owner(
            &self,
            owner: symbols::SymbolHandle,
        ) -> symbols::SymbolHandle {
            if !owner.is_valid() {
                return owner;
            }
            let enclosing = self.symbols.get(owner).declaration_owner;
            if enclosing.is_valid()
                && self
                    .conformance_by_symbol(enclosing)
                    .is_some_and(|conformance| {
                        conformance.rows.iter().any(|row| {
                            row.source.owns_realization() && row.realization_machine == owner
                        })
                    })
            {
                return enclosing;
            }
            self.symbols.get(owner).parent
        }

        /// The unapplied map whose member physically contains this declaration.
        /// Generated roots live in a separate tree with their map arguments bound.
        pub fn enclosing_source_conformance(
            &self,
            mut machine: symbols::SymbolHandle,
        ) -> Option<&crate::source_state::trait_definition::Conformance> {
            while machine.is_valid() {
                if let Some((map, _)) = self.owned_conformance_realization(machine) {
                    return Some(map);
                }
                let parent = self.symbols.get(machine).parent;
                if !parent.is_valid() {
                    return None;
                }
                machine = self.machine_by_own_or_state_symbol(parent)?.symbol;
            }
            None
        }

        pub fn owned_conformance_realization(
            &self,
            machine: symbols::SymbolHandle,
        ) -> Option<(
            &crate::source_state::trait_definition::Conformance,
            &crate::source_state::trait_definition::ConformanceRow,
        )> {
            if !machine.is_valid() {
                return None;
            }
            let owner = self.symbols.get(machine).declaration_owner;
            let implementation = self.conformance_by_symbol(owner)?;
            let mut rows = implementation
                .rows
                .iter()
                .filter(|row| row.source.owns_realization() && row.realization_machine == machine);
            let row = rows.next()?;
            rows.next().is_none().then_some((implementation, row))
        }

        pub fn owned_conformance_requirement_scope(
            &self,
            realization: symbols::SymbolHandle,
            declaring_trait: symbols::SymbolHandle,
            requirement: symbols::SymbolHandle,
        ) -> Option<crate::source_state::trait_definition::AppliedTraitScope<'_>> {
            let (implementation, row) = self.owned_conformance_realization(realization)?;
            if row.declaring_trait != declaring_trait || row.requirement != requirement {
                return None;
            }
            let machine = self.machine_by_symbol(realization)?;
            let entry = self.machine_states(machine).first()?;
            if entry.symbol != row.realization_state {
                return None;
            }
            crate::source_state::trait_definition::AppliedTraitScope::from_conformance(
                self,
                implementation,
            )?
            .declaring_scope(self, declaring_trait)
        }

        pub fn live_conformance_occurrence_applications(
            &self,
        ) -> Vec<StaticMachineApplicationHandle> {
            crate::source_state::references::collect_program_conformance_occurrences(self)
        }

        pub fn live_product_operand_applications(
            &self,
        ) -> Vec<Handle<crate::source_state::product_operand::ProductOperandApplication>> {
            if self.product_operand_applications.is_empty() {
                return Vec::new();
            }
            let mut authors = self
                .product_operand_applications
                .iter()
                .filter_map(|(_, row)| {
                    row.role?;
                    let symbol = self.symbols.authored_origin(row.owner);
                    Some((symbol.arena_index(), symbol.generation()))
                })
                .collect::<Vec<_>>();
            authors.sort_unstable();
            authors.dedup();
            let occurrences = crate::source_state::product_operand::selections_in_machines(
                self,
                self.machines().iter().filter(|machine| {
                    let author = self.symbols.authored_origin(machine.symbol);
                    authors
                        .binary_search(&(author.arena_index(), author.generation()))
                        .is_ok()
                }),
            );
            let mut live = self
                .product_operand_applications
                .iter()
                .filter_map(|(handle, selected)| {
                    let role = selected.role?;
                    let author = self.symbols.authored_origin(selected.owner);
                    occurrences
                        .iter()
                        .any(|occurrence| {
                            self.symbols.authored_origin(occurrence.machine) == author
                                && occurrence.request.operands.iter().enumerate().any(
                                    |(ordinal, operand)| {
                                        occurrence.request.operation.product_operand_role(ordinal)
                                            == Some(role)
                                            && self.same_product_operand_source(
                                                operand,
                                                &selected.operand,
                                            )
                                    },
                                )
                        })
                        .then_some(handle)
                })
                .collect::<Vec<_>>();
            for handle in self
                .retained_product_application_handles
                .span_or_empty(self.roots.retained_product_applications)
            {
                if self.product_operand_applications.is_valid(*handle) && !live.contains(handle) {
                    live.push(*handle);
                }
            }
            live
        }

        pub(crate) fn closed_conformance_application_sites_from_occurrences(
            &self,
            occurrences: &[StaticMachineApplicationHandle],
        ) -> Vec<ConformanceSite<'_>> {
            self.closed_conformance_application_sites_matching(|_| true, Some(occurrences))
        }

        fn closed_conformance_application_sites_matching(
            &self,
            includes_owner: impl Fn(symbols::SymbolHandle) -> bool,
            known_live: Option<&[StaticMachineApplicationHandle]>,
        ) -> Vec<ConformanceSite<'_>> {
            let mut sites = Vec::new();
            for (s, receipt) in self.machine_specializations.iter().enumerate() {
                if !includes_owner(receipt.instance) {
                    continue;
                }
                for (a, application) in receipt.conformance_applications.iter().enumerate() {
                    sites.push((
                        crate::source_state::ClosedConformanceApplicationSite::Invocation {
                            specialization: s,
                            application: a,
                        },
                        receipt.instance,
                        receipt.binding_application,
                        application,
                    ));
                }
            }
            let mut occurrences = self
                .expression_table
                .static_machine_applications()
                .filter(|(_, source)| includes_owner(source.lexical_owner))
                .filter_map(|(handle, source)| {
                    let application = source
                        .conformance_selection
                        .as_ref()?
                        .application
                        .as_deref()?;
                    Some((handle, source.lexical_owner, application))
                })
                .peekable();
            if occurrences.peek().is_some() {
                let discovered;
                let live = match known_live {
                    Some(occurrences) => occurrences,
                    None => {
                        discovered = self.live_conformance_occurrence_applications();
                        &discovered
                    }
                };
                for (handle, owner, application) in occurrences {
                    if live
                        .binary_search_by_key(&handle.arena_index(), |live| live.arena_index())
                        .is_ok_and(|position| live[position] == handle)
                    {
                        sites.push((Occurrence(handle), owner, handle, application));
                    }
                }
            }
            for (handle, selected) in self.trait_implementation_applications.iter() {
                let source = self.static_machine_application(selected.supplying_application);
                if !includes_owner(source.lexical_owner) {
                    continue;
                }
                sites.push((
                    crate::source_state::ClosedConformanceApplicationSite::TraitArgument(handle),
                    source.lexical_owner,
                    selected.supplying_application,
                    &selected.application,
                ));
            }
            for handle in self.live_product_operand_applications() {
                let selected = self.product_operand_applications.get(handle);
                let Some(application) = selected.implementation.as_ref() else {
                    continue;
                };
                let source = self.static_machine_application(selected.supplying_application);
                if !includes_owner(source.lexical_owner) {
                    continue;
                }
                sites.push((
                    crate::source_state::ClosedConformanceApplicationSite::ProductOperand(handle),
                    source.lexical_owner,
                    selected.supplying_application,
                    application,
                ));
            }
            for (handle, selected) in self.data_implementation_applications.iter() {
                if includes_owner(selected.lexical_owner) {
                    sites.push((
                        crate::source_state::ClosedConformanceApplicationSite::DataArgument(handle),
                        selected.lexical_owner,
                        selected.supplying_application,
                        &selected.application,
                    ));
                }
            }
            sites
        }

        pub fn retain_live_trait_implementation_applications(
            &mut self,
            removed: impl Fn(symbols::SymbolHandle) -> bool,
        ) {
            let mut captured_supplies =
                std::collections::HashMap::<_, Vec<_>, arena::BuildIndexHasher>::default();
            for (_, capture) in self.captured_machine_applications.iter() {
                if capture
                    .declarations
                    .iter()
                    .any(|declaration| self.machine_by_symbol(declaration.instance).is_some())
                {
                    captured_supplies
                        .entry(capture.supplying_application)
                        .or_default()
                        .push(&capture.conformance_application);
                }
            }
            let owner_removed = |mut owner: symbols::SymbolHandle| {
                while owner.is_valid() {
                    if removed(owner) {
                        return true;
                    }
                    owner = self.symbols.get(owner).parent;
                }
                false
            };
            let selected = self
                .data_implementation_applications
                .iter()
                .filter(|(_, selected)| {
                    !owner_removed(selected.lexical_owner)
                        || captured_supplies
                            .get(&selected.supplying_application)
                            .is_some_and(|applications| {
                                applications
                                    .iter()
                                    .any(|application| **application == selected.application)
                            })
                })
                .map(|(_, selected)| selected.clone())
                .collect::<Vec<_>>();
            let mut applications = arena::Arena::new();
            applications.insert_many(selected);
            self.data_implementation_applications = applications.into();
            let known_live = self
                .trait_implementation_applications
                .iter()
                .filter(|(_, selected)| {
                    let source_owner = selected.source_scope.supplying_owner();
                    let supplying_owner = if selected.supplying_application.is_valid() {
                        self.expression_table
                            .static_machine_application(selected.supplying_application)
                            .lexical_owner
                    } else {
                        symbols::SymbolHandle::invalid()
                    };
                    !(owner_removed(source_owner) && owner_removed(supplying_owner))
                })
                .map(|(_, selected)| selected.clone())
                .collect::<Vec<_>>();
            let mut applications = arena::Arena::default();
            applications.insert_many(known_live);
            self.trait_implementation_applications = applications.into();
            if self.trait_implementation_applications.is_empty() {
                return;
            }
            let roots = self.applied_trait_roots();
            let selected = self
                .trait_implementation_applications
                .iter()
                .filter(|(_, selected)| {
                    let Some(scope) = selected.source_scope.scope(self) else {
                        return true;
                    };
                    let mut live = false;
                    for root in &roots {
                        root.visit(self, &mut |current| {
                            live |= current.argument_owner == scope.argument_owner
                                && current.same_application(self, &scope);
                        });
                    }
                    live
                })
                .map(|(_, selected)| selected.clone())
                .collect::<Vec<_>>();
            let mut applications = arena::Arena::default();
            applications.insert_many(selected);
            self.trait_implementation_applications = applications.into();
        }

        pub fn specialization_binding(
            &self,
            specialization: &crate::source_state::MachineSpecialization,
            parameter: symbols::SymbolHandle,
        ) -> Option<&StaticMachineBindingValue> {
            let mut bindings = self
                .static_machine_application_bindings(specialization.binding_application)
                .iter()
                .filter(|binding| binding.parameter == parameter);
            let selected = bindings.next()?;
            bindings.next().is_none().then_some(&selected.value)
        }

        pub fn executable_application_template(
            &self,
            instance: symbols::SymbolHandle,
        ) -> Result<Option<symbols::SymbolHandle>, &'static str> {
            Ok(self
                .machine_instantiation(instance)?
                .map(|application| application.template()))
        }

        /// Reads a generated callable's exact declaration from its retained
        /// application, not from symbol provenance. Entry correspondence belongs
        /// to the application just as the machine and its arguments do.
        pub fn executable_callable_template(
            &self,
            callable: symbols::SymbolHandle,
        ) -> Result<Option<symbols::SymbolHandle>, &'static str> {
            if !callable.is_valid() || !self.symbols.symbols().nodes().is_valid(callable) {
                return Err("executable callable has no retained symbol");
            }
            let symbol = self.symbols.get(callable);
            if symbol.kind != symbols::SymbolKind::State {
                return self.executable_application_template(callable);
            }
            let Some(application) = self.machine_instantiation(symbol.parent)? else {
                return Ok(None);
            };
            application.entry_template(self, callable).map(Some)
        }

        pub fn lifetime_declaration_owner(
            &self,
            owner: symbols::SymbolHandle,
        ) -> symbols::SymbolHandle {
            self.lifetime_declaration_owner_with_templates(
                owner,
                |owner| {
                    let mut templates = self
                        .machine_specializations
                        .for_instance(owner)
                        .map(|application| application.template)
                        .chain(
                            self.captured_declarations()
                                .filter(|(_, application)| application.instance == owner)
                                .map(|(_, application)| application.template),
                        );
                    match templates.next() {
                        None => LifetimeTemplateCandidates::Absent,
                        Some(template) => {
                            if templates.next().is_some() {
                                LifetimeTemplateCandidates::Ambiguous
                            } else {
                                LifetimeTemplateCandidates::One(template)
                            }
                        }
                    }
                },
                |symbol| self.retained_static_machine_contract(symbol).is_some(),
            )
        }

        pub(crate) fn lifetime_declaration_owner_with_templates(
            &self,
            mut owner: symbols::SymbolHandle,
            mut templates_for: impl FnMut(symbols::SymbolHandle) -> LifetimeTemplateCandidates,
            mut retained_contract: impl FnMut(symbols::SymbolHandle) -> bool,
        ) -> symbols::SymbolHandle {
            let mut visited = Vec::new();
            if let Some(application) = self.closed_requirement_application(owner) {
                owner = application.template;
            }
            loop {
                let mut templates = templates_for(owner);
                if let Some(original) = retained_contract(owner)
                    .then(|| {
                        let original = self.symbols.get(owner).generated_from;
                        (original.is_valid() && retained_contract(original)).then_some(original)
                    })
                    .flatten()
                {
                    templates.include(original);
                }
                let template = match templates {
                    LifetimeTemplateCandidates::Absent => break,
                    LifetimeTemplateCandidates::One(template) => template,
                    LifetimeTemplateCandidates::Ambiguous => {
                        return symbols::SymbolHandle::invalid();
                    }
                };
                if visited.contains(&owner) {
                    return symbols::SymbolHandle::invalid();
                }
                visited.push(owner);
                owner = template;
            }
            owner
        }
        crate::source_state::typed_tree_table! {
            const_declarations => const_declarations(crate::source_state::constant::ConstDeclaration) [push_const_declaration];
            data_definitions => data_definitions(data::DataDefinition) [push_data_definition], inline;
            type_aliases => type_aliases(crate::source_state::type_aliases::TypeAliasDefinition) [push_type_alias_definition], inline;
            domain_definitions => domain_definitions(domain::DomainDefinition) [push_domain_definition];
            propositions => propositions(proposition::PropositionDefinition) [push_proposition];
            mathematical_definitions => mathematical_definitions(MathematicalDefinition);
            measures => measures(measure::MeasureDefinition) [push_measure];
            operators => operators(crate::source_state::operator::OperatorDefinition) [push_operator];
        }

        pub fn retain_authored_declaration_selections(
            &mut self,
            selections: crate::source_selections::AuthoredDeclarationSelections,
        ) {
            self.tables.authored_declaration_selections = selections;
        }

        /// Retain one resolved source selection without copying the program's
        /// complete selection table. A failed finalization changes no row.
        pub fn finalize_authored_declaration_selection(
            &mut self,
            occurrence: crate::source_selections::AuthoredDeclarationSelectionOccurrenceId,
            binding: crate::declaration_selection::AuthoredDeclarationSelectionLateBinding,
            selected: symbols::SymbolHandle,
        ) -> Result<(), crate::source_selections::AuthoredDeclarationSelectionFinalizationError>
        {
            self.tables
                .authored_declaration_selections
                .finalize_late_bound(occurrence, binding, selected)
        }

        pub fn authored_declaration_selections(
            &self,
        ) -> &crate::source_selections::AuthoredDeclarationSelections {
            &self.tables.authored_declaration_selections
        }

        /// Complete an existing typed intrinsic occurrence without inventing a
        /// nominal declaration or changing an already selected target.
        pub fn finalize_authored_intrinsic_selection(
            &mut self,
            occurrence: crate::source_selections::AuthoredDeclarationSelectionOccurrenceId,
            binding: crate::declaration_selection::AuthoredDeclarationSelectionLateBinding,
            intrinsic: crate::declaration_selection::AuthoredDeclarationSelectionIntrinsic,
        ) -> Result<(), crate::source_selections::AuthoredDeclarationSelectionFinalizationError>
        {
            self.tables
                .authored_declaration_selections
                .finalize_intrinsic(occurrence, binding, intrinsic)
        }

        /// A qualified value name selects its constant at the leaf. Its head
        /// can instead denote the module that owns that declaration.
        pub fn named_const_declaration(
            &self,
            path: &crate::source_state::expression::TableNamePath,
        ) -> Option<&crate::source_state::constant::ConstDeclaration> {
            if path.static_application.is_valid()
                || path.reserved_result_of.is_valid()
                || !self.symbols.symbols().nodes().is_valid(path.symbol)
                || self.symbols.get(path.symbol).kind != symbols::SymbolKind::Const
            {
                return None;
            }
            self.const_declaration_by_symbol(path.symbol)
        }

        pub fn const_declaration_by_symbol(
            &self,
            symbol: symbols::SymbolHandle,
        ) -> Option<&crate::source_state::constant::ConstDeclaration> {
            self.const_declarations()
                .iter()
                .find(|declaration| declaration.symbol == symbol)
        }

        pub fn const_declaration_for_evaluation_entry(
            &self,
            entry: symbols::SymbolHandle,
        ) -> Option<&crate::source_state::constant::ConstDeclaration> {
            if !entry.is_valid() {
                return None;
            }
            self.const_declarations().iter().find(|declaration| {
                self.tables.machines.is_valid(declaration.evaluation_entry)
                    && self
                        .tables
                        .machines
                        .get(declaration.evaluation_entry)
                        .symbol
                        == entry
            })
        }

        pub fn expression_const_declaration(
            &self,
            expression: crate::source_state::expression::ExpressionHandle,
        ) -> Result<Option<&crate::source_state::constant::ConstDeclaration>, &'static str>
        {
            let mut declaration: Option<&crate::source_state::constant::ConstDeclaration> = None;
            for occurrence in self
                .expression_table
                .authored_selection_occurrences(expression)
            {
                let selection = self
                    .authored_declaration_selections()
                    .get(occurrence)
                    .ok_or("constant use has a missing declaration selection")?;
                if selection.source_span() != self.expression_table.source_span(expression) {
                    continue;
                }
                let target = selection.target();
                let Some(selected) = target.as_resolved() else {
                    continue;
                };
                let Some(current) = self.const_declaration_by_symbol(selected.selected_symbol())
                else {
                    continue;
                };
                if declaration.is_some_and(|previous| previous.symbol != current.symbol) {
                    return Err("constant use selects multiple declarations");
                }
                declaration = Some(current);
            }
            Ok(declaration)
        }

        pub fn record_late_bound_authored_declaration_selection(
            &mut self,
            source_span: source_text::SourceSpan,
            exposure: crate::declaration_selection::AuthoredDeclarationSelectionExposure,
            kind: crate::declaration_selection::AuthoredDeclarationSelectionKind,
            binding: crate::declaration_selection::AuthoredDeclarationSelectionLateBinding,
        ) -> Result<
            crate::source_selections::AuthoredDeclarationSelectionOccurrenceId,
            crate::source_selections::AuthoredDeclarationSelectionRecordError,
        > {
            self.tables
                .authored_declaration_selections
                .record_late_bound(source_span, exposure, kind, binding)
        }

        /// Close one retained source choice through its existing ledger
        /// protocol without copying every unrelated selection in the cohort.
        pub fn finalize_late_bound_authored_declaration_selection(
            &mut self,
            occurrence: crate::source_selections::AuthoredDeclarationSelectionOccurrenceId,
            expected: crate::declaration_selection::AuthoredDeclarationSelectionLateBinding,
            selected: symbols::SymbolHandle,
        ) -> Result<(), crate::source_selections::AuthoredDeclarationSelectionFinalizationError>
        {
            self.tables
                .authored_declaration_selections
                .finalize_late_bound(occurrence, expected, selected)
        }

        pub fn record_resolved_authored_declaration_selection_once(
            &mut self,
            source_span: source_text::SourceSpan,
            exposure: crate::declaration_selection::AuthoredDeclarationSelectionExposure,
            kind: crate::declaration_selection::AuthoredDeclarationSelectionKind,
            selected_symbol: symbols::SymbolHandle,
        ) -> Result<
            crate::source_selections::AuthoredDeclarationSelectionOccurrenceId,
            crate::source_selections::AuthoredDeclarationSelectionRecordError,
        > {
            if let Some(existing) = self
                .tables
                .authored_declaration_selections
                .resolved_occurrence(source_span, exposure, kind, selected_symbol)
            {
                return Ok(existing);
            }
            self.tables.authored_declaration_selections.record_resolved(
                source_span,
                exposure,
                kind,
                selected_symbol,
            )
        }

        pub fn retain_data_application_definition(
            &mut self,
            application: TypeReferenceHandle,
            definition: data::DataDefinition,
            is_closed: bool,
        ) {
            while self.tables.data_application_definitions.len()
                < self.type_reference_table.type_reference_count()
            {
                self.tables
                    .data_application_definitions
                    .insert(crate::source_state::DataApplicationView::default());
            }
            let row = Handle::from_parts(application.arena_index(), application.generation());
            let definition = self.tables.data_definitions.insert(definition);
            self.tables.data_application_definitions.set(
                row,
                crate::source_state::DataApplicationView {
                    definition,
                    is_closed,
                },
            );
        }

        /// Remove the retained open view of a source occurrence before its
        /// producer rebuilds it with a newly settled argument.
        pub fn discard_open_data_application(&mut self, application: TypeReferenceHandle) {
            if self.data_application_definition(application).is_some()
                && !self.data_application_is_closed(application)
            {
                let row = Handle::from_parts(application.arena_index(), application.generation());
                self.tables
                    .data_application_definitions
                    .set(row, crate::source_state::DataApplicationView::default());
            }
        }

        pub fn data_application_definition(
            &self,
            application: TypeReferenceHandle,
        ) -> Option<&data::DataDefinition> {
            if !self.contains_type_reference(application) {
                return None;
            }
            // The view table grows only when a view is retained, so a
            // reference past its end has no view yet rather than a stale row.
            let row = Handle::from_parts(application.arena_index(), application.generation());
            let definition = self
                .tables
                .data_application_definitions
                .try_get(row)?
                .definition;
            self.tables
                .data_definitions
                .is_valid(definition)
                .then(|| self.tables.data_definitions.get(definition))
        }

        pub(crate) fn set_data_application_closed(
            &mut self,
            application: TypeReferenceHandle,
            closed: bool,
        ) {
            let row = Handle::from_parts(application.arena_index(), application.generation());
            self.tables
                .data_application_definitions
                .get_mut(row)
                .is_closed = closed;
        }

        pub fn data_application_is_closed(&self, application: TypeReferenceHandle) -> bool {
            let row = Handle::from_parts(application.arena_index(), application.generation());
            self.tables
                .data_application_definitions
                .try_get(row)
                .is_some_and(|view| view.is_closed)
        }

        pub fn data_definition_by_name_str(&self, name: &str) -> Option<&data::DataDefinition> {
            self.data_definitions()
                .iter()
                .find(|definition| definition.name.as_str() == name)
        }

        crate::source_state::declaration_columns! {
            data_type_parameters(data_definition: data::DataDefinition)
                -> rows[data::TypeParameter] = data_type_parameters.type_parameters;
            #[inline]
            data_members(data_definition: data::DataDefinition)
                -> rows[data::DataMember] = data_members.members
                [push_data_member];
            #[inline]
            data_payload_fields(variant: data::DataVariant)
                -> rows[data::DataField] = data_payload_fields.payload
                [push_data_payload_field];
            domain_type_parameters(domain: domain::DomainDefinition)
                -> rows[data::TypeParameter] = data_type_parameters.type_parameters;
            proposition_binders(proposition: proposition::PropositionDefinition)
                -> rows[proposition::PropositionBinder] = proposition_binders.binders
                [push_proposition_binder];
            proposition_parameters(proposition: proposition::PropositionDefinition)
                -> rows[signature::StateParameter] = state_parameters.parameters
                [push_proposition_parameter];
            proof_facts(domain: domain::DomainDefinition)
                -> rows[domain::ProofFact] = proof_facts.facts;
            operator_type_parameters(operator: crate::source_state::operator::OperatorDefinition)
                -> rows[data::TypeParameter] = data_type_parameters.type_parameters;
            operator_parameters(operator: crate::source_state::operator::OperatorDefinition)
                -> rows[signature::StateParameter] = state_parameters.parameters
                [push_operator_parameter];
            operator_contracts(operator: crate::source_state::operator::OperatorDefinition)
                -> rows[signature::SignatureContract] = signature_contracts.contracts
                [push_operator_contract];
        }

        crate::source_state::declaration_columns! {
            append push_mathematical_parameter(
                definition: MathematicalDefinition,
                crate::source_state::mathematical::MathematicalParameter
            ) = mathematical_parameters.parameters;
            append push_measure_path_member(
                measure: measure::MeasureDefinition,
                Identifier
            ) = measure_path_members.name;
            append push_operator_path_member(
                operator: crate::source_state::operator::OperatorDefinition,
                Identifier
            ) = operator_path_members.name;
        }

        pub fn data_member_fields<'a>(
            &'a self,
            members: impl IntoIterator<Item = &'a data::DataMember> + 'a,
        ) -> impl Iterator<Item = &'a data::DataField> + 'a {
            members.into_iter().flat_map(|member| match member {
                data::DataMember::Field(field) => {
                    arena::RootRows::from_slice(std::slice::from_ref(field))
                }
                data::DataMember::Variant(variant) => self.data_payload_fields(variant),
            })
        }

        pub fn domain_operators(
            &self,
            domain: &domain::DomainDefinition,
        ) -> arena::RootRows<'_, crate::source_state::operator::OperatorDefinition> {
            self.operators.span_or_empty(domain.operators)
        }

        pub fn push_domain_operator(
            &mut self,
            domain: &mut domain::DomainDefinition,
            value: crate::source_state::operator::OperatorDefinition,
        ) {
            self.operators.append_to_span(&mut domain.operators, value);
        }

        pub fn data_field(
            &self,
            definition: &data::DataDefinition,
            symbol: symbols::SymbolHandle,
        ) -> Option<&data::DataField> {
            self.data_members(definition).iter().find_map(|member| {
                let data::DataMember::Field(field) = member else {
                    return None;
                };
                (field.symbol == symbol).then_some(field)
            })
        }

        pub fn field_owner(
            &self,
            symbol: symbols::SymbolHandle,
        ) -> Option<(&data::DataDefinition, &data::DataField)> {
            for (data_position, member_position, payload_position) in
                self.data_field_positions_for_symbol(symbol)
            {
                if payload_position != u32::MAX {
                    continue;
                }
                let definition = self.data_definitions().get(data_position as usize)?;
                let data::DataMember::Field(field) = self
                    .data_members(definition)
                    .get(member_position as usize)?
                else {
                    continue;
                };
                return Some((definition, field));
            }
            None
        }

        pub fn variant_owner(
            &self,
            symbol: symbols::SymbolHandle,
        ) -> Option<(&data::DataDefinition, &data::DataVariant)> {
            let (data_position, member_position) = self.data_variant_position_for_symbol(symbol)?;
            let definition = self.data_definitions().get(data_position as usize)?;
            let data::DataMember::Variant(variant) = self
                .data_members(definition)
                .get(member_position as usize)?
            else {
                return None;
            };
            Some((definition, variant))
        }

        pub fn data_payload_field_by_symbol(
            &self,
            variant: &data::DataVariant,
            symbol: symbols::SymbolHandle,
        ) -> Option<&data::DataField> {
            self.data_payload_fields(variant)
                .iter()
                .find(|candidate| candidate.symbol == symbol)
        }

        pub fn domain_definition(
            &self,
            symbol: symbols::SymbolHandle,
        ) -> Option<&domain::DomainDefinition> {
            self.domain_position_by_symbol(symbol)
                .map(|position| self.domain_definitions().at(position))
        }

        pub fn proof_fact_source_span(
            &self,
            handle: Handle<domain::ProofFact>,
        ) -> Option<source_text::SourceSpan> {
            self.tables
                .proof_fact_source_spans
                .get(proof_fact_source_span_index(handle))
                .copied()
                .flatten()
        }

        pub fn set_proof_fact_source_span(
            &mut self,
            handle: Handle<domain::ProofFact>,
            source_span: source_text::SourceSpan,
        ) {
            let index = proof_fact_source_span_index(handle);
            self.tables.proof_fact_source_spans.resize(index + 1, None);
            self.tables.proof_fact_source_spans[index] = Some(source_span);
        }

        pub fn proposition_definition_by_symbol(
            &self,
            symbol: symbols::SymbolHandle,
        ) -> Option<&proposition::PropositionDefinition> {
            self.propositions()
                .iter()
                .find(|definition| definition.symbol == symbol)
        }

        pub fn push_mathematical_definition(&mut self, definition: MathematicalDefinition) {
            self.tables
                .mathematical_definitions
                .append_to_span(&mut self.roots.mathematical_definitions, definition);
        }

        pub fn mathematical_parameters(
            &self,
            span: HandleSpan<crate::source_state::mathematical::MathematicalParameter>,
        ) -> arena::RootRows<'_, crate::source_state::mathematical::MathematicalParameter> {
            self.tables.mathematical_parameters.span_or_empty(span)
        }

        pub fn insert_mathematical_type(
            &mut self,
            ty: crate::source_state::mathematical::MathematicalType,
        ) -> crate::source_state::mathematical::MathematicalTypeHandle {
            self.tables.mathematical_types.insert(ty)
        }

        pub fn mathematical_type(
            &self,
            handle: crate::source_state::mathematical::MathematicalTypeHandle,
        ) -> &crate::source_state::mathematical::MathematicalType {
            self.tables.mathematical_types.get(handle)
        }

        pub fn domain_path_members(
            &self,
            span: HandleSpan<Identifier>,
        ) -> arena::RootRows<'_, Identifier> {
            self.domain_path_members.span_or_empty(span)
        }

        pub fn measure_path_members(
            &self,
            span: HandleSpan<Identifier>,
        ) -> arena::RootRows<'_, Identifier> {
            self.measure_path_members.span_or_empty(span)
        }

        pub fn operator_definition_by_symbol(
            &self,
            symbol: symbols::SymbolHandle,
        ) -> Option<&crate::source_state::operator::OperatorDefinition> {
            self.operators()
                .iter()
                .find(|definition| definition.symbol == symbol)
        }

        pub fn push_machine_token_binding(
            &mut self,
            view: crate::source_state::operator::OperatorDefinition,
        ) {
            self.tables
                .operators
                .append_to_span(&mut self.roots.machine_token_bindings, view);
        }

        pub fn machine_token_bindings(
            &self,
        ) -> arena::RootRows<'_, crate::source_state::operator::OperatorDefinition> {
            self.tables
                .operators
                .span_or_empty(self.roots.machine_token_bindings)
        }

        pub fn machine_token_binding_by_symbol(
            &self,
            symbol: symbols::SymbolHandle,
        ) -> Option<&crate::source_state::operator::OperatorDefinition> {
            self.machine_token_bindings()
                .iter()
                .find(|binding| binding.symbol == symbol)
        }

        pub fn all_operators(
            &self,
        ) -> impl Iterator<Item = &crate::source_state::operator::OperatorDefinition> + '_ {
            self.operators().iter().chain(
                self.domain_definitions()
                    .iter()
                    .flat_map(|domain| self.domain_operators(domain)),
            )
        }

        pub fn operator_path_members(
            &self,
            span: HandleSpan<Identifier>,
        ) -> arena::RootRows<'_, Identifier> {
            self.operator_path_members.span_or_empty(span)
        }

        pub fn operator_path_string(&self, span: HandleSpan<Identifier>) -> String {
            self.operator_path_members(span).joined_path()
        }
    }

    impl TypedTrees {
        pub fn retain_designated_static_type_argument(
            &mut self,
            owner: symbols::SymbolHandle,
            reference: TypeReferenceHandle,
            source_span: source_text::SourceSpan,
        ) {
            let row = crate::source_state::DesignatedStaticTypeArgument {
                owner,
                reference,
                source_span,
            };
            if !self
                .tables
                .designated_static_type_arguments
                .iter()
                .any(|(_, prior)| prior == &row)
            {
                self.tables.designated_static_type_arguments.insert(row);
            }
        }
        pub fn designated_static_type_arguments(
            &self,
        ) -> impl Iterator<Item = &crate::source_state::DesignatedStaticTypeArgument> {
            self.tables
                .designated_static_type_arguments
                .iter()
                .map(|(_, row)| row)
        }
    }

    #[cfg(test)]
    mod captured_evidence_retention_tests {
        use super::*;

        #[test]
        fn captured_supply_keeps_only_its_exact_application_without_executing_the_owner() {
            let mut symbols = crate::source_symbols::SymbolTableBuilder::default();
            let owner = symbols.insert_root(
                symbols::SymbolKind::Machine,
                symbols::SymbolNameRef::Static("source"),
            );
            let instance = symbols.insert_root(
                symbols::SymbolKind::Machine,
                symbols::SymbolNameRef::Static("captured"),
            );
            let constructor = symbols.insert_root(
                symbols::SymbolKind::Data,
                symbols::SymbolNameRef::Static("StorageConstructor"),
            );
            let mut program = TypedTrees {
                symbols: symbols.finish(),
                ..Default::default()
            };
            program.push_machine(crate::source_state::machine::Machine {
                symbol: instance,
                ..Default::default()
            });
            let source_application = program.type_reference_table.insert(
                crate::source_state::types::TypeReferenceNode::Named {
                    symbol: constructor,
                    name: crate::source_state::name::Identifier::generated("StorageConstructor"),
                },
            );
            let supplying = program.expression_table.retain_static_machine_application(
                constructor,
                Default::default(),
                &[],
            );
            program
                .expression_table
                .static_machine_application_mut(supplying)
                .lexical_owner = owner;
            let application = crate::source_state::ClosedConformanceApplication {
                trait_arguments: vec!["exact".to_owned()],
                ..Default::default()
            };
            let selected = crate::source_state::DataImplementationApplication {
                source_application,
                lexical_owner: owner,
                supplying_application: supplying,
                application: application.clone(),
                ..Default::default()
            };
            program
                .data_implementation_applications
                .insert(selected.clone());
            let mut wrong_supplier = selected.clone();
            wrong_supplier.supplying_application =
                crate::source_state::static_applications::StaticMachineApplicationHandle::from_parts(3, 2);
            program
                .data_implementation_applications
                .insert(wrong_supplier);
            let mut wrong_application = selected.clone();
            wrong_application.application.trait_arguments = vec!["other".to_owned()];
            program
                .data_implementation_applications
                .insert(wrong_application);
            program.captured_machine_applications.insert(
                crate::source_state::CapturedMachineApplication {
                    declarations: vec![crate::source_state::CapturedMachineDeclaration {
                        instance,
                        ..Default::default()
                    }],
                    supplying_application: supplying,
                    conformance_application: application,
                },
            );
            let removed = std::collections::HashSet::from([owner]);
            program
                .retain_live_trait_implementation_applications(|symbol| removed.contains(&symbol));
            assert!(program.machine_by_symbol(owner).is_none());
            assert_eq!(program.data_implementation_applications.len(), 1);
            assert_eq!(
                program
                    .data_implementation_applications
                    .iter()
                    .next()
                    .unwrap()
                    .1,
                &selected
            );

            let references = crate::source_state::references::collect_program_references(&program);
            assert!(references.symbols.contains(&constructor));
            assert!(references.descriptor_symbols.contains(&owner));
            assert!(!references.symbols.contains(&owner));

            program.roots.machines = Default::default();
            program
                .retain_live_trait_implementation_applications(|symbol| removed.contains(&symbol));
            assert!(program.data_implementation_applications.is_empty());
        }
    }
}

pub(crate) mod machine_declarations {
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
}

pub(crate) mod machine_parameter_signatures {
    use crate::source_state::TypedTrees;
    use crate::source_state::declaration_tables::LifetimeTemplateCandidates;
    use crate::source_state::{machine, signature};
    use symbols::SymbolHandle;

    pub struct MachineParameterSignatureQueries<'program> {
        program: &'program TypedTrees,
        scope_parents: arena::HandleKeyMap<SymbolHandle, SymbolHandle>,
        templates: arena::HandleKeyMap<SymbolHandle, LifetimeTemplateCandidates>,
    }

    impl TypedTrees {
        pub fn machine_parameter_signature_queries(&self) -> MachineParameterSignatureQueries<'_> {
            let mut templates: arena::HandleKeyMap<SymbolHandle, LifetimeTemplateCandidates> =
                Default::default();
            for (instance, template) in self
                .machine_specializations
                .iter()
                .map(|application| (application.instance, application.template))
                .chain(
                    self.captured_declarations()
                        .map(|(_, declaration)| (declaration.instance, declaration.template)),
                )
            {
                templates.entry(instance).or_default().include(template);
            }
            MachineParameterSignatureQueries {
                program: self,
                scope_parents: Default::default(),
                templates,
            }
        }
    }

    impl<'program> MachineParameterSignatureQueries<'program> {
        pub fn get(
            &mut self,
            symbol: SymbolHandle,
        ) -> Option<(
            &'program machine::Machine,
            &'program signature::StateSignature,
        )> {
            let program = self.program;
            program.retained_static_machine_contract(symbol)?;
            let parents = &mut self.scope_parents;
            let templates = &self.templates;
            program.machines().iter().find_map(|machine| {
                program
                    .machine_parameter_contract_in_with_scope_parents(machine, symbol, |owner| {
                        *parents.entry(owner).or_insert_with(|| {
                            let normalized = program.lifetime_declaration_owner_with_templates(
                                owner,
                                |owner| templates.get(&owner).copied().unwrap_or_default(),
                                |symbol| program.retained_static_machine_contract(symbol).is_some(),
                            );
                            program.declaration_scope_parent_for_lifetime_owner(normalized)
                        })
                    })
                    .map(|contract| (machine, contract.signature()))
            })
        }
    }

    #[cfg(test)]
    pub(crate) mod tests {
        use super::{MachineParameterSignatureQueries, SymbolHandle, TypedTrees};
        use crate::source_state::MachineSpecialization;
        use crate::source_state::data::{
            MachineParameterContract, TypeParameter, TypeParameterKind,
        };
        use crate::source_state::name::Identifier;
        use crate::source_state::signature::StateSignature;
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::{SymbolKind, SymbolNameRef};

        fn symbol(
            symbols: &mut SymbolTableBuilder,
            kind: SymbolKind,
            name: &'static str,
        ) -> SymbolHandle {
            symbols.insert_root(kind, SymbolNameRef::Static(name))
        }

        fn children(
            symbols: &mut SymbolTableBuilder,
            owner: SymbolHandle,
            members: &[(SymbolKind, &'static str)],
        ) -> Vec<SymbolHandle> {
            symbols
                .insert_children(
                    owner,
                    members
                        .iter()
                        .map(|(kind, name)| (*kind, SymbolNameRef::Static(name))),
                )
                .handles()
                .collect()
        }

        fn parameter(
            symbol: SymbolHandle,
            name: &'static str,
            blocking: Option<bool>,
        ) -> TypeParameter {
            TypeParameter {
                symbol,
                name: Identifier::from(name),
                kind: blocking.map_or(TypeParameterKind::Type, |blocks| {
                    TypeParameterKind::Machine {
                        contract: MachineParameterContract::Structural(StateSignature {
                            symbol,
                            blocks,
                            ..StateSignature::default()
                        }),
                    }
                }),
                ..TypeParameter::default()
            }
        }

        fn machine(program: &mut TypedTrees, symbol: SymbolHandle, parameters: Vec<TypeParameter>) {
            let type_parameters = program.data_type_parameters.insert_many(parameters);
            program.push_machine(crate::source_state::machine::Machine {
                symbol,
                type_parameters,
                ..crate::source_state::machine::Machine::default()
            });
        }

        fn same(
            program: &TypedTrees,
            queries: &mut MachineParameterSignatureQueries<'_>,
            symbol: SymbolHandle,
        ) {
            match (
                program.machine_parameter_signature(symbol),
                queries.get(symbol),
            ) {
                (Some((old_owner, old_signature)), Some((owner, signature))) => {
                    assert!(std::ptr::eq(old_owner, owner));
                    assert!(std::ptr::eq(old_signature, signature));
                }
                (None, None) => {}
                _ => panic!("batched lookup changed the exact owner or signature for {symbol:?}"),
            }
        }

        #[test]
        fn batch_preserves_first_owner_generations_and_negative_questions() {
            let mut symbols = SymbolTableBuilder::default();
            let first = symbol(&mut symbols, SymbolKind::Machine, "first");
            let second = symbol(&mut symbols, SymbolKind::Machine, "second");
            let first_members = children(
                &mut symbols,
                first,
                &[
                    (SymbolKind::TypeParameter, "T"),
                    (SymbolKind::TypeParameter, "Shared"),
                ],
            );
            let (ty, shared) = (first_members[0], first_members[1]);
            let selected = children(
                &mut symbols,
                second,
                &[(SymbolKind::TypeParameter, "Selected")],
            )[0];
            let mut program = TypedTrees {
                symbols: symbols.finish(),
                ..TypedTrees::default()
            };
            machine(
                &mut program,
                first,
                vec![
                    parameter(ty, "T", None),
                    parameter(shared, "Shared", Some(false)),
                ],
            );
            machine(
                &mut program,
                second,
                vec![
                    parameter(shared, "Shared", Some(true)),
                    parameter(selected, "Selected", Some(true)),
                ],
            );
            let mut queries = program.machine_parameter_signature_queries();
            same(&program, &mut queries, ty);
            same(
                &program,
                &mut queries,
                SymbolHandle::from_parts(selected.arena_index(), selected.generation() + 1),
            );
            assert!(queries.scope_parents.is_empty());
            for _ in 0..8 {
                same(&program, &mut queries, shared);
                same(&program, &mut queries, selected);
            }
            assert_eq!(queries.get(shared).unwrap().0.symbol, first);
            assert!(!queries.get(shared).unwrap().1.blocks);
            assert_eq!(queries.get(selected).unwrap().0.symbol, second);
            assert!(queries.get(selected).unwrap().1.blocks);
            assert_eq!(queries.scope_parents.len(), 1);
            // The second machine carries its own applied header for Shared.
            let scoped = program
                .machine_parameter_contract_in(program.machine_by_symbol(second).unwrap(), shared)
                .unwrap();
            assert!(scoped.signature().blocks);
            drop(queries);
            let mut projection = program.clone();
            projection.roots.machines = arena::HandleSpan::empty();
            let mut projected = projection.machine_parameter_signature_queries();
            same(&projection, &mut projected, selected);
            assert!(projected.get(selected).is_none());
        }

        #[test]
        fn lexical_callback_selection_reaches_the_named_outer_machine() {
            let mut symbols = SymbolTableBuilder::default();
            let outer = symbol(&mut symbols, SymbolKind::Machine, "outer");
            let members = children(
                &mut symbols,
                outer,
                &[
                    (SymbolKind::TypeParameter, "Step"),
                    (SymbolKind::Machine, "middle"),
                    (SymbolKind::Machine, "shadow"),
                ],
            );
            let (step, middle, shadow) = (members[0], members[1], members[2]);
            let inner = children(&mut symbols, middle, &[(SymbolKind::Machine, "inner")])[0];
            let shadowed = children(
                &mut symbols,
                shadow,
                &[
                    (SymbolKind::TypeParameter, "Step"),
                    (SymbolKind::Machine, "inner"),
                ],
            );
            let mut program = TypedTrees {
                symbols: symbols.finish(),
                ..TypedTrees::default()
            };
            machine(
                &mut program,
                outer,
                vec![parameter(step, "Step", Some(true))],
            );
            machine(&mut program, middle, vec![]);
            machine(&mut program, inner, vec![]);
            machine(
                &mut program,
                shadow,
                vec![parameter(shadowed[0], "Step", None)],
            );
            machine(&mut program, shadowed[1], vec![]);

            let lookup = |owner| {
                program
                    .machine_parameter_signature_in(program.machine_by_symbol(owner).unwrap(), step)
            };
            assert!(lookup(inner).unwrap().blocks);
            assert!(lookup(shadow).is_none());
            assert!(lookup(shadowed[1]).is_none());
        }

        #[test]
        fn batch_keeps_conformance_shadowing_and_first_visible_owner() {
            let mut symbols = SymbolTableBuilder::default();
            let map = symbol(&mut symbols, SymbolKind::Conformance, "Map");
            let members = children(
                &mut symbols,
                map,
                &[
                    (SymbolKind::Machine, "hidden"),
                    (SymbolKind::Machine, "visible"),
                    (SymbolKind::TypeParameter, "Callback"),
                ],
            );
            let (hidden, visible, callback) = (members[0], members[1], members[2]);
            let shadow = children(
                &mut symbols,
                hidden,
                &[(SymbolKind::TypeParameter, "Callback")],
            )[0];
            let mut program = TypedTrees {
                symbols: symbols.finish(),
                ..TypedTrees::default()
            };
            let type_parameters = program.data_type_parameters.insert_many([parameter(
                callback,
                "Callback",
                Some(true),
            )]);
            program.push_conformance(crate::source_state::trait_definition::Conformance {
                symbol: map,
                type_parameters,
                ..crate::source_state::trait_definition::Conformance::default()
            });
            machine(
                &mut program,
                hidden,
                vec![parameter(shadow, "Callback", None)],
            );
            machine(&mut program, visible, Vec::new());
            let mut queries = program.machine_parameter_signature_queries();
            for _ in 0..8 {
                same(&program, &mut queries, callback);
            }
            let (owner, signature) = queries.get(callback).unwrap();
            assert_eq!(owner.symbol, visible);
            assert!(signature.blocks);
            assert_eq!(queries.scope_parents.len(), 2);
        }

        #[test]
        fn batches_do_not_carry_answers_across_changed_specialization_ancestry() {
            let mut symbols = SymbolTableBuilder::default();
            let map = symbol(&mut symbols, SymbolKind::Conformance, "Map");
            let members = children(
                &mut symbols,
                map,
                &[
                    (SymbolKind::Machine, "template"),
                    (SymbolKind::TypeParameter, "Callback"),
                ],
            );
            let (template, callback) = (members[0], members[1]);
            let instance = symbol(&mut symbols, SymbolKind::Machine, "instance");
            let mut program = TypedTrees {
                symbols: symbols.finish(),
                ..TypedTrees::default()
            };
            let type_parameters = program.data_type_parameters.insert_many([parameter(
                callback,
                "Callback",
                Some(true),
            )]);
            program.push_conformance(crate::source_state::trait_definition::Conformance {
                symbol: map,
                type_parameters,
                ..crate::source_state::trait_definition::Conformance::default()
            });
            machine(&mut program, instance, Vec::new());
            program.machine_specializations.push(MachineSpecialization {
                instance,
                template,
                ..MachineSpecialization::default()
            });
            {
                let mut queries = program.machine_parameter_signature_queries();
                same(&program, &mut queries, callback);
                assert!(queries.get(callback).is_some());
            }
            program
                .machine_specializations
                .edit(|rows| rows[0].template = instance);
            {
                let mut queries = program.machine_parameter_signature_queries();
                same(&program, &mut queries, callback);
                assert!(queries.get(callback).is_none());
            }
            program
                .machine_specializations
                .edit(|rows| rows[0].template = template);
            {
                let mut queries = program.machine_parameter_signature_queries();
                same(&program, &mut queries, callback);
                assert!(queries.get(callback).is_some());
            }
            let duplicate = program.machine_specializations[0].clone();
            program.machine_specializations.push(duplicate);
            let mut queries = program.machine_parameter_signature_queries();
            same(&program, &mut queries, callback);
            assert!(queries.get(callback).is_none());
        }

        #[test]
        fn first_viewless_contract_does_not_hide_a_later_retained_view() {
            let mut symbols = SymbolTableBuilder::default();
            let first = symbol(&mut symbols, SymbolKind::Machine, "first");
            let second = symbol(&mut symbols, SymbolKind::Machine, "second");
            let callback = children(
                &mut symbols,
                first,
                &[(SymbolKind::TypeParameter, "Callback")],
            )[0];
            let mut program = TypedTrees {
                symbols: symbols.finish(),
                ..TypedTrees::default()
            };
            let mut identity_only = parameter(callback, "Callback", Some(false));
            identity_only.kind = TypeParameterKind::Machine {
                contract: MachineParameterContract::RequirementIdentity,
            };
            machine(&mut program, first, vec![identity_only]);
            machine(
                &mut program,
                second,
                vec![parameter(callback, "Callback", Some(true))],
            );
            assert!(
                program
                    .retained_static_machine_contract(callback)
                    .unwrap()
                    .signature()
                    .blocks
            );
            {
                let mut queries = program.machine_parameter_signature_queries();
                same(&program, &mut queries, callback);
                assert_eq!(queries.get(callback).unwrap().0.symbol, second);
            }
            let later = program.machines()[1].type_parameters.start();
            program.data_type_parameters.get_mut(later).kind = TypeParameterKind::Machine {
                contract: MachineParameterContract::RequirementIdentity,
            };
            assert!(program.retained_static_machine_contract(callback).is_none());
            let mut queries = program.machine_parameter_signature_queries();
            same(&program, &mut queries, callback);
            assert!(queries.get(callback).is_none());
        }

        #[test]
        fn logical_callable_derivation_uses_any_retained_view_and_refreshes_after_mutation() {
            let mut symbols = SymbolTableBuilder::default();
            let map = symbol(&mut symbols, SymbolKind::Conformance, "Map");
            let original = children(
                &mut symbols,
                map,
                &[(SymbolKind::TypeParameter, "Callback")],
            )[0];
            let mut program = TypedTrees {
                symbols: symbols.finish(),
                ..TypedTrees::default()
            };
            let derived = program.symbols.insert_generated_root_from(
                original,
                SymbolKind::Machine,
                "derived",
            );
            let type_parameters = program.data_type_parameters.insert_many([parameter(
                original,
                "Callback",
                Some(true),
            )]);
            program.push_conformance(crate::source_state::trait_definition::Conformance {
                symbol: map,
                type_parameters,
                ..Default::default()
            });
            let mut identity_only = parameter(derived, "derived", Some(false));
            identity_only.kind = TypeParameterKind::Machine {
                contract: MachineParameterContract::RequirementIdentity,
            };
            program.data_type_parameters.insert(identity_only);
            let later =
                program
                    .data_type_parameters
                    .insert(parameter(derived, "derived", Some(false)));
            machine(&mut program, derived, Vec::new());
            assert_eq!(program.lifetime_declaration_owner(derived), original);
            {
                let mut queries = program.machine_parameter_signature_queries();
                same(&program, &mut queries, original);
                assert!(queries.get(original).unwrap().1.blocks);
            }
            program.data_type_parameters.get_mut(later).kind = TypeParameterKind::Machine {
                contract: MachineParameterContract::RequirementIdentity,
            };
            assert_eq!(program.lifetime_declaration_owner(derived), derived);
            let mut queries = program.machine_parameter_signature_queries();
            same(&program, &mut queries, original);
            assert!(queries.get(original).is_none());
        }
    }
}

pub(crate) mod spelled_declarations {
    use arena::Arena;
    use std::ops::{Deref, DerefMut};
    use std::sync::Arc;

    #[derive(Clone, Default)]
    pub(crate) struct DeclarationStorageIdentity(Arc<()>);

    impl PartialEq for DeclarationStorageIdentity {
        fn eq(&self, other: &Self) -> bool {
            Arc::ptr_eq(&self.0, &other.0)
        }
    }
    impl Eq for DeclarationStorageIdentity {}

    #[derive(Clone)]
    pub struct SpelledDeclarationTable<T> {
        arena: arena::RootedArena<T>,
        identity: DeclarationStorageIdentity,
    }

    impl<T: Default> Default for SpelledDeclarationTable<T> {
        fn default() -> Self {
            Arena::default().into()
        }
    }
    impl<T> From<Arena<T>> for SpelledDeclarationTable<T> {
        fn from(arena: Arena<T>) -> Self {
            Self::from(arena::RootedArena::from(arena))
        }
    }
    impl<T> From<arena::RootedArena<T>> for SpelledDeclarationTable<T> {
        fn from(arena: arena::RootedArena<T>) -> Self {
            Self {
                arena,
                identity: DeclarationStorageIdentity::default(),
            }
        }
    }
    impl<T> Deref for SpelledDeclarationTable<T> {
        type Target = arena::RootedArena<T>;
        fn deref(&self) -> &Self::Target {
            &self.arena
        }
    }
    impl<T> DerefMut for SpelledDeclarationTable<T> {
        fn deref_mut(&mut self) -> &mut Self::Target {
            self.identity = DeclarationStorageIdentity::default();
            &mut self.arena
        }
    }
    impl<T> SpelledDeclarationTable<T> {
        pub(crate) fn storage_identity(&self) -> DeclarationStorageIdentity {
            self.identity.clone()
        }
    }
    impl<T: PartialEq> PartialEq for SpelledDeclarationTable<T> {
        fn eq(&self, other: &Self) -> bool {
            self.arena == other.arena
        }
    }
    impl<T: Eq> Eq for SpelledDeclarationTable<T> {}
    impl<T: std::fmt::Debug> std::fmt::Debug for SpelledDeclarationTable<T> {
        fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            std::fmt::Debug::fmt(&self.arena, formatter)
        }
    }

    impl<T: record_storage::Record> record_storage::Record for SpelledDeclarationTable<T> {
        fn write(
            &self,
            output: &mut record_storage::RecordWriter,
        ) -> Result<(), record_storage::RecordError> {
            record_storage::Record::write(&self.arena, output)
        }
        fn read<Context>(
            input: &mut record_storage::RecordReader<'_, Context>,
        ) -> Result<Self, record_storage::RecordError> {
            let identity_allocation =
                record_storage::shared_allocation_bytes(std::alloc::Layout::new::<()>())
                    .ok_or_else(|| {
                        input.error("declaration storage identity allocation overflow")
                    })?;
            input.allocate(identity_allocation)?;
            <arena::RootedArena<T> as record_storage::Record>::read(input).map(Self::from)
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use record_storage::{RecordLimits, decode, encode, shared_allocation_bytes};
        use std::alloc::Layout;

        #[test]
        fn record_recovery_charges_rooted_storage_and_its_fresh_identity() {
            let original = SpelledDeclarationTable::<u32>::default();
            let limits = RecordLimits::default();
            let bytes = encode(&original, limits).unwrap();
            assert_eq!(bytes, encode(&Arena::<u32>::new(), limits).unwrap());
            let identity = shared_allocation_bytes(Layout::new::<()>()).unwrap();
            let rooted = shared_allocation_bytes(Layout::new::<u32>()).unwrap()
                + shared_allocation_bytes(Layout::new::<Vec<u32>>()).unwrap()
                + std::mem::size_of::<Arc<Vec<u32>>>();
            assert!(
                decode::<arena::RootedArena<u32>>(
                    &bytes,
                    RecordLimits {
                        allocation: rooted,
                        ..limits
                    }
                )
                .is_ok()
            );
            for allocation in [identity, rooted, rooted + identity - 1] {
                assert!(
                    decode::<SpelledDeclarationTable<u32>>(
                        &bytes,
                        RecordLimits {
                            allocation,
                            ..limits
                        }
                    )
                    .is_err()
                );
            }
            let recovered: SpelledDeclarationTable<u32> = decode(
                &bytes,
                RecordLimits {
                    allocation: rooted + identity,
                    ..limits
                },
            )
            .unwrap();
            assert_eq!(recovered, original);
            assert!(recovered.storage_identity() != original.storage_identity());
        }
    }
}

pub(crate) mod table_reads {
    use crate::source_state::expression::StaticMachineArgument;
    use crate::source_state::static_applications::{
        StaticMachineApplication, StaticMachineApplicationHandle, StaticMachineBinding,
        StaticMachineLifetimeBinding,
    };
    use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
    use arena::HandleSpan;

    impl crate::source_state::TypedTreeTables {
        pub(crate) fn type_reference_handles(
            &self,
            span: HandleSpan<TypeReferenceHandle>,
        ) -> &[TypeReferenceHandle] {
            self.type_reference_table.type_reference_handles(span)
        }

        pub(crate) fn type_reference_node(
            &self,
            handle: TypeReferenceHandle,
        ) -> &TypeReferenceNode {
            self.type_reference_table.type_reference(handle)
        }

        pub fn contains_type_reference(&self, handle: TypeReferenceHandle) -> bool {
            self.type_reference_table.contains_type_reference(handle)
        }

        pub(crate) fn static_machine_application(
            &self,
            application: StaticMachineApplicationHandle,
        ) -> &StaticMachineApplication {
            self.expression_table
                .static_machine_application(application)
        }

        pub(crate) fn static_machine_application_arguments(
            &self,
            application: StaticMachineApplicationHandle,
        ) -> &[StaticMachineArgument] {
            self.expression_table
                .static_machine_application_arguments(application)
        }

        pub(crate) fn static_machine_application_bindings(
            &self,
            application: StaticMachineApplicationHandle,
        ) -> &[StaticMachineBinding] {
            self.expression_table
                .static_machine_application_bindings(application)
        }

        pub(crate) fn static_machine_application_lifetimes(
            &self,
            application: StaticMachineApplicationHandle,
        ) -> &[StaticMachineLifetimeBinding] {
            self.expression_table
                .static_machine_application_lifetimes(application)
        }
    }
}

pub(crate) mod trait_and_machine_tables {
    use crate::source_state::TypedTrees;

    use crate::source_state::state::state_by_symbol;

    use crate::source_state::{data, machine, signature, trait_definition};
    use symbols::SymbolHandle;

    impl TypedTrees {
        crate::source_state::typed_tree_table! {
            traits => traits(trait_definition::TraitDefinition) [push_trait_definition];
            conformances => conformances(trait_definition::Conformance) [push_conformance];
            machines => machines(machine::Machine) [push_machine], inline;
        }

        pub fn trait_definition_by_symbol(
            &self,
            symbol: symbols::SymbolHandle,
        ) -> Option<&trait_definition::TraitDefinition> {
            self.with_call_target_index(|index| index.trait_by_symbol.get(&symbol).copied())
                .map(|position| self.traits().at(position as usize))
        }

        pub fn conformance_by_symbol(
            &self,
            symbol: symbols::SymbolHandle,
        ) -> Option<&trait_definition::Conformance> {
            self.conformances()
                .iter()
                .find(|conformance| conformance.symbol == symbol)
        }

        /*
            The value identity of an implementation about to join the table.
            Only selection rows leave the constructor's binders out of the
            fields, so only then can a binder be unused or two names construct
            one value; every form this walk does not read counts as a use.
        */
        pub fn implementation_value_identity(
            &self,
            conformance: &trait_definition::Conformance,
        ) -> trait_definition::ImplementationValueIdentity {
            use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
            if conformance
                .rows
                .iter()
                .any(|row| row.source != trait_definition::ConformanceRowSource::Reference)
            {
                return Default::default();
            }
            /*
                One entry per node of the schema arguments in written order, so
                two argument lists are the same application exactly when their
                shapes are equal. A primitive has no declaration and is told
                apart by its name.
            */
            #[derive(PartialEq, Eq)]
            enum Shape {
                Declared(symbols::SymbolHandle),
                Primitive(String),
                Slice,
                Unit,
            }
            struct Uses<'program> {
                program: &'program TypedTrees,
                shape: Vec<Shape>,
                lifetimes: Vec<String>,
                closed: bool,
            }
            impl Uses<'_> {
                fn read(&mut self, reference: TypeReferenceHandle) {
                    match self.program.type_reference_table.type_reference(reference) {
                        TypeReferenceNode::Named { symbol, name } => {
                            self.shape.push(if symbol.is_valid() {
                                Shape::Declared(*symbol)
                            } else {
                                Shape::Primitive(name.as_str().to_owned())
                            })
                        }
                        TypeReferenceNode::Slice { element_type } => {
                            self.shape.push(Shape::Slice);
                            self.read(*element_type);
                        }
                        TypeReferenceNode::Reference {
                            referee, lifetime, ..
                        } => {
                            self.lifetimes
                                .extend(lifetime.iter().map(|name| name.as_str().to_owned()));
                            self.closed &= lifetime.is_some();
                            self.read(*referee);
                        }
                        TypeReferenceNode::Generic {
                            base_symbol,
                            lifetime_arguments,
                            arguments,
                            ..
                        } => {
                            self.shape.push(Shape::Declared(*base_symbol));
                            self.lifetimes.extend(
                                lifetime_arguments
                                    .iter()
                                    .map(|name| name.as_str().to_owned()),
                            );
                            for argument in self.program.type_reference_handles(*arguments) {
                                self.read(*argument);
                            }
                        }
                        TypeReferenceNode::Unit => self.shape.push(Shape::Unit),
                        TypeReferenceNode::Constrained { .. }
                        | TypeReferenceNode::FixedArray { .. }
                        | TypeReferenceNode::ConstExpression(_)
                        | TypeReferenceNode::Callable { .. } => self.closed = false,
                    }
                }
            }
            let uses = |conformance: &trait_definition::Conformance| {
                let mut uses = Uses {
                    program: self,
                    shape: Vec::new(),
                    lifetimes: Vec::new(),
                    closed: true,
                };
                for argument in self.type_reference_handles(conformance.arguments) {
                    uses.read(*argument);
                }
                uses
            };
            let own = uses(conformance);
            if !own.closed {
                return Default::default();
            }
            let unused_lifetimes = conformance
                .lifetime_parameters
                .iter()
                .enumerate()
                .map(|(ordinal, lifetime)| {
                    !conformance
                        .trait_lifetime_arguments
                        .iter()
                        .any(|argument| *argument as usize == ordinal)
                        && !own.lifetimes.iter().any(|name| name == lifetime.as_str())
                })
                .collect::<Vec<_>>();
            let unused_parameters = self
                .data_type_parameters
                .span_or_empty(conformance.type_parameters)
                .iter()
                .map(|parameter| !own.shape.contains(&Shape::Declared(parameter.symbol)))
                .collect::<Vec<_>>();
            let all_unused = |identity: &trait_definition::ImplementationValueIdentity| {
                identity
                    .unused_lifetimes
                    .iter()
                    .chain(&identity.unused_parameters)
                    .all(|unused| *unused)
            };
            let mut identity = trait_definition::ImplementationValueIdentity {
                representative: symbols::SymbolHandle::invalid(),
                unused_lifetimes,
                unused_parameters,
            };
            if all_unused(&identity) && own.lifetimes.is_empty() {
                identity.representative =
                    self.conformances()
                        .iter()
                        .find(|earlier| {
                            let known = &earlier.value_identity;
                            !known.representative.is_valid()
                                && known.unused_parameters.len()
                                    == self.conformance_type_parameters(earlier).len()
                                && known.unused_lifetimes.len() == earlier.lifetime_parameters.len()
                                && all_unused(known)
                                && earlier.trait_symbol == conformance.trait_symbol
                                && earlier.rows.len() == conformance.rows.len()
                                && earlier.rows.iter().zip(&conformance.rows).all(
                                    |(left, right)| {
                                        left.source
                                            == trait_definition::ConformanceRowSource::Reference
                                            && left.declaring_trait == right.declaring_trait
                                            && left.requirement == right.requirement
                                            && left.realization_machine == right.realization_machine
                                            && left.realization_state == right.realization_state
                                    },
                                )
                                && {
                                    let earlier = uses(earlier);
                                    earlier.closed
                                        && earlier.lifetimes.is_empty()
                                        && earlier.shape == own.shape
                                }
                        })
                        .map_or_else(symbols::SymbolHandle::invalid, |earlier| earlier.symbol);
            }
            identity
        }

        /* The declaration whose name stands for the value `symbol` constructs. */
        pub fn implementation_value_head(
            &self,
            symbol: symbols::SymbolHandle,
        ) -> symbols::SymbolHandle {
            self.implementation_value_identity_of(symbol)
                .map(|identity| identity.representative)
                .filter(|representative| representative.is_valid())
                .unwrap_or(symbol)
        }

        /* Whether the argument at a binder position is part of the constructed value. */
        pub fn application_lifetime_is_relevant(
            &self,
            symbol: symbols::SymbolHandle,
            ordinal: usize,
        ) -> bool {
            !self
                .implementation_value_identity_of(symbol)
                .and_then(|identity| identity.unused_lifetimes.get(ordinal))
                .is_some_and(|unused| *unused)
        }

        pub fn application_argument_is_relevant(
            &self,
            symbol: symbols::SymbolHandle,
            ordinal: usize,
        ) -> bool {
            !self
                .implementation_value_identity_of(symbol)
                .and_then(|identity| identity.unused_parameters.get(ordinal))
                .is_some_and(|unused| *unused)
        }

        fn implementation_value_identity_of(
            &self,
            symbol: symbols::SymbolHandle,
        ) -> Option<&trait_definition::ImplementationValueIdentity> {
            (symbol.is_valid() && self.symbols.get(symbol).kind == symbols::SymbolKind::Conformance)
                .then(|| self.conformance_by_symbol(symbol))
                .flatten()
                .map(|conformance| &conformance.value_identity)
        }

        crate::source_state::declaration_columns! {
            conformance_type_parameters(conformance: trait_definition::Conformance)
                -> rows[data::TypeParameter] = data_type_parameters.type_parameters;
            trait_type_parameters(trait_definition: trait_definition::TraitDefinition)
                -> rows[data::TypeParameter] = data_type_parameters.type_parameters;
            trait_requirements(trait_definition: trait_definition::TraitDefinition)
                -> rows[trait_definition::TraitRequirement] = trait_requirements.requires
                [push_trait_requirement];
            trait_machine_signatures(trait_definition: trait_definition::TraitDefinition)
                -> rows[signature::StateSignature] = trait_machine_signatures.machines
                [push_trait_machine_signature];
            #[inline]
            machine_type_parameters(machine: machine::Machine)
                -> rows[data::TypeParameter] = data_type_parameters.type_parameters;
            machine_owned_data(machine: machine::Machine)
                -> rows[machine::OwnedData] = machine_owned_data.owned_data
                [push_machine_owned_data];
            machine_trait_conformances(machine: machine::Machine)
                -> rows[machine::TraitConformance] = machine_trait_conformances.satisfies
                [push_machine_trait_conformance];
            machine_invokes(machine: machine::Machine)
                -> rows[signature::AuthoredInvocation] = signature_invokes.invokes
                [push_machine_invoke];
            machine_contracts(machine: machine::Machine)
                -> rows[signature::SignatureContract] = signature_contracts.contracts
                [push_machine_contract];
            #[inline]
            machine_states(machine: machine::Machine)
                -> rows[crate::source_state::state::State] = machine_states.states
                [push_machine_state];
            #[inline]
            state_parameters(state: crate::source_state::state::State)
                -> rows[signature::StateParameter] = state_parameters.parameters
                [push_state_parameter];
            #[inline]
            state_contracts(state: crate::source_state::state::State)
                -> rows[signature::SignatureContract] = signature_contracts.contracts
                [push_state_contract];
            state_signature_parameters(signature: signature::StateSignature)
                -> rows[signature::StateParameter] = state_parameters.parameters
                [push_state_signature_parameter];
            state_signature_type_parameters(signature: signature::StateSignature)
                -> rows[data::TypeParameter] = data_type_parameters.type_parameters;
            state_signature_invokes(signature: signature::StateSignature)
                -> rows[signature::AuthoredInvocation] = signature_invokes.invokes
                [push_state_signature_invoke];
            state_signature_contracts(signature: signature::StateSignature)
                -> rows[signature::SignatureContract] = signature_contracts.contracts
                [push_state_signature_contract];
        }

        pub fn trait_machine_signature_by_symbol(
            &self,
            trait_definition: &trait_definition::TraitDefinition,
            symbol: symbols::SymbolHandle,
        ) -> Option<&signature::StateSignature> {
            self.trait_machine_signatures(trait_definition)
                .iter()
                .find(|candidate| candidate.symbol == symbol)
                .or_else(|| {
                    self.trait_definition_by_symbol(trait_definition.symbol)?
                        .refinement_clauses
                        .iter()
                        .map(|clause| &clause.signature)
                        .find(|signature| signature.symbol == symbol)
                })
                .or_else(|| {
                    self.closed_requirement_application(symbol)
                        .filter(|application| {
                            application.declaring_trait == trait_definition.symbol
                        })
                        .map(|application| application.signature)
                })
        }

        pub fn machine_parameter_contract_view<'program>(
            &'program self,
            contract: &'program data::MachineParameterContract,
        ) -> Option<data::MachineParameterContractView<'program>> {
            match contract {
                data::MachineParameterContract::RequirementIdentity => None,
                data::MachineParameterContract::Structural(signature) => {
                    Some(data::MachineParameterContractView::Structural(signature))
                }
                data::MachineParameterContract::Nominal {
                    trait_definition,
                    requirement,
                    instantiated,
                    ..
                } => {
                    let trait_definition = self.trait_definition_by_symbol(*trait_definition)?;
                    let declared =
                        self.trait_machine_signature_by_symbol(trait_definition, *requirement)?;
                    Some(data::MachineParameterContractView::Nominal {
                        trait_definition,
                        requirement: instantiated.as_deref().unwrap_or(declared),
                    })
                }
            }
        }

        pub fn realized_machine_named(&self, name: &str) -> Option<&machine::Machine> {
            self.machines()
                .iter()
                .find(|machine| machine.target.is_none() && machine.name.as_str() == name)
        }

        pub fn machine_states_named(
            &self,
            symbol: SymbolHandle,
        ) -> impl Iterator<Item = (&machine::Machine, &crate::source_state::state::State)> + '_
        {
            self.state_positions_for_symbol(symbol).into_iter().map(
                |(machine_position, state_position)| {
                    let machine = self.machines().at(machine_position as usize);
                    (
                        machine,
                        self.machine_states(machine).at(state_position as usize),
                    )
                },
            )
        }

        pub fn machine_or_state_symbol(
            &self,
            machine: &machine::Machine,
            symbol: SymbolHandle,
        ) -> bool {
            machine.symbol == symbol
                || self
                    .machine_states(machine)
                    .iter()
                    .any(|state| state.symbol == symbol)
        }

        pub fn trait_machine_signature(
            &self,
            symbol: SymbolHandle,
        ) -> Option<(
            &trait_definition::TraitDefinition,
            &signature::StateSignature,
        )> {
            if let Some((trait_index, signature_index)) =
                self.with_call_target_index(|index| index.trait_signature.get(&symbol).copied())
            {
                let trait_definition = self.traits().at(trait_index as usize);
                let signature = self
                    .trait_machine_signatures(trait_definition)
                    .at(signature_index as usize);
                return Some((trait_definition, signature));
            }
            if symbol.is_valid()
                && let Some(owner) =
                    self.trait_definition_by_symbol(self.symbols.get(symbol).parent)
                && let Some(clause) = owner
                    .refinement_clauses
                    .iter()
                    .find(|clause| clause.signature.symbol == symbol)
            {
                return Some((owner, &clause.signature));
            }
            let application = self.closed_requirement_application(symbol)?;
            let trait_definition = self.trait_definition_by_symbol(application.declaring_trait)?;
            Some((trait_definition, application.signature))
        }

        pub fn machine(&self, symbol: symbols::SymbolHandle) -> Option<&machine::Machine> {
            self.machine_by_symbol(symbol)
        }

        pub fn machine_state(
            &self,
            machine_symbol: SymbolHandle,
            state_symbol: SymbolHandle,
        ) -> Option<(&machine::Machine, &crate::source_state::state::State)> {
            let machine = self.machine(machine_symbol)?;
            let state = state_by_symbol(self.machine_states(machine), state_symbol)?;
            Some((machine, state))
        }

        #[inline]
        pub fn machine_mut(&mut self, position: usize) -> &mut machine::Machine {
            assert!(
                position < self.roots.machines.len(),
                "machine position out of bounds"
            );
            self.tables
                .machines
                .get_mut(self.roots.machines.handle_at(position as u32))
        }

        pub fn set_machine(&mut self, position: usize, machine: machine::Machine) {
            assert!(
                position < self.roots.machines.len(),
                "machine position out of bounds"
            );
            self.tables
                .machines
                .set(self.roots.machines.handle_at(position as u32), machine);
        }

        pub fn declaration_type_parameters(
            &self,
            symbol: SymbolHandle,
        ) -> arena::RootRows<'_, data::TypeParameter> {
            use symbols::SymbolKind;
            match self.symbols.get(symbol).kind {
                SymbolKind::Data => self
                    .data_definition_by_symbol(symbol)
                    .map(|declaration| self.data_type_parameters(declaration)),
                SymbolKind::TypeAlias => self
                    .type_aliases()
                    .iter()
                    .find(|alias| alias.symbol == symbol)
                    .map(|alias| {
                        self.data_type_parameters
                            .span_or_empty(alias.type_parameters)
                    }),
                SymbolKind::Domain => crate::source_state::domain::domain_by_symbol(self, symbol)
                    .map(|declaration| self.domain_type_parameters(declaration)),
                SymbolKind::Trait => self
                    .trait_definition_by_symbol(symbol)
                    .map(|declaration| self.trait_type_parameters(declaration)),
                SymbolKind::Conformance => self
                    .conformance_by_symbol(symbol)
                    .map(|declaration| self.conformance_type_parameters(declaration)),
                SymbolKind::MachineParameter => self
                    .retained_static_machine_contract(symbol)
                    .map(|contract| self.state_signature_type_parameters(contract.signature())),
                SymbolKind::Machine | SymbolKind::State => self
                    .machine_by_own_or_state_symbol(symbol)
                    .map(|declaration| self.machine_type_parameters(declaration))
                    .or_else(|| {
                        self.trait_machine_signature(symbol)
                            .map(|(_, signature)| self.state_signature_type_parameters(signature))
                    })
                    .or_else(|| {
                        self.retained_static_machine_contract(symbol)
                            .map(|contract| {
                                self.state_signature_type_parameters(contract.signature())
                            })
                    })
                    .or_else(|| {
                        self.prepared_callable_signatures()
                            .find(|signature| signature.symbol == symbol)
                            .map(|signature| self.state_signature_type_parameters(signature))
                    })
                    .or_else(|| {
                        self.runtime_callable_contracts
                            .iter()
                            .find(|(_, contract)| contract.signature.symbol == symbol)
                            .map(|(_, contract)| {
                                self.state_signature_type_parameters(&contract.signature)
                            })
                    }),
                SymbolKind::Operator => {
                    self.operator_definition_by_symbol(symbol)
                        .map(|declaration| {
                            self.data_type_parameters
                                .span_or_empty(declaration.type_parameters)
                        })
                }
                _ => None,
            }
            .unwrap_or_default()
        }

        pub fn machine_parameter_signature_in(
            &self,
            machine: &machine::Machine,
            symbol: SymbolHandle,
        ) -> Option<&signature::StateSignature> {
            self.machine_parameter_contract_in(machine, symbol)
                .map(data::MachineParameterContractView::signature)
        }

        pub fn machine_parameter_contract_in(
            &self,
            machine: &machine::Machine,
            symbol: SymbolHandle,
        ) -> Option<data::MachineParameterContractView<'_>> {
            self.machine_parameter_contract_in_with_scope_parents(machine, symbol, |owner| {
                self.declaration_scope_parent(owner)
            })
        }

        pub(crate) fn machine_parameter_contract_in_with_scope_parents<'program>(
            &'program self,
            machine: &machine::Machine,
            symbol: SymbolHandle,
            mut scope_parent: impl FnMut(SymbolHandle) -> SymbolHandle,
        ) -> Option<data::MachineParameterContractView<'program>> {
            let mut parameters = self.machine_type_parameters(machine);
            let mut nearer_names = std::collections::BTreeSet::new();
            let mut enclosing = machine.symbol;
            let mut visited = Vec::new();
            loop {
                if let Some(parameter) = parameters
                    .iter()
                    .find(|parameter| parameter.symbol == symbol)
                {
                    if nearer_names.contains(parameter.name.as_str()) {
                        return None;
                    }
                    return match &parameter.kind {
                        data::TypeParameterKind::Machine { contract } => {
                            self.machine_parameter_contract_view(contract)
                        }
                        _ => None,
                    };
                }
                nearer_names.extend(parameters.iter().map(|parameter| parameter.name.as_str()));
                enclosing = scope_parent(enclosing);
                if !enclosing.is_valid() || visited.contains(&enclosing) {
                    return None;
                }
                visited.push(enclosing);
                parameters =
                    if let Some(parent) = self.machine_declaration_for_lexical_scope(enclosing) {
                        self.machine_type_parameters(parent)
                    } else if let Some(map) = self.conformance_by_symbol(enclosing) {
                        self.conformance_type_parameters(map)
                    } else {
                        Default::default()
                    };
            }
        }

        pub fn retained_static_machine_contract(
            &self,
            symbol: SymbolHandle,
        ) -> Option<data::MachineParameterContractView<'_>> {
            if !symbol.is_valid() {
                return None;
            }
            self.with_type_parameter_declarations(symbol, |rows| {
                rows.iter().find_map(|handle| {
                    let parameter = self.data_type_parameters.get(*handle);
                    let data::TypeParameterKind::Machine { contract } = &parameter.kind else {
                        return None;
                    };
                    self.machine_parameter_contract_view(contract)
                })
            })
        }

        pub fn machine_parameter_signature(
            &self,
            symbol: SymbolHandle,
        ) -> Option<(&machine::Machine, &signature::StateSignature)> {
            self.retained_static_machine_contract(symbol)?;
            self.machines().iter().find_map(|machine| {
                self.machine_parameter_signature_in(machine, symbol)
                    .map(|signature| (machine, signature))
            })
        }

        /// A proof's declared contract does not select executable code. Keep
        /// this lookup separate from `retained_static_machine_contract` so a
        /// logical argument cannot satisfy a callback request.
        pub fn proof_parameter_contract(
            &self,
            symbol: SymbolHandle,
        ) -> Option<&signature::StateSignature> {
            if !symbol.is_valid() || !self.symbols.symbols().nodes().is_valid(symbol) {
                return None;
            }
            self.with_type_parameter_declarations(symbol, |rows| {
                let mut found = None;
                for handle in rows {
                    if !self.data_type_parameters.is_valid(*handle) {
                        return None;
                    }
                    let parameter = self.data_type_parameters.get(*handle);
                    let data::TypeParameterKind::Proof { contract } = &parameter.kind else {
                        return None;
                    };
                    if found.is_some_and(|previous| previous != contract) {
                        return None;
                    }
                    found = Some(contract);
                }
                found
            })
        }

        /*
            A machine's `crashes` clause is a ceiling its body and calls are
            checked against, instead of a request to infer the routes, when
            anything fixes that ceiling: a public or bodyless declaration, an
            authored route, or `crashes none`. The last leaves no contract row
            to find, so a private body that wrote it is told from one that
            omitted the clause by `declares_no_crash_route` alone. A member
            that realizes a trait requirement which wrote `crashes none` is
            held to that empty ceiling too: generics.md, "`crashes none`
            admitting only crash-free members".
        */
        pub fn state_in_machine(
            &self,
            machine: &machine::Machine,
            symbol: SymbolHandle,
        ) -> Option<&crate::source_state::state::State> {
            state_by_symbol(self.machine_states(machine), symbol)
        }

        pub fn machine_holding_state(
            &self,
            state_symbol: SymbolHandle,
        ) -> Option<&machine::Machine> {
            if !state_symbol.is_valid() {
                return None;
            }
            let symbol = self.symbols.get(state_symbol);
            let parent = symbol.parent;
            let parent_machine_position = self.machine_position_by_symbol(parent);
            self.with_state_positions_for_symbol(state_symbol, |positions| {
                let mut other = None;
                for (machine_position, _) in positions {
                    let machine = self.machines().at(*machine_position as usize);
                    if parent_machine_position == Some(*machine_position as usize) {
                        return Some(machine);
                    }
                    if other.is_none() && machine.symbol != parent {
                        other = Some(machine);
                    }
                }
                if !self.may_name_stored_state(symbol) {
                    return None;
                }
                other
            })
        }

        pub fn may_name_stored_state(&self, symbol: &symbols::Symbol) -> bool {
            matches!(
                symbol.kind,
                symbols::SymbolKind::State | symbols::SymbolKind::Unknown
            ) && self.symbols.get(symbol.parent).kind != symbols::SymbolKind::Trait
        }

        pub fn state_by_symbol(
            &self,
            state_symbol: SymbolHandle,
        ) -> Option<&crate::source_state::state::State> {
            self.machine_holding_state(state_symbol)
                .and_then(|machine| state_by_symbol(self.machine_states(machine), state_symbol))
        }

        pub fn state_parameter_by_symbol(
            &self,
            state: &crate::source_state::state::State,
            symbol: SymbolHandle,
        ) -> Option<&signature::StateParameter> {
            self.state_parameters(state)
                .iter()
                .find(|parameter| parameter.symbol == symbol)
        }

        pub fn immutable_local_initializer(
            &self,
            symbol: SymbolHandle,
        ) -> Option<crate::source_state::expression::ExpressionHandle> {
            if !self.symbols.symbols().nodes().is_valid(symbol) {
                return None;
            }
            let binding = self.symbols.get(symbol);
            if binding.kind != symbols::SymbolKind::Local {
                return None;
            }
            let state = binding.parent;
            if !self.symbols.symbols().nodes().is_valid(state) {
                return None;
            }
            let owner = self.symbols.get(state).parent;
            let machine = self.machine_by_symbol(owner)?;
            let state = self.state_in_machine(machine, state)?;
            let (_, local) = self.state_local_declaration(state, symbol)?;
            if local.is_mutable {
                return None;
            }
            local.ordinary_value_initializer()
        }
    }

    #[cfg(test)]
    mod tests {
        use crate::source_state::TypedTrees;
        use crate::source_state::data::{
            MachineParameterContract, TypeParameter, TypeParameterKind,
        };
        use crate::source_state::machine::Machine;
        use crate::source_state::signature::StateSignature;
        use crate::source_state::state::State;
        use arena::HandleSpan;
        use symbols::SymbolHandle;

        fn assert_state_lookups_match_roster(program: &TypedTrees, symbols: &[SymbolHandle]) {
            for &symbol in symbols {
                let expected: Vec<_> = program
                    .machines()
                    .iter()
                    .flat_map(|machine| {
                        program
                            .machine_states(machine)
                            .iter()
                            .filter(move |state| state.symbol == symbol)
                            .map(move |state| (machine, state))
                    })
                    .collect();
                let actual: Vec<_> = program.machine_states_named(symbol).collect();
                assert_eq!(actual.len(), expected.len());
                for ((actual_machine, actual_state), (expected_machine, expected_state)) in
                    actual.iter().zip(&expected)
                {
                    assert!(std::ptr::eq(*actual_machine, *expected_machine));
                    assert!(std::ptr::eq(*actual_state, *expected_state));
                }
                let expected_owner = program
                    .machines()
                    .iter()
                    .find(|machine| program.machine_or_state_symbol(machine, symbol));
                assert_eq!(
                    program
                        .machine_by_own_or_state_symbol(symbol)
                        .map(std::ptr::from_ref),
                    expected_owner.map(std::ptr::from_ref)
                );
                let expected_entry = program.machines().iter().find_map(|machine| {
                    program
                        .machine_states(machine)
                        .first()
                        .filter(|entry| entry.symbol == symbol)
                        .map(|entry| (machine, entry))
                });
                assert_eq!(
                    program
                        .machine_by_entry_state_symbol(symbol)
                        .map(|(machine, state)| (
                            std::ptr::from_ref(machine),
                            std::ptr::from_ref(state)
                        )),
                    expected_entry.map(|(machine, state)| (
                        std::ptr::from_ref(machine),
                        std::ptr::from_ref(state)
                    ))
                );
                for &machine_symbol in symbols {
                    let expected_position = (machine_symbol.is_valid() && symbol.is_valid())
                        .then(|| {
                            program
                                .machines()
                                .iter()
                                .filter(|machine| machine.symbol == machine_symbol)
                                .find_map(|machine| {
                                    program
                                        .machine_states(machine)
                                        .iter()
                                        .position(|state| state.symbol == symbol)
                                })
                        })
                        .flatten();
                    assert_eq!(
                        program.state_position_by_symbol(machine_symbol, symbol),
                        expected_position
                    );
                }
            }
        }

        #[test]
        fn projected_state_owner_prefers_the_first_logical_parent() {
            use crate::source_symbols::SymbolTableBuilder;
            use symbols::{SymbolKind, SymbolNameRef};

            let mut symbols = SymbolTableBuilder::default();
            let parent = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("parent"));
            let other = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("other"));
            let entry = symbols
                .insert_children(
                    parent,
                    [(SymbolKind::State, SymbolNameRef::Static("entry"))],
                )
                .start();
            let mut program = TypedTrees {
                symbols: symbols.finish(),
                ..TypedTrees::default()
            };
            let mut machine = Machine {
                symbol: other,
                ..Machine::default()
            };
            program.push_machine_state(
                &mut machine,
                State {
                    symbol: entry,
                    ..State::default()
                },
            );
            program.push_machine(machine.clone());
            machine.symbol = parent;
            program.push_machine(machine);
            let original = program.roots.machines;
            let projected = program.tables.machines.project(original, |_| true);
            program.roots.machines = projected;
            assert!(std::ptr::eq(
                program.tables.machines.get(original.handle_at(1)),
                program.tables.machines.get(projected.handle_at(1)),
            ));
            assert_eq!(program.machine_holding_state(entry).unwrap().symbol, parent);

            // Both versions have the same symbol; root order, not the shared
            // record address, chooses which logical parent the reader returns.
            program.roots.machines = HandleSpan::from_parts(original.start(), 4);
            program.machine_mut(1).is_public = true;
            assert!(program.machine_holding_state(entry).unwrap().is_public);
            program.roots.machines = projected;
            assert!(!program.machine_holding_state(entry).unwrap().is_public);
        }

        #[test]
        fn state_lookup_preserves_roster_order_duplicates_and_mutation() {
            let first = SymbolHandle::from_parts(1, 1);
            let second = SymbolHandle::from_parts(2, 1);
            let shared = SymbolHandle::from_parts(3, 1);
            let replaced = SymbolHandle::from_parts(3, 2);
            let symbols = [first, second, shared, replaced, SymbolHandle::invalid()];
            let mut program = TypedTrees::default();
            assert_state_lookups_match_roster(&program, &symbols);
            for (machine_symbol, states) in [
                (first, vec![first, shared, second]),
                (second, vec![shared, shared]),
                (first, vec![replaced]),
                (SymbolHandle::invalid(), vec![SymbolHandle::invalid()]),
            ] {
                let mut machine = Machine {
                    symbol: machine_symbol,
                    ..Machine::default()
                };
                for symbol in states {
                    program.push_machine_state(
                        &mut machine,
                        State {
                            symbol,
                            ..State::default()
                        },
                    );
                }
                program.push_machine(machine);
                assert_state_lookups_match_roster(&program, &symbols);
            }
            let snapshot = program.clone();
            let machine = program.machines()[0].clone();
            program
                .machine_states
                .get_mut(machine.states.handle_at(1))
                .symbol = replaced;
            assert_state_lookups_match_roster(&program, &symbols);
            assert_state_lookups_match_roster(&snapshot, &symbols);

            let original = program.roots.machines;
            program.machine_mut(0).symbol = replaced;
            program.roots.machines = HandleSpan::from_parts(original.start(), original.count() - 1);
            assert_state_lookups_match_roster(&program, &symbols);
            program.roots.machines = HandleSpan::from_parts(original.start(), 2);
            assert_state_lookups_match_roster(&program, &symbols);
            program.roots.machines = HandleSpan::from_parts(original.handle_at(1), 2);
            assert_state_lookups_match_roster(&program, &symbols);
            program.roots.machines = original;
            program.machine_mut(0).symbol = replaced;
            assert_state_lookups_match_roster(&program, &symbols);
        }

        #[test]
        fn machine_parameter_lookup_refreshes_misses_without_selecting_index_duplicates() {
            let original = SymbolHandle::from_parts(1, 1);
            let replacement = SymbolHandle::from_parts(1, 2);
            let contract_symbol = SymbolHandle::from_parts(2, 1);
            let mut program = TypedTrees::default();
            assert!(program.machine_parameter_signature(original).is_none());
            let mut machine = Machine::default();
            let parameter = program.data_type_parameters.append_to_span(
                &mut machine.type_parameters,
                TypeParameter {
                    symbol: original,
                    kind: TypeParameterKind::Machine {
                        contract: MachineParameterContract::Structural(StateSignature {
                            symbol: contract_symbol,
                            ..StateSignature::default()
                        }),
                    },
                    ..TypeParameter::default()
                },
            );
            program.push_machine(machine);
            assert_eq!(
                program
                    .machine_parameter_signature(original)
                    .map(|(_, signature)| signature.symbol),
                Some(contract_symbol)
            );
            assert!(program.machine_parameter_signature(replacement).is_none());
            program.data_type_parameters.get_mut(parameter).symbol = replacement;
            assert!(program.machine_parameter_signature(original).is_none());
            assert_eq!(
                program
                    .machine_parameter_signature(replacement)
                    .map(|(_, signature)| signature.symbol),
                Some(contract_symbol)
            );

            program.data_type_parameters.insert(TypeParameter {
                symbol: replacement,
                ..TypeParameter::default()
            });
            assert_eq!(
                program
                    .machine_parameter_signature(replacement)
                    .map(|(_, signature)| signature.symbol),
                Some(contract_symbol)
            );
            assert!(
                program
                    .machine_parameter_signature(SymbolHandle::invalid())
                    .is_none()
            );
        }

        #[test]
        fn machine_lookup_retains_first_match_and_refreshes_after_mutation() {
            let original = SymbolHandle::from_parts(1, 1);
            let replacement = SymbolHandle::from_parts(1, 2);
            let mut program = TypedTrees::default();
            program.push_machine(Machine {
                symbol: original,
                ..Machine::default()
            });
            assert_eq!(
                program.machine(original).map(|machine| machine.is_public),
                Some(false)
            );
            assert!(program.machine(replacement).is_none());
            assert!(program.machine(SymbolHandle::invalid()).is_none());

            program.push_machine(Machine {
                symbol: original,
                is_public: true,
                ..Machine::default()
            });
            assert_eq!(
                program.machine(original).map(|machine| machine.is_public),
                Some(false)
            );

            let snapshot = program.clone();
            program.machine_mut(0).symbol = replacement;
            assert_eq!(
                program.machine(original).map(|machine| machine.is_public),
                Some(true)
            );
            assert_eq!(
                program
                    .machine(replacement)
                    .map(|machine| machine.is_public),
                Some(false)
            );
            assert_eq!(
                snapshot.machine(original).map(|machine| machine.is_public),
                Some(false)
            );
            assert!(snapshot.machine(replacement).is_none());
        }
    }
}

pub(crate) mod type_parameters {
    use crate::source_state::data::TypeParameter;
    use crate::source_state::declaration_index::SymbolRows;
    use arena::{Arena, Handle, OwnedIndex, RootedArena};

    pub(crate) type TypeParameterIndex = SymbolRows<Handle<TypeParameter>>;

    #[derive(Clone, Default, PartialEq, Eq, record_storage::Record)]
    pub struct TypeParameterTable {
        arena: RootedArena<TypeParameter>,
        index: OwnedIndex<TypeParameterIndex, ()>,
    }

    impl From<Arena<TypeParameter>> for TypeParameterTable {
        fn from(arena: Arena<TypeParameter>) -> Self {
            Self {
                arena: arena.into(),
                index: OwnedIndex::default(),
            }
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
    impl std::ops::DerefMut for TypeParameterTable {
        fn deref_mut(&mut self) -> &mut Self::Target {
            self.index.clear();
            &mut self.arena
        }
    }
    impl TypeParameterTable {
        pub(crate) fn with_index<R>(&self, read: impl FnOnce(&TypeParameterIndex) -> R) -> R {
            self.index.with(
                (),
                || {
                    SymbolRows::new(
                        self.arena
                            .iter()
                            .filter(|(_, parameter)| parameter.symbol.is_valid())
                            .map(|(handle, parameter)| (parameter.symbol, handle))
                            .collect(),
                    )
                },
                read,
            )
        }
        pub(crate) fn seal(&mut self) {
            self.with_index(|_| ());
            self.index.seal_with(SymbolRows::densify);
        }
        pub(crate) fn unseal(&mut self) {
            self.index.unseal();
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
                    contract: MachineParameterContract::Structural(StateSignature {
                        name: Identifier::generated(name),
                        ..Default::default()
                    }),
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
            cloned.tables.data_type_parameters.get_mut(handle).symbol = other;
            assert_queries(&cloned, &symbols);
            assert_queries(&p, &symbols);
            let mut replacement = Arena::default();
            replacement.insert(callable(other, "replacement"));
            assert_ne!(
                replacement.revision(),
                p.tables.data_type_parameters.revision()
            );
            *p.tables.data_type_parameters = replacement.into();
            assert_queries(&p, &symbols);
            let frozen = FrozenTypedTrees::from(p);
            assert_queries(&frozen, &symbols);
            let mut p = frozen.into_inner();
            p.tables.data_type_parameters.get_mut(handle).symbol = first;
            assert_queries(&p, &symbols);
            p.tables.data_type_parameters = cloned.tables.data_type_parameters.clone();
            assert_queries(&p, &symbols);
            assert_queries(&cloned, &symbols);
        }
    }
}

pub(crate) mod type_reference_queries {

    use crate::source_state::{
        AccessViewPlan, StaticConstArgumentValue, TypedTrees, static_const_argument_value,
    };
    use crate::source_state::{expression, types};

    pub(crate) mod reference_descriptors {
        use crate::source_state::{
            TypedTrees, types::TypeReferenceHandle, types::TypeReferenceNode,
        };
        use symbols::{BuiltinTypeAtom, SymbolKind};

        impl TypedTrees {
            pub fn reference_descriptor_word_count(
                &self,
                mut referee: TypeReferenceHandle,
            ) -> Option<u64> {
                let mut visited = Vec::new();
                loop {
                    if !self.type_reference_table.contains_type_reference(referee)
                        || visited.contains(&referee)
                    {
                        return None;
                    }
                    visited.push(referee);
                    match self.type_reference_table.type_reference(referee) {
                        TypeReferenceNode::Constrained { base_type, .. } => referee = *base_type,
                        TypeReferenceNode::Slice { .. } => return Some(2),
                        TypeReferenceNode::FixedArray { .. }
                        | TypeReferenceNode::Reference { .. }
                        | TypeReferenceNode::Callable { .. }
                        | TypeReferenceNode::Unit => return Some(1),
                        TypeReferenceNode::Named { symbol, .. }
                        | TypeReferenceNode::Generic {
                            base_symbol: symbol,
                            ..
                        } => {
                            if !symbol.is_valid() {
                                return None;
                            }
                            if let Some(atom) = self.symbols.builtin_type_atom(*symbol) {
                                return (atom != BuiltinTypeAtom::Slice).then_some(1);
                            }
                            return match self.symbols.get(*symbol).kind {
                                SymbolKind::Data
                                    if self.unique_data_definition_by_symbol(*symbol).is_some() =>
                                {
                                    Some(1)
                                }
                                SymbolKind::Machine
                                    if self.machine_by_symbol(*symbol).is_some() =>
                                {
                                    Some(1)
                                }
                                _ => None,
                            };
                        }
                        TypeReferenceNode::ConstExpression(_) => return None,
                    }
                }
            }
        }

        #[cfg(test)]
        mod tests {
            use super::*;
            use crate::source_state::{
                data::{DataDefinition, TypeParameter, TypeParameterKind},
                name::Identifier,
            };
            use crate::source_symbols::SymbolTableBuilder;
            use symbols::{SymbolHandle, SymbolNameRef};

            #[test]
            fn descriptor_shape_requires_known_referent_kind_without_pointee_geometry() {
                let mut symbols = SymbolTableBuilder::default();
                let root =
                    symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("descriptors"));
                let children = symbols.insert_children(
                    root,
                    crate::source_symbols::builtin_type_symbols()
                        .into_iter()
                        .chain([
                            (SymbolKind::Data, SymbolNameRef::Static("Open")),
                            (SymbolKind::Data, SymbolNameRef::Static("string")),
                            (SymbolKind::TypeParameter, SymbolNameRef::Static("T")),
                            (SymbolKind::TypeParameter, SymbolNameRef::Static("u64")),
                            (SymbolKind::BuiltinType, SymbolNameRef::Static("Slice")),
                        ]),
                );
                let data = children.handle_at(symbols::BUILTIN_TYPE_COUNT as u32);
                let string = children.handle_at(symbols::BUILTIN_TYPE_COUNT as u32 + 1);
                let unknown = children.handle_at(symbols::BUILTIN_TYPE_COUNT as u32 + 2);
                let primitive_spelling = children.handle_at(symbols::BUILTIN_TYPE_COUNT as u32 + 3);
                let fake_slice = children.handle_at(symbols::BUILTIN_TYPE_COUNT as u32 + 4);
                let marker = symbols
                    .insert_children(
                        data,
                        [(SymbolKind::TypeParameter, SymbolNameRef::Static("N"))],
                    )
                    .handle_at(0);
                let mut program = TypedTrees {
                    symbols: symbols.finish(),
                    ..Default::default()
                };
                let named = |program: &mut TypedTrees, symbol: SymbolHandle, name: &str| {
                    program
                        .type_reference_table
                        .insert(TypeReferenceNode::Named {
                            symbol,
                            name: Identifier::generated(name),
                        })
                };
                let u64_type = named(
                    &mut program,
                    children.handle_at(BuiltinTypeAtom::U64.ordinal() as u32),
                    "u64",
                );
                let marker_type = named(&mut program, marker, "N");
                let parameters = program.data_type_parameters.insert_many([TypeParameter {
                    symbol: marker,
                    name: Identifier::generated("N"),
                    kind: TypeParameterKind::Const {
                        type_reference: u64_type,
                    },
                    ..Default::default()
                }]);
                program.push_data_definition(DataDefinition {
                    symbol: data,
                    name: Identifier::generated("Open"),
                    type_parameters: parameters,
                    ..Default::default()
                });
                program.push_data_definition(DataDefinition {
                    symbol: string,
                    name: Identifier::generated("string"),
                    ..Default::default()
                });
                let arguments = program
                    .type_reference_table
                    .insert_type_reference_handles([marker_type]);
                let open = program
                    .type_reference_table
                    .insert(TypeReferenceNode::Generic {
                        base_symbol: data,
                        base_name: Identifier::generated("Open"),
                        lifetime_arguments: Vec::new(),
                        arguments,
                    });
                assert!(program.closed_data_definition(open).is_none());
                assert_eq!(program.reference_descriptor_word_count(open), Some(1));
                assert_eq!(program.reference_descriptor_word_count(u64_type), Some(1));
                let unknown = named(&mut program, unknown, "T");
                assert_eq!(program.reference_descriptor_word_count(unknown), None);
                let primitive_spelling = named(&mut program, primitive_spelling, "u64");
                assert_eq!(
                    program.reference_descriptor_word_count(primitive_spelling),
                    None
                );
                let string = named(&mut program, string, "string");
                assert_eq!(program.reference_descriptor_word_count(string), Some(1));
                let unresolved = named(&mut program, SymbolHandle::invalid(), "string");
                assert_eq!(program.reference_descriptor_word_count(unresolved), None);
                let fake_slice = named(&mut program, fake_slice, "Slice");
                assert_eq!(program.reference_descriptor_word_count(fake_slice), None);
                let builtin_slice = named(
                    &mut program,
                    children.handle_at(BuiltinTypeAtom::Slice.ordinal() as u32),
                    "Slice",
                );
                assert_eq!(program.reference_descriptor_word_count(builtin_slice), None);
                let slice = program
                    .type_reference_table
                    .insert(TypeReferenceNode::Slice {
                        element_type: unknown,
                    });
                let constrained =
                    program
                        .type_reference_table
                        .insert(TypeReferenceNode::Constrained {
                            base_type: slice,
                            constraints: Default::default(),
                        });
                assert_eq!(program.reference_descriptor_word_count(slice), Some(2));
                assert_eq!(
                    program.reference_descriptor_word_count(constrained),
                    Some(2)
                );
                let reference = program
                    .type_reference_table
                    .insert(TypeReferenceNode::Reference {
                        referee: slice,
                        access: language_core::ReferenceAccess::Shared,
                        lifetime: None,
                    });
                assert_eq!(program.reference_descriptor_word_count(reference), Some(1));
                assert_eq!(
                    program.reference_descriptor_word_count(TypeReferenceHandle::invalid()),
                    None
                );
                assert_eq!(
                    program.reference_descriptor_word_count(TypeReferenceHandle::from_parts(
                        open.arena_index(),
                        open.generation() + 1
                    )),
                    None
                );
            }
        }
    }

    impl TypedTrees {
        pub fn retain_collection_result_types(&mut self, reference: types::TypeReferenceHandle) {
            self.tables
                .type_reference_table
                .retain_collection_result_types(&self.symbols, reference);
        }

        pub fn unwrapped_type_reference(
            &self,
            type_reference: types::TypeReferenceHandle,
        ) -> Option<types::TypeReferenceHandle> {
            type_reference.is_valid().then(|| {
                self.type_reference_table
                    .peeled_type_reference(type_reference)
            })
        }

        /*
            A nominal whose values a contract can name field by field: a
            checked-shape, non-generic declaration with no quotient and no laid
            layout, access view or wire schema that would give its fields a
            representation the proof side cannot read structurally.
        */
        /*
            The erased scalar lanes of one erased binding type, in declaration
            order. A primitive, or a shared reference to one, is a single lane
            with an empty path. A closed record of runtime-relevant scalar
            fields (nested records included), by value or behind a shared
            reference, contributes one lane per scalar leaf, so a contract can
            name `record.field` without the record acquiring a runtime field,
            address, read or cleanup. Every other type has no lanes: arrays,
            sums, erased fields and proof-only carriers stay with the
            contract-term lane or are refused by its admission.

            This is the only owner of the expansion. Erased formal positions,
            parameter plans and call-site actuals all index the lanes it
            returns; none re-derives the leaf order.
        */
        /*
            Dense index of the first erased scalar lane owned by the parameter at
            `position`: the lanes of every erased formal authored before it.
        */
        pub fn display_type_reference(&self, type_reference: types::TypeReferenceHandle) -> String {
            self.type_reference_table.display_name(type_reference)
        }

        pub fn display_type_reference_with_constraints(
            &self,
            type_reference: types::TypeReferenceHandle,
        ) -> String {
            self.type_reference_table
                .display_name_with_constraints(type_reference, &self.expression_table)
        }

        pub fn primitive_type_reference(
            &self,
            type_reference: types::TypeReferenceHandle,
        ) -> Option<types::PrimitiveType> {
            self.type_reference_table
                .primitive_type(type_reference, &self.symbols)
        }

        pub fn static_const_argument_identity(
            &self,
            argument: &expression::StaticMachineArgument,
        ) -> Option<String> {
            match static_const_argument_value(self, argument)? {
                StaticConstArgumentValue::Integer(value) => Some(
                    application_identity::const_value::FiniteScalarValue::Integer(value)
                        .canonical_identity(),
                ),
                StaticConstArgumentValue::Literal(literal) => Some(format!(
                    "named(name({}))",
                    crate::source_state::escape(&literal.to_string())
                )),
                StaticConstArgumentValue::Canonical(value) => value.application_identity(),
            }
        }

        pub fn static_const_type_reference_identity(
            &self,
            reference: types::TypeReferenceHandle,
        ) -> Option<String> {
            if let Some(literal) = self.static_const_literal_from_type_reference(reference) {
                return self.static_const_argument_identity(&expression::StaticMachineArgument {
                    const_literal: Some(literal),
                    ..expression::StaticMachineArgument::default()
                });
            }
            match self.type_reference_table.type_reference(reference) {
                types::TypeReferenceNode::ConstExpression(value) => {
                    let expression::ExpressionNode::Boolean(value) =
                        self.expression_table.expression(*value)
                    else {
                        return None;
                    };
                    Some(
                        application_identity::const_value::FiniteScalarValue::Boolean(*value)
                            .canonical_identity(),
                    )
                }
                types::TypeReferenceNode::Named { symbol, name } if symbol.is_valid() => self
                    .static_const_argument_identity(&expression::StaticMachineArgument {
                        symbol: *symbol,
                        path: vec![name.clone()].into_boxed_slice(),
                        ..expression::StaticMachineArgument::default()
                    }),
                types::TypeReferenceNode::Named { symbol, name } => self
                    .static_const_argument_identity(&expression::StaticMachineArgument {
                        symbol: *symbol,
                        path: vec![name.clone()].into_boxed_slice(),
                        ..expression::StaticMachineArgument::default()
                    })
                    .or_else(|| Some(self.normalized_type_identity_text(reference))),
                _ => None,
            }
        }

        pub fn static_binding_matches_argument(
            &self,
            kind: &crate::source_state::data::TypeParameterKind,
            value: &crate::source_state::static_applications::StaticMachineBindingValue,
            argument: &crate::source_state::expression::StaticMachineArgument,
            source_owner: symbols::SymbolHandle,
            binding_owner: symbols::SymbolHandle,
        ) -> bool {
            use crate::source_state::data::TypeParameterKind;
            use crate::source_state::static_applications::StaticMachineBindingValue;
            match (kind, value) {
                (TypeParameterKind::Proof { .. }, StaticMachineBindingValue::Proof(actual)) => {
                    // This compares the retained citation, not logical proof
                    // identity and not a selected executable declaration.
                    argument == actual
                }
                (TypeParameterKind::Type, StaticMachineBindingValue::Type(actual)) => {
                    use crate::source_state::type_identity::{
                        IndexIdentityArgument, applied_index_identity,
                    };
                    applied_index_identity(
                        self,
                        IndexIdentityArgument::StaticArgument(argument),
                        source_owner,
                        &[],
                    )
                    .zip(applied_index_identity(
                        self,
                        IndexIdentityArgument::TypeArgument(*actual),
                        binding_owner,
                        &[],
                    ))
                    .is_some_and(|(expected, actual)| expected == actual)
                }
                (
                    TypeParameterKind::Const { type_reference }
                    | TypeParameterKind::Value { type_reference },
                    StaticMachineBindingValue::Const(actual),
                ) => {
                    if self.is_closed_aggregate_operand(*type_reference, argument) {
                        let Ok(bound) = self.static_operand_from_type_reference(*actual) else {
                            return false;
                        };
                        let identity = |operand: &_| {
                            self.canonical_aggregate_argument(*type_reference, operand)
                                .ok()
                                .and_then(|value| value.application_identity())
                        };
                        return identity(argument)
                            .zip(identity(&bound))
                            .is_some_and(|(a, b)| a == b);
                    }
                    // Inference may carry the same scalar as a typed operand, while
                    // the binding retains its landed literal. Compare their values at
                    // the declared carrier before considering symbolic operands.
                    if let Some(primitive) = self.primitive_type_reference(*type_reference)
                        && (primitive.computational_integer().is_some()
                            || primitive == types::PrimitiveType::Bool)
                    {
                        let Ok(bound_operand) = self.static_operand_from_type_reference(*actual)
                        else {
                            return false;
                        };
                        let supplied = self.callable_scalar_value(primitive, argument);
                        let bound = self.callable_scalar_value(primitive, &bound_operand);
                        match (supplied, bound) {
                            (Ok(supplied), Ok(bound)) => return supplied == bound,
                            (Err(_), Err(_))
                                if static_const_argument_value(self, &bound_operand).is_none()
                                    && static_const_argument_value(self, argument).is_none() => {}
                            _ => return false,
                        }
                    }
                    if let Some((expected, actual)) = self
                        .static_const_argument_identity(argument)
                        .zip(self.static_const_type_reference_identity(*actual))
                    {
                        return expected == actual;
                    }
                    let expression = argument.type_reference.is_valid()
                        && matches!(
                            self.type_reference_table
                                .type_reference(argument.type_reference),
                            types::TypeReferenceNode::ConstExpression(_)
                        );
                    let value = if expression {
                        crate::source_state::type_identity::IndexIdentityArgument::StaticArgument(
                            argument,
                        )
                    } else if argument.symbol.is_valid()
                        && self.symbols.get(argument.symbol).kind
                            == symbols::SymbolKind::TypeParameter
                        && self
                            .data_type_parameter_by_symbol(argument.symbol)
                            .is_some_and(|parameter| {
                                matches!(parameter.kind, TypeParameterKind::Const { .. })
                            })
                        && argument.const_literal.is_none()
                        && argument.application.is_none()
                        && argument.evidence_projection.is_none()
                        && (!argument.type_reference.is_valid()
                            || matches!(
                                self.type_reference_table.type_reference(argument.type_reference),
                                types::TypeReferenceNode::Named { symbol, .. } if *symbol == argument.symbol
                            ))
                    {
                        crate::source_state::type_identity::IndexIdentityArgument::Subject(
                            argument.symbol,
                        )
                    } else {
                        return false;
                    };
                    crate::source_state::type_identity::applied_index_identity(
                        self,
                        value,
                        source_owner,
                        &[],
                    )
                    .zip(crate::source_state::type_identity::applied_index_identity(
                        self,
                        crate::source_state::type_identity::IndexIdentityArgument::TypeReference(
                            *actual,
                        ),
                        binding_owner,
                        &[],
                    ))
                    .is_some_and(|(expected, actual)| expected == actual)
                }
                (
                    TypeParameterKind::Machine {
                        contract:
                            crate::source_state::data::MachineParameterContract::RequirementIdentity,
                    },
                    StaticMachineBindingValue::Machine(actual),
                )
                | (
                    TypeParameterKind::Implementation,
                    StaticMachineBindingValue::Conformance(actual),
                ) => {
                    self.same_static_machine_operand(argument, source_owner, actual, binding_owner)
                }
                (TypeParameterKind::Machine { .. }, StaticMachineBindingValue::Machine(actual)) => {
                    // Executable callable selections can name the machine or
                    // its entry. Declaration-only operands keep their exact
                    // authored correspondence in the preceding arm.
                    use crate::source_state::type_identity::{
                        IndexIdentityArgument, portable_applied_index_identity,
                    };
                    argument.const_literal == actual.const_literal
                        && argument.evidence_projection == actual.evidence_projection
                        && portable_applied_index_identity(
                            self,
                            IndexIdentityArgument::StaticArgument(argument),
                            source_owner,
                            &[],
                        )
                        .zip(portable_applied_index_identity(
                            self,
                            IndexIdentityArgument::StaticArgument(actual),
                            binding_owner,
                            &[],
                        ))
                        .is_some_and(|(left, right)| left == right)
                }
                _ => false,
            }
        }

        /// Whether two machine or conformance operands select the same thing.
        ///
        /// Each call spells its operand through its own type reference, so two
        /// calls that select one operand differ by handle and never compare
        /// equal field for field. Everything authored must still match exactly;
        /// only the type reference is compared by what it denotes, as type and
        /// constant operands already are.
        pub(crate) fn same_static_machine_operand(
            &self,
            left: &crate::source_state::expression::StaticMachineArgument,
            left_owner: symbols::SymbolHandle,
            right: &crate::source_state::expression::StaticMachineArgument,
            right_owner: symbols::SymbolHandle,
        ) -> bool {
            use crate::source_state::type_identity::applied_type_identity;
            self.expression_table
                .static_arguments_equal_with(left, right, &|left, right| {
                    left == right
                        || left.is_valid()
                            && right.is_valid()
                            && applied_type_identity(self, left, left_owner, &[])
                                .zip(applied_type_identity(self, right, right_owner, &[]))
                                .is_some_and(|(left, right)| left == right)
                })
        }

        pub fn access_view_plan_for_type_reference(
            &self,
            type_reference: types::TypeReferenceHandle,
        ) -> Option<&AccessViewPlan> {
            let view_symbol = self.type_reference_table.type_symbol(type_reference);
            if !view_symbol.is_valid() {
                return None;
            }
            self.access_view_plans
                .iter()
                .find(|view| view.data_symbol == view_symbol)
        }

        pub fn access_view_plan_for_input_type_reference(
            &self,
            type_reference: types::TypeReferenceHandle,
        ) -> Option<&AccessViewPlan> {
            let types::TypeReferenceNode::Reference { referee, .. } =
                self.type_reference_table.type_reference(type_reference)
            else {
                return None;
            };
            self.access_view_plan_for_type_reference(*referee)
        }

        pub fn is_borrowed_byte_slice(&self, type_reference: types::TypeReferenceHandle) -> bool {
            self.type_reference_table
                .is_borrowed_byte_slice(type_reference, &self.symbols)
        }

        pub fn type_multiplicity(
            &self,
            type_reference: types::TypeReferenceHandle,
        ) -> language_core::Multiplicity {
            use language_core::Multiplicity;
            use types::TypeReferenceNode;

            if !type_reference.is_valid() {
                return Multiplicity::Affine;
            }
            if let Some(storage) = self.layout_storage_arguments(type_reference) {
                return self.type_multiplicity(storage.semantic_type);
            }
            match self.type_reference_table.type_reference(type_reference) {
                TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::Unit => Multiplicity::Unrestricted,
                TypeReferenceNode::Constrained { base_type, .. } => {
                    self.type_multiplicity(*base_type)
                }
                TypeReferenceNode::FixedArray { element_type, .. } => {
                    self.stored_value_multiplicity(*element_type)
                }
                TypeReferenceNode::Named { symbol, name } => {
                    let parameter = if symbol.is_valid() {
                        self.first_data_type_parameter_by_symbol(*symbol)
                    } else {
                        self.data_type_parameters.iter().find_map(|(_, parameter)| {
                            (parameter.symbol == *symbol).then_some(parameter)
                        })
                    };
                    if let Some(parameter) = parameter {
                        return parameter.bounds.multiplicity;
                    }
                    if self.symbols.primitive_type(*symbol).is_some() {
                        return Multiplicity::Unrestricted;
                    }
                    let data_definitions = self.data_definitions();
                    data_definitions
                        .iter()
                        .find(|definition| symbol.is_valid() && definition.symbol == *symbol)
                        .or_else(|| {
                            data_definitions
                                .iter()
                                .find(|definition| definition.name.as_str() == name.as_str())
                        })
                        .map(|definition| definition.properties.multiplicity)
                        .unwrap_or(Multiplicity::Affine)
                }
                TypeReferenceNode::Generic {
                    base_symbol,
                    base_name,
                    ..
                } => {
                    let data_definitions = self.data_definitions();
                    data_definitions
                        .iter()
                        .find(|definition| {
                            base_symbol.is_valid() && definition.symbol == *base_symbol
                        })
                        .or_else(|| {
                            data_definitions
                                .iter()
                                .find(|definition| definition.name.as_str() == base_name.as_str())
                        })
                        .map(|definition| definition.properties.multiplicity)
                        .unwrap_or(Multiplicity::Affine)
                }
                TypeReferenceNode::Callable { .. } => Multiplicity::Unrestricted,
                TypeReferenceNode::Slice { .. } => Multiplicity::Affine,
            }
        }

        pub fn stored_value_multiplicity(
            &self,
            type_reference: types::TypeReferenceHandle,
        ) -> language_core::Multiplicity {
            match self.type_reference_table.type_reference(type_reference) {
                types::TypeReferenceNode::Reference { access, .. }
                    if *access != language_core::ReferenceAccess::Shared =>
                {
                    language_core::Multiplicity::Affine
                }
                types::TypeReferenceNode::Constrained { base_type, .. } => {
                    self.stored_value_multiplicity(*base_type)
                }
                _ => self.type_multiplicity(type_reference),
            }
        }

        pub fn type_reference_symbol(
            &self,
            type_reference: types::TypeReferenceHandle,
        ) -> symbols::SymbolHandle {
            self.type_reference_table.type_symbol(type_reference)
        }
    }
    #[cfg(test)]
    pub(crate) mod static_const_binding_tests {
        use crate::source_state::TypedTrees;
        use crate::source_state::data::{
            MachineParameterContract, TypeParameter, TypeParameterKind,
        };
        use crate::source_state::expression::{
            EvidenceProjection, ExpressionNode, StaticMachineArgument, StaticSymbolApplication,
            TableNamePath,
        };
        use crate::source_state::name::Identifier;
        use crate::source_state::static_applications::StaticMachineBindingValue;
        use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
        use crate::source_symbols::SymbolTableBuilder;
        use numeric_literals::{IntegerLiteral, IntegerRadix};
        use symbols::{SymbolHandle, SymbolKind, SymbolNameRef};

        macro_rules! same {
            ($fixture:expr => $argument:expr => $reference:expr => $owner:expr) => {
                matches($fixture, $argument, $reference, $owner)
            };
        }

        struct Fixture {
            program: TypedTrees,
            owner: SymbolHandle,
            foreign_owner: SymbolHandle,
            carrier: TypeReferenceHandle,
            parameters: [SymbolHandle; 6],
            references: [TypeReferenceHandle; 6],
        }

        fn fixture() -> Fixture {
            let mut builder = SymbolTableBuilder::default();
            let root =
                builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("binding_tests"));
            let roots = builder
                .insert_children(
                    root,
                    [
                        (SymbolKind::Machine, SymbolNameRef::Static("Owner")),
                        (SymbolKind::Machine, SymbolNameRef::Static("Foreign")),
                        (SymbolKind::Data, SymbolNameRef::Static("i32")),
                    ],
                )
                .handles()
                .collect::<Vec<_>>();
            let (owner, foreign_owner, carrier_symbol) = (roots[0], roots[1], roots[2]);
            let local = builder
                .insert_children(
                    owner,
                    [
                        (SymbolKind::TypeParameter, SymbolNameRef::Static("Tag")),
                        (SymbolKind::TypeParameter, SymbolNameRef::Static("Other")),
                        (SymbolKind::TypeParameter, SymbolNameRef::Static("Type")),
                        (SymbolKind::TypeParameter, SymbolNameRef::Static("Value")),
                        (
                            SymbolKind::MachineParameter,
                            SymbolNameRef::Static("Machine"),
                        ),
                    ],
                )
                .handles()
                .collect::<Vec<_>>();
            let foreign = builder
                .insert_children(
                    foreign_owner,
                    [(SymbolKind::TypeParameter, SymbolNameRef::Static("Tag"))],
                )
                .start();
            let parameters = [local[0], local[1], local[2], local[3], local[4], foreign];
            let mut program = TypedTrees {
                symbols: builder.finish(),
                ..TypedTrees::default()
            };
            let carrier = program
                .type_reference_table
                .insert(TypeReferenceNode::Named {
                    symbol: carrier_symbol,
                    name: Identifier::from("i32"),
                });
            let kinds = [
                TypeParameterKind::Const {
                    type_reference: carrier,
                },
                TypeParameterKind::Const {
                    type_reference: carrier,
                },
                TypeParameterKind::Type,
                TypeParameterKind::Value {
                    type_reference: carrier,
                },
                TypeParameterKind::Machine {
                    contract: MachineParameterContract::RequirementIdentity,
                },
                TypeParameterKind::Const {
                    type_reference: carrier,
                },
            ];
            for (symbol, kind) in parameters.into_iter().zip(kinds) {
                let name = Identifier::from(program.symbols.name(symbol));
                program.data_type_parameters.insert(TypeParameter {
                    symbol,
                    name,
                    kind,
                    ..TypeParameter::default()
                });
            }
            let references = parameters.map(|symbol| {
                let name = Identifier::from(program.symbols.name(symbol));
                program
                    .type_reference_table
                    .insert(TypeReferenceNode::Named { symbol, name })
            });
            Fixture {
                program,
                owner,
                foreign_owner,
                carrier,
                parameters,
                references,
            }
        }

        fn named(fixture: &Fixture, index: usize) -> StaticMachineArgument {
            StaticMachineArgument {
                symbol: fixture.parameters[index],
                path: vec![Identifier::from(
                    fixture.program.symbols.name(fixture.parameters[index]),
                )]
                .into_boxed_slice(),
                ..StaticMachineArgument::default()
            }
        }

        fn matches(
            fixture: &Fixture,
            argument: &StaticMachineArgument,
            retained: TypeReferenceHandle,
            retained_owner: SymbolHandle,
        ) -> bool {
            fixture.program.static_binding_matches_argument(
                &TypeParameterKind::Const {
                    type_reference: fixture.carrier,
                },
                &StaticMachineBindingValue::Const(retained),
                argument,
                fixture.owner,
                retained_owner,
            )
        }

        fn integer(value: &str) -> IntegerLiteral {
            IntegerLiteral::from_parts(false, IntegerRadix::Decimal, value).unwrap()
        }

        #[test]
        fn open_const_rejoins_its_exact_retained_named_value() {
            let fixture = fixture();
            let argument = named(&fixture, 0);
            assert!(same!(&fixture => &argument => fixture.references[0] => fixture.owner));
            let typed_argument = StaticMachineArgument {
                type_reference: fixture.references[0],
                ..argument
            };
            assert!(same!(&fixture => &typed_argument => fixture.references[0] => fixture.owner));
        }

        #[test]
        fn static_const_identity_uses_the_retained_value_without_reparsing_a_key() {
            let program = TypedTrees::default();
            for (radix, digits, expected) in [
                (IntegerRadix::Hexadecimal, "10", "named(integer-const(16))"),
                (
                    IntegerRadix::Decimal,
                    "18446744073709551616",
                    "named(integer-const(18446744073709551616))",
                ),
                (
                    IntegerRadix::Decimal,
                    "170141183460469231731687303715884105728",
                    "named(name(170141183460469231731687303715884105728))",
                ),
            ] {
                let argument = StaticMachineArgument {
                    const_literal: Some(IntegerLiteral::from_parts(false, radix, digits).unwrap()),
                    ..StaticMachineArgument::default()
                };
                assert_eq!(
                    program.static_const_argument_identity(&argument).as_deref(),
                    Some(expected)
                );
            }
            let malformed = StaticMachineArgument {
                path: vec![Identifier::from("canonical-const:broken")].into_boxed_slice(),
                ..StaticMachineArgument::default()
            };
            assert!(program.static_const_argument_identity(&malformed).is_none());
        }

        #[test]
        fn another_const_or_same_spelled_foreign_const_is_not_the_selected_value() {
            let fixture = fixture();
            let argument = named(&fixture, 0);
            assert!(!same!(&fixture => &argument => fixture.references[1] => fixture.owner));
            assert!(
                !same!(&fixture => &argument => fixture.references[5] => fixture.foreign_owner)
            );
            assert!(
                !same!(&fixture => &named(&fixture, 5) => fixture.references[0] => fixture.owner)
            );
        }

        #[test]
        fn receiving_const_kind_does_not_reclassify_type_value_or_machine_binders() {
            let fixture = fixture();
            for index in [2, 3, 4] {
                let argument = StaticMachineArgument {
                    type_reference: fixture.references[index],
                    ..named(&fixture, index)
                };
                assert!(
                    !same!(&fixture => &argument => fixture.references[index] => fixture.owner)
                );
            }
        }

        #[test]
        fn named_const_rejects_conflicting_or_mixed_source_payloads() {
            let fixture = fixture();
            let original = named(&fixture, 0);
            let conflicting_reference = StaticMachineArgument {
                type_reference: fixture.references[1],
                ..original.clone()
            };
            assert!(
                !same!(&fixture => &conflicting_reference => fixture.references[0] => fixture.owner)
            );
            let mixed_literal = StaticMachineArgument {
                const_literal: Some(integer("7")),
                ..original.clone()
            };
            assert!(!same!(&fixture => &mixed_literal => fixture.references[0] => fixture.owner));
            let mixed_application = StaticMachineArgument {
                application: Some(Box::new(StaticSymbolApplication {
                    member: arena::Handle::invalid(),
                    lifetime_arguments: Box::default(),
                    arguments: Box::default(),
                })),
                ..original.clone()
            };
            assert!(
                !same!(&fixture => &mixed_application => fixture.references[0] => fixture.owner)
            );
            let mixed_evidence = StaticMachineArgument {
                evidence_projection: Some(EvidenceProjection {
                    term: Identifier::from("proof"),
                    member: Identifier::from("value"),
                    term_symbol: SymbolHandle::invalid(),
                }),
                ..original
            };
            assert!(!same!(&fixture => &mixed_evidence => fixture.references[0] => fixture.owner));
        }

        #[test]
        fn closed_literal_value_comparison_keeps_equal_and_unequal_values_distinct() {
            let mut fixture = fixture();
            let seven = fixture
                .program
                .type_reference_table
                .insert(TypeReferenceNode::Named {
                    symbol: SymbolHandle::invalid(),
                    name: Identifier::from("7"),
                });
            let nineteen = fixture
                .program
                .type_reference_table
                .insert(TypeReferenceNode::Named {
                    symbol: SymbolHandle::invalid(),
                    name: Identifier::from("19"),
                });
            let argument = StaticMachineArgument {
                const_literal: Some(integer("7")),
                ..StaticMachineArgument::default()
            };
            assert!(matches(&fixture, &argument, seven, fixture.owner));
            assert!(!matches(&fixture, &argument, nineteen, fixture.owner));
        }

        #[test]
        fn existing_const_expression_value_route_keeps_exact_open_subject_identity() {
            let mut fixture = fixture();
            let expression = fixture
                .program
                .expression_table
                .insert(ExpressionNode::Name(TableNamePath {
                    head_symbol: fixture.parameters[0],
                    symbol: fixture.parameters[0],
                    ..TableNamePath::default()
                }));
            let reference = fixture
                .program
                .type_reference_table
                .insert(TypeReferenceNode::ConstExpression(expression));
            let argument = StaticMachineArgument {
                type_reference: reference,
                ..StaticMachineArgument::default()
            };
            assert!(same!(&fixture => &argument => fixture.references[0] => fixture.owner));
            assert!(!same!(&fixture => &argument => fixture.references[1] => fixture.owner));
        }
    }
}
