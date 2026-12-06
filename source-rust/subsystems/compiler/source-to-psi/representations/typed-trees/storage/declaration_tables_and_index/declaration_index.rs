use crate::source_state::declared_bindings::{BindingScope, StateDeclarationIndex};
use crate::source_state::{constant::ConstDeclaration, data, machine};
use arena::{HandleSpan, OwnedIndex};
use std::sync::{Arc, OnceLock};
use symbols::SymbolHandle;

pub(crate) mod operator_spellings {
    use crate::source_state::TypedTrees;
    use crate::source_state::domain::DomainDefinition;
    use crate::source_state::operator::OperatorDefinition;
    use crate::source_state::spelled_declarations::roster_offset;
    use arena::Handle;
    use language_core::OperatorSpelling;

    #[derive(Clone, Copy)]
    pub(crate) enum OperatorSpellingRow {
        Root(Handle<OperatorDefinition>),
        Domain {
            operator: Handle<OperatorDefinition>,
            domain: Handle<DomainDefinition>,
        },
    }

    impl TypedTrees {
        pub(crate) fn operator_spelling_rows(
            &self,
            spelling: OperatorSpelling,
        ) -> Vec<OperatorSpellingRow> {
            let candidates = self.tables.operators.handles_for_spelling(spelling);
            if candidates.is_empty() {
                return Vec::new();
            }
            let mut rows = Vec::with_capacity(candidates.len());
            for span in [self.roots.operators, self.roots.machine_token_bindings] {
                let live_len = self.tables.operators.span_or_empty(span).len() as u32;
                if live_len == 0 {
                    continue;
                }
                for &handle in candidates {
                    if roster_offset(span, live_len, handle).is_some() {
                        rows.push(OperatorSpellingRow::Root(handle));
                    }
                }
            }
            let domain_roster = self.roots.domain_definitions;
            let live_domains = self
                .tables
                .domain_definitions
                .span_or_empty(domain_roster)
                .len() as u32;
            if live_domains > 0 {
                let mut domain_rows: Vec<(
                    u32,
                    u32,
                    Handle<OperatorDefinition>,
                    Handle<DomainDefinition>,
                )> = Vec::new();
                for &operator in candidates {
                    for &domain_handle in self
                        .tables
                        .domain_definitions
                        .domains_owning_operator(operator)
                    {
                        let Some(domain_offset) =
                            roster_offset(domain_roster, live_domains, domain_handle)
                        else {
                            continue;
                        };
                        let domain = self.tables.domain_definitions.get(domain_handle);
                        let live_ops =
                            self.tables.operators.span_or_empty(domain.operators).len() as u32;
                        if let Some(op_offset) = roster_offset(domain.operators, live_ops, operator)
                        {
                            domain_rows.push((domain_offset, op_offset, operator, domain_handle));
                        }
                    }
                }
                domain_rows.sort_unstable_by_key(|&(domain_offset, op_offset, _, _)| {
                    (domain_offset, op_offset)
                });
                rows.extend(domain_rows.into_iter().map(|(_, _, operator, domain)| {
                    OperatorSpellingRow::Domain { operator, domain }
                }));
            }
            rows
        }
    }
}
pub(crate) use operator_spellings::OperatorSpellingRow;
pub(crate) mod relationships {

    use crate::source_state::data::DataMember;
    use symbols::SymbolHandle;

    /// The most direct offsets a relation may allocate per row it holds.
    const DENSE_OFFSETS_PER_ROW: usize = 4;

    /// First declaration in roster order for a full symbol handle.
    pub(super) enum FirstSymbolPositions {
        Direct {
            first: u32,
            slots: Vec<Option<(u32, usize)>>,
        },
        Sorted(Vec<(SymbolHandle, usize)>),
    }

    impl FirstSymbolPositions {
        pub(super) fn new(rows: impl Iterator<Item = (SymbolHandle, usize)>) -> Self {
            let mut rows: Vec<_> = rows.collect();
            if let Some(direct) = Self::direct(&rows) {
                return direct;
            }
            rows.sort_unstable_by_key(|(symbol, position)| {
                (symbol.arena_index(), symbol.generation(), *position)
            });
            rows.dedup_by_key(|(symbol, _)| *symbol);
            Self::Sorted(rows)
        }

        fn direct(rows: &[(SymbolHandle, usize)]) -> Option<Self> {
            let first = rows.iter().map(|(s, _)| s.arena_index()).min()?;
            let last = rows.iter().map(|(s, _)| s.arena_index()).max()?;
            let count = usize::try_from(u64::from(last - first) + 1).ok()?;
            if count > rows.len().saturating_mul(DENSE_OFFSETS_PER_ROW) {
                return None;
            }
            let mut slots = vec![None; count];
            for &(symbol, position) in rows {
                let slot = &mut slots[(symbol.arena_index() - first) as usize];
                match *slot {
                    None => *slot = Some((symbol.generation(), position)),
                    Some((generation, _)) if generation != symbol.generation() => return None,
                    _ => {}
                }
            }
            Some(Self::Direct { first, slots })
        }

        pub(super) fn get(&self, symbol: SymbolHandle) -> Option<usize> {
            match self {
                Self::Direct { first, slots } => {
                    let offset = symbol.arena_index().checked_sub(*first)? as usize;
                    let (generation, position) = slots.get(offset).copied().flatten()?;
                    (generation == symbol.generation()).then_some(position)
                }
                Self::Sorted(rows) => {
                    let key = (symbol.arena_index(), symbol.generation());
                    let index = rows
                        .binary_search_by_key(&key, |(s, _)| (s.arena_index(), s.generation()))
                        .ok()?;
                    Some(rows[index].1)
                }
            }
        }
    }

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

        pub(crate) fn rows(&self) -> impl Iterator<Item = (SymbolHandle, &Position)> {
            self.symbols.iter().copied().zip(&self.positions)
        }

        #[cfg(test)]
        fn is_dense(&self) -> bool {
            !self.starts.is_empty()
        }
    }

    impl crate::source_state::TypedTrees {
        fn data_members_well_formed(&self) -> bool {
            let Some(definitions) = self
                .tables
                .data_definitions
                .span(self.roots.data_definitions)
            else {
                return false;
            };
            if self
                .tables
                .data_definitions
                .member_spans_valid_in(&self.tables.data_members)
                && self
                    .tables
                    .data_members
                    .payload_spans_valid_in(&self.tables.data_payload_fields)
            {
                return true;
            }
            for definition in definitions.iter() {
                let Some(members) = self.tables.data_members.span(definition.members) else {
                    return false;
                };
                for member in members.iter() {
                    if let DataMember::Variant(variant) = member
                        && self
                            .tables
                            .data_payload_fields
                            .span(variant.payload)
                            .is_none()
                    {
                        return false;
                    }
                }
            }
            true
        }

        /// An operation record's named field uses the requirement declaration
        /// itself, not another field with a coincident spelling.
        pub fn is_record_field_declaration(&self, symbol: SymbolHandle) -> bool {
            self.symbols.symbols().nodes().is_valid(symbol)
                && match self.symbols.get(symbol).kind {
                    symbols::SymbolKind::Field => true,
                    symbols::SymbolKind::State => {
                        self.trait_machine_signature(symbol)
                            .is_some_and(|(owner, _)| {
                                self.symbols.get(symbol).parent == owner.symbol
                                    && !self.data_field_positions_for_symbol(symbol).is_empty()
                            })
                    }
                    _ => false,
                }
        }

        pub fn data_field_positions_for_symbol(
            &self,
            symbol: SymbolHandle,
        ) -> Vec<(u32, u32, u32)> {
            use crate::source_state::spelled_declarations::roster_offset;
            if !self.data_members_well_formed() {
                return Vec::new();
            }
            let direct_members = self.tables.data_members.field_handles_for_symbol(symbol);
            let payload_fields = self.tables.data_payload_fields.handles_for_symbol(symbol);
            if direct_members.is_empty() && payload_fields.is_empty() {
                return Vec::new();
            }
            let data_roster = self.roots.data_definitions;
            let live_data = self
                .tables
                .data_definitions
                .span_or_empty(data_roster)
                .len() as u32;
            if live_data == 0 {
                return Vec::new();
            }
            let mut positions = Vec::with_capacity(direct_members.len() + payload_fields.len());
            for &member_handle in direct_members {
                for &data_handle in self
                    .tables
                    .data_definitions
                    .data_definitions_owning_member(member_handle)
                {
                    let Some(data_offset) = roster_offset(data_roster, live_data, data_handle)
                    else {
                        continue;
                    };
                    let definition = self.tables.data_definitions.get(data_handle);
                    let live_members = self
                        .tables
                        .data_members
                        .span_or_empty(definition.members)
                        .len() as u32;
                    if let Some(member_offset) =
                        roster_offset(definition.members, live_members, member_handle)
                    {
                        positions.push((data_offset, member_offset, u32::MAX));
                    }
                }
            }
            for &payload_handle in payload_fields {
                for &member_handle in self
                    .tables
                    .data_members
                    .variants_owning_payload(payload_handle)
                {
                    let DataMember::Variant(variant) = self.tables.data_members.get(member_handle)
                    else {
                        continue;
                    };
                    let live_payloads = self
                        .tables
                        .data_payload_fields
                        .span_or_empty(variant.payload)
                        .len() as u32;
                    let Some(payload_offset) =
                        roster_offset(variant.payload, live_payloads, payload_handle)
                    else {
                        continue;
                    };
                    for &data_handle in self
                        .tables
                        .data_definitions
                        .data_definitions_owning_member(member_handle)
                    {
                        let Some(data_offset) = roster_offset(data_roster, live_data, data_handle)
                        else {
                            continue;
                        };
                        let definition = self.tables.data_definitions.get(data_handle);
                        let live_members = self
                            .tables
                            .data_members
                            .span_or_empty(definition.members)
                            .len() as u32;
                        if let Some(member_offset) =
                            roster_offset(definition.members, live_members, member_handle)
                        {
                            positions.push((data_offset, member_offset, payload_offset));
                        }
                    }
                }
            }
            if positions.len() > 1 {
                positions.sort_unstable();
                positions.dedup();
            }
            positions
        }

        /// Borrow the sole declaration of an exact field, including case
        /// payloads. Duplicate rows cannot select a constructor's type.
        /// An inherited trait requirement may appear in both its declaring
        /// trait's operation record and a child trait's operation record with
        /// the exact same field declaration; return that shared declaration.
        pub fn unique_declared_field_by_symbol(
            &self,
            symbol: SymbolHandle,
        ) -> Option<&crate::source_state::data::DataField> {
            if !self.is_record_field_declaration(symbol) {
                return None;
            }
            let positions = self.data_field_positions_for_symbol(symbol);
            let field_at = |(data, member, payload): (u32, u32, u32)| {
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
            };
            match positions.as_slice() {
                [only] => field_at(*only),
                [first, rest @ ..]
                    if self.symbols.get(symbol).kind == symbols::SymbolKind::State =>
                {
                    let canonical = field_at(*first)?;
                    for position in rest {
                        let other = field_at(*position)?;
                        if other.symbol != canonical.symbol
                            || other.identity != canonical.identity
                            || other.relevance != canonical.relevance
                        {
                            return None;
                        }
                    }
                    Some(canonical)
                }
                _ => None,
            }
        }

        pub fn data_variant_position_for_symbol(&self, symbol: SymbolHandle) -> Option<(u32, u32)> {
            use crate::source_state::spelled_declarations::roster_offset;
            if !self.data_members_well_formed() {
                return None;
            }
            let variants = self.tables.data_members.variant_handles_for_symbol(symbol);
            if variants.is_empty() {
                return None;
            }
            let data_roster = self.roots.data_definitions;
            let live_data = self
                .tables
                .data_definitions
                .span_or_empty(data_roster)
                .len() as u32;
            if live_data == 0 {
                return None;
            }
            let mut best: Option<(u32, u32)> = None;
            for &member_handle in variants {
                for &data_handle in self
                    .tables
                    .data_definitions
                    .data_definitions_owning_member(member_handle)
                {
                    let Some(data_offset) = roster_offset(data_roster, live_data, data_handle)
                    else {
                        continue;
                    };
                    let definition = self.tables.data_definitions.get(data_handle);
                    let live_members = self
                        .tables
                        .data_members
                        .span_or_empty(definition.members)
                        .len() as u32;
                    let Some(member_offset) =
                        roster_offset(definition.members, live_members, member_handle)
                    else {
                        continue;
                    };
                    let pair = (data_offset, member_offset);
                    if best.is_none_or(|current| pair < current) {
                        best = Some(pair);
                    }
                }
            }
            best
        }
    }

    #[cfg(test)]
    mod tests {
        use super::{FirstSymbolPositions, SymbolRows};
        use symbols::SymbolHandle;

        #[test]
        fn first_positions_bound_sparse_storage_and_preserve_full_handles() {
            let a = SymbolHandle::from_parts(u32::MAX - 2, 7);
            let b = SymbolHandle::from_parts(u32::MAX, 7);
            let other_generation = SymbolHandle::from_parts(a.arena_index(), 8);
            let low = SymbolHandle::from_parts(1, 3);
            let dense = FirstSymbolPositions::new([(a, 0), (a, 1), (b, 2)].into_iter());
            assert!(
                matches!(&dense, FirstSymbolPositions::Direct { slots, .. } if slots.len() == 3)
            );
            assert_eq!(dense.get(a), Some(0));
            assert_eq!(dense.get(b), Some(2));
            assert_eq!(dense.get(other_generation), None);
            assert_eq!(dense.get(low), None);
            for extra in [other_generation, low] {
                let sparse =
                    FirstSymbolPositions::new([(b, 0), (a, 1), (extra, 2), (a, 3)].into_iter());
                assert!(matches!(&sparse, FirstSymbolPositions::Sorted(rows) if rows.len() == 3));
                assert_eq!(sparse.get(b), Some(0));
                assert_eq!(sparse.get(a), Some(1));
                assert_eq!(sparse.get(extra), Some(2));
            }
            assert_eq!(FirstSymbolPositions::new(std::iter::empty()).get(a), None);
        }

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
                    assert_eq!(rows.get(symbol).first(), expected.first());
                }
            }
            assert!(dense.is_dense());
            let mut empty = SymbolRows::<usize>::new(Vec::new());
            empty.densify();
            assert!(empty.get(SymbolHandle::invalid()).is_empty());
        }

        #[test]
        fn sparse_relations_over_high_symbols_stay_sorted_rows() {
            // Three rows whose symbols climb towards the top of the ordinal
            // range: the relation's size stays fixed while its high-water mark
            // grows, so sealing must not allocate an offset per ordinal.
            for top in [64u32, 4_096, 1 << 20] {
                let symbols =
                    [top - 2, top - 1, top].map(|position| SymbolHandle::from_parts(position, 1));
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
impl crate::source_state::TypedTrees {
    pub(crate) fn closed_requirement_signature(
        &self,
        symbol: SymbolHandle,
    ) -> Option<&crate::source_state::callable_applications::AppliedCallableSignature> {
        let handle = self
            .applied_callable_signatures
            .first_requirement_instance(symbol)?;
        Some(self.applied_callable_signatures.get(handle))
    }
}
use relationships::FirstSymbolPositions;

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

    #[test]
    fn constant_lookup_follows_its_roster_and_the_current_entry_machine() {
        use crate::source_state::{constant::ConstDeclaration, machine::Machine};

        let symbol = SymbolHandle::from_parts(21, 1);
        let entry = SymbolHandle::from_parts(22, 1);
        let replacement = SymbolHandle::from_parts(23, 1);
        let mut program = TypedTrees::default();
        let machine = program.tables.machines.insert(Machine {
            symbol: entry,
            ..Default::default()
        });
        let mut roster = arena::HandleSpan::empty();
        for is_public in [false, true] {
            program.tables.const_declarations.append_to_span(
                &mut roster,
                ConstDeclaration {
                    symbol,
                    evaluation_entry: machine,
                    is_public,
                    ..Default::default()
                },
            );
        }
        program.roots.const_declarations = roster;
        program.seal_declaration_indexes();
        let published = program.published_constants().unwrap();
        assert!(published.by_symbol.get().is_none());
        assert!(published.by_entry.get().is_none());
        let mut edited_machine = program.clone();
        edited_machine.tables.machines.get_mut(machine).symbol = replacement;
        assert!(
            edited_machine
                .const_declaration_for_evaluation_entry(replacement)
                .is_some()
        );
        assert!(published.by_entry.get().is_none());
        assert!(
            !program
                .const_declaration_by_symbol(symbol)
                .unwrap()
                .is_public
        );
        assert!(published.by_symbol.get().is_some());
        assert!(published.by_entry.get().is_none());
        let next_generation =
            SymbolHandle::from_parts(symbol.arena_index(), symbol.generation() + 1);
        assert!(
            program
                .const_declaration_by_symbol(next_generation)
                .is_none()
        );
        assert!(
            !program
                .const_declaration_for_evaluation_entry(entry)
                .unwrap()
                .is_public
        );

        let mut fork = program.clone();
        fork.tables
            .const_declarations
            .get_mut(roster.handle_at(0))
            .symbol = replacement;
        fork.tables.machines.get_mut(machine).symbol = replacement;
        assert!(fork.const_declaration_by_symbol(symbol).unwrap().is_public);
        assert!(fork.const_declaration_for_evaluation_entry(entry).is_none());
        assert_eq!(
            fork.const_declaration_for_evaluation_entry(replacement)
                .unwrap()
                .symbol,
            replacement
        );
        assert_eq!(
            program
                .const_declaration_for_evaluation_entry(entry)
                .unwrap()
                .symbol,
            symbol
        );

        fork.roots.const_declarations = arena::HandleSpan::empty();
        assert!(fork.const_declaration_by_symbol(replacement).is_none());
        assert!(
            fork.const_declaration_for_evaluation_entry(replacement)
                .is_none()
        );
    }

    /// The call-target index is keyed on every input it reads, so a warmed index
    /// agrees with a cold rebuild after its trait storage is replaced at the same
    /// row count, after a same-length symbol edit and after a roster generation
    /// change. Statement edits are not inputs, so they keep the warmed index.
    #[test]
    fn trait_lookup_follows_storage_generation_and_same_length_edits() {
        use crate::source_state::signature::StateSignature;
        use crate::source_state::trait_definition::TraitDefinition;
        let first = SymbolHandle::from_parts(21, 1);
        let second = SymbolHandle::from_parts(22, 1);
        let replaced = SymbolHandle::from_parts(23, 1);
        let sig_a = SymbolHandle::from_parts(31, 1);
        let sig_b = SymbolHandle::from_parts(32, 1);
        let trait_row = |symbol, machines| TraitDefinition {
            symbol,
            machines,
            ..TraitDefinition::default()
        };
        let mut program = TypedTrees::default();
        let sig_span = program.tables.trait_machine_signatures.insert_many([
            StateSignature {
                symbol: sig_a,
                ..StateSignature::default()
            },
            StateSignature {
                symbol: sig_b,
                ..StateSignature::default()
            },
        ]);
        let mut roster = arena::HandleSpan::empty();
        program
            .tables
            .traits
            .append_to_span(&mut roster, trait_row(first, arena::HandleSpan::empty()));
        program
            .tables
            .traits
            .append_to_span(&mut roster, trait_row(second, sig_span));
        program.roots.traits = roster;
        assert_eq!(program.trait_position_by_symbol(first), Some(0));
        assert_eq!(program.trait_position_by_symbol(second), Some(1));
        assert_eq!(program.trait_signature_position(sig_a), Some((1, 0)));
        assert_eq!(program.trait_signature_position(sig_b), Some((1, 1)));

        let mut replacement = arena::Arena::default();
        let mut replacement_roster = arena::HandleSpan::empty();
        replacement.append_to_span(
            &mut replacement_roster,
            trait_row(replaced, arena::HandleSpan::empty()),
        );
        replacement.append_to_span(&mut replacement_roster, trait_row(second, sig_span));
        assert_eq!(replacement_roster, roster);
        program.tables.traits = replacement.into();
        assert_eq!(program.trait_position_by_symbol(first), None);
        assert_eq!(program.trait_position_by_symbol(replaced), Some(0));
        assert_eq!(program.trait_signature_position(sig_b), Some((1, 1)));

        program.tables.traits.get_mut(roster.start()).symbol = first;
        assert_eq!(program.trait_position_by_symbol(first), Some(0));
        assert_eq!(program.trait_position_by_symbol(replaced), None);

        program
            .tables
            .trait_machine_signatures
            .get_mut(sig_span.start())
            .symbol = replaced;
        assert_eq!(program.trait_signature_position(sig_a), None);
        assert_eq!(program.trait_signature_position(replaced), Some((1, 0)));

        let rebased = arena::Arena::from_storage(
            TraitDefinition::default(),
            program.tables.traits.stored_values().cloned().collect(),
            None,
            2,
            true,
        )
        .unwrap();
        program.tables.traits = rebased.into();
        program.roots.traits = arena::HandleSpan::from_parts(
            arena::Handle::from_parts(roster.start().arena_index(), 2),
            roster.count(),
        );
        assert_eq!(program.trait_position_by_symbol(first), Some(0));
        assert_eq!(program.trait_signature_position(sig_b), Some((1, 1)));
    }

    /// Eager data-member queries distinguish roster generations so a stale
    /// generation returns no matches.
    #[test]
    fn data_member_lookup_distinguishes_roster_generation() {
        use crate::source_state::data::{DataDefinition, DataField, DataMember, DataVariant};
        let field_sym = SymbolHandle::from_parts(11, 1);
        let variant_sym = SymbolHandle::from_parts(12, 1);
        let mut program = TypedTrees::default();
        let members = program.tables.data_members.insert_many([
            DataMember::Field(DataField {
                symbol: field_sym,
                ..DataField::default()
            }),
            DataMember::Variant(DataVariant {
                symbol: variant_sym,
                ..DataVariant::default()
            }),
        ]);
        program.push_data_definition(DataDefinition {
            members,
            ..DataDefinition::default()
        });
        assert_eq!(
            program.data_field_positions_for_symbol(field_sym),
            vec![(0, 0, u32::MAX)]
        );
        assert_eq!(
            program.data_variant_position_for_symbol(variant_sym),
            Some((0, 1))
        );
        let roster = program.roots.data_definitions;
        program.roots.data_definitions = arena::HandleSpan::from_parts(
            arena::Handle::from_parts(
                roster.start().arena_index(),
                roster.start().generation() + 1,
            ),
            roster.count(),
        );
        assert!(
            program
                .data_field_positions_for_symbol(field_sym)
                .is_empty()
        );
        assert_eq!(program.data_variant_position_for_symbol(variant_sym), None);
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
        program
            .data_type_parameters
            .mutate_handle(first, |parameter| parameter.symbol = replacement);
        assert_eq!(
            program.first_data_type_parameter_by_symbol(original),
            Some(program.data_type_parameters.get(last))
        );
        assert!(program.data_type_parameter_by_symbol(replacement).is_some());

        let mut snapshot = program.clone();
        snapshot
            .data_type_parameters
            .mutate_handle(first, |parameter| {
                parameter.kind = TypeParameterKind::Implementation;
            });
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

/// Frozen trees and their unchanged projections share each lookup table.
/// Record the source identities at freeze and fill a table on its first read.
struct PublishedConstantRows {
    roots: HandleSpan<ConstDeclaration>,
    declarations_revision: u64,
    machines_revision: u64,
    by_symbol: OnceLock<FirstSymbolPositions>,
    by_entry: OnceLock<FirstSymbolPositions>,
}

impl PublishedConstantRows {
    fn from_program(program: &crate::TypedTrees) -> Self {
        Self {
            roots: program.roots.const_declarations,
            declarations_revision: program.tables.const_declarations.revision(),
            machines_revision: program.tables.machines.revision(),
            by_symbol: OnceLock::new(),
            by_entry: OnceLock::new(),
        }
    }
}

#[derive(Clone, Default, record_storage::Record)]
pub struct DeclarationIndexes {
    #[record(skip)]
    constants: Option<Arc<PublishedConstantRows>>,
    pub(crate) state_declarations: OwnedIndex<StateDeclarationIndex, BindingScope>,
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
        self.prepare_root_state_declarations();
        self.declaration_indexes.constants = (!self.roots.const_declarations.is_empty())
            .then(|| Arc::new(PublishedConstantRows::from_program(self)));
        let indexes = &mut self.declaration_indexes;
        indexes
            .state_declarations
            .seal_with(StateDeclarationIndex::densify);
    }

    pub(crate) fn unseal_declaration_indexes(&mut self) {
        let indexes = &mut self.declaration_indexes;
        indexes.state_declarations.unseal();
        indexes.constants = None;
    }

    pub fn machine_position_by_symbol(&self, symbol: SymbolHandle) -> Option<usize> {
        if !symbol.is_valid() {
            return None;
        }
        self.tables
            .machines
            .first_position_for_symbol(self.roots.machines, symbol)
            .map(|position| position as usize)
    }

    pub fn machine_positions_for_symbol(&self, symbol: SymbolHandle) -> Vec<u32> {
        self.tables
            .machines
            .positions_for_symbol(self.roots.machines, symbol)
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
        self.state_positions_for_symbol(state)
            .into_iter()
            .find(|(machine_position, _)| {
                self.machines()[*machine_position as usize].symbol == machine
            })
            .map(|(_, state_position)| state_position as usize)
    }

    pub(crate) fn with_state_positions_for_symbol<R>(
        &self,
        symbol: SymbolHandle,
        read: impl FnOnce(&[(u32, u32)]) -> R,
    ) -> R {
        let positions = self.state_positions_for_symbol(symbol);
        read(&positions)
    }

    pub(crate) fn state_positions_for_symbol(&self, symbol: SymbolHandle) -> Vec<(u32, u32)> {
        use crate::source_state::spelled_declarations::roster_offset;
        let candidates = self.tables.machine_states.handles_for_symbol(symbol);
        if candidates.is_empty() {
            return Vec::new();
        }
        let machine_roster = self.roots.machines;
        let live_machines = self.tables.machines.span_or_empty(machine_roster).len() as u32;
        if live_machines == 0 {
            return Vec::new();
        }
        let mut positions = Vec::with_capacity(candidates.len());
        for &state_handle in candidates {
            for &machine_handle in self.tables.machines.machines_owning_state(state_handle) {
                let Some(machine_offset) =
                    roster_offset(machine_roster, live_machines, machine_handle)
                else {
                    continue;
                };
                let machine = self.tables.machines.get(machine_handle);
                let live_states = self
                    .tables
                    .machine_states
                    .span_or_empty(machine.states)
                    .len() as u32;
                if let Some(state_offset) = roster_offset(machine.states, live_states, state_handle)
                {
                    positions.push((machine_offset, state_offset));
                }
            }
        }
        if positions.len() > 1 {
            positions.sort_unstable();
            positions.dedup();
        }
        positions
    }

    pub fn machine_by_own_or_state_symbol(
        &self,
        symbol: SymbolHandle,
    ) -> Option<&machine::Machine> {
        let direct = self
            .tables
            .machines
            .first_position_for_symbol(self.roots.machines, symbol);
        let containing = self
            .state_positions_for_symbol(symbol)
            .first()
            .map(|(machine_position, _)| *machine_position);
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
        let machine_position = self
            .state_positions_for_symbol(symbol)
            .into_iter()
            .find(|(_, state_position)| *state_position == 0)
            .map(|(machine_position, _)| machine_position)?;
        let machine = self.machines().at(machine_position as usize);
        Some((machine, self.machine_states(machine).at(0)))
    }

    pub fn unique_machine_by_entry_state_symbol(
        &self,
        symbol: SymbolHandle,
    ) -> Option<(&machine::Machine, &crate::source_state::state::State)> {
        let positions = self.state_positions_for_symbol(symbol);
        let mut entries = positions
            .into_iter()
            .filter(|(_, state_position)| *state_position == 0)
            .map(|(machine_position, _)| machine_position);
        let first = entries.next()?;
        let machine_position = entries.next().is_none().then_some(first)?;
        let machine = self.machines().at(machine_position as usize);
        Some((machine, self.machine_states(machine).at(0)))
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
        self.data_type_parameters
            .handles_for_symbol(symbol)
            .last()
            .copied()
    }

    pub fn first_data_type_parameter_by_symbol(
        &self,
        symbol: SymbolHandle,
    ) -> Option<&data::TypeParameter> {
        let handle = self
            .data_type_parameters
            .handles_for_symbol(symbol)
            .first()
            .copied()?;
        Some(self.data_type_parameters.get(handle))
    }

    pub fn data_definition_position_by_symbol(&self, symbol: SymbolHandle) -> Option<usize> {
        self.tables
            .data_definitions
            .first_position_for_symbol(self.roots.data_definitions, symbol)
    }

    pub fn data_definition_by_symbol(&self, symbol: SymbolHandle) -> Option<&data::DataDefinition> {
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
        let position = self
            .tables
            .data_definitions
            .unique_position_for_symbol(self.roots.data_definitions, symbol)?;
        self.data_definitions().get(position)
    }

    pub fn data_definition_positions_for_symbol(&self, symbol: SymbolHandle) -> Vec<u32> {
        self.tables
            .data_definitions
            .positions_for_symbol(self.roots.data_definitions, symbol)
    }

    pub fn data_definition_positions_for_name(&self, name: &str) -> Vec<u32> {
        self.tables
            .data_definitions
            .positions_for_name(self.roots.data_definitions, name)
    }

    fn published_constants(&self) -> Option<&PublishedConstantRows> {
        self.declaration_indexes
            .constants
            .as_deref()
            .filter(|rows| {
                rows.roots == self.roots.const_declarations
                    && rows.declarations_revision == self.tables.const_declarations.revision()
            })
    }

    pub fn const_declaration_by_symbol(&self, symbol: SymbolHandle) -> Option<&ConstDeclaration> {
        let declarations = self.const_declarations();
        if let Some(rows) = self.published_constants() {
            let index = rows.by_symbol.get_or_init(|| {
                FirstSymbolPositions::new(
                    declarations
                        .iter()
                        .enumerate()
                        .map(|(position, declaration)| (declaration.symbol, position)),
                )
            });
            return declarations.get(index.get(symbol)?);
        }
        declarations
            .iter()
            .find(|declaration| declaration.symbol == symbol)
    }

    pub fn const_declaration_for_evaluation_entry(
        &self,
        entry: SymbolHandle,
    ) -> Option<&ConstDeclaration> {
        if !entry.is_valid() {
            return None;
        }
        let declarations = self.const_declarations();
        if let Some(rows) = self.published_constants()
            && rows.machines_revision == self.tables.machines.revision()
        {
            let index = rows.by_entry.get_or_init(|| {
                FirstSymbolPositions::new(declarations.iter().enumerate().filter_map(
                    |(position, declaration)| {
                        let machine = self.tables.machines.try_get(declaration.evaluation_entry)?;
                        Some((machine.symbol, position))
                    },
                ))
            });
            return declarations.get(index.get(entry)?);
        }
        declarations.iter().find(|declaration| {
            self.tables
                .machines
                .try_get(declaration.evaluation_entry)
                .is_some_and(|machine| machine.symbol == entry)
        })
    }

    pub fn domain_position_by_symbol(&self, symbol: SymbolHandle) -> Option<usize> {
        self.tables
            .domain_definitions
            .first_position_for_symbol(self.roots.domain_definitions, symbol)
    }

    pub fn trait_position_by_symbol(&self, symbol: SymbolHandle) -> Option<usize> {
        self.tables
            .traits
            .first_position_for_symbol(self.roots.traits, symbol)
    }

    pub fn trait_signature_position(&self, symbol: SymbolHandle) -> Option<(usize, usize)> {
        use crate::source_state::spelled_declarations::roster_offset;
        let candidates = self
            .tables
            .trait_machine_signatures
            .handles_for_symbol(symbol);
        if candidates.is_empty() {
            return None;
        }
        let trait_roster = self.roots.traits;
        let live_traits = self.tables.traits.span_or_empty(trait_roster).len() as u32;
        if live_traits == 0 {
            return None;
        }
        let mut best: Option<(u32, u32)> = None;
        for &sig_handle in candidates {
            for &trait_handle in self.tables.traits.traits_owning_signature(sig_handle) {
                let Some(trait_offset) = roster_offset(trait_roster, live_traits, trait_handle)
                else {
                    continue;
                };
                let trait_def = self.tables.traits.get(trait_handle);
                let live_sigs = self
                    .tables
                    .trait_machine_signatures
                    .span_or_empty(trait_def.machines)
                    .len() as u32;
                let Some(sig_offset) = roster_offset(trait_def.machines, live_sigs, sig_handle)
                else {
                    continue;
                };
                let pair = (trait_offset, sig_offset);
                if best.is_none_or(|current| pair < current) {
                    best = Some(pair);
                }
            }
        }
        best.map(|(trait_offset, sig_offset)| (trait_offset as usize, sig_offset as usize))
    }

    pub fn domain_positions_for_symbol(&self, symbol: SymbolHandle) -> Vec<usize> {
        self.tables
            .domain_definitions
            .positions_for_symbol(self.roots.domain_definitions, symbol)
    }

    pub fn domain_positions_for_relative_spelling(&self, spelling: &str) -> Vec<usize> {
        self.tables
            .domain_definitions
            .positions_for_relative_spelling(self.roots.domain_definitions, spelling)
    }
}
