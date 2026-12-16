use crate::source_state::data::DataDefinition;
use arena::{Arena, Handle, HandleSpan, RootedArena};
use std::sync::Arc;
use symbols::SymbolHandle;

use super::flat_handle_index::{
    FlatHandleIndex, shared_index_get, shared_index_get_by_borrowed, shared_index_mut,
    shared_index_remove, shared_index_remove_by_borrowed,
};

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
            .mutate_handle(roster.start(), |definition| {
                definition.symbol = replacement;
            });
        assert_ne!(program.tables.data_definitions.revision(), revision);
        program.roots.data_definitions = HandleSpan::from_parts(roster.start(), 1);
        assert_fresh_rows(&program, &symbols, &names);
        program.roots.data_definitions = roster;
        assert_fresh_rows(&program, &symbols, &names);

        let mut snapshot = program.clone();
        snapshot
            .tables
            .data_definitions
            .mutate_handle(roster.start(), |definition| {
                definition.symbol = original;
            });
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
            .mutate_handle(roster.start(), |definition| {
                definition.symbol = original;
            });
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
        program.tables.data_definitions.replace_arena(incoming);
        assert_fresh_rows(&program, &symbols, &names);

        // Interleaving an unindexed application view forces the next root push to relocate
        // the roster span; queries must still match the relocated roster positions.
        program
            .tables
            .data_definitions
            .insert_application_view(definition(replacement, "Replacement"));
        program.push_data_definition(definition(other, "Second"));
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

use super::spelled_declarations::SpanEnvelope;

#[derive(Clone, Default)]
pub struct DataDefinitionTable {
    arena: RootedArena<DataDefinition>,
    by_symbol: Option<Arc<FlatHandleIndex<SymbolHandle, DataDefinition>>>,
    by_name: Option<Arc<FlatHandleIndex<Box<str>, DataDefinition>>>,
    by_member:
        Option<Arc<FlatHandleIndex<Handle<crate::source_state::data::DataMember>, DataDefinition>>>,
    member_envelope: Arc<SpanEnvelope>,
}

impl PartialEq for DataDefinitionTable {
    fn eq(&self, other: &Self) -> bool {
        self.arena == other.arena
    }
}

impl Eq for DataDefinitionTable {}

impl record_storage::Record for DataDefinitionTable {
    fn write(
        &self,
        writer: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        self.arena.write(writer)
    }

    fn read<Context>(
        reader: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let arena = RootedArena::<DataDefinition>::read(reader)?;
        Ok(Self::from_rooted_arena(arena))
    }
}

impl From<Arena<DataDefinition>> for DataDefinitionTable {
    fn from(arena: Arena<DataDefinition>) -> Self {
        Self::from_rooted_arena(arena.into())
    }
}

impl From<RootedArena<DataDefinition>> for DataDefinitionTable {
    fn from(arena: RootedArena<DataDefinition>) -> Self {
        Self::from_rooted_arena(arena)
    }
}

impl std::fmt::Debug for DataDefinitionTable {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.arena, formatter)
    }
}

impl std::ops::Deref for DataDefinitionTable {
    type Target = RootedArena<DataDefinition>;

    fn deref(&self) -> &Self::Target {
        &self.arena
    }
}

impl DataDefinitionTable {
    pub fn reserve(&mut self, additional: usize) {
        if additional == 0 {
            return;
        }
        self.arena.reserve(additional);
        shared_index_mut(&mut self.by_symbol).reserve(additional);
        shared_index_mut(&mut self.by_name).reserve(additional);
    }

    pub fn from_rooted_arena(arena: RootedArena<DataDefinition>) -> Self {
        let mut by_symbol = FlatHandleIndex::new();
        let mut by_name: FlatHandleIndex<Box<str>, DataDefinition> = FlatHandleIndex::new();
        if !arena.is_empty() {
            by_symbol.reserve(arena.len());
            by_name.reserve(arena.len());
        }
        let mut by_member = FlatHandleIndex::new();
        let mut member_envelope = SpanEnvelope::default();
        for (handle, definition) in arena.iter() {
            if definition.symbol.is_valid() {
                by_symbol.insert_ordered(definition.symbol, handle);
            }
            by_name.insert_ordered_borrowed(
                definition.name.as_str(),
                |text| Box::<str>::from(text),
                handle,
            );
            for member in definition.members.handles() {
                by_member.insert_ordered(member, handle);
            }
            member_envelope.record(definition.members);
        }
        Self {
            arena,
            by_symbol: (!by_symbol.is_empty()).then(|| Arc::new(by_symbol)),
            by_name: (!by_name.is_empty()).then(|| Arc::new(by_name)),
            by_member: (!by_member.is_empty()).then(|| Arc::new(by_member)),
            member_envelope: Arc::new(member_envelope),
        }
    }

    /// Store an instantiated data-application view outside the root declaration
    /// roster. Root queries filter by the roster span, so skipping index
    /// insertion avoids retaining non-root handles in the root lookup maps.
    pub fn insert_application_view(
        &mut self,
        definition: DataDefinition,
    ) -> Handle<DataDefinition> {
        self.arena.insert(definition)
    }

    pub fn project(
        &mut self,
        span: HandleSpan<DataDefinition>,
        keep: impl FnMut(&DataDefinition) -> bool,
    ) -> HandleSpan<DataDefinition> {
        let before_len = self.arena.len();
        let projected = self.arena.project(span, keep);
        if self.arena.len() > before_len {
            self.record_span(projected);
        }
        projected
    }

    pub fn append_to_span(
        &mut self,
        span: &mut HandleSpan<DataDefinition>,
        definition: DataDefinition,
    ) -> Handle<DataDefinition> {
        let before_len = self.arena.len();
        let handle = self.arena.append_to_span(span, definition);
        let added = self.arena.len().saturating_sub(before_len);
        if added == 1 {
            let (symbol, members) = {
                let row = self.arena.get(handle);
                (row.symbol, row.members)
            };
            let name = self.arena.get(handle).name.as_str();
            if symbol.is_valid() {
                shared_index_mut(&mut self.by_symbol).insert_ordered(symbol, handle);
            }
            shared_index_mut(&mut self.by_name).insert_ordered_borrowed(
                name,
                |text| Box::<str>::from(text),
                handle,
            );
            if !members.is_empty() {
                let by_member = shared_index_mut(&mut self.by_member);
                for member in members.handles() {
                    by_member.insert_ordered(member, handle);
                }
                Arc::make_mut(&mut self.member_envelope).record(members);
            }
        } else if added > 1 {
            self.record_span(*span);
        }
        handle
    }

    pub fn mutate_handle<R>(
        &mut self,
        handle: Handle<DataDefinition>,
        edit: impl FnOnce(&mut DataDefinition) -> R,
    ) -> R {
        let (old_symbol, old_name, old_members) = {
            let row = self.arena.get(handle);
            (row.symbol, row.name.clone(), row.members)
        };
        let result = edit(self.arena.get_mut(handle));
        let (new_symbol, new_members) = {
            let row = self.arena.get(handle);
            (row.symbol, row.members)
        };
        let new_name = self.arena.get(handle).name.as_str();
        if old_symbol != new_symbol {
            if old_symbol.is_valid() {
                shared_index_remove(&mut self.by_symbol, &old_symbol, handle);
            }
            if new_symbol.is_valid() {
                shared_index_mut(&mut self.by_symbol).insert_ordered(new_symbol, handle);
            }
        }
        if old_name.as_str() != new_name {
            shared_index_remove_by_borrowed(&mut self.by_name, old_name.as_str(), handle);
            shared_index_mut(&mut self.by_name).insert_ordered_borrowed(
                new_name,
                |text| Box::<str>::from(text),
                handle,
            );
        }
        if old_members != new_members {
            for member in old_members.handles() {
                shared_index_remove(&mut self.by_member, &member, handle);
            }
            if !new_members.is_empty() {
                let by_member = shared_index_mut(&mut self.by_member);
                for member in new_members.handles() {
                    by_member.insert_ordered(member, handle);
                }
            }
            let envelope = Arc::make_mut(&mut self.member_envelope);
            envelope.unrecord(old_members);
            envelope.record(new_members);
        }
        result
    }

    pub fn replace_arena(&mut self, arena: impl Into<RootedArena<DataDefinition>>) {
        *self = Self::from_rooted_arena(arena.into());
    }

    pub(crate) fn handles_for_symbol(&self, symbol: SymbolHandle) -> &[Handle<DataDefinition>] {
        if !symbol.is_valid() {
            return &[];
        }
        shared_index_get(&self.by_symbol, &symbol)
    }

    pub(crate) fn first_position_for_symbol(
        &self,
        roster: HandleSpan<DataDefinition>,
        symbol: SymbolHandle,
    ) -> Option<usize> {
        if !symbol.is_valid() {
            return None;
        }
        let live_len = self.arena.span_or_empty(roster).len() as u32;
        if live_len == 0 {
            return None;
        }
        shared_index_get(&self.by_symbol, &symbol)
            .iter()
            .find_map(|&handle| roster_offset(roster, live_len, handle))
            .map(|position| position as usize)
    }

    pub(crate) fn unique_position_for_symbol(
        &self,
        roster: HandleSpan<DataDefinition>,
        symbol: SymbolHandle,
    ) -> Option<usize> {
        if !symbol.is_valid() {
            return None;
        }
        let live_len = self.arena.span_or_empty(roster).len() as u32;
        if live_len == 0 {
            return None;
        }
        let mut matches = shared_index_get(&self.by_symbol, &symbol)
            .iter()
            .filter_map(|&handle| roster_offset(roster, live_len, handle));
        let first = matches.next()?;
        matches.next().is_none().then_some(first as usize)
    }

    #[cfg(test)]
    pub(crate) fn positions_for_symbol(
        &self,
        roster: HandleSpan<DataDefinition>,
        symbol: SymbolHandle,
    ) -> Vec<u32> {
        if !symbol.is_valid() {
            return Vec::new();
        }
        let live_len = self.arena.span_or_empty(roster).len() as u32;
        if live_len == 0 {
            return Vec::new();
        }
        shared_index_get(&self.by_symbol, &symbol)
            .iter()
            .filter_map(|&handle| roster_offset(roster, live_len, handle))
            .collect()
    }

    pub(crate) fn first_position_for_name(
        &self,
        roster: HandleSpan<DataDefinition>,
        name: &str,
    ) -> Option<usize> {
        let live_len = self.arena.span_or_empty(roster).len() as u32;
        if live_len == 0 {
            return None;
        }
        shared_index_get_by_borrowed(&self.by_name, name)
            .iter()
            .find_map(|&handle| roster_offset(roster, live_len, handle))
            .map(|position| position as usize)
    }

    pub(crate) fn positions_for_name(
        &self,
        roster: HandleSpan<DataDefinition>,
        name: &str,
    ) -> Vec<u32> {
        let live_len = self.arena.span_or_empty(roster).len() as u32;
        if live_len == 0 {
            return Vec::new();
        }
        shared_index_get_by_borrowed(&self.by_name, name)
            .iter()
            .filter_map(|&handle| roster_offset(roster, live_len, handle))
            .collect()
    }

    pub(crate) fn data_definitions_owning_member(
        &self,
        member: Handle<crate::source_state::data::DataMember>,
    ) -> &[Handle<DataDefinition>] {
        shared_index_get(&self.by_member, &member)
    }

    pub(crate) fn member_spans_valid_in(
        &self,
        members: &RootedArena<crate::source_state::data::DataMember>,
    ) -> bool {
        self.member_envelope.all_valid_in(members)
    }

    fn record_span(&mut self, span: HandleSpan<DataDefinition>) {
        if span.is_empty() {
            return;
        }
        let by_name = shared_index_mut(&mut self.by_name);
        let envelope = Arc::make_mut(&mut self.member_envelope);
        for (offset, definition) in self.arena.span_or_empty(span).iter().enumerate() {
            let handle = span.handle_at(offset as u32);
            if definition.symbol.is_valid() {
                shared_index_mut(&mut self.by_symbol).insert_ordered(definition.symbol, handle);
            }
            by_name.insert_ordered_borrowed(
                definition.name.as_str(),
                |text| Box::<str>::from(text),
                handle,
            );
            if !definition.members.is_empty() {
                let by_member = shared_index_mut(&mut self.by_member);
                for member in definition.members.handles() {
                    by_member.insert_ordered(member, handle);
                }
            }
            envelope.record(definition.members);
        }
    }
}

use crate::source_state::data::{DataField, DataMember};
use std::ops::{Deref, DerefMut};

#[derive(Clone, Copy, PartialEq, Eq)]
enum MemberIndexKey {
    Field(SymbolHandle),
    Variant {
        symbol: SymbolHandle,
        payload: HandleSpan<DataField>,
    },
}

impl MemberIndexKey {
    fn from_member(member: &DataMember) -> Self {
        match member {
            DataMember::Field(field) => Self::Field(field.symbol),
            DataMember::Variant(variant) => Self::Variant {
                symbol: variant.symbol,
                payload: variant.payload,
            },
        }
    }
}

#[derive(Clone, Default)]
pub struct DataMemberTable {
    arena: RootedArena<DataMember>,
    field_by_symbol: Option<Arc<FlatHandleIndex<SymbolHandle, DataMember>>>,
    variant_by_symbol: Option<Arc<FlatHandleIndex<SymbolHandle, DataMember>>>,
    by_payload: Option<Arc<FlatHandleIndex<Handle<DataField>, DataMember>>>,
    payload_envelope: Arc<SpanEnvelope>,
}

impl PartialEq for DataMemberTable {
    fn eq(&self, other: &Self) -> bool {
        self.arena == other.arena
    }
}

impl Eq for DataMemberTable {}

impl record_storage::Record for DataMemberTable {
    fn write(
        &self,
        writer: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        self.arena.write(writer)
    }

    fn read<Context>(
        reader: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let arena = RootedArena::<DataMember>::read(reader)?;
        Ok(Self::from_rooted_arena(arena))
    }
}

impl From<Arena<DataMember>> for DataMemberTable {
    fn from(arena: Arena<DataMember>) -> Self {
        Self::from_rooted_arena(arena.into())
    }
}

impl From<RootedArena<DataMember>> for DataMemberTable {
    fn from(arena: RootedArena<DataMember>) -> Self {
        Self::from_rooted_arena(arena)
    }
}

impl std::fmt::Debug for DataMemberTable {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.arena, formatter)
    }
}

impl Deref for DataMemberTable {
    type Target = RootedArena<DataMember>;

    fn deref(&self) -> &Self::Target {
        &self.arena
    }
}

/// Mutable handle guard for a row in [`DataMemberTable`]. Reindexes member
/// symbols and variant payload spans on drop only if they changed.
pub struct DataMemberMut<'a> {
    table: &'a mut DataMemberTable,
    handle: Handle<DataMember>,
    old_key: MemberIndexKey,
}

impl Deref for DataMemberMut<'_> {
    type Target = DataMember;

    fn deref(&self) -> &Self::Target {
        self.table.arena.get(self.handle)
    }
}

impl DerefMut for DataMemberMut<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.table.arena.get_mut(self.handle)
    }
}

impl Drop for DataMemberMut<'_> {
    fn drop(&mut self) {
        let new_key = MemberIndexKey::from_member(self.table.arena.get(self.handle));
        if self.old_key != new_key {
            self.table
                .reindex_member_change(self.handle, self.old_key, new_key);
        }
    }
}

impl DataMemberTable {
    pub fn reserve(&mut self, additional: usize) {
        if additional == 0 {
            return;
        }
        self.arena.reserve(additional);
        shared_index_mut(&mut self.field_by_symbol).reserve(additional);
        shared_index_mut(&mut self.variant_by_symbol).reserve(additional);
    }

    pub fn from_rooted_arena(arena: RootedArena<DataMember>) -> Self {
        let mut field_by_symbol = FlatHandleIndex::new();
        let mut variant_by_symbol = FlatHandleIndex::new();
        let mut by_payload = FlatHandleIndex::new();
        let mut payload_envelope = SpanEnvelope::default();
        for (handle, member) in arena.iter() {
            match member {
                DataMember::Field(field) => {
                    field_by_symbol.insert_ordered(field.symbol, handle);
                }
                DataMember::Variant(variant) => {
                    variant_by_symbol.insert_ordered(variant.symbol, handle);
                    for payload in variant.payload.handles() {
                        by_payload.insert_ordered(payload, handle);
                    }
                    payload_envelope.record(variant.payload);
                }
            }
        }
        Self {
            arena,
            field_by_symbol: (!field_by_symbol.is_empty()).then(|| Arc::new(field_by_symbol)),
            variant_by_symbol: (!variant_by_symbol.is_empty()).then(|| Arc::new(variant_by_symbol)),
            by_payload: (!by_payload.is_empty()).then(|| Arc::new(by_payload)),
            payload_envelope: Arc::new(payload_envelope),
        }
    }

    pub fn insert(&mut self, member: DataMember) -> Handle<DataMember> {
        let key = MemberIndexKey::from_member(&member);
        let handle = self.arena.insert(member);
        self.record_key(handle, key);
        handle
    }

    pub fn insert_many(
        &mut self,
        values: impl IntoIterator<Item = DataMember>,
    ) -> HandleSpan<DataMember> {
        let span = self.arena.insert_many(values);
        self.record_span(span);
        span
    }

    pub fn append_to_span(
        &mut self,
        span: &mut HandleSpan<DataMember>,
        member: DataMember,
    ) -> Handle<DataMember> {
        let before_len = self.arena.len();
        let key = MemberIndexKey::from_member(&member);
        let handle = self.arena.append_to_span(span, member);
        let added = self.arena.len().saturating_sub(before_len);
        if added == 1 {
            self.record_key(handle, key);
        } else if added > 1 {
            self.record_span(*span);
        }
        handle
    }

    pub fn project(
        &mut self,
        span: HandleSpan<DataMember>,
        keep: impl FnMut(&DataMember) -> bool,
    ) -> HandleSpan<DataMember> {
        let before_len = self.arena.len();
        let projected = self.arena.project(span, keep);
        if self.arena.len() > before_len {
            self.record_span(projected);
        }
        projected
    }

    pub fn get_mut(&mut self, handle: Handle<DataMember>) -> DataMemberMut<'_> {
        let old_key = MemberIndexKey::from_member(self.arena.get(handle));
        DataMemberMut {
            table: self,
            handle,
            old_key,
        }
    }

    pub fn set(&mut self, handle: Handle<DataMember>, member: DataMember) {
        let old_key = MemberIndexKey::from_member(self.arena.get(handle));
        let new_key = MemberIndexKey::from_member(&member);
        self.arena.set(handle, member);
        if old_key != new_key {
            self.reindex_member_change(handle, old_key, new_key);
        }
    }

    pub fn free(&mut self, handle: Handle<DataMember>) -> bool {
        if !self.arena.is_valid(handle) {
            return false;
        }
        let old_key = MemberIndexKey::from_member(self.arena.get(handle));
        let freed = self.arena.free(handle);
        if freed {
            self.unrecord_key(handle, old_key);
        }
        freed
    }

    pub fn replace_arena(&mut self, arena: impl Into<RootedArena<DataMember>>) {
        *self = Self::from_rooted_arena(arena.into());
    }

    pub(crate) fn field_handles_for_symbol(&self, symbol: SymbolHandle) -> &[Handle<DataMember>] {
        shared_index_get(&self.field_by_symbol, &symbol)
    }

    pub(crate) fn variant_handles_for_symbol(&self, symbol: SymbolHandle) -> &[Handle<DataMember>] {
        shared_index_get(&self.variant_by_symbol, &symbol)
    }

    pub(crate) fn variants_owning_payload(
        &self,
        payload: Handle<DataField>,
    ) -> &[Handle<DataMember>] {
        shared_index_get(&self.by_payload, &payload)
    }

    pub(crate) fn payload_spans_valid_in(&self, payloads: &RootedArena<DataField>) -> bool {
        self.payload_envelope.all_valid_in(payloads)
    }

    fn record_key(&mut self, handle: Handle<DataMember>, key: MemberIndexKey) {
        match key {
            MemberIndexKey::Field(symbol) => {
                shared_index_mut(&mut self.field_by_symbol).insert_ordered(symbol, handle);
            }
            MemberIndexKey::Variant { symbol, payload } => {
                shared_index_mut(&mut self.variant_by_symbol).insert_ordered(symbol, handle);
                if !payload.is_empty() {
                    let by_payload = shared_index_mut(&mut self.by_payload);
                    for field in payload.handles() {
                        by_payload.insert_ordered(field, handle);
                    }
                    Arc::make_mut(&mut self.payload_envelope).record(payload);
                }
            }
        }
    }

    fn unrecord_key(&mut self, handle: Handle<DataMember>, key: MemberIndexKey) {
        match key {
            MemberIndexKey::Field(symbol) => {
                shared_index_remove(&mut self.field_by_symbol, &symbol, handle);
            }
            MemberIndexKey::Variant { symbol, payload } => {
                shared_index_remove(&mut self.variant_by_symbol, &symbol, handle);
                if !payload.is_empty() {
                    for field in payload.handles() {
                        shared_index_remove(&mut self.by_payload, &field, handle);
                    }
                    Arc::make_mut(&mut self.payload_envelope).unrecord(payload);
                }
            }
        }
    }

    fn reindex_member_change(
        &mut self,
        handle: Handle<DataMember>,
        old_key: MemberIndexKey,
        new_key: MemberIndexKey,
    ) {
        match (old_key, new_key) {
            (
                MemberIndexKey::Variant {
                    symbol: old_symbol,
                    payload: old_payload,
                },
                MemberIndexKey::Variant {
                    symbol: new_symbol,
                    payload: new_payload,
                },
            ) => {
                if old_symbol != new_symbol {
                    shared_index_remove(&mut self.variant_by_symbol, &old_symbol, handle);
                    shared_index_mut(&mut self.variant_by_symbol)
                        .insert_ordered(new_symbol, handle);
                }
                if old_payload != new_payload {
                    for field in old_payload.handles() {
                        shared_index_remove(&mut self.by_payload, &field, handle);
                    }
                    if !new_payload.is_empty() {
                        let by_payload = shared_index_mut(&mut self.by_payload);
                        for field in new_payload.handles() {
                            by_payload.insert_ordered(field, handle);
                        }
                    }
                    let envelope = Arc::make_mut(&mut self.payload_envelope);
                    envelope.unrecord(old_payload);
                    envelope.record(new_payload);
                }
            }
            _ => {
                self.unrecord_key(handle, old_key);
                self.record_key(handle, new_key);
            }
        }
    }

    fn record_span(&mut self, span: HandleSpan<DataMember>) {
        if span.is_empty() {
            return;
        }
        let envelope = Arc::make_mut(&mut self.payload_envelope);
        for (offset, member) in self.arena.span_or_empty(span).iter().enumerate() {
            let handle = span.handle_at(offset as u32);
            match member {
                DataMember::Field(field) => {
                    shared_index_mut(&mut self.field_by_symbol)
                        .insert_ordered(field.symbol, handle);
                }
                DataMember::Variant(variant) => {
                    shared_index_mut(&mut self.variant_by_symbol)
                        .insert_ordered(variant.symbol, handle);
                    if !variant.payload.is_empty() {
                        let by_payload = shared_index_mut(&mut self.by_payload);
                        for field in variant.payload.handles() {
                            by_payload.insert_ordered(field, handle);
                        }
                    }
                    envelope.record(variant.payload);
                }
            }
        }
    }
}

#[derive(Clone, Default)]
pub struct DataPayloadFieldTable {
    arena: RootedArena<DataField>,
    by_symbol: Option<Arc<FlatHandleIndex<SymbolHandle, DataField>>>,
}

impl PartialEq for DataPayloadFieldTable {
    fn eq(&self, other: &Self) -> bool {
        self.arena == other.arena
    }
}

impl Eq for DataPayloadFieldTable {}

impl record_storage::Record for DataPayloadFieldTable {
    fn write(
        &self,
        writer: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        self.arena.write(writer)
    }

    fn read<Context>(
        reader: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let arena = RootedArena::<DataField>::read(reader)?;
        Ok(Self::from_rooted_arena(arena))
    }
}

impl From<Arena<DataField>> for DataPayloadFieldTable {
    fn from(arena: Arena<DataField>) -> Self {
        Self::from_rooted_arena(arena.into())
    }
}

impl From<RootedArena<DataField>> for DataPayloadFieldTable {
    fn from(arena: RootedArena<DataField>) -> Self {
        Self::from_rooted_arena(arena)
    }
}

impl std::fmt::Debug for DataPayloadFieldTable {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.arena, formatter)
    }
}

impl Deref for DataPayloadFieldTable {
    type Target = RootedArena<DataField>;

    fn deref(&self) -> &Self::Target {
        &self.arena
    }
}

/// Mutable handle guard for a row in [`DataPayloadFieldTable`]. Reindexes
/// `by_symbol` on drop only if the field's `symbol` changed.
pub struct DataPayloadFieldMut<'a> {
    table: &'a mut DataPayloadFieldTable,
    handle: Handle<DataField>,
    old_symbol: SymbolHandle,
}

impl Deref for DataPayloadFieldMut<'_> {
    type Target = DataField;

    fn deref(&self) -> &Self::Target {
        self.table.arena.get(self.handle)
    }
}

impl DerefMut for DataPayloadFieldMut<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.table.arena.get_mut(self.handle)
    }
}

impl Drop for DataPayloadFieldMut<'_> {
    fn drop(&mut self) {
        let new_symbol = self.table.arena.get(self.handle).symbol;
        if self.old_symbol != new_symbol {
            self.table
                .reindex_symbol_change(self.handle, self.old_symbol, new_symbol);
        }
    }
}

impl DataPayloadFieldTable {
    pub fn reserve(&mut self, additional: usize) {
        if additional == 0 {
            return;
        }
        self.arena.reserve(additional);
        shared_index_mut(&mut self.by_symbol).reserve(additional);
    }

    pub fn from_rooted_arena(arena: RootedArena<DataField>) -> Self {
        let mut by_symbol = FlatHandleIndex::new();
        if !arena.is_empty() {
            by_symbol.reserve(arena.len());
        }
        for (handle, field) in arena.iter() {
            by_symbol.insert_ordered(field.symbol, handle);
        }
        Self {
            arena,
            by_symbol: (!by_symbol.is_empty()).then(|| Arc::new(by_symbol)),
        }
    }

    pub fn insert(&mut self, field: DataField) -> Handle<DataField> {
        let symbol = field.symbol;
        let handle = self.arena.insert(field);
        shared_index_mut(&mut self.by_symbol).insert_ordered(symbol, handle);
        handle
    }

    pub fn insert_many(
        &mut self,
        values: impl IntoIterator<Item = DataField>,
    ) -> HandleSpan<DataField> {
        let span = self.arena.insert_many(values);
        self.record_span(span);
        span
    }

    pub fn append_to_span(
        &mut self,
        span: &mut HandleSpan<DataField>,
        field: DataField,
    ) -> Handle<DataField> {
        let before_len = self.arena.len();
        let handle = self.arena.append_to_span(span, field);
        let added = self.arena.len().saturating_sub(before_len);
        if added == 1 {
            let symbol = self.arena.get(handle).symbol;
            shared_index_mut(&mut self.by_symbol).insert_ordered(symbol, handle);
        } else if added > 1 {
            self.record_span(*span);
        }
        handle
    }

    pub fn project(
        &mut self,
        span: HandleSpan<DataField>,
        keep: impl FnMut(&DataField) -> bool,
    ) -> HandleSpan<DataField> {
        let before_len = self.arena.len();
        let projected = self.arena.project(span, keep);
        if self.arena.len() > before_len {
            self.record_span(projected);
        }
        projected
    }

    pub fn get_mut(&mut self, handle: Handle<DataField>) -> DataPayloadFieldMut<'_> {
        let old_symbol = self.arena.get(handle).symbol;
        DataPayloadFieldMut {
            table: self,
            handle,
            old_symbol,
        }
    }

    pub fn set(&mut self, handle: Handle<DataField>, field: DataField) {
        let old_symbol = self.arena.get(handle).symbol;
        let new_symbol = field.symbol;
        self.arena.set(handle, field);
        if old_symbol != new_symbol {
            self.reindex_symbol_change(handle, old_symbol, new_symbol);
        }
    }

    pub fn free(&mut self, handle: Handle<DataField>) -> bool {
        if !self.arena.is_valid(handle) {
            return false;
        }
        let old_symbol = self.arena.get(handle).symbol;
        let freed = self.arena.free(handle);
        if freed {
            shared_index_remove(&mut self.by_symbol, &old_symbol, handle);
        }
        freed
    }

    pub fn replace_arena(&mut self, arena: impl Into<RootedArena<DataField>>) {
        *self = Self::from_rooted_arena(arena.into());
    }

    pub(crate) fn handles_for_symbol(&self, symbol: SymbolHandle) -> &[Handle<DataField>] {
        shared_index_get(&self.by_symbol, &symbol)
    }

    fn reindex_symbol_change(
        &mut self,
        handle: Handle<DataField>,
        old_symbol: SymbolHandle,
        new_symbol: SymbolHandle,
    ) {
        shared_index_remove(&mut self.by_symbol, &old_symbol, handle);
        shared_index_mut(&mut self.by_symbol).insert_ordered(new_symbol, handle);
    }

    fn record_span(&mut self, span: HandleSpan<DataField>) {
        if span.is_empty() {
            return;
        }
        let map = shared_index_mut(&mut self.by_symbol);
        for (offset, field) in self.arena.span_or_empty(span).iter().enumerate() {
            map.insert_ordered(field.symbol, span.handle_at(offset as u32));
        }
    }
}

use super::spelled_declarations::roster_offset;
