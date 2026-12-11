use crate::source_state::data::DataDefinition;
use arena::{Arena, Handle, HandleKeyMap, HandleSpan, RootedArena};
use std::sync::Arc;
use symbols::SymbolHandle;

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
    by_symbol: Arc<HandleKeyMap<SymbolHandle, Vec<Handle<DataDefinition>>>>,
    by_name: Arc<HandleKeyMap<Box<str>, Vec<Handle<DataDefinition>>>>,
    by_member: Arc<
        HandleKeyMap<Handle<crate::source_state::data::DataMember>, Vec<Handle<DataDefinition>>>,
    >,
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
        Arc::make_mut(&mut self.by_symbol).reserve(additional);
        Arc::make_mut(&mut self.by_name).reserve(additional);
    }

    pub fn from_rooted_arena(arena: RootedArena<DataDefinition>) -> Self {
        let mut by_symbol: HandleKeyMap<SymbolHandle, Vec<Handle<DataDefinition>>> =
            HandleKeyMap::default();
        let mut by_name: HandleKeyMap<Box<str>, Vec<Handle<DataDefinition>>> =
            HandleKeyMap::default();
        if !arena.is_empty() {
            by_symbol.reserve(arena.len());
            by_name.reserve(arena.len());
        }
        let mut by_member: HandleKeyMap<
            Handle<crate::source_state::data::DataMember>,
            Vec<Handle<DataDefinition>>,
        > = HandleKeyMap::default();
        let mut member_envelope = SpanEnvelope::default();
        for (handle, definition) in arena.iter() {
            if definition.symbol.is_valid() {
                by_symbol.entry(definition.symbol).or_default().push(handle);
            }
            let name = definition.name.as_str();
            if let Some(rows) = by_name.get_mut(name) {
                rows.push(handle);
            } else {
                by_name.insert(name.into(), vec![handle]);
            }
            for member in definition.members.handles() {
                by_member.entry(member).or_default().push(handle);
            }
            member_envelope.record(definition.members);
        }
        Self {
            arena,
            by_symbol: Arc::new(by_symbol),
            by_name: Arc::new(by_name),
            by_member: Arc::new(by_member),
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
                let rows = Arc::make_mut(&mut self.by_symbol)
                    .entry(symbol)
                    .or_default();
                insert_handle_ordered(rows, handle);
            }
            let by_name = Arc::make_mut(&mut self.by_name);
            if let Some(rows) = by_name.get_mut(name) {
                insert_handle_ordered(rows, handle);
            } else {
                by_name.insert(name.into(), vec![handle]);
            }
            if !members.is_empty() {
                let by_member = Arc::make_mut(&mut self.by_member);
                for member in members.handles() {
                    insert_handle_ordered(by_member.entry(member).or_default(), handle);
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
            let map = Arc::make_mut(&mut self.by_symbol);
            if old_symbol.is_valid()
                && let Some(rows) = map.get_mut(&old_symbol)
            {
                remove_handle_ordered(rows, handle);
                if rows.is_empty() {
                    map.remove(&old_symbol);
                }
            }
            if new_symbol.is_valid() {
                insert_handle_ordered(map.entry(new_symbol).or_default(), handle);
            }
        }
        if old_name.as_str() != new_name {
            let map = Arc::make_mut(&mut self.by_name);
            if let Some(rows) = map.get_mut(old_name.as_str()) {
                remove_handle_ordered(rows, handle);
                if rows.is_empty() {
                    map.remove(old_name.as_str());
                }
            }
            if let Some(rows) = map.get_mut(new_name) {
                insert_handle_ordered(rows, handle);
            } else {
                map.insert(new_name.into(), vec![handle]);
            }
        }
        if old_members != new_members {
            let map = Arc::make_mut(&mut self.by_member);
            for member in old_members.handles() {
                if let Some(rows) = map.get_mut(&member) {
                    remove_handle_ordered(rows, handle);
                    if rows.is_empty() {
                        map.remove(&member);
                    }
                }
            }
            for member in new_members.handles() {
                insert_handle_ordered(map.entry(member).or_default(), handle);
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
        self.by_symbol
            .get(&symbol)?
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
        let mut matches = self
            .by_symbol
            .get(&symbol)?
            .iter()
            .filter_map(|&handle| roster_offset(roster, live_len, handle));
        let first = matches.next()?;
        matches.next().is_none().then_some(first as usize)
    }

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
        self.by_symbol
            .get(&symbol)
            .map(|handles| {
                handles
                    .iter()
                    .filter_map(|&handle| roster_offset(roster, live_len, handle))
                    .collect()
            })
            .unwrap_or_default()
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
        self.by_name
            .get(name)?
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
        self.by_name
            .get(name)
            .map(|handles| {
                handles
                    .iter()
                    .filter_map(|&handle| roster_offset(roster, live_len, handle))
                    .collect()
            })
            .unwrap_or_default()
    }

    pub(crate) fn data_definitions_owning_member(
        &self,
        member: Handle<crate::source_state::data::DataMember>,
    ) -> &[Handle<DataDefinition>] {
        self.by_member
            .get(&member)
            .map(Vec::as_slice)
            .unwrap_or(&[])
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
        let by_symbol = Arc::make_mut(&mut self.by_symbol);
        let by_name = Arc::make_mut(&mut self.by_name);
        let by_member = Arc::make_mut(&mut self.by_member);
        let envelope = Arc::make_mut(&mut self.member_envelope);
        for (offset, definition) in self.arena.span_or_empty(span).iter().enumerate() {
            let handle = span.handle_at(offset as u32);
            if definition.symbol.is_valid() {
                insert_handle_ordered(by_symbol.entry(definition.symbol).or_default(), handle);
            }
            let name = definition.name.as_str();
            if let Some(rows) = by_name.get_mut(name) {
                insert_handle_ordered(rows, handle);
            } else {
                by_name.insert(name.into(), vec![handle]);
            }
            for member in definition.members.handles() {
                insert_handle_ordered(by_member.entry(member).or_default(), handle);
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
    field_by_symbol: Arc<HandleKeyMap<SymbolHandle, Vec<Handle<DataMember>>>>,
    variant_by_symbol: Arc<HandleKeyMap<SymbolHandle, Vec<Handle<DataMember>>>>,
    by_payload: Arc<HandleKeyMap<Handle<DataField>, Vec<Handle<DataMember>>>>,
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
        Arc::make_mut(&mut self.field_by_symbol).reserve(additional);
        Arc::make_mut(&mut self.variant_by_symbol).reserve(additional);
    }

    pub fn from_rooted_arena(arena: RootedArena<DataMember>) -> Self {
        let mut field_by_symbol: HandleKeyMap<SymbolHandle, Vec<Handle<DataMember>>> =
            HandleKeyMap::default();
        let mut variant_by_symbol: HandleKeyMap<SymbolHandle, Vec<Handle<DataMember>>> =
            HandleKeyMap::default();
        let mut by_payload: HandleKeyMap<Handle<DataField>, Vec<Handle<DataMember>>> =
            HandleKeyMap::default();
        let mut payload_envelope = SpanEnvelope::default();
        for (handle, member) in arena.iter() {
            match member {
                DataMember::Field(field) => {
                    field_by_symbol
                        .entry(field.symbol)
                        .or_default()
                        .push(handle);
                }
                DataMember::Variant(variant) => {
                    variant_by_symbol
                        .entry(variant.symbol)
                        .or_default()
                        .push(handle);
                    for payload in variant.payload.handles() {
                        by_payload.entry(payload).or_default().push(handle);
                    }
                    payload_envelope.record(variant.payload);
                }
            }
        }
        Self {
            arena,
            field_by_symbol: Arc::new(field_by_symbol),
            variant_by_symbol: Arc::new(variant_by_symbol),
            by_payload: Arc::new(by_payload),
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
        self.field_by_symbol
            .get(&symbol)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    pub(crate) fn variant_handles_for_symbol(&self, symbol: SymbolHandle) -> &[Handle<DataMember>] {
        self.variant_by_symbol
            .get(&symbol)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    pub(crate) fn variants_owning_payload(
        &self,
        payload: Handle<DataField>,
    ) -> &[Handle<DataMember>] {
        self.by_payload
            .get(&payload)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    pub(crate) fn payload_spans_valid_in(&self, payloads: &RootedArena<DataField>) -> bool {
        self.payload_envelope.all_valid_in(payloads)
    }

    fn record_key(&mut self, handle: Handle<DataMember>, key: MemberIndexKey) {
        match key {
            MemberIndexKey::Field(symbol) => {
                insert_handle_ordered(
                    Arc::make_mut(&mut self.field_by_symbol)
                        .entry(symbol)
                        .or_default(),
                    handle,
                );
            }
            MemberIndexKey::Variant { symbol, payload } => {
                insert_handle_ordered(
                    Arc::make_mut(&mut self.variant_by_symbol)
                        .entry(symbol)
                        .or_default(),
                    handle,
                );
                if !payload.is_empty() {
                    let by_payload = Arc::make_mut(&mut self.by_payload);
                    for field in payload.handles() {
                        insert_handle_ordered(by_payload.entry(field).or_default(), handle);
                    }
                    Arc::make_mut(&mut self.payload_envelope).record(payload);
                }
            }
        }
    }

    fn unrecord_key(&mut self, handle: Handle<DataMember>, key: MemberIndexKey) {
        match key {
            MemberIndexKey::Field(symbol) => {
                let map = Arc::make_mut(&mut self.field_by_symbol);
                if let Some(rows) = map.get_mut(&symbol) {
                    remove_handle_ordered(rows, handle);
                    if rows.is_empty() {
                        map.remove(&symbol);
                    }
                }
            }
            MemberIndexKey::Variant { symbol, payload } => {
                let map = Arc::make_mut(&mut self.variant_by_symbol);
                if let Some(rows) = map.get_mut(&symbol) {
                    remove_handle_ordered(rows, handle);
                    if rows.is_empty() {
                        map.remove(&symbol);
                    }
                }
                if !payload.is_empty() {
                    let by_payload = Arc::make_mut(&mut self.by_payload);
                    for field in payload.handles() {
                        if let Some(rows) = by_payload.get_mut(&field) {
                            remove_handle_ordered(rows, handle);
                            if rows.is_empty() {
                                by_payload.remove(&field);
                            }
                        }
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
                    let map = Arc::make_mut(&mut self.variant_by_symbol);
                    if let Some(rows) = map.get_mut(&old_symbol) {
                        remove_handle_ordered(rows, handle);
                        if rows.is_empty() {
                            map.remove(&old_symbol);
                        }
                    }
                    insert_handle_ordered(map.entry(new_symbol).or_default(), handle);
                }
                if old_payload != new_payload {
                    let by_payload = Arc::make_mut(&mut self.by_payload);
                    for field in old_payload.handles() {
                        if let Some(rows) = by_payload.get_mut(&field) {
                            remove_handle_ordered(rows, handle);
                            if rows.is_empty() {
                                by_payload.remove(&field);
                            }
                        }
                    }
                    for field in new_payload.handles() {
                        insert_handle_ordered(by_payload.entry(field).or_default(), handle);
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
        let field_by_symbol = Arc::make_mut(&mut self.field_by_symbol);
        let variant_by_symbol = Arc::make_mut(&mut self.variant_by_symbol);
        let by_payload = Arc::make_mut(&mut self.by_payload);
        let envelope = Arc::make_mut(&mut self.payload_envelope);
        for (offset, member) in self.arena.span_or_empty(span).iter().enumerate() {
            let handle = span.handle_at(offset as u32);
            match member {
                DataMember::Field(field) => {
                    insert_handle_ordered(field_by_symbol.entry(field.symbol).or_default(), handle);
                }
                DataMember::Variant(variant) => {
                    insert_handle_ordered(
                        variant_by_symbol.entry(variant.symbol).or_default(),
                        handle,
                    );
                    for field in variant.payload.handles() {
                        insert_handle_ordered(by_payload.entry(field).or_default(), handle);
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
    by_symbol: Arc<HandleKeyMap<SymbolHandle, Vec<Handle<DataField>>>>,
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
        Arc::make_mut(&mut self.by_symbol).reserve(additional);
    }

    pub fn from_rooted_arena(arena: RootedArena<DataField>) -> Self {
        let mut by_symbol: HandleKeyMap<SymbolHandle, Vec<Handle<DataField>>> =
            HandleKeyMap::default();
        if !arena.is_empty() {
            by_symbol.reserve(arena.len());
        }
        for (handle, field) in arena.iter() {
            by_symbol.entry(field.symbol).or_default().push(handle);
        }
        Self {
            arena,
            by_symbol: Arc::new(by_symbol),
        }
    }

    pub fn insert(&mut self, field: DataField) -> Handle<DataField> {
        let symbol = field.symbol;
        let handle = self.arena.insert(field);
        insert_handle_ordered(
            Arc::make_mut(&mut self.by_symbol)
                .entry(symbol)
                .or_default(),
            handle,
        );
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
            insert_handle_ordered(
                Arc::make_mut(&mut self.by_symbol)
                    .entry(symbol)
                    .or_default(),
                handle,
            );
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
            let map = Arc::make_mut(&mut self.by_symbol);
            if let Some(rows) = map.get_mut(&old_symbol) {
                remove_handle_ordered(rows, handle);
                if rows.is_empty() {
                    map.remove(&old_symbol);
                }
            }
        }
        freed
    }

    pub fn replace_arena(&mut self, arena: impl Into<RootedArena<DataField>>) {
        *self = Self::from_rooted_arena(arena.into());
    }

    pub(crate) fn handles_for_symbol(&self, symbol: SymbolHandle) -> &[Handle<DataField>] {
        self.by_symbol
            .get(&symbol)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    fn reindex_symbol_change(
        &mut self,
        handle: Handle<DataField>,
        old_symbol: SymbolHandle,
        new_symbol: SymbolHandle,
    ) {
        let map = Arc::make_mut(&mut self.by_symbol);
        if let Some(rows) = map.get_mut(&old_symbol) {
            remove_handle_ordered(rows, handle);
            if rows.is_empty() {
                map.remove(&old_symbol);
            }
        }
        insert_handle_ordered(map.entry(new_symbol).or_default(), handle);
    }

    fn record_span(&mut self, span: HandleSpan<DataField>) {
        if span.is_empty() {
            return;
        }
        let map = Arc::make_mut(&mut self.by_symbol);
        for (offset, field) in self.arena.span_or_empty(span).iter().enumerate() {
            insert_handle_ordered(
                map.entry(field.symbol).or_default(),
                span.handle_at(offset as u32),
            );
        }
    }
}

use super::spelled_declarations::{insert_handle_ordered, remove_handle_ordered, roster_offset};
