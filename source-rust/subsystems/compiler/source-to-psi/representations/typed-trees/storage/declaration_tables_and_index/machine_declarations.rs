use super::spelled_declarations::{
    SpanEnvelope, insert_handle_ordered, remove_handle_ordered, roster_offset,
};
use crate::source_state::machine::Machine;
use crate::source_state::signature::StateParameter;
use crate::source_state::state::State;
use crate::source_state::statement::{StatementHandle, StatementNode};
use arena::{Arena, Handle, HandleKeyMap, HandleSpan, RootedArena};
use std::ops::{Deref, DerefMut};
use std::sync::Arc;
use symbols::SymbolHandle;

const STATEMENT_BUCKET_SHIFT: u32 = 6;
const MAX_STATEMENT_SPAN_BUCKETS: u32 = 1024;

fn statement_span_buckets(span: HandleSpan<StatementNode>) -> Option<(u32, u32, u32)> {
    if span.is_empty() {
        return None;
    }
    let start = span.start().arena_index();
    let end_inclusive = start.checked_add(span.count() - 1)?;
    let first_bucket = start >> STATEMENT_BUCKET_SHIFT;
    let last_bucket = end_inclusive >> STATEMENT_BUCKET_SHIFT;
    if last_bucket - first_bucket > MAX_STATEMENT_SPAN_BUCKETS {
        return None;
    }
    Some((span.start().generation(), first_bucket, last_bucket))
}

fn record_state_statement_span(
    by_bucket: &mut HandleKeyMap<(u32, u32), Vec<Handle<State>>>,
    large: &mut Vec<Handle<State>>,
    handle: Handle<State>,
    span: HandleSpan<StatementNode>,
) {
    if span.is_empty() {
        return;
    }
    if let Some((generation, first_bucket, last_bucket)) = statement_span_buckets(span) {
        for bucket in first_bucket..=last_bucket {
            insert_handle_ordered(by_bucket.entry((generation, bucket)).or_default(), handle);
        }
    } else {
        insert_handle_ordered(large, handle);
    }
}

fn unrecord_state_statement_span(
    by_bucket: &mut HandleKeyMap<(u32, u32), Vec<Handle<State>>>,
    large: &mut Vec<Handle<State>>,
    handle: Handle<State>,
    span: HandleSpan<StatementNode>,
) {
    if span.is_empty() {
        return;
    }
    if let Some((generation, first_bucket, last_bucket)) = statement_span_buckets(span) {
        for bucket in first_bucket..=last_bucket {
            if let Some(rows) = by_bucket.get_mut(&(generation, bucket)) {
                remove_handle_ordered(rows, handle);
                if rows.is_empty() {
                    by_bucket.remove(&(generation, bucket));
                }
            }
        }
    } else {
        remove_handle_ordered(large, handle);
    }
}

#[derive(Clone, Default)]
pub struct MachineDeclarationTable {
    arena: RootedArena<Machine>,
    by_symbol: Arc<HandleKeyMap<SymbolHandle, Vec<Handle<Machine>>>>,
    by_state: Arc<HandleKeyMap<Handle<State>, Vec<Handle<Machine>>>>,
    states_envelope: Arc<SpanEnvelope>,
}

impl PartialEq for MachineDeclarationTable {
    fn eq(&self, other: &Self) -> bool {
        self.arena == other.arena
    }
}

impl Eq for MachineDeclarationTable {}

impl record_storage::Record for MachineDeclarationTable {
    fn write(
        &self,
        writer: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        self.arena.write(writer)
    }

    fn read<Context>(
        reader: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let arena = RootedArena::<Machine>::read(reader)?;
        Ok(Self::from_rooted_arena(arena))
    }
}

impl From<Arena<Machine>> for MachineDeclarationTable {
    fn from(arena: Arena<Machine>) -> Self {
        Self::from_rooted_arena(arena.into())
    }
}

impl From<RootedArena<Machine>> for MachineDeclarationTable {
    fn from(arena: RootedArena<Machine>) -> Self {
        Self::from_rooted_arena(arena)
    }
}

impl std::fmt::Debug for MachineDeclarationTable {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.arena, formatter)
    }
}

impl Deref for MachineDeclarationTable {
    type Target = RootedArena<Machine>;

    fn deref(&self) -> &Self::Target {
        &self.arena
    }
}

/// Mutable handle guard for a row in [`MachineDeclarationTable`]. Reindexes
/// `by_symbol` and `by_state` on drop only if `symbol` or `states` changed.
pub struct MachineMut<'a> {
    table: &'a mut MachineDeclarationTable,
    handle: Handle<Machine>,
    old_symbol: SymbolHandle,
    old_states: HandleSpan<State>,
}

impl Deref for MachineMut<'_> {
    type Target = Machine;

    fn deref(&self) -> &Self::Target {
        self.table.arena.get(self.handle)
    }
}

impl DerefMut for MachineMut<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.table.arena.get_mut(self.handle)
    }
}

impl Drop for MachineMut<'_> {
    fn drop(&mut self) {
        let (new_symbol, new_states) = {
            let machine = self.table.arena.get(self.handle);
            (machine.symbol, machine.states)
        };
        if self.old_symbol != new_symbol {
            self.table
                .reindex_symbol_change(self.handle, self.old_symbol, new_symbol);
        }
        if self.old_states != new_states {
            self.table
                .reindex_states_change(self.handle, self.old_states, new_states);
        }
    }
}

impl MachineDeclarationTable {
    pub fn reserve(&mut self, additional: usize) {
        if additional == 0 {
            return;
        }
        self.arena.reserve(additional);
        Arc::make_mut(&mut self.by_symbol).reserve(additional);
    }

    pub fn from_rooted_arena(arena: RootedArena<Machine>) -> Self {
        let mut by_symbol: HandleKeyMap<SymbolHandle, Vec<Handle<Machine>>> =
            HandleKeyMap::default();
        if !arena.is_empty() {
            by_symbol.reserve(arena.len());
        }
        let mut by_state: HandleKeyMap<Handle<State>, Vec<Handle<Machine>>> =
            HandleKeyMap::default();
        let mut states_envelope = SpanEnvelope::default();
        for (handle, machine) in arena.iter() {
            by_symbol.entry(machine.symbol).or_default().push(handle);
            states_envelope.record(machine.states);
            for state in machine.states.handles() {
                by_state.entry(state).or_default().push(handle);
            }
        }
        Self {
            arena,
            by_symbol: Arc::new(by_symbol),
            by_state: Arc::new(by_state),
            states_envelope: Arc::new(states_envelope),
        }
    }

    pub fn insert(&mut self, machine: Machine) -> Handle<Machine> {
        let handle = self.arena.insert(machine);
        self.record_handle(handle);
        handle
    }

    pub fn append_to_span(
        &mut self,
        span: &mut HandleSpan<Machine>,
        machine: Machine,
    ) -> Handle<Machine> {
        let before_len = self.arena.len();
        let handle = self.arena.append_to_span(span, machine);
        let added = self.arena.len().saturating_sub(before_len);
        if added == 1 {
            self.record_handle(handle);
        } else if added > 1 {
            self.record_span(*span);
        }
        handle
    }

    pub fn project(
        &mut self,
        span: HandleSpan<Machine>,
        keep: impl FnMut(&Machine) -> bool,
    ) -> HandleSpan<Machine> {
        let before_len = self.arena.len();
        let projected = self.arena.project(span, keep);
        if self.arena.len() > before_len {
            self.record_span(projected);
        }
        projected
    }

    pub fn get_mut(&mut self, handle: Handle<Machine>) -> MachineMut<'_> {
        let (old_symbol, old_states) = {
            let machine = self.arena.get(handle);
            (machine.symbol, machine.states)
        };
        MachineMut {
            table: self,
            handle,
            old_symbol,
            old_states,
        }
    }

    pub fn set(&mut self, handle: Handle<Machine>, machine: Machine) {
        let (old_symbol, old_states) = {
            let existing = self.arena.get(handle);
            (existing.symbol, existing.states)
        };
        let new_symbol = machine.symbol;
        let new_states = machine.states;
        self.arena.set(handle, machine);
        if old_symbol != new_symbol {
            self.reindex_symbol_change(handle, old_symbol, new_symbol);
        }
        if old_states != new_states {
            self.reindex_states_change(handle, old_states, new_states);
        }
    }

    pub fn free(&mut self, handle: Handle<Machine>) -> bool {
        if !self.arena.is_valid(handle) {
            return false;
        }
        let (old_symbol, old_states) = {
            let existing = self.arena.get(handle);
            (existing.symbol, existing.states)
        };
        let freed = self.arena.free(handle);
        if freed {
            let map = Arc::make_mut(&mut self.by_symbol);
            if let Some(rows) = map.get_mut(&old_symbol) {
                remove_handle_ordered(rows, handle);
                if rows.is_empty() {
                    map.remove(&old_symbol);
                }
            }
            if !old_states.is_empty() {
                Arc::make_mut(&mut self.states_envelope).unrecord(old_states);
                let by_state = Arc::make_mut(&mut self.by_state);
                for state in old_states.handles() {
                    if let Some(rows) = by_state.get_mut(&state) {
                        remove_handle_ordered(rows, handle);
                        if rows.is_empty() {
                            by_state.remove(&state);
                        }
                    }
                }
            }
        }
        freed
    }

    pub fn replace_arena(&mut self, arena: impl Into<RootedArena<Machine>>) {
        *self = Self::from_rooted_arena(arena.into());
    }

    pub(crate) fn first_position_for_symbol(
        &self,
        roster: HandleSpan<Machine>,
        symbol: SymbolHandle,
    ) -> Option<u32> {
        let live_len = self.arena.span_or_empty(roster).len() as u32;
        if live_len == 0 {
            return None;
        }
        self.by_symbol
            .get(&symbol)?
            .iter()
            .find_map(|&handle| roster_offset(roster, live_len, handle))
    }

    pub(crate) fn positions_for_symbol(
        &self,
        roster: HandleSpan<Machine>,
        symbol: SymbolHandle,
    ) -> Vec<u32> {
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

    pub(crate) fn retained_declaration(&self, symbol: SymbolHandle) -> Option<&Machine> {
        let handles = self.by_symbol.get(&symbol)?;
        let (&first, rest) = handles.split_first()?;
        let machine = self.arena.get(first);
        rest.iter()
            .all(|&other| self.arena.get(other) == machine)
            .then_some(machine)
    }

    pub(crate) fn machines_owning_state(&self, state: Handle<State>) -> &[Handle<Machine>] {
        self.by_state.get(&state).map(Vec::as_slice).unwrap_or(&[])
    }

    pub(crate) fn handles_for_symbol(&self, symbol: SymbolHandle) -> &[Handle<Machine>] {
        self.by_symbol
            .get(&symbol)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    pub(crate) fn all_state_spans_valid(&self, states: &RootedArena<State>) -> bool {
        self.states_envelope.all_valid_in(states)
    }

    fn record_handle(&mut self, handle: Handle<Machine>) {
        let (symbol, states) = {
            let machine = self.arena.get(handle);
            (machine.symbol, machine.states)
        };
        insert_handle_ordered(
            Arc::make_mut(&mut self.by_symbol)
                .entry(symbol)
                .or_default(),
            handle,
        );
        if !states.is_empty() {
            Arc::make_mut(&mut self.states_envelope).record(states);
            let by_state = Arc::make_mut(&mut self.by_state);
            for state in states.handles() {
                insert_handle_ordered(by_state.entry(state).or_default(), handle);
            }
        }
    }

    fn reindex_symbol_change(
        &mut self,
        handle: Handle<Machine>,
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

    fn reindex_states_change(
        &mut self,
        handle: Handle<Machine>,
        old_states: HandleSpan<State>,
        new_states: HandleSpan<State>,
    ) {
        let envelope = Arc::make_mut(&mut self.states_envelope);
        envelope.unrecord(old_states);
        envelope.record(new_states);
        let map = Arc::make_mut(&mut self.by_state);
        for state in old_states.handles() {
            if let Some(rows) = map.get_mut(&state) {
                remove_handle_ordered(rows, handle);
                if rows.is_empty() {
                    map.remove(&state);
                }
            }
        }
        for state in new_states.handles() {
            insert_handle_ordered(map.entry(state).or_default(), handle);
        }
    }

    fn record_span(&mut self, span: HandleSpan<Machine>) {
        if span.is_empty() {
            return;
        }
        let by_symbol = Arc::make_mut(&mut self.by_symbol);
        let by_state = Arc::make_mut(&mut self.by_state);
        let envelope = Arc::make_mut(&mut self.states_envelope);
        for (offset, machine) in self.arena.span_or_empty(span).iter().enumerate() {
            let handle = span.handle_at(offset as u32);
            insert_handle_ordered(by_symbol.entry(machine.symbol).or_default(), handle);
            envelope.record(machine.states);
            for state in machine.states.handles() {
                insert_handle_ordered(by_state.entry(state).or_default(), handle);
            }
        }
    }
}

#[derive(Clone, Default)]
pub struct MachineStateTable {
    arena: RootedArena<State>,
    by_symbol: Arc<HandleKeyMap<SymbolHandle, Vec<Handle<State>>>>,
    by_statement_bucket: Arc<HandleKeyMap<(u32, u32), Vec<Handle<State>>>>,
    large_statement_spans: Arc<Vec<Handle<State>>>,
    parameters_envelope: Arc<SpanEnvelope>,
    statements_envelope: Arc<SpanEnvelope>,
}

impl PartialEq for MachineStateTable {
    fn eq(&self, other: &Self) -> bool {
        self.arena == other.arena
    }
}

impl Eq for MachineStateTable {}

impl record_storage::Record for MachineStateTable {
    fn write(
        &self,
        writer: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        self.arena.write(writer)
    }

    fn read<Context>(
        reader: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let arena = RootedArena::<State>::read(reader)?;
        Ok(Self::from_rooted_arena(arena))
    }
}

impl From<Arena<State>> for MachineStateTable {
    fn from(arena: Arena<State>) -> Self {
        Self::from_rooted_arena(arena.into())
    }
}

impl From<RootedArena<State>> for MachineStateTable {
    fn from(arena: RootedArena<State>) -> Self {
        Self::from_rooted_arena(arena)
    }
}

impl std::fmt::Debug for MachineStateTable {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.arena, formatter)
    }
}

impl Deref for MachineStateTable {
    type Target = RootedArena<State>;

    fn deref(&self) -> &Self::Target {
        &self.arena
    }
}

/// Mutable handle guard for a row in [`MachineStateTable`]. Reindexes
/// `by_symbol`, parameter/statement envelopes, and statement-owner buckets on
/// drop only if those keys changed.
pub struct StateMut<'a> {
    table: &'a mut MachineStateTable,
    handle: Handle<State>,
    old_symbol: SymbolHandle,
    old_parameters: HandleSpan<StateParameter>,
    old_statement_nodes: HandleSpan<StatementNode>,
}

impl Deref for StateMut<'_> {
    type Target = State;

    fn deref(&self) -> &Self::Target {
        self.table.arena.get(self.handle)
    }
}

impl DerefMut for StateMut<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.table.arena.get_mut(self.handle)
    }
}

impl Drop for StateMut<'_> {
    fn drop(&mut self) {
        let (new_symbol, new_parameters, new_statement_nodes) = {
            let state = self.table.arena.get(self.handle);
            (state.symbol, state.parameters, state.statement_nodes)
        };
        if self.old_symbol != new_symbol {
            self.table
                .reindex_symbol_change(self.handle, self.old_symbol, new_symbol);
        }
        if self.old_parameters != new_parameters {
            self.table
                .reindex_parameters_change(self.old_parameters, new_parameters);
        }
        if self.old_statement_nodes != new_statement_nodes {
            self.table.reindex_statements_change(
                self.handle,
                self.old_statement_nodes,
                new_statement_nodes,
            );
        }
    }
}

impl MachineStateTable {
    pub fn reserve(&mut self, additional: usize) {
        if additional == 0 {
            return;
        }
        self.arena.reserve(additional);
        Arc::make_mut(&mut self.by_symbol).reserve(additional);
    }

    pub fn from_rooted_arena(arena: RootedArena<State>) -> Self {
        let mut by_symbol: HandleKeyMap<SymbolHandle, Vec<Handle<State>>> = HandleKeyMap::default();
        if !arena.is_empty() {
            by_symbol.reserve(arena.len());
        }
        let mut by_statement_bucket: HandleKeyMap<(u32, u32), Vec<Handle<State>>> =
            HandleKeyMap::default();
        let mut large_statement_spans = Vec::new();
        let mut parameters_envelope = SpanEnvelope::default();
        let mut statements_envelope = SpanEnvelope::default();
        for (handle, state) in arena.iter() {
            by_symbol.entry(state.symbol).or_default().push(handle);
            parameters_envelope.record(state.parameters);
            statements_envelope.record(state.statement_nodes);
            record_state_statement_span(
                &mut by_statement_bucket,
                &mut large_statement_spans,
                handle,
                state.statement_nodes,
            );
        }
        Self {
            arena,
            by_symbol: Arc::new(by_symbol),
            by_statement_bucket: Arc::new(by_statement_bucket),
            large_statement_spans: Arc::new(large_statement_spans),
            parameters_envelope: Arc::new(parameters_envelope),
            statements_envelope: Arc::new(statements_envelope),
        }
    }

    pub fn insert(&mut self, state: State) -> Handle<State> {
        let handle = self.arena.insert(state);
        self.record_handle(handle);
        handle
    }

    pub fn insert_many(&mut self, values: impl IntoIterator<Item = State>) -> HandleSpan<State> {
        let span = self.arena.insert_many(values);
        self.record_span(span);
        span
    }

    pub fn append_to_span(&mut self, span: &mut HandleSpan<State>, state: State) -> Handle<State> {
        let before_len = self.arena.len();
        let handle = self.arena.append_to_span(span, state);
        let added = self.arena.len().saturating_sub(before_len);
        if added == 1 {
            self.record_handle(handle);
        } else if added > 1 {
            self.record_span(*span);
        }
        handle
    }

    pub fn project(
        &mut self,
        span: HandleSpan<State>,
        keep: impl FnMut(&State) -> bool,
    ) -> HandleSpan<State> {
        let before_len = self.arena.len();
        let projected = self.arena.project(span, keep);
        if self.arena.len() > before_len {
            self.record_span(projected);
        }
        projected
    }

    pub fn get_mut(&mut self, handle: Handle<State>) -> StateMut<'_> {
        let (old_symbol, old_parameters, old_statement_nodes) = {
            let state = self.arena.get(handle);
            (state.symbol, state.parameters, state.statement_nodes)
        };
        StateMut {
            table: self,
            handle,
            old_symbol,
            old_parameters,
            old_statement_nodes,
        }
    }

    pub fn set(&mut self, handle: Handle<State>, state: State) {
        let (old_symbol, old_parameters, old_statement_nodes) = {
            let existing = self.arena.get(handle);
            (
                existing.symbol,
                existing.parameters,
                existing.statement_nodes,
            )
        };
        let new_symbol = state.symbol;
        let new_parameters = state.parameters;
        let new_statement_nodes = state.statement_nodes;
        self.arena.set(handle, state);
        if old_symbol != new_symbol {
            self.reindex_symbol_change(handle, old_symbol, new_symbol);
        }
        if old_parameters != new_parameters {
            self.reindex_parameters_change(old_parameters, new_parameters);
        }
        if old_statement_nodes != new_statement_nodes {
            self.reindex_statements_change(handle, old_statement_nodes, new_statement_nodes);
        }
    }

    pub fn free(&mut self, handle: Handle<State>) -> bool {
        if !self.arena.is_valid(handle) {
            return false;
        }
        let (old_symbol, old_parameters, old_statement_nodes) = {
            let existing = self.arena.get(handle);
            (
                existing.symbol,
                existing.parameters,
                existing.statement_nodes,
            )
        };
        let freed = self.arena.free(handle);
        if freed {
            let map = Arc::make_mut(&mut self.by_symbol);
            if let Some(rows) = map.get_mut(&old_symbol) {
                remove_handle_ordered(rows, handle);
                if rows.is_empty() {
                    map.remove(&old_symbol);
                }
            }
            if !old_parameters.is_empty() {
                Arc::make_mut(&mut self.parameters_envelope).unrecord(old_parameters);
            }
            if !old_statement_nodes.is_empty() {
                Arc::make_mut(&mut self.statements_envelope).unrecord(old_statement_nodes);
                unrecord_state_statement_span(
                    Arc::make_mut(&mut self.by_statement_bucket),
                    Arc::make_mut(&mut self.large_statement_spans),
                    handle,
                    old_statement_nodes,
                );
            }
        }
        freed
    }

    pub fn replace_arena(&mut self, arena: impl Into<RootedArena<State>>) {
        *self = Self::from_rooted_arena(arena.into());
    }

    pub(crate) fn handles_for_symbol(&self, symbol: SymbolHandle) -> &[Handle<State>] {
        self.by_symbol
            .get(&symbol)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    pub(crate) fn all_parameter_spans_valid(
        &self,
        parameters: &RootedArena<StateParameter>,
    ) -> bool {
        self.parameters_envelope.all_valid_in(parameters)
    }

    pub(crate) fn statements_envelope_prefix(&self) -> Option<(u32, u32)> {
        self.statements_envelope.single_generation_prefix()
    }

    pub(crate) fn for_each_state_owning_statement(
        &self,
        statement: StatementHandle,
        mut visit: impl FnMut(Handle<State>),
    ) {
        let bucket = (
            statement.generation(),
            statement.arena_index() >> STATEMENT_BUCKET_SHIFT,
        );
        if let Some(candidates) = self.by_statement_bucket.get(&bucket) {
            for &state in candidates {
                visit(state);
            }
        }
        for &state in self.large_statement_spans.iter() {
            visit(state);
        }
    }

    fn record_handle(&mut self, handle: Handle<State>) {
        let (symbol, parameters, statement_nodes) = {
            let state = self.arena.get(handle);
            (state.symbol, state.parameters, state.statement_nodes)
        };
        insert_handle_ordered(
            Arc::make_mut(&mut self.by_symbol)
                .entry(symbol)
                .or_default(),
            handle,
        );
        if !parameters.is_empty() {
            Arc::make_mut(&mut self.parameters_envelope).record(parameters);
        }
        if !statement_nodes.is_empty() {
            Arc::make_mut(&mut self.statements_envelope).record(statement_nodes);
            record_state_statement_span(
                Arc::make_mut(&mut self.by_statement_bucket),
                Arc::make_mut(&mut self.large_statement_spans),
                handle,
                statement_nodes,
            );
        }
    }

    fn reindex_symbol_change(
        &mut self,
        handle: Handle<State>,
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

    fn reindex_parameters_change(
        &mut self,
        old_parameters: HandleSpan<StateParameter>,
        new_parameters: HandleSpan<StateParameter>,
    ) {
        let envelope = Arc::make_mut(&mut self.parameters_envelope);
        envelope.unrecord(old_parameters);
        envelope.record(new_parameters);
    }

    fn reindex_statements_change(
        &mut self,
        handle: Handle<State>,
        old_statements: HandleSpan<StatementNode>,
        new_statements: HandleSpan<StatementNode>,
    ) {
        let envelope = Arc::make_mut(&mut self.statements_envelope);
        envelope.unrecord(old_statements);
        envelope.record(new_statements);
        let by_bucket = Arc::make_mut(&mut self.by_statement_bucket);
        let large = Arc::make_mut(&mut self.large_statement_spans);
        unrecord_state_statement_span(by_bucket, large, handle, old_statements);
        record_state_statement_span(by_bucket, large, handle, new_statements);
    }

    fn record_span(&mut self, span: HandleSpan<State>) {
        if span.is_empty() {
            return;
        }
        let by_symbol = Arc::make_mut(&mut self.by_symbol);
        let by_bucket = Arc::make_mut(&mut self.by_statement_bucket);
        let large = Arc::make_mut(&mut self.large_statement_spans);
        let parameters_envelope = Arc::make_mut(&mut self.parameters_envelope);
        let statements_envelope = Arc::make_mut(&mut self.statements_envelope);
        for (offset, state) in self.arena.span_or_empty(span).iter().enumerate() {
            let handle = span.handle_at(offset as u32);
            insert_handle_ordered(by_symbol.entry(state.symbol).or_default(), handle);
            parameters_envelope.record(state.parameters);
            statements_envelope.record(state.statement_nodes);
            record_state_statement_span(by_bucket, large, handle, state.statement_nodes);
        }
    }
}

#[derive(Clone, Default)]
pub struct StateParameterTable {
    arena: RootedArena<StateParameter>,
    by_symbol: Arc<HandleKeyMap<SymbolHandle, Vec<Handle<StateParameter>>>>,
}

impl PartialEq for StateParameterTable {
    fn eq(&self, other: &Self) -> bool {
        self.arena == other.arena
    }
}

impl Eq for StateParameterTable {}

impl record_storage::Record for StateParameterTable {
    fn write(
        &self,
        writer: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        self.arena.write(writer)
    }

    fn read<Context>(
        reader: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let arena = RootedArena::<StateParameter>::read(reader)?;
        Ok(Self::from_rooted_arena(arena))
    }
}

impl From<Arena<StateParameter>> for StateParameterTable {
    fn from(arena: Arena<StateParameter>) -> Self {
        Self::from_rooted_arena(arena.into())
    }
}

impl From<RootedArena<StateParameter>> for StateParameterTable {
    fn from(arena: RootedArena<StateParameter>) -> Self {
        Self::from_rooted_arena(arena)
    }
}

impl std::fmt::Debug for StateParameterTable {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.arena, formatter)
    }
}

impl Deref for StateParameterTable {
    type Target = RootedArena<StateParameter>;

    fn deref(&self) -> &Self::Target {
        &self.arena
    }
}

/// Mutable handle guard for a row in [`StateParameterTable`]. Reindexes
/// `by_symbol` on drop only if the parameter's `symbol` changed.
pub struct StateParameterMut<'a> {
    table: &'a mut StateParameterTable,
    handle: Handle<StateParameter>,
    old_symbol: SymbolHandle,
}

impl Deref for StateParameterMut<'_> {
    type Target = StateParameter;

    fn deref(&self) -> &Self::Target {
        self.table.arena.get(self.handle)
    }
}

impl DerefMut for StateParameterMut<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.table.arena.get_mut(self.handle)
    }
}

impl Drop for StateParameterMut<'_> {
    fn drop(&mut self) {
        let new_symbol = self.table.arena.get(self.handle).symbol;
        if self.old_symbol != new_symbol {
            self.table
                .reindex_symbol_change(self.handle, self.old_symbol, new_symbol);
        }
    }
}

impl StateParameterTable {
    pub fn reserve(&mut self, additional: usize) {
        if additional == 0 {
            return;
        }
        self.arena.reserve(additional);
        Arc::make_mut(&mut self.by_symbol).reserve(additional);
    }

    pub fn from_rooted_arena(arena: RootedArena<StateParameter>) -> Self {
        let mut by_symbol: HandleKeyMap<SymbolHandle, Vec<Handle<StateParameter>>> =
            HandleKeyMap::default();
        if !arena.is_empty() {
            by_symbol.reserve(arena.len());
        }
        for (handle, parameter) in arena.iter() {
            by_symbol.entry(parameter.symbol).or_default().push(handle);
        }
        Self {
            arena,
            by_symbol: Arc::new(by_symbol),
        }
    }

    pub fn insert(&mut self, parameter: StateParameter) -> Handle<StateParameter> {
        let symbol = parameter.symbol;
        let handle = self.arena.insert(parameter);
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
        values: impl IntoIterator<Item = StateParameter>,
    ) -> HandleSpan<StateParameter> {
        let span = self.arena.insert_many(values);
        self.record_span(span);
        span
    }

    pub fn append_to_span(
        &mut self,
        span: &mut HandleSpan<StateParameter>,
        parameter: StateParameter,
    ) -> Handle<StateParameter> {
        let before_len = self.arena.len();
        let handle = self.arena.append_to_span(span, parameter);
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

    pub fn get_mut(&mut self, handle: Handle<StateParameter>) -> StateParameterMut<'_> {
        let old_symbol = self.arena.get(handle).symbol;
        StateParameterMut {
            table: self,
            handle,
            old_symbol,
        }
    }

    pub fn set(&mut self, handle: Handle<StateParameter>, parameter: StateParameter) {
        let old_symbol = self.arena.get(handle).symbol;
        let new_symbol = parameter.symbol;
        self.arena.set(handle, parameter);
        if old_symbol != new_symbol {
            self.reindex_symbol_change(handle, old_symbol, new_symbol);
        }
    }

    pub fn free(&mut self, handle: Handle<StateParameter>) -> bool {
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

    pub fn replace_arena(&mut self, arena: impl Into<RootedArena<StateParameter>>) {
        *self = Self::from_rooted_arena(arena.into());
    }

    pub(crate) fn handles_for_symbol(&self, symbol: SymbolHandle) -> &[Handle<StateParameter>] {
        self.by_symbol
            .get(&symbol)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    fn reindex_symbol_change(
        &mut self,
        handle: Handle<StateParameter>,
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

    fn record_span(&mut self, span: HandleSpan<StateParameter>) {
        if span.is_empty() {
            return;
        }
        let map = Arc::make_mut(&mut self.by_symbol);
        for (offset, parameter) in self.arena.span_or_empty(span).iter().enumerate() {
            insert_handle_ordered(
                map.entry(parameter.symbol).or_default(),
                span.handle_at(offset as u32),
            );
        }
    }
}
