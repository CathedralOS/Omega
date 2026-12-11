use crate::source_state::domain::DomainDefinition;
use crate::source_state::name::Identifier;
use crate::source_state::operator::OperatorDefinition;
use arena::{Arena, Handle, HandleKeyMap, HandleSpan, RootedArena};
use language_core::OperatorSpelling;
use std::ops::{Deref, DerefMut};
use std::sync::Arc;
use symbols::SymbolHandle;

#[derive(Clone)]
pub struct DomainDeclarationTable {
    arena: RootedArena<DomainDefinition>,
    by_symbol: Arc<HandleKeyMap<SymbolHandle, Vec<Handle<DomainDefinition>>>>,
    by_relative_spelling: Arc<HandleKeyMap<Box<str>, Vec<Handle<DomainDefinition>>>>,
    by_operator: Arc<HandleKeyMap<Handle<OperatorDefinition>, Vec<Handle<DomainDefinition>>>>,
}

impl Default for DomainDeclarationTable {
    fn default() -> Self {
        Self::from_rooted_arena(RootedArena::default())
    }
}

impl From<Arena<DomainDefinition>> for DomainDeclarationTable {
    fn from(arena: Arena<DomainDefinition>) -> Self {
        Self::from_rooted_arena(arena.into())
    }
}

impl From<RootedArena<DomainDefinition>> for DomainDeclarationTable {
    fn from(arena: RootedArena<DomainDefinition>) -> Self {
        Self::from_rooted_arena(arena)
    }
}

impl PartialEq for DomainDeclarationTable {
    fn eq(&self, other: &Self) -> bool {
        self.arena == other.arena
    }
}

impl Eq for DomainDeclarationTable {}

impl std::fmt::Debug for DomainDeclarationTable {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.arena, formatter)
    }
}

impl Deref for DomainDeclarationTable {
    type Target = RootedArena<DomainDefinition>;

    fn deref(&self) -> &Self::Target {
        &self.arena
    }
}

impl record_storage::Record for DomainDeclarationTable {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        record_storage::Record::write(&self.arena, output)
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        <RootedArena<DomainDefinition> as record_storage::Record>::read(input)
            .map(Self::from_rooted_arena)
    }
}

/// Mutable handle guard for a row in [`DomainDeclarationTable`]. Reindexes
/// `by_symbol`, `by_relative_spelling`, and `by_operator` on drop only if those keys changed.
pub struct DomainMut<'a> {
    table: &'a mut DomainDeclarationTable,
    handle: Handle<DomainDefinition>,
    old_symbol: SymbolHandle,
    old_name: Identifier,
    old_operators: HandleSpan<OperatorDefinition>,
}

impl Deref for DomainMut<'_> {
    type Target = DomainDefinition;

    fn deref(&self) -> &Self::Target {
        self.table.arena.get(self.handle)
    }
}

impl DerefMut for DomainMut<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.table.arena.get_mut(self.handle)
    }
}

impl Drop for DomainMut<'_> {
    fn drop(&mut self) {
        let (new_symbol, name_changed, new_operators) = {
            let domain = self.table.arena.get(self.handle);
            (
                domain.symbol,
                domain.name.as_str() != self.old_name.as_str(),
                domain.operators,
            )
        };
        if self.old_symbol != new_symbol {
            self.table
                .reindex_symbol_change(self.handle, self.old_symbol, new_symbol);
        }
        if name_changed {
            let new_name = self.table.arena.get(self.handle).name.clone();
            self.table
                .reindex_name_change(self.handle, self.old_name.as_str(), new_name.as_str());
        }
        if self.old_operators != new_operators {
            self.table
                .reindex_operators_change(self.handle, self.old_operators, new_operators);
        }
    }
}

fn for_each_relative_spelling(local: &str, mut visit: impl FnMut(&str)) {
    visit(local);
    let members = local.split_once("::").map(|(_, members)| members);
    if let Some(members) = members
        && members != local
    {
        visit(members);
    }
    if let Some(leaf) = local.rsplit("::").next()
        && leaf != local
        && Some(leaf) != members
    {
        visit(leaf);
    }
}

impl DomainDeclarationTable {
    pub fn reserve(&mut self, additional: usize) {
        if additional == 0 {
            return;
        }
        self.arena.reserve(additional);
        Arc::make_mut(&mut self.by_symbol).reserve(additional);
    }

    pub fn from_rooted_arena(arena: RootedArena<DomainDefinition>) -> Self {
        let mut by_symbol: HandleKeyMap<SymbolHandle, Vec<Handle<DomainDefinition>>> =
            HandleKeyMap::default();
        if !arena.is_empty() {
            by_symbol.reserve(arena.len());
        }
        let mut by_relative_spelling: HandleKeyMap<Box<str>, Vec<Handle<DomainDefinition>>> =
            HandleKeyMap::default();
        let mut by_operator: HandleKeyMap<
            Handle<OperatorDefinition>,
            Vec<Handle<DomainDefinition>>,
        > = HandleKeyMap::default();
        for (handle, domain) in arena.iter() {
            if domain.symbol.is_valid() {
                by_symbol.entry(domain.symbol).or_default().push(handle);
            }
            for_each_relative_spelling(domain.name.as_str(), |spelling| {
                if let Some(rows) = by_relative_spelling.get_mut(spelling) {
                    rows.push(handle);
                } else {
                    by_relative_spelling.insert(spelling.into(), vec![handle]);
                }
            });
            for operator in domain.operators.handles() {
                by_operator.entry(operator).or_default().push(handle);
            }
        }
        Self {
            arena,
            by_symbol: Arc::new(by_symbol),
            by_relative_spelling: Arc::new(by_relative_spelling),
            by_operator: Arc::new(by_operator),
        }
    }

    pub fn append_to_span(
        &mut self,
        span: &mut HandleSpan<DomainDefinition>,
        domain: DomainDefinition,
    ) -> Handle<DomainDefinition> {
        let before_len = self.arena.len();
        let handle = self.arena.append_to_span(span, domain);
        let added = self.arena.len().saturating_sub(before_len);
        if added == 1 {
            let (symbol, name, operators) = {
                let row = self.arena.get(handle);
                (row.symbol, row.name.clone(), row.operators)
            };
            if symbol.is_valid() {
                let rows = Arc::make_mut(&mut self.by_symbol)
                    .entry(symbol)
                    .or_default();
                insert_handle_ordered(rows, handle);
            }
            let by_relative = Arc::make_mut(&mut self.by_relative_spelling);
            for_each_relative_spelling(name.as_str(), |spelling| {
                if let Some(rows) = by_relative.get_mut(spelling) {
                    insert_handle_ordered(rows, handle);
                } else {
                    by_relative.insert(spelling.into(), vec![handle]);
                }
            });
            if !operators.is_empty() {
                let by_operator = Arc::make_mut(&mut self.by_operator);
                for operator in operators.handles() {
                    insert_handle_ordered(by_operator.entry(operator).or_default(), handle);
                }
            }
        } else if added > 1 {
            self.record_span(*span);
        }
        handle
    }

    pub fn project(
        &mut self,
        span: HandleSpan<DomainDefinition>,
        keep: impl FnMut(&DomainDefinition) -> bool,
    ) -> HandleSpan<DomainDefinition> {
        let before_len = self.arena.len();
        let projected = self.arena.project(span, keep);
        if self.arena.len() > before_len {
            self.record_span(projected);
        }
        projected
    }

    pub fn get_mut(&mut self, handle: Handle<DomainDefinition>) -> DomainMut<'_> {
        let (old_symbol, old_name, old_operators) = {
            let domain = self.arena.get(handle);
            (domain.symbol, domain.name.clone(), domain.operators)
        };
        DomainMut {
            table: self,
            handle,
            old_symbol,
            old_name,
            old_operators,
        }
    }

    pub(crate) fn first_position_for_symbol(
        &self,
        roster: HandleSpan<DomainDefinition>,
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

    pub(crate) fn positions_for_symbol(
        &self,
        roster: HandleSpan<DomainDefinition>,
        symbol: SymbolHandle,
    ) -> Vec<usize> {
        if !symbol.is_valid() {
            return Vec::new();
        }
        let live_len = self.arena.span_or_empty(roster).len() as u32;
        if live_len == 0 {
            return Vec::new();
        }
        self.by_symbol
            .get(&symbol)
            .map(|rows| {
                rows.iter()
                    .filter_map(|&handle| {
                        roster_offset(roster, live_len, handle).map(|position| position as usize)
                    })
                    .collect()
            })
            .unwrap_or_default()
    }

    pub(crate) fn positions_for_relative_spelling(
        &self,
        roster: HandleSpan<DomainDefinition>,
        spelling: &str,
    ) -> Vec<usize> {
        let live_len = self.arena.span_or_empty(roster).len() as u32;
        if live_len == 0 {
            return Vec::new();
        }
        self.by_relative_spelling
            .get(spelling)
            .map(|rows| {
                rows.iter()
                    .filter_map(|&handle| {
                        roster_offset(roster, live_len, handle).map(|position| position as usize)
                    })
                    .collect()
            })
            .unwrap_or_default()
    }

    pub(crate) fn domains_owning_operator(
        &self,
        operator: Handle<OperatorDefinition>,
    ) -> &[Handle<DomainDefinition>] {
        self.by_operator
            .get(&operator)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    fn reindex_symbol_change(
        &mut self,
        handle: Handle<DomainDefinition>,
        old_symbol: SymbolHandle,
        new_symbol: SymbolHandle,
    ) {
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

    fn reindex_name_change(
        &mut self,
        handle: Handle<DomainDefinition>,
        old_name: &str,
        new_name: &str,
    ) {
        let map = Arc::make_mut(&mut self.by_relative_spelling);
        for_each_relative_spelling(old_name, |spelling| {
            let empty = if let Some(rows) = map.get_mut(spelling) {
                rows.retain(|&existing| existing != handle);
                rows.is_empty()
            } else {
                false
            };
            if empty {
                map.remove(spelling);
            }
        });
        for_each_relative_spelling(new_name, |spelling| {
            if let Some(rows) = map.get_mut(spelling) {
                insert_handle_ordered(rows, handle);
            } else {
                map.insert(spelling.into(), vec![handle]);
            }
        });
    }

    fn reindex_operators_change(
        &mut self,
        handle: Handle<DomainDefinition>,
        old_operators: HandleSpan<OperatorDefinition>,
        new_operators: HandleSpan<OperatorDefinition>,
    ) {
        let map = Arc::make_mut(&mut self.by_operator);
        for operator in old_operators.handles() {
            if let Some(rows) = map.get_mut(&operator) {
                rows.retain(|&existing| existing != handle);
                if rows.is_empty() {
                    map.remove(&operator);
                }
            }
        }
        for operator in new_operators.handles() {
            insert_handle_ordered(map.entry(operator).or_default(), handle);
        }
    }

    fn record_span(&mut self, span: HandleSpan<DomainDefinition>) {
        if span.is_empty() {
            return;
        }
        let by_symbol = Arc::make_mut(&mut self.by_symbol);
        let by_relative = Arc::make_mut(&mut self.by_relative_spelling);
        let by_operator = Arc::make_mut(&mut self.by_operator);
        for (offset, domain) in self.arena.span_or_empty(span).iter().enumerate() {
            let handle = span.handle_at(offset as u32);
            if domain.symbol.is_valid() {
                insert_handle_ordered(by_symbol.entry(domain.symbol).or_default(), handle);
            }
            for_each_relative_spelling(domain.name.as_str(), |spelling| {
                if let Some(rows) = by_relative.get_mut(spelling) {
                    insert_handle_ordered(rows, handle);
                } else {
                    by_relative.insert(spelling.into(), vec![handle]);
                }
            });
            for operator in domain.operators.handles() {
                insert_handle_ordered(by_operator.entry(operator).or_default(), handle);
            }
        }
    }
}

#[derive(Clone)]
pub struct OperatorDeclarationTable {
    arena: RootedArena<OperatorDefinition>,
    by_spelling: Arc<HandleKeyMap<OperatorSpelling, Vec<Handle<OperatorDefinition>>>>,
    by_symbol: Arc<HandleKeyMap<SymbolHandle, Vec<Handle<OperatorDefinition>>>>,
}

impl Default for OperatorDeclarationTable {
    fn default() -> Self {
        Self::from_rooted_arena(RootedArena::default())
    }
}

impl From<Arena<OperatorDefinition>> for OperatorDeclarationTable {
    fn from(arena: Arena<OperatorDefinition>) -> Self {
        Self::from_rooted_arena(arena.into())
    }
}

impl From<RootedArena<OperatorDefinition>> for OperatorDeclarationTable {
    fn from(arena: RootedArena<OperatorDefinition>) -> Self {
        Self::from_rooted_arena(arena)
    }
}

impl PartialEq for OperatorDeclarationTable {
    fn eq(&self, other: &Self) -> bool {
        self.arena == other.arena
    }
}

impl Eq for OperatorDeclarationTable {}

impl std::fmt::Debug for OperatorDeclarationTable {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.arena, formatter)
    }
}

impl Deref for OperatorDeclarationTable {
    type Target = RootedArena<OperatorDefinition>;

    fn deref(&self) -> &Self::Target {
        &self.arena
    }
}

impl record_storage::Record for OperatorDeclarationTable {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        record_storage::Record::write(&self.arena, output)
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        <RootedArena<OperatorDefinition> as record_storage::Record>::read(input)
            .map(Self::from_rooted_arena)
    }
}

/// Mutable handle guard for a row in [`OperatorDeclarationTable`]. Reindexes
/// `by_spelling` and `by_symbol` on drop if the operator's spelling or symbol changed.
pub struct OperatorMut<'a> {
    table: &'a mut OperatorDeclarationTable,
    handle: Handle<OperatorDefinition>,
    old_spelling: Option<OperatorSpelling>,
    old_symbol: SymbolHandle,
}

impl Deref for OperatorMut<'_> {
    type Target = OperatorDefinition;

    fn deref(&self) -> &Self::Target {
        self.table.arena.get(self.handle)
    }
}

impl DerefMut for OperatorMut<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.table.arena.get_mut(self.handle)
    }
}

impl Drop for OperatorMut<'_> {
    fn drop(&mut self) {
        let operator = self.table.arena.get(self.handle);
        let new_spelling = operator.spelling;
        let new_symbol = operator.symbol;
        if self.old_spelling != new_spelling {
            self.table
                .reindex_spelling_change(self.handle, self.old_spelling, new_spelling);
        }
        if self.old_symbol != new_symbol {
            self.table
                .reindex_symbol_change(self.handle, self.old_symbol, new_symbol);
        }
    }
}

impl OperatorDeclarationTable {
    pub fn from_rooted_arena(arena: RootedArena<OperatorDefinition>) -> Self {
        let mut by_spelling: HandleKeyMap<OperatorSpelling, Vec<Handle<OperatorDefinition>>> =
            HandleKeyMap::default();
        let mut by_symbol: HandleKeyMap<SymbolHandle, Vec<Handle<OperatorDefinition>>> =
            HandleKeyMap::default();
        for (handle, operator) in arena.iter() {
            if let Some(spelling) = operator.spelling {
                by_spelling.entry(spelling).or_default().push(handle);
            }
            if operator.symbol.is_valid() {
                by_symbol.entry(operator.symbol).or_default().push(handle);
            }
        }
        Self {
            arena,
            by_spelling: Arc::new(by_spelling),
            by_symbol: Arc::new(by_symbol),
        }
    }

    pub fn append_to_span(
        &mut self,
        span: &mut HandleSpan<OperatorDefinition>,
        operator: OperatorDefinition,
    ) -> Handle<OperatorDefinition> {
        let before_len = self.arena.len();
        let handle = self.arena.append_to_span(span, operator);
        let added = self.arena.len().saturating_sub(before_len);
        if added == 1 {
            let stored = self.arena.get(handle);
            let spelling = stored.spelling;
            let symbol = stored.symbol;
            if let Some(spelling) = spelling {
                let rows = Arc::make_mut(&mut self.by_spelling)
                    .entry(spelling)
                    .or_default();
                insert_handle_ordered(rows, handle);
            }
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

    pub fn project(
        &mut self,
        span: HandleSpan<OperatorDefinition>,
        keep: impl FnMut(&OperatorDefinition) -> bool,
    ) -> HandleSpan<OperatorDefinition> {
        let before_len = self.arena.len();
        let projected = self.arena.project(span, keep);
        if self.arena.len() > before_len {
            self.record_span(projected);
        }
        projected
    }

    pub fn get_mut(&mut self, handle: Handle<OperatorDefinition>) -> OperatorMut<'_> {
        let operator = self.arena.get(handle);
        let old_spelling = operator.spelling;
        let old_symbol = operator.symbol;
        OperatorMut {
            table: self,
            handle,
            old_spelling,
            old_symbol,
        }
    }

    pub(crate) fn handles_for_spelling(
        &self,
        spelling: OperatorSpelling,
    ) -> &[Handle<OperatorDefinition>] {
        self.by_spelling
            .get(&spelling)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    pub(crate) fn handles_for_symbol(&self, symbol: SymbolHandle) -> &[Handle<OperatorDefinition>] {
        if !symbol.is_valid() {
            return &[];
        }
        self.by_symbol
            .get(&symbol)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    pub(crate) fn first_position_for_symbol(
        &self,
        roster: HandleSpan<OperatorDefinition>,
        symbol: SymbolHandle,
    ) -> Option<usize> {
        if !symbol.is_valid() {
            return None;
        }
        let live_len = self.arena.span_or_empty(roster).len() as u32;
        if live_len == 0 {
            return None;
        }
        self.handles_for_symbol(symbol)
            .iter()
            .find_map(|&handle| roster_offset(roster, live_len, handle))
            .map(|offset| offset as usize)
    }

    pub(crate) fn definitions_in_roster_by_symbol(
        &self,
        roster: HandleSpan<OperatorDefinition>,
        symbol: SymbolHandle,
    ) -> impl Iterator<Item = &OperatorDefinition> + '_ {
        let live_len = self.arena.span_or_empty(roster).len() as u32;
        self.handles_for_symbol(symbol)
            .iter()
            .filter_map(move |&handle| {
                roster_offset(roster, live_len, handle)?;
                Some(self.arena.get(handle))
            })
    }

    fn reindex_spelling_change(
        &mut self,
        handle: Handle<OperatorDefinition>,
        old_spelling: Option<OperatorSpelling>,
        new_spelling: Option<OperatorSpelling>,
    ) {
        let map = Arc::make_mut(&mut self.by_spelling);
        if let Some(spelling) = old_spelling
            && let Some(rows) = map.get_mut(&spelling)
        {
            rows.retain(|&existing| existing != handle);
            if rows.is_empty() {
                map.remove(&spelling);
            }
        }
        if let Some(spelling) = new_spelling {
            insert_handle_ordered(map.entry(spelling).or_default(), handle);
        }
    }

    fn reindex_symbol_change(
        &mut self,
        handle: Handle<OperatorDefinition>,
        old_symbol: SymbolHandle,
        new_symbol: SymbolHandle,
    ) {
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

    fn record_span(&mut self, span: HandleSpan<OperatorDefinition>) {
        if span.is_empty() {
            return;
        }
        let by_spelling = Arc::make_mut(&mut self.by_spelling);
        let by_symbol = Arc::make_mut(&mut self.by_symbol);
        for (offset, operator) in self.arena.span_or_empty(span).iter().enumerate() {
            let handle = span.handle_at(offset as u32);
            if let Some(spelling) = operator.spelling {
                insert_handle_ordered(by_spelling.entry(spelling).or_default(), handle);
            }
            if operator.symbol.is_valid() {
                insert_handle_ordered(by_symbol.entry(operator.symbol).or_default(), handle);
            }
        }
    }
}

pub(crate) fn roster_offset<T>(
    roster: HandleSpan<T>,
    live_len: u32,
    handle: Handle<T>,
) -> Option<u32> {
    if live_len == 0 || handle.generation() != roster.start().generation() {
        return None;
    }
    let offset = handle
        .arena_index()
        .checked_sub(roster.start().arena_index())?;
    (offset < live_len).then_some(offset)
}

pub(crate) fn insert_handle_ordered<T>(rows: &mut Vec<Handle<T>>, handle: Handle<T>) {
    match rows.last() {
        None => rows.push(handle),
        Some(last) if last.arena_index() < handle.arena_index() => rows.push(handle),
        Some(_) => {
            let insertion_index =
                rows.partition_point(|existing| existing.arena_index() < handle.arena_index());
            if rows.get(insertion_index) != Some(&handle) {
                rows.insert(insertion_index, handle);
            }
        }
    }
}

pub(crate) fn remove_handle_ordered<T>(rows: &mut Vec<Handle<T>>, handle: Handle<T>) {
    if rows.len() <= 4 {
        rows.retain(|&existing| existing != handle);
        return;
    }
    let mut candidate_row_index =
        rows.partition_point(|existing| existing.arena_index() < handle.arena_index());
    while candidate_row_index < rows.len()
        && rows[candidate_row_index].arena_index() == handle.arena_index()
    {
        if rows[candidate_row_index] == handle {
            rows.remove(candidate_row_index);
        } else {
            candidate_row_index += 1;
        }
    }
}

#[derive(Clone, Default)]
pub(crate) struct SpanEnvelope {
    primary_generation: u32,
    primary_count: u32,
    extra_generations: Vec<(u32, u32)>,
    max_end: u32,
    invalid_bounds: u32,
}

impl SpanEnvelope {
    pub(crate) fn record<T>(&mut self, span: HandleSpan<T>) {
        if span.is_empty() {
            return;
        }
        let start = span.start().arena_index();
        let Some(end) = start
            .checked_sub(1)
            .and_then(|zero_based| zero_based.checked_add(span.count()))
        else {
            self.invalid_bounds += 1;
            return;
        };
        self.max_end = self.max_end.max(end);
        let generation = span.start().generation();
        if self.primary_count == 0 {
            self.primary_generation = generation;
            self.primary_count = 1;
        } else if self.primary_generation == generation {
            self.primary_count += 1;
        } else if let Some((_, count)) = self
            .extra_generations
            .iter_mut()
            .find(|(existing, _)| *existing == generation)
        {
            *count += 1;
        } else {
            self.extra_generations.push((generation, 1));
        }
    }

    pub(crate) fn unrecord<T>(&mut self, span: HandleSpan<T>) {
        if span.is_empty() {
            return;
        }
        let start = span.start().arena_index();
        if start
            .checked_sub(1)
            .and_then(|zero_based| zero_based.checked_add(span.count()))
            .is_none()
        {
            self.invalid_bounds = self.invalid_bounds.saturating_sub(1);
            return;
        }
        let generation = span.start().generation();
        if self.primary_count > 0 && self.primary_generation == generation {
            self.primary_count -= 1;
            if self.primary_count == 0
                && let Some((promoted_generation, promoted_count)) = self.extra_generations.pop()
            {
                self.primary_generation = promoted_generation;
                self.primary_count = promoted_count;
            }
        } else if let Some(index) = self
            .extra_generations
            .iter()
            .position(|&(existing, _)| existing == generation)
        {
            self.extra_generations[index].1 -= 1;
            if self.extra_generations[index].1 == 0 {
                self.extra_generations.swap_remove(index);
            }
        }
    }

    pub(crate) fn all_valid_in<T>(&self, arena: &RootedArena<T>) -> bool {
        let Some((generation, max_end)) = self.single_generation_prefix() else {
            return false;
        };
        if max_end == 0 {
            return true;
        }
        arena
            .span(HandleSpan::from_parts(
                Handle::from_parts(1, generation),
                max_end,
            ))
            .is_some()
    }

    pub(crate) fn single_generation_prefix(&self) -> Option<(u32, u32)> {
        if self.invalid_bounds > 0 {
            return None;
        }
        if self.primary_count == 0 {
            return Some((0, 0));
        }
        if !self.extra_generations.is_empty() {
            return None;
        }
        Some((self.primary_generation, self.max_end))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use record_storage::{RecordLimits, decode, encode};

    #[test]
    fn domain_relative_spellings_and_record_round_trip_stay_consistent() {
        let mut table = DomainDeclarationTable::default();
        let mut roster = HandleSpan::empty();
        let symbol = SymbolHandle::from_arena_index(7);
        let first = table.append_to_span(
            &mut roster,
            DomainDefinition {
                symbol,
                name: Identifier::from("pkg::Carrier::NonZero"),
                ..Default::default()
            },
        );
        assert_eq!(
            table.positions_for_relative_spelling(roster, "pkg::Carrier::NonZero"),
            vec![0]
        );
        assert_eq!(
            table.positions_for_relative_spelling(roster, "Carrier::NonZero"),
            vec![0]
        );
        assert_eq!(
            table.positions_for_relative_spelling(roster, "NonZero"),
            vec![0]
        );

        table.get_mut(first).name = Identifier::from("Bounded");
        assert!(
            table
                .positions_for_relative_spelling(roster, "NonZero")
                .is_empty()
        );
        assert_eq!(
            table.positions_for_relative_spelling(roster, "Bounded"),
            vec![0]
        );

        let limits = RecordLimits::default();
        let bytes = encode(&table, limits).unwrap();
        let recovered: DomainDeclarationTable = decode(&bytes, limits).unwrap();
        assert_eq!(recovered, table);
        assert_eq!(
            recovered.positions_for_relative_spelling(roster, "Bounded"),
            vec![0]
        );
        assert_eq!(recovered.positions_for_symbol(roster, symbol), vec![0]);
    }
}
