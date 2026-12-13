use super::CompletedValueCapture;
use super::ValueCaptureOwner;
use crate::source_state::name::Identifier;
use crate::source_state::remapped;
use crate::source_state::values::expression::{
    ExpressionHandle, ExpressionNode, ExpressionTable, MatchPattern, TableAtomicExpression,
    TableBinaryExpression, TableBorrowExpression, TableCallExpression, TableCastExpression,
    TableIndexedExpression, TableMatchArm, TableMatchExpression, TableMemberExpression,
    TableNamePath, TableRangeExpression, TableStructLiteral, TableStructLiteralField,
    TableUnaryExpression,
};
use arena::{Handle, HandleSpan};

const SMALL_COPY_MAP_INLINE: usize = 16;
const SMALL_COPY_MAP_SPILL_INITIAL_SLOTS: usize = 64;

#[inline]
fn handle_key<T>(handle: Handle<T>) -> (u32, u32) {
    (handle.arena_index(), handle.generation())
}

#[inline]
fn handle_slot_hash<T>(handle: Handle<T>) -> u64 {
    let low = handle.arena_index() as u64;
    let generation_part = handle.generation() as u64;
    let mixed_a = low ^ (low << 17) ^ (low >> 7) ^ (generation_part << 29) ^ (generation_part >> 3);
    let mixed_b = mixed_a ^ (mixed_a >> 33);
    mixed_b ^ (mixed_b >> 16)
}

enum SmallHandleMap<T> {
    Inline {
        entries: [(Handle<T>, Handle<T>); SMALL_COPY_MAP_INLINE],
        len: usize,
    },
    Spilled {
        slots: Vec<Option<(Handle<T>, Handle<T>)>>,
        count: usize,
    },
}

impl<T> Default for SmallHandleMap<T> {
    fn default() -> Self {
        Self::Inline {
            entries: [(Handle::invalid(), Handle::invalid()); SMALL_COPY_MAP_INLINE],
            len: 0,
        }
    }
}

impl<T> SmallHandleMap<T> {
    fn get(&self, key: Handle<T>) -> Option<Handle<T>> {
        match self {
            Self::Inline { entries, len } => entries[..*len]
                .iter()
                .find_map(|&(original, copied)| (original == key).then_some(copied)),
            Self::Spilled { slots, .. } => {
                let mask = slots.len() - 1;
                let mut slot_index = (handle_slot_hash(key) as usize) & mask;
                loop {
                    let (original, copied) = slots[slot_index]?;
                    if original == key {
                        return Some(copied);
                    }
                    slot_index = (slot_index + 1) & mask;
                }
            }
        }
    }

    fn upsert_into_slots(
        slots: &mut [Option<(Handle<T>, Handle<T>)>],
        key: Handle<T>,
        value: Handle<T>,
    ) -> bool {
        let mask = slots.len() - 1;
        let mut slot_index = (handle_slot_hash(key) as usize) & mask;
        loop {
            match slots[slot_index] {
                None => {
                    slots[slot_index] = Some((key, value));
                    return true;
                }
                Some((existing_key, _)) if existing_key == key => {
                    slots[slot_index] = Some((key, value));
                    return false;
                }
                Some(_) => {
                    slot_index = (slot_index + 1) & mask;
                }
            }
        }
    }

    fn rehash_slots(slots: &mut Vec<Option<(Handle<T>, Handle<T>)>>, new_slot_count: usize) {
        let mut next_slots = vec![None; new_slot_count];
        let mask = new_slot_count - 1;
        for (key, value) in slots.drain(..).flatten() {
            let mut slot_index = (handle_slot_hash(key) as usize) & mask;
            while next_slots[slot_index].is_some() {
                slot_index = (slot_index + 1) & mask;
            }
            next_slots[slot_index] = Some((key, value));
        }
        *slots = next_slots;
    }

    fn insert(&mut self, key: Handle<T>, value: Handle<T>) {
        match self {
            Self::Inline { entries, len } => {
                for (original, copied) in &mut entries[..*len] {
                    if *original == key {
                        *copied = value;
                        return;
                    }
                }
                if *len < SMALL_COPY_MAP_INLINE {
                    entries[*len] = (key, value);
                    *len += 1;
                } else {
                    let mut slots = vec![None; SMALL_COPY_MAP_SPILL_INITIAL_SLOTS];
                    let mut count = 0usize;
                    for &(existing_key, existing_value) in &entries[..*len] {
                        if Self::upsert_into_slots(&mut slots, existing_key, existing_value) {
                            count += 1;
                        }
                    }
                    if Self::upsert_into_slots(&mut slots, key, value) {
                        count += 1;
                    }
                    *self = Self::Spilled { slots, count };
                }
            }
            Self::Spilled { slots, count } => {
                if (*count + 1) * 2 > slots.len() {
                    let next_len = slots.len() * 2;
                    Self::rehash_slots(slots, next_len);
                }
                if Self::upsert_into_slots(slots, key, value) {
                    *count += 1;
                }
            }
        }
    }
}

#[derive(Default)]
struct CopyGraph {
    expressions: Vec<(ExpressionHandle, ExpressionHandle)>,
    expression_index: SmallHandleMap<ExpressionNode>,
    subjects: Vec<(Handle<CompletedValueCapture>, Handle<CompletedValueCapture>)>,
    subject_index: SmallHandleMap<CompletedValueCapture>,
    build_calls: Vec<(
        Handle<super::BuildSelectionCall>,
        Handle<super::BuildSelectionCall>,
    )>,
}

impl CopyGraph {
    fn find_expression(&self, original: ExpressionHandle) -> Option<ExpressionHandle> {
        self.expression_index.get(original)
    }

    fn record_expression(&mut self, original: ExpressionHandle, copied: ExpressionHandle) {
        self.expressions.push((original, copied));
        self.expression_index.insert(original, copied);
    }

    fn find_subject(
        &self,
        original: Handle<CompletedValueCapture>,
    ) -> Option<Handle<CompletedValueCapture>> {
        self.subject_index.get(original)
    }

    fn record_subject(
        &mut self,
        original: Handle<CompletedValueCapture>,
        copied: Handle<CompletedValueCapture>,
    ) {
        self.subjects.push((original, copied));
        self.subject_index.insert(original, copied);
    }
}
use symbols::SymbolHandle;

pub struct ExpressionCopy {
    pub root: ExpressionHandle,
    pub correspondence: Vec<(ExpressionHandle, ExpressionHandle)>,
}

#[derive(Clone, Copy)]
enum CopySource<'source> {
    Own,
    Table(&'source ExpressionTable),
}

impl<'source> CopySource<'source> {
    fn table<'table>(self, destination: &'table ExpressionTable) -> &'table ExpressionTable
    where
        'source: 'table,
    {
        match self {
            Self::Own => destination,
            Self::Table(source) => source,
        }
    }
}

fn retain_every_field(_: &TableStructLiteral, _: &TableStructLiteralField) -> bool {
    true
}

#[cfg(test)]
mod correspondence_tests;

#[cfg(test)]
mod small_handle_map_tests {
    use super::{CopyGraph, ExpressionHandle, SMALL_COPY_MAP_INLINE, SmallHandleMap};
    use arena::Handle;

    #[test]
    fn copy_graph_small_handle_map_spills_rehashes_and_overwrites_cleanly() {
        let mut graph = CopyGraph::default();
        for i in 1..=(SMALL_COPY_MAP_INLINE as u32) {
            let k: ExpressionHandle = Handle::from_parts(i, 1);
            let v: ExpressionHandle = Handle::from_parts(i * 10, 1);
            graph.record_expression(k, v);
            assert_eq!(graph.find_expression(k), Some(v));
        }
        assert!(matches!(
            graph.expression_index,
            SmallHandleMap::Inline { .. }
        ));

        for i in 1..=80u32 {
            let k: ExpressionHandle = Handle::from_parts(100 + i, 2);
            let v: ExpressionHandle = Handle::from_parts(1000 + i, 2);
            graph.record_expression(k, v);
            assert_eq!(graph.find_expression(k), Some(v));
        }
        assert!(matches!(
            graph.expression_index,
            SmallHandleMap::Spilled { count, ref slots } if count == SMALL_COPY_MAP_INLINE + 80 && slots.len() >= 256
        ));

        let existing: ExpressionHandle = Handle::from_parts(1, 1);
        let updated: ExpressionHandle = Handle::from_parts(9999, 3);
        graph.record_expression(existing, updated);
        assert_eq!(graph.find_expression(existing), Some(updated));
        assert_eq!(graph.find_expression(Handle::from_parts(999, 9)), None);
    }
}

impl ExpressionTable {
    fn copy_build_selection_call(
        &mut self,
        source: CopySource<'_>,
        request: Handle<super::BuildSelectionCall>,
        copies: &mut CopyGraph,
    ) -> Handle<super::BuildSelectionCall> {
        if !request.is_valid() {
            return request;
        }
        let key = handle_key(request);
        match copies
            .build_calls
            .binary_search_by_key(&key, |&(original, _)| handle_key(original))
        {
            Ok(position) => copies.build_calls[position].1,
            Err(position) => {
                let original = source
                    .table(self)
                    .build_selection_call(request)
                    .expect("copied Build call keeps its exact operation generation")
                    .clone();
                let copied = self.insert_build_selection_call(original);
                copies.build_calls.insert(position, (request, copied));
                copied
            }
        }
    }

    pub fn copy_graph(
        &mut self,
        source: Option<&ExpressionTable>,
        expression: ExpressionHandle,
    ) -> ExpressionCopy {
        let source = source.map_or(CopySource::Own, CopySource::Table);
        let mut copies = CopyGraph::default();
        let root = self.copy_subtree_with_occurrences(
            source,
            expression,
            &retain_every_field,
            &mut copies,
        );
        ExpressionCopy {
            root,
            correspondence: copies.expressions,
        }
    }

    pub(crate) fn remap_static_application(
        &mut self,
        handle: crate::source_state::static_applications::StaticMachineApplicationHandle,
        symbols: crate::source_state::SymbolRebinding<'_>,
    ) {
        if !handle.is_valid() {
            return;
        }
        let application = self.static_machine_application_mut(handle);
        application.lexical_owner = remapped(application.lexical_owner, symbols);
        self.remap_static_application_operands(handle, symbols);
        if !self.static_machine_application_bindings(handle).is_empty() {
            let subject_expressions = self
                .static_machine_application_bindings(handle)
                .iter()
                .filter_map(|binding| {
                    match &binding.value {
                    crate::source_state::static_applications::StaticMachineBindingValue::RuntimeValue {
                        expression,
                        ..
                    } if expression.is_valid() => Some(*expression),
                    _ => None,
                }
                })
                .collect::<Vec<_>>();
            let mut bindings = self.static_machine_application_bindings(handle).to_vec();
            for binding in &mut bindings {
                self.remap_static_binding_symbols(binding, symbols.authored());
            }
            self.static_machine_application_bindings_mut(handle)
                .clone_from_slice(&bindings);
            for expression in subject_expressions {
                self.remap_symbols_in(expression, symbols);
            }
        }
    }

    fn copy_static_machine_application(
        &mut self,
        source: CopySource<'_>,
        application: crate::source_state::static_applications::StaticMachineApplicationHandle,
        copies: &mut CopyGraph,
    ) -> crate::source_state::static_applications::StaticMachineApplicationHandle {
        if !application.is_valid() {
            return application;
        }
        let origin = source.table(self);
        let declaration = origin.static_machine_application(application).clone();
        let mut arguments = if origin
            .static_machine_application_arguments(application)
            .is_empty()
        {
            Vec::new()
        } else {
            origin
                .static_machine_application_arguments(application)
                .to_vec()
        };
        let mut bindings = if origin
            .static_machine_application_bindings(application)
            .is_empty()
        {
            Vec::new()
        } else {
            origin
                .static_machine_application_bindings(application)
                .to_vec()
        };
        let mut selected = if origin
            .static_machine_application_selected_machines(application)
            .is_empty()
        {
            Vec::new()
        } else {
            origin
                .static_machine_application_selected_machines(application)
                .to_vec()
        };
        let lifetimes = if origin
            .static_machine_application_lifetimes(application)
            .is_empty()
        {
            Vec::new()
        } else {
            origin
                .static_machine_application_lifetimes(application)
                .to_vec()
        };
        for argument in &mut arguments {
            *argument = match source {
                CopySource::Own => self.copy_static_argument_from_self(argument),
                CopySource::Table(table) => self.copy_static_argument_from(table, argument),
            };
        }
        for argument in &mut selected {
            *argument = match source {
                CopySource::Own => self.copy_static_argument_from_self(argument),
                CopySource::Table(table) => self.copy_static_argument_from(table, argument),
            };
        }
        for binding in &mut bindings {
            if let crate::source_state::static_applications::StaticMachineBindingValue::RuntimeValue {
                expression,
                ..
            } = &mut binding.value
                && expression.is_valid()
            {
                *expression = self.copy_subtree_with_occurrences(
                    source,
                    *expression,
                    &retain_every_field,
                    copies,
                );
            }
            if let crate::source_state::static_applications::StaticMachineBindingValue::Machine(
                argument,
            )
            | crate::source_state::static_applications::StaticMachineBindingValue::Proof(
                argument,
            )
            | crate::source_state::static_applications::StaticMachineBindingValue::Conformance(
                argument,
            ) = &mut binding.value
            {
                *argument = match source {
                    CopySource::Own => self.copy_static_argument_from_self(argument),
                    CopySource::Table(table) => {
                        self.copy_static_argument_from(table, argument)
                    }
                };
            }
        }
        let copy = self.retain_static_machine_application(
            declaration.registration_operation,
            declaration.target,
            &arguments,
        );
        {
            let copied_app = self.static_machine_application_mut(copy);
            copied_app.lexical_owner = declaration.lexical_owner;
            copied_app.source_record_receiver = declaration.source_record_receiver;
            copied_app.binding_declaration = declaration.binding_declaration;
            copied_app.conformance_selection =
                declaration.conformance_selection.map(|mut selection| {
                    selection.application = None;
                    selection
                });
        }
        if !bindings.is_empty() {
            self.set_static_machine_application_bindings(copy, &bindings);
        }
        if !selected.is_empty() {
            self.set_static_machine_application_selected_machines(copy, &selected);
        }
        if !lifetimes.is_empty() || declaration.lifetime_binding_declaration.is_valid() {
            self.set_static_machine_application_lifetimes(
                copy,
                declaration.lifetime_binding_declaration,
                &lifetimes,
            );
        }
        copy
    }

    pub fn replace_with_existing(
        &mut self,
        destination: ExpressionHandle,
        source: ExpressionHandle,
    ) {
        let component = if self.direct_pattern_component(destination)
            == Some(language_core::PatternComponent::Case)
            || self.direct_pattern_component(source) == Some(language_core::PatternComponent::Case)
        {
            language_core::PatternComponent::Case
        } else {
            language_core::PatternComponent::Fields
        };
        let node = self.expression(source).clone();
        let occurrences = self.metadata(source).authored_selection_occurrences;
        let build_inputs = self
            .build_selection_inputs(source)
            .expect("replaced expression keeps its Build input association")
            .cloned();
        let source_span = self.source_span(source);
        let materialization_source = self.materialization_source(source);
        let materialization_source = if materialization_source == destination {
            self.insert_copy(materialization_source)
        } else {
            materialization_source
        };
        let carrier = self.constructed_value_type_reference(source);
        let resolved_domain_cast = self.metadata(source).resolved_domain_cast;
        *self.expression_mut(destination) = node;
        self.set_pattern_component(destination, component);
        self.set_source_span(destination, source_span);
        self.metadata_mut(destination)
            .authored_selection_occurrences = occurrences;
        self.metadata_mut(destination).materialization_source = materialization_source;
        self.metadata_mut(destination).resolved_domain_cast = resolved_domain_cast;
        self.build_selection_inputs.0[super::source_span_index(destination)] = build_inputs;
        if carrier.is_valid() {
            self.set_constructed_value_type_reference(destination, carrier);
        } else {
            self.metadata_mut(destination).constructed_value_type = Default::default();
        }
        self.metadata_mut(destination).construction_required_type = Default::default();
    }

    pub fn copy_from(
        &mut self,
        source: &ExpressionTable,
        expression: ExpressionHandle,
    ) -> ExpressionHandle {
        self.copy_subtree(CopySource::Table(source), expression, &retain_every_field)
    }

    pub fn insert_copy(&mut self, expression: ExpressionHandle) -> ExpressionHandle {
        self.copy_subtree(CopySource::Own, expression, &retain_every_field)
    }

    pub fn remap_symbols_in<'scope>(
        &mut self,
        root: ExpressionHandle,
        symbols: impl Into<crate::source_state::SymbolRebinding<'scope>>,
    ) {
        let symbols = symbols.into();
        let mut visited = Vec::new();
        let mut visited_index = Vec::new();
        self.remap_symbols_in_inner(root, symbols, &mut visited, &mut visited_index);
    }

    pub(crate) fn remap_symbols_in_with_visited(
        &mut self,
        root: ExpressionHandle,
        symbols: crate::source_state::SymbolRebinding<'_>,
        visited: &mut Vec<ExpressionHandle>,
    ) {
        let mut visited_index = visited
            .iter()
            .map(|&handle| handle_key(handle))
            .collect::<Vec<_>>();
        if visited_index.len() > 1 {
            visited_index.sort_unstable();
        }
        self.remap_symbols_in_inner(root, symbols, visited, &mut visited_index);
    }

    fn remap_symbols_in_inner(
        &mut self,
        root: ExpressionHandle,
        symbols: crate::source_state::SymbolRebinding<'_>,
        visited: &mut Vec<ExpressionHandle>,
        visited_index: &mut Vec<(u32, u32)>,
    ) {
        if !root.is_valid() {
            return;
        }
        let root_key = handle_key(root);
        match visited_index.binary_search(&root_key) {
            Ok(_) => return,
            Err(position) => {
                visited_index.insert(position, root_key);
                visited.push(root);
            }
        }
        self.remap_symbols_in_inner(
            self.materialization_source(root),
            symbols,
            visited,
            visited_index,
        );
        let span_index = super::source_span_index(root);
        if self
            .build_selection_inputs
            .0
            .get(span_index)
            .is_some_and(Option::is_some)
            && let Some(Some(inputs)) = self.build_selection_inputs.0.get_mut(span_index)
        {
            inputs.lexical_owner = remapped(inputs.lexical_owner, symbols);
            for input in &mut inputs.inputs {
                input.resolved_target = input
                    .resolved_target
                    .map(|target| remapped(target, symbols));
            }
        }

        if !self.executable_domain_tests(root).is_empty() {
            let mut tests = self.executable_domain_tests(root).to_vec();
            for test in &mut tests {
                self.remap_symbols_in_inner(test.subject, symbols, visited, visited_index);
                test.domain = remapped(test.domain, symbols);
            }
            self.replace_executable_domain_tests(root, tests);
        }

        match self.expression(root) {
            ExpressionNode::SavedSubject(_)
            | ExpressionNode::TypeExpression(_)
            | crate::source_state::spelled_literal_expression_pattern!() => return,
            // `remap_statement_symbols` remaps the block's statements.
            ExpressionNode::Block(block) => {
                let tail = block.tail;
                self.remap_symbols_in_inner(tail, symbols, visited, visited_index);
                return;
            }
            ExpressionNode::ArrayLiteral(values) => {
                let values = *values;
                if !values.is_empty() {
                    let children = self.expression_handles(values).to_vec();
                    for child in children {
                        self.remap_symbols_in_inner(child, symbols, visited, visited_index);
                    }
                }
                return;
            }
            ExpressionNode::Atomic(atomic) => {
                let atomic = *atomic;
                for input in atomic.inputs() {
                    self.remap_symbols_in_inner(input, symbols, visited, visited_index);
                }
                self.remap_symbols_in_inner(atomic.result, symbols, visited, visited_index);
                return;
            }
            ExpressionNode::Binary(binary) => {
                let (left, right) = (binary.left, binary.right);
                self.remap_symbols_in_inner(left, symbols, visited, visited_index);
                self.remap_symbols_in_inner(right, symbols, visited, visited_index);
                return;
            }
            ExpressionNode::Cast(cast) => {
                let value = cast.value;
                self.remap_symbols_in_inner(value, symbols, visited, visited_index);
                return;
            }
            ExpressionNode::Indexed(indexed) => {
                let (collection, index) = (indexed.collection, indexed.index);
                self.remap_symbols_in_inner(collection, symbols, visited, visited_index);
                self.remap_symbols_in_inner(index, symbols, visited, visited_index);
                return;
            }
            ExpressionNode::Member(member) => {
                let receiver = member.receiver;
                let field_remap = match member.selection {
                    crate::source_state::expression::MemberSelection::Field(symbol) => {
                        let next = remapped(symbol, symbols);
                        (next != symbol).then_some(next)
                    }
                    _ => None,
                };
                self.remap_symbols_in_inner(receiver, symbols, visited, visited_index);
                if let Some(next_symbol) = field_remap
                    && let ExpressionNode::Member(member) = self.expression_mut(root)
                    && let crate::source_state::expression::MemberSelection::Field(symbol) =
                        &mut member.selection
                {
                    *symbol = next_symbol;
                }
                return;
            }
            ExpressionNode::Borrow(inner) => {
                let target = inner.target;
                self.remap_symbols_in_inner(target, symbols, visited, visited_index);
                return;
            }
            ExpressionNode::Name(path) => {
                let static_application = path.static_application;
                let head_symbol = path.head_symbol;
                let symbol = path.symbol;
                let reserved_result_of = path.reserved_result_of;
                let member_symbols = path.member_symbols;
                let name_symbols = if static_application.is_valid() {
                    symbols.authored()
                } else {
                    symbols.execution()
                };
                if let Some(mut application) = self.static_member(static_application).cloned() {
                    self.remap_static_argument_symbols(&mut application, name_symbols);
                    *self
                        .static_member_mut(static_application)
                        .expect("declaration application remains in its owning table") =
                        application;
                }
                let next_head = remapped(head_symbol, name_symbols);
                let next_symbol = remapped(symbol, name_symbols);
                let next_reserved = remapped(reserved_result_of, symbols.execution());
                if next_head != head_symbol
                    || next_symbol != symbol
                    || next_reserved != reserved_result_of
                {
                    let ExpressionNode::Name(current) = self.expression_mut(root) else {
                        unreachable!();
                    };
                    current.head_symbol = next_head;
                    current.symbol = next_symbol;
                    current.reserved_result_of = next_reserved;
                }
                for member_symbol in self
                    .name_path_member_symbols
                    .span_mut_or_empty(member_symbols)
                {
                    *member_symbol = remapped(*member_symbol, name_symbols);
                }
                return;
            }
            ExpressionNode::Range(range) => {
                let (start, end) = (range.start, range.end);
                self.remap_symbols_in_inner(start, symbols, visited, visited_index);
                self.remap_symbols_in_inner(end, symbols, visited, visited_index);
                return;
            }
            ExpressionNode::StructLiteral(literal) => {
                let fields = literal.fields;
                if !fields.is_empty() {
                    let children: Vec<_> = self
                        .struct_fields(fields)
                        .iter()
                        .map(|field| field.value)
                        .collect();
                    for child in children {
                        self.remap_symbols_in_inner(child, symbols, visited, visited_index);
                    }
                }
                return;
            }
            ExpressionNode::Unary(unary) => {
                let operand = unary.operand;
                self.remap_symbols_in_inner(operand, symbols, visited, visited_index);
                return;
            }
            ExpressionNode::Match(_)
            | ExpressionNode::MachineValue(_)
            | ExpressionNode::Call(_) => {}
        }

        let node = self.expression(root).clone();
        match node {
            ExpressionNode::Match(dispatch) => {
                for subject in self.match_subject_values(dispatch).collect::<Vec<_>>() {
                    self.remap_symbols_in_inner(subject, symbols, visited, visited_index);
                }
                if !dispatch.arms.is_empty() {
                    let arms = self.match_arms(dispatch.arms).to_vec();
                    for arm in arms {
                        for pattern in self.match_row_dependencies(&arm).collect::<Vec<_>>() {
                            self.remap_symbols_in_inner(pattern, symbols, visited, visited_index);
                        }
                        if !arm.patterns.is_empty() {
                            for component in self.match_patterns(arm.patterns).to_vec() {
                                if let MatchPattern::Destructure(pattern) = component {
                                    for position in 0..pattern.fields.count() {
                                        let field = self
                                            .match_field_mut(pattern.fields.handle_at(position));
                                        field.field_symbol = remapped(field.field_symbol, symbols);
                                    }
                                }
                            }
                        }
                        self.remap_symbols_in_inner(arm.value, symbols, visited, visited_index);
                    }
                }
            }
            ExpressionNode::MachineValue(mut value) => {
                self.remap_static_argument_symbols(&mut value.selected, symbols.execution());
                self.remap_static_application(value.application, symbols);
                value.conformance = remapped(value.conformance, symbols);
                value.requirement = remapped(value.requirement, symbols);
                if let Some(binding) = &mut value.requirement_binding {
                    binding.trait_symbol = remapped(binding.trait_symbol, symbols);
                    binding.declaring_trait_symbol =
                        remapped(binding.declaring_trait_symbol, symbols);
                    binding.requirement_symbol = remapped(binding.requirement_symbol, symbols);
                }
                if let ExpressionNode::MachineValue(current) = self.expression_mut(root) {
                    *current = value;
                }
            }
            ExpressionNode::Call(mut call) => {
                if let Some(binding) = call.runtime_call {
                    self.remap_symbols_in_inner(binding.callee, symbols, visited, visited_index);
                }
                self.remap_symbols_in_inner(call.receiver, symbols, visited, visited_index);
                self.remap_static_application(call.authored_machine_application, symbols);
                if !call.arguments.is_empty() {
                    let arguments = self.expression_handles(call.arguments).to_vec();
                    for argument in arguments {
                        self.remap_symbols_in_inner(argument, symbols, visited, visited_index);
                    }
                }
                call.target_symbol = remapped(call.target_symbol, symbols);
                call.callback_result_relation = remapped(call.callback_result_relation, symbols);
                if let Some(binding) = &mut call.authored_call_binding {
                    binding.selected = remapped(binding.selected, symbols);
                }
                if let Some(request) = &mut call.installed_interrupt_operation {
                    request.registrar_trait = remapped(request.registrar_trait, symbols);
                }
                call.visit_static_arguments_mut(|argument| {
                    self.remap_static_argument_symbols(argument, symbols.execution())
                });
                *self.expression_mut(root) = ExpressionNode::Call(call);
            }
            _ => unreachable!("handled all other variants above"),
        }
    }

    /// Copy the existing call inputs and application into this table.
    /// The caller assigns the new invocation owner and judges it; the
    /// original application's tuple and scope remain untouched.
    pub fn copy_call_operands_from(
        &mut self,
        source: &ExpressionTable,
        expressions: &[ExpressionHandle],
        application: crate::source_state::static_applications::StaticMachineApplicationHandle,
    ) -> (
        HandleSpan<ExpressionHandle>,
        Vec<(Handle<CompletedValueCapture>, ValueCaptureOwner)>,
        crate::source_state::static_applications::StaticMachineApplicationHandle,
    ) {
        let mut copies = CopyGraph::default();
        let expressions = self.copy_expression_list_with_occurrences(
            CopySource::Table(source),
            expressions,
            &retain_every_field,
            &mut copies,
        );
        let application = self.copy_static_machine_application(
            CopySource::Table(source),
            application,
            &mut copies,
        );
        (
            expressions,
            copies
                .subjects
                .into_iter()
                .map(|(original, capture)| (capture, source.value_capture(original).owner))
                .collect(),
            application,
        )
    }

    pub fn relocate_statement_operand_captures(
        &mut self,
        source: crate::source_state::statement::StatementHandle,
        target: crate::source_state::statement::StatementHandle,
    ) {
        let captures = self
            .completed_values
            .iter()
            .filter_map(|(capture, value)| {
                matches!(value.owner,
                    ValueCaptureOwner::StatementArgument { call, .. } if call == source
                )
                .then_some((capture, value.owner))
            })
            .collect::<Vec<_>>();
        self.rebind_statement_operand_captures(&captures, source, target);
    }

    pub(crate) fn rebind_statement_operand_captures(
        &mut self,
        captures: &[(Handle<CompletedValueCapture>, ValueCaptureOwner)],
        source: crate::source_state::statement::StatementHandle,
        target: crate::source_state::statement::StatementHandle,
    ) {
        for &(capture, owner) in captures {
            if let ValueCaptureOwner::StatementArgument { call, position } = owner
                && call == source
            {
                self.completed_values.get_mut(capture).owner =
                    ValueCaptureOwner::StatementArgument {
                        call: target,
                        position,
                    };
            }
        }
    }

    fn copy_subtree<RetainField>(
        &mut self,
        source: CopySource<'_>,
        expression: ExpressionHandle,
        retain: &RetainField,
    ) -> ExpressionHandle
    where
        RetainField: Fn(&TableStructLiteral, &TableStructLiteralField) -> bool,
    {
        self.copy_subtree_with_occurrences(source, expression, retain, &mut CopyGraph::default())
    }

    fn copy_subtree_with_occurrences<RetainField>(
        &mut self,
        source: CopySource<'_>,
        expression: ExpressionHandle,
        retain: &RetainField,
        copies: &mut CopyGraph,
    ) -> ExpressionHandle
    where
        RetainField: Fn(&TableStructLiteral, &TableStructLiteralField) -> bool,
    {
        if !expression.is_valid() {
            return expression;
        }
        if let Some(copied) = copies.find_expression(expression) {
            return copied;
        }
        let origin = source.table(self);
        let source_span = origin.source_span(expression);
        let unresolved_name = origin.unresolved_name(expression);
        let component = origin
            .direct_pattern_component(expression)
            .expect("copied expression retains its component row");
        let materialization_source = origin.materialization_source(expression);
        let domain_tests = if origin.executable_domain_tests(expression).is_empty() {
            Vec::new()
        } else {
            origin.executable_domain_tests(expression).to_vec()
        };
        let carrier = origin.constructed_value_type_reference(expression);
        let required = origin.construction_required_type_reference(expression);
        let occurrences = if origin
            .metadata(expression)
            .authored_selection_occurrences
            .is_empty()
        {
            Vec::new()
        } else {
            origin
                .authored_selection_occurrences(expression)
                .collect::<Vec<_>>()
        };
        let build_inputs = origin
            .build_selection_inputs(expression)
            .expect("copied expression keeps its exact Build input association")
            .cloned();
        let copied = match origin.expression(expression).clone() {
            // The statements live in the statement table; a statement
            // copy (`copy_statement_nodes_with_type_expressions`) gives
            // each copied block statements of its own.
            ExpressionNode::Block(block) => {
                let tail = self.copy_subtree_with_occurrences(source, block.tail, retain, copies);
                self.insert(ExpressionNode::Block(super::TableBlockExpression {
                    statements: block.statements,
                    tail,
                }))
            }
            ExpressionNode::Match(dispatch) => {
                let originals = source.table(self).match_captures(dispatch).to_vec();
                let captures = originals
                    .into_iter()
                    .map(|capture| self.copy_match_subject(source, capture, retain, copies))
                    .collect::<Vec<_>>();
                let subjects = self.insert_match_captures(captures);
                let source_arms = source.table(self).match_arms(dispatch.arms).to_vec();
                let mut arms = Vec::with_capacity(source_arms.len());
                for arm in source_arms {
                    let components = source.table(self).match_patterns(arm.patterns).to_vec();
                    let patterns = components
                        .into_iter()
                        .map(|component| match component {
                            MatchPattern::Value(value) => MatchPattern::Value(
                                self.copy_subtree_with_occurrences(source, value, retain, copies),
                            ),
                            MatchPattern::Wildcard => MatchPattern::Wildcard,
                            MatchPattern::Destructure(pattern) => MatchPattern::Destructure(
                                self.copy_destructure_pattern(source, pattern, retain, copies),
                            ),
                        })
                        .collect::<Vec<_>>();
                    arms.push(TableMatchArm {
                        patterns: self.insert_match_patterns(patterns),
                        guard: self
                            .copy_subtree_with_occurrences(source, arm.guard, retain, copies),
                        value: self
                            .copy_subtree_with_occurrences(source, arm.value, retain, copies),
                        source_span: arm.source_span,
                    });
                }
                let arms = self.insert_match_arms(arms);
                self.insert(ExpressionNode::Match(TableMatchExpression {
                    subjects,
                    arms,
                }))
            }
            ExpressionNode::SavedSubject(saved) => {
                let copied_capture = copies.find_subject(saved.capture);
                if copied_capture.is_none() && matches!(source, CopySource::Own) {
                    self.insert(ExpressionNode::SavedSubject(saved))
                } else {
                    let capture = self.copy_match_subject(source, saved.capture, retain, copies);
                    let pattern_head = self.copy_subtree_with_occurrences(
                        source,
                        saved.pattern_head,
                        retain,
                        copies,
                    );
                    self.insert(ExpressionNode::SavedSubject(super::TableSavedSubject {
                        component: saved.component,
                        capture,
                        pattern_head,
                    }))
                }
            }
            ExpressionNode::ArrayLiteral(values) => {
                let values = self.copy_expression_span(source, values, retain, copies);
                self.insert(ExpressionNode::ArrayLiteral(values))
            }
            ExpressionNode::Atomic(atomic) => {
                let value =
                    self.copy_subtree_with_occurrences(source, atomic.value, retain, copies);
                let result = self.copy_optional_subtree(source, atomic.result, retain, copies);
                let exchange_operands = atomic.exchange_operands.map(|operands| {
                    operands.map(|operand| {
                        self.copy_subtree_with_occurrences(source, operand, retain, copies)
                    })
                });
                self.insert(ExpressionNode::Atomic(TableAtomicExpression {
                    value,
                    exchange_operands,
                    result,
                    ordering: atomic.ordering,
                    result_custody: atomic.result_custody,
                }))
            }
            ExpressionNode::Binary(binary) => {
                let left = self.copy_subtree_with_occurrences(source, binary.left, retain, copies);
                let right =
                    self.copy_subtree_with_occurrences(source, binary.right, retain, copies);
                self.insert(ExpressionNode::Binary(TableBinaryExpression {
                    policy: binary.policy,
                    policy_operands: binary.policy_operands,
                    negation: binary.negation,
                    left,
                    operator: binary.operator,
                    right,
                }))
            }
            ExpressionNode::Boolean(value) => self.insert(ExpressionNode::Boolean(value)),
            ExpressionNode::Cast(cast) => {
                let value = self.copy_subtree_with_occurrences(source, cast.value, retain, copies);
                let target_label = self.copy_name_path_members(source, cast.target_label);
                let semantic_domain = self.copy_name_path_members(source, cast.semantic_domain);
                self.insert(ExpressionNode::Cast(TableCastExpression {
                    value,
                    target_type: cast.target_type,
                    operand_type: cast.operand_type,
                    recast_storage_type: cast.recast_storage_type,
                    result_type: cast.result_type,
                    target_label,
                    domain: cast.domain,
                    semantic_domain,
                    semantic_domain_arguments: cast.semantic_domain_arguments,
                    semantic_domain_symbol: cast.semantic_domain_symbol,
                    semantic_domain_id: cast.semantic_domain_id,
                    form: cast.form,
                }))
            }
            ExpressionNode::MachineValue(value) => {
                let mut value = value;
                value.selected = match source {
                    CopySource::Own => self.copy_static_argument_from_self(&value.selected),
                    CopySource::Table(table) => {
                        self.copy_static_argument_from(table, &value.selected)
                    }
                };
                value.application =
                    self.copy_static_machine_application(source, value.application, copies);
                self.insert(ExpressionNode::MachineValue(value))
            }
            ExpressionNode::Call(call) => {
                let runtime_call = call.runtime_call.map(|binding| {
                    crate::source_state::callable_values::RuntimeCallBinding {
                        callee: self.copy_subtree_with_occurrences(
                            source,
                            binding.callee,
                            retain,
                            copies,
                        ),
                        contract: binding.contract,
                    }
                });
                let receiver = self.copy_optional_subtree(source, call.receiver, retain, copies);
                let arguments = self.copy_expression_span(source, call.arguments, retain, copies);
                let mut call = call;
                call.visit_static_arguments_mut(|argument| {
                    *argument = match source {
                        CopySource::Own => self.copy_static_argument_from_self(argument),
                        CopySource::Table(table) => self.copy_static_argument_from(table, argument),
                    };
                });
                let build_selection =
                    self.copy_build_selection_call(source, call.build_selection, copies);
                let authored_machine_application = self.copy_static_machine_application(
                    source,
                    call.authored_machine_application,
                    copies,
                );
                self.insert(ExpressionNode::Call(Box::new(TableCallExpression {
                    authored_operator: call.authored_operator,
                    runtime_call,
                    authored_call_selection: call.authored_call_selection,
                    authored_call_binding: call.authored_call_binding,
                    authored_machine_application,
                    requirement_application: call.requirement_application,
                    exact_coercion_target: call.exact_coercion_target,
                    receiver,
                    target_symbol: call.target_symbol,
                    target: call.target,
                    static_requirement_dispatch: call.static_requirement_dispatch,
                    static_machine_parameter: call.static_machine_parameter,
                    callback_result_relation: call.callback_result_relation,
                    machine_arguments: call.machine_arguments,
                    quotient_operation: call.quotient_operation,
                    private_layout_operation: call.private_layout_operation,
                    installed_interrupt_operation: call.installed_interrupt_operation,
                    layout_query: call.layout_query,
                    native_code_layout: call.native_code_layout,
                    build_selection,
                    arguments,
                    evidence_arguments: call.evidence_arguments,
                    operational_acknowledgement: call.operational_acknowledgement,
                })))
            }
            ExpressionNode::Float(value) => self.insert(ExpressionNode::Float(value)),
            ExpressionNode::UndeterminedNaN(format) => {
                self.insert(ExpressionNode::UndeterminedNaN(format))
            }
            ExpressionNode::Indexed(indexed) => {
                let collection =
                    self.copy_subtree_with_occurrences(source, indexed.collection, retain, copies);
                let index =
                    self.copy_subtree_with_occurrences(source, indexed.index, retain, copies);
                self.insert(ExpressionNode::Indexed(TableIndexedExpression {
                    collection,
                    index,
                }))
            }
            ExpressionNode::Integer(value) => self.insert(ExpressionNode::Integer(value)),
            ExpressionNode::Member(member) => {
                let receiver =
                    self.copy_subtree_with_occurrences(source, member.receiver, retain, copies);
                self.insert(ExpressionNode::Member(TableMemberExpression {
                    receiver,
                    selection: member.selection,
                    member: member.member,
                    case_variant: member.case_variant,
                }))
            }
            ExpressionNode::Borrow(borrow) => {
                let target =
                    self.copy_subtree_with_occurrences(source, borrow.target, retain, copies);
                self.insert(ExpressionNode::Borrow(TableBorrowExpression {
                    target,
                    access: borrow.access,
                }))
            }
            ExpressionNode::Name(path) => {
                let static_application = if path.static_application.is_valid() {
                    let argument = source
                        .table(self)
                        .static_member(path.static_application)
                        .expect("declaration application belongs to its source expression table")
                        .clone();
                    let copied = match source {
                        CopySource::Own => self.copy_static_argument_from_self(&argument),
                        CopySource::Table(table) => {
                            self.copy_static_argument_from(table, &argument)
                        }
                    };
                    self.insert_static_member(copied)
                } else {
                    arena::Handle::invalid()
                };
                let members = self.copy_name_path_members(source, path.members);
                let member_symbols =
                    self.copy_name_path_member_symbols(source, path.member_symbols);
                self.insert(ExpressionNode::Name(TableNamePath {
                    members,
                    member_symbols,
                    head_symbol: path.head_symbol,
                    symbol: path.symbol,
                    reserved_result_of: path.reserved_result_of,
                    static_application,
                }))
            }
            ExpressionNode::Range(range) => {
                let start = self.copy_optional_subtree(source, range.start, retain, copies);
                let end = self.copy_optional_subtree(source, range.end, retain, copies);
                self.insert(ExpressionNode::Range(TableRangeExpression {
                    start,
                    end,
                    end_inclusive: range.end_inclusive,
                }))
            }
            ExpressionNode::StructLiteral(literal) => {
                let fields = self.copy_struct_literal_fields(source, &literal, retain, copies);
                self.insert(ExpressionNode::StructLiteral(TableStructLiteral {
                    package: literal.package,
                    zero_omitted_fields: literal.zero_omitted_fields,
                    application_type: literal.application_type,
                    type_name: literal.type_name,
                    type_symbol: literal.type_symbol,
                    case_name: literal.case_name,
                    case_symbol: literal.case_symbol,
                    fields,
                }))
            }
            ExpressionNode::String(value) => self.insert(ExpressionNode::String(value)),
            ExpressionNode::Unary(unary) => {
                let operand =
                    self.copy_subtree_with_occurrences(source, unary.operand, retain, copies);
                self.insert(ExpressionNode::Unary(TableUnaryExpression {
                    operator: unary.operator,
                    operand,
                }))
            }
            ExpressionNode::TypeExpression(type_reference) => {
                self.insert(ExpressionNode::TypeExpression(type_reference))
            }
            ExpressionNode::ZeroValue(type_reference) => {
                self.insert(ExpressionNode::ZeroValue(type_reference))
            }
        };
        self.set_source_span(copied, source_span);
        self.set_unresolved_name(copied, unresolved_name);
        if carrier.is_valid() {
            self.set_constructed_value_type_reference(copied, carrier);
        }
        if required.is_valid() {
            self.set_construction_required_type_reference(copied, required);
        }
        if !occurrences.is_empty() {
            self.attach_authored_selection_occurrences(copied, occurrences);
        }
        if let Some(mut inputs) = build_inputs {
            let ExpressionNode::Call(call) = self.expression(copied) else {
                unreachable!("Build inputs were copied with their call");
            };
            inputs.request = call.build_selection;
            self.retain_build_selection_inputs(copied, inputs)
                .expect("copied Build input association follows its exact call");
        }
        self.set_pattern_component(copied, component);
        copies.record_expression(expression, copied);
        let original_plan = match source {
            CopySource::Own => self.resolved_domain_cast(expression).cloned(),
            CopySource::Table(table) => table.resolved_domain_cast(expression).cloned(),
        };
        if let Some(original_plan) = original_plan {
            let remap_expr = |old: ExpressionHandle| copies.find_expression(old).unwrap_or(old);
            let remapped = super::ResolvedDomainCast {
                operand: remap_expr(original_plan.operand),
                input_type: original_plan.input_type,
                result_type: original_plan.result_type,
                slice_element: original_plan.slice_element,
                added_domains: original_plan
                    .added_domains
                    .into_iter()
                    .map(|entry| super::ResolvedDomainEntry {
                        entry: remap_expr(entry.entry),
                        ..entry
                    })
                    .collect(),
                removed_domains: original_plan
                    .removed_domains
                    .into_iter()
                    .map(|entry| super::ResolvedDomainEntry {
                        entry: remap_expr(entry.entry),
                        ..entry
                    })
                    .collect(),
                entry_handles: original_plan
                    .entry_handles
                    .into_iter()
                    .map(remap_expr)
                    .collect(),
                adds_trapping_policy: original_plan.adds_trapping_policy,
            };
            self.set_resolved_domain_cast(copied, remapped);
        }
        if materialization_source.is_valid() {
            let authored =
                self.copy_subtree_with_occurrences(source, materialization_source, retain, copies);
            self.retain_materialization_source(copied, authored);
        }
        for test in domain_tests {
            let subject = self.copy_subtree_with_occurrences(source, test.subject, retain, copies);
            self.retain_executable_domain_test(
                copied,
                super::ExecutableDomainTest { subject, ..test },
            );
        }
        for (original, capture) in &copies.subjects {
            if let ValueCaptureOwner::ExpressionArgument { call, position } =
                source.table(self).value_capture(*original).owner
                && call == expression
            {
                self.completed_values.get_mut(*capture).owner =
                    ValueCaptureOwner::ExpressionArgument {
                        call: copied,
                        position,
                    };
            }
        }
        copied
    }

    pub(crate) fn copy_transition_pattern_from(
        &mut self,
        source: &ExpressionTable,
        retained: crate::source_state::statement::TransitionPattern,
    ) -> crate::source_state::statement::TransitionPattern {
        let copies = &mut CopyGraph::default();
        let source = CopySource::Table(source);
        let subject = self.copy_subtree_with_occurrences(
            source,
            retained.subject,
            &retain_every_field,
            copies,
        );
        let pattern =
            self.copy_destructure_pattern(source, retained.pattern, &retain_every_field, copies);
        crate::source_state::statement::TransitionPattern {
            is_structural: retained.is_structural,
            subject,
            pattern,
        }
    }

    fn copy_match_subject<RetainField>(
        &mut self,
        source: CopySource<'_>,
        capture: Handle<CompletedValueCapture>,
        retain: &RetainField,
        copies: &mut CopyGraph,
    ) -> Handle<CompletedValueCapture>
    where
        RetainField: Fn(&TableStructLiteral, &TableStructLiteralField) -> bool,
    {
        if !capture.is_valid() {
            return capture;
        }
        if let Some(copied) = copies.find_subject(capture) {
            return copied;
        }
        let captured = *source.table(self).value_capture(capture);
        let subject = self.copy_subtree_with_occurrences(source, captured.subject, retain, copies);
        let copied = if matches!(captured.owner, ValueCaptureOwner::Match) {
            self.insert_match_subject(subject)
        } else {
            let owner = match captured.owner {
                ValueCaptureOwner::ExpressionArgument { call, position } => {
                    let call = copies
                        .find_expression(call)
                        .unwrap_or_else(ExpressionHandle::invalid);
                    ValueCaptureOwner::ExpressionArgument { call, position }
                }
                ValueCaptureOwner::StatementArgument { position, .. } => {
                    ValueCaptureOwner::StatementArgument {
                        call: crate::source_state::statement::StatementHandle::invalid(),
                        position,
                    }
                }
                owner => owner,
            };
            self.insert_call_operand_capture(subject, owner)
        };
        copies.record_subject(capture, copied);
        copied
    }

    /// A record pattern's field roster: it names no expression, so
    /// the rows copy as they stand.
    pub fn copy_pattern_fields_from(
        &mut self,
        source: &ExpressionTable,
        fields: HandleSpan<super::TableMatchField>,
    ) -> HandleSpan<super::TableMatchField> {
        if fields.is_empty() {
            return HandleSpan::empty();
        }
        let fields = source.match_fields(fields).to_vec();
        self.insert_match_fields(fields)
    }

    fn copy_destructure_pattern<RetainField>(
        &mut self,
        source: CopySource<'_>,
        pattern: super::TableDestructurePattern,
        retain: &RetainField,
        copies: &mut CopyGraph,
    ) -> super::TableDestructurePattern
    where
        RetainField: Fn(&TableStructLiteral, &TableStructLiteralField) -> bool,
    {
        let head = self.copy_subtree_with_occurrences(source, pattern.head, retain, copies);
        let fields = if pattern.fields.is_empty() {
            HandleSpan::empty()
        } else {
            let mut fields = source.table(self).match_fields(pattern.fields).to_vec();
            for field in &mut fields {
                if let super::MatchFieldAction::Equal(value) = &mut field.action {
                    *value = self.copy_subtree_with_occurrences(source, *value, retain, copies);
                }
            }
            self.insert_match_fields(fields)
        };
        let guard = self.copy_subtree_with_occurrences(source, pattern.guard, retain, copies);
        let condition =
            self.copy_subtree_with_occurrences(source, pattern.condition, retain, copies);
        let proof_selectors = if pattern.proof_selectors.is_empty() {
            HandleSpan::empty()
        } else {
            let selectors = source
                .table(self)
                .match_proof_selectors(pattern.proof_selectors)
                .to_vec();
            self.insert_match_proof_selectors(selectors)
        };
        super::TableDestructurePattern {
            application_type: pattern.application_type,
            head,
            fields,
            has_rest: pattern.has_rest,
            guard,
            condition,
            proof_selectors,
        }
    }

    fn copy_optional_subtree<RetainField>(
        &mut self,
        source: CopySource<'_>,
        expression: ExpressionHandle,
        retain: &RetainField,
        copies: &mut CopyGraph,
    ) -> ExpressionHandle
    where
        RetainField: Fn(&TableStructLiteral, &TableStructLiteralField) -> bool,
    {
        if expression.is_valid() {
            self.copy_subtree_with_occurrences(source, expression, retain, copies)
        } else {
            ExpressionHandle::invalid()
        }
    }

    fn copy_expression_span<RetainField>(
        &mut self,
        source: CopySource<'_>,
        expressions: HandleSpan<ExpressionHandle>,
        retain: &RetainField,
        copies: &mut CopyGraph,
    ) -> HandleSpan<ExpressionHandle>
    where
        RetainField: Fn(&TableStructLiteral, &TableStructLiteralField) -> bool,
    {
        if expressions.is_empty() {
            return HandleSpan::empty();
        }
        let expressions = source.table(self).expression_handles(expressions).to_vec();
        self.copy_expression_list_with_occurrences(source, &expressions, retain, copies)
    }

    fn copy_expression_list_with_occurrences<RetainField>(
        &mut self,
        source: CopySource<'_>,
        expressions: &[ExpressionHandle],
        retain: &RetainField,
        copies: &mut CopyGraph,
    ) -> HandleSpan<ExpressionHandle>
    where
        RetainField: Fn(&TableStructLiteral, &TableStructLiteralField) -> bool,
    {
        if expressions.is_empty() {
            return HandleSpan::empty();
        }
        let copied = self.reserve_expression_handles(
            expressions
                .len()
                .try_into()
                .expect("expression handle span count overflow"),
        );

        for (offset, expression) in expressions.iter().enumerate() {
            let expression =
                self.copy_subtree_with_occurrences(source, *expression, retain, copies);
            self.set_expression_handle_at_offset(
                copied,
                offset
                    .try_into()
                    .expect("expression handle span count overflow"),
                expression,
            );
        }

        copied
    }

    fn copy_name_path_members(
        &mut self,
        source: CopySource<'_>,
        members: HandleSpan<Identifier>,
    ) -> HandleSpan<Identifier> {
        if members.is_empty() {
            return HandleSpan::empty();
        }
        match source {
            CopySource::Table(table) => self
                .name_path_members
                .insert_many(table.name_path_members(members).iter().cloned()),
            CopySource::Own => {
                let members = self.name_path_members(members).to_vec();
                self.name_path_members.insert_many(members)
            }
        }
    }

    fn copy_name_path_member_symbols(
        &mut self,
        source: CopySource<'_>,
        member_symbols: HandleSpan<SymbolHandle>,
    ) -> HandleSpan<SymbolHandle> {
        if member_symbols.is_empty() {
            return HandleSpan::empty();
        }
        match source {
            CopySource::Table(table) => self.name_path_member_symbols.insert_many(
                table
                    .name_path_member_symbols(member_symbols)
                    .iter()
                    .copied(),
            ),
            CopySource::Own => {
                let member_symbols = self.name_path_member_symbols(member_symbols).to_vec();
                self.name_path_member_symbols.insert_many(member_symbols)
            }
        }
    }

    fn copy_struct_literal_fields<RetainField>(
        &mut self,
        source: CopySource<'_>,
        literal: &TableStructLiteral,
        retain: &RetainField,
        copies: &mut CopyGraph,
    ) -> HandleSpan<TableStructLiteralField>
    where
        RetainField: Fn(&TableStructLiteral, &TableStructLiteralField) -> bool,
    {
        if literal.fields.is_empty() {
            return HandleSpan::empty();
        }
        let retained = source
            .table(self)
            .struct_fields(literal.fields)
            .iter()
            .filter(|field| retain(literal, field))
            .cloned()
            .collect::<Vec<_>>();
        if retained.is_empty() {
            return HandleSpan::empty();
        }
        let copied = self.reserve_struct_fields(
            retained
                .len()
                .try_into()
                .expect("struct literal field span count overflow"),
        );

        for (offset, field) in retained.into_iter().enumerate() {
            let value = self.copy_subtree_with_occurrences(source, field.value, retain, copies);
            self.set_struct_field_at_offset(
                copied,
                offset
                    .try_into()
                    .expect("struct literal field span count overflow"),
                TableStructLiteralField {
                    name: field.name,
                    field_symbol: field.field_symbol,
                    value,
                },
            );
        }

        copied
    }
}

#[cfg(test)]
mod materialization_tests;
