//! Expression insertion, metadata accessors, build-selection call records,
//! authored selection attachments, iterators, and name-path queries on
//! `ExpressionTable`.

use super::*;

macro_rules! expression_node_accessors {
($($(#[$doc:meta])* $name:ident($variant:ident) -> $node_type:ty;)*) => {
    $(
        $(#[$doc])*
        pub fn $name(&self, handle: ExpressionHandle) -> Option<&$node_type> {
            match self.expression(handle) {
                ExpressionNode::$variant(node) => Some(node),
                _ => None,
            }
        }
    )*
};
}

impl ExpressionTable {
    pub fn insert(&mut self, expression: ExpressionNode) -> ExpressionHandle {
        let component = match &expression {
            ExpressionNode::SavedSubject(saved) => saved.component,
            _ => language_core::PatternComponent::Fields,
        };
        let captures = match &expression {
            ExpressionNode::Match(dispatch) => dispatch.subjects,
            _ => HandleSpan::empty(),
        };
        let alias_capture = match &expression {
            ExpressionNode::SavedSubject(saved) => saved.capture,
            _ => Handle::invalid(),
        };
        let handle = expression_handle(self.expressions.insert(StoredExpression {
            node: expression,
            metadata: ExpressionMetadata {
                pattern_component: component,
                ..Default::default()
            },
        }));
        if self.completed_values.is_valid(alias_capture) {
            let capture = self.completed_values.get_mut(alias_capture);
            if !capture.value_anchor.is_valid() {
                capture.value_anchor = handle;
            }
        }
        for &capture in self.match_capture_handles.span_or_empty(captures) {
            if !self.completed_values.is_valid(capture) {
                continue;
            }
            let subject = self.completed_values.get_mut(capture);
            if !subject.definition.is_valid() {
                subject.definition = handle;
            }
        }
        self.expression_roots.insert(handle);
        self.build_selection_inputs.0.push(None);
        handle
    }

    pub(super) fn metadata(&self, handle: ExpressionHandle) -> &ExpressionMetadata {
        source_span_index(handle);
        &self
            .expressions
            .get(stored_expression_handle(handle))
            .metadata
    }

    pub(super) fn metadata_mut(&mut self, handle: ExpressionHandle) -> &mut ExpressionMetadata {
        source_span_index(handle);
        &mut self
            .expressions
            .get_mut(stored_expression_handle(handle))
            .metadata
    }

    pub fn materialization_source(&self, handle: ExpressionHandle) -> ExpressionHandle {
        self.metadata(handle).materialization_source
    }

    pub fn retain_materialization_source(
        &mut self,
        value: ExpressionHandle,
        authored: ExpressionHandle,
    ) {
        assert!(value.is_valid() && authored.is_valid() && value != authored);
        assert!(!self.materialization_source(value).is_valid());
        self.metadata_mut(value).materialization_source = authored;
    }

    pub fn source_span(&self, handle: ExpressionHandle) -> SourceSpan {
        self.metadata(handle).source_span
    }

    pub fn try_source_span(&self, handle: ExpressionHandle) -> Option<SourceSpan> {
        if !self.expression_is_valid(handle) {
            return None;
        }
        Some(self.metadata(handle).source_span)
    }

    /// The source owner's scoped result, retained through copying and typing.
    pub fn unresolved_name(
        &self,
        handle: ExpressionHandle,
    ) -> crate::source_symbols::UnresolvedName {
        if !self.expression_is_valid(handle) {
            return Default::default();
        }
        self.metadata(handle).unresolved_name
    }

    pub fn set_unresolved_name(
        &mut self,
        handle: ExpressionHandle,
        outcome: crate::source_symbols::UnresolvedName,
    ) {
        if self.metadata(handle).unresolved_name != outcome {
            self.metadata_mut(handle).unresolved_name = outcome;
        }
    }

    pub fn insert_build_selection_call(
        &mut self,
        call: BuildSelectionCall,
    ) -> Handle<BuildSelectionCall> {
        self.build_selection_requests.insert(call)
    }

    pub fn has_build_selection_requests(&self) -> bool {
        !self.build_selection_requests.is_empty()
    }

    pub fn build_selection_call(
        &self,
        call: Handle<BuildSelectionCall>,
    ) -> Option<&BuildSelectionCall> {
        self.build_selection_requests
            .is_valid(call)
            .then(|| self.build_selection_requests.get(call))
    }

    /// Readiness is checked for every authored call, including calls outside the
    /// selected entry's executable closure. The commit row names its lexical owner.
    pub fn build_provider_readiness_calls(
        &self,
    ) -> impl Iterator<
        Item = (
            &crate::declaration_selection::ProviderReadinessRequest<
                crate::source_state::types::TypeReferenceHandle,
            >,
            SymbolHandle,
        ),
    > {
        self.build_selection_inputs
            .0
            .iter()
            .flatten()
            .filter_map(|inputs| {
                if inputs.phase != BuildSelectionPhase::Commit {
                    return None;
                }
                match self.build_selection_request(inputs.request)? {
                    BuildSelectionRequest::ProviderReadiness(request) => {
                        Some((request, inputs.lexical_owner))
                    }
                    _ => None,
                }
            })
    }

    pub fn build_selection_request(
        &self,
        call: Handle<BuildSelectionCall>,
    ) -> Option<&BuildSelectionRequest> {
        self.build_selection_call(call).map(|call| &call.request)
    }

    pub(crate) fn replace_build_selection_request(
        &mut self,
        request: Handle<BuildSelectionCall>,
        replacement: BuildSelectionRequest,
    ) {
        self.build_selection_requests.get_mut(request).request = replacement;
    }

    pub fn retain_build_selection_inputs(
        &mut self,
        expression: ExpressionHandle,
        inputs: BuildSelectionInputs,
    ) -> Result<(), &'static str> {
        self.build_selection_call_request(expression, inputs.request)?;
        if !inputs.lexical_owner.is_valid() {
            return Err("Build input association has no lexical source owner");
        }
        self.require_build_selection_phase(inputs.request, inputs.phase)?;
        if inputs.phase == BuildSelectionPhase::Preparation && !inputs.inputs.is_empty() {
            return Err("Build preparation carries designation inputs");
        }
        let slot = self
            .build_selection_inputs
            .0
            .get_mut(source_span_index(expression))
            .ok_or("Build call lost its input association slot")?;
        if slot.as_ref().is_some_and(|previous| previous != &inputs) {
            return Err("Build call changes its exact input association");
        }
        *slot = Some(inputs);
        let _ = self
            .expressions
            .get_mut(stored_expression_handle(expression));
        Ok(())
    }

    fn build_selection_call_request(
        &self,
        expression: ExpressionHandle,
        request: Handle<BuildSelectionCall>,
    ) -> Result<(), &'static str> {
        if !self
            .expressions
            .is_valid(stored_expression_handle(expression))
        {
            return Err("Build input association names a stale expression");
        }
        let ExpressionNode::Call(call) = self.expression(expression) else {
            return Err("Build input association names no call");
        };
        if !self.build_selection_requests.is_valid(request) || call.build_selection != request {
            return Err("Build input association names another request or generation");
        }
        Ok(())
    }

    fn require_build_selection_phase(
        &self,
        call: Handle<BuildSelectionCall>,
        phase: BuildSelectionPhase,
    ) -> Result<(), &'static str> {
        let call = self
            .build_selection_call(call)
            .ok_or("Build input phase names a stale operation")?;
        if call.operation.prepares() != (phase == BuildSelectionPhase::Preparation) {
            return Err("Build input phase differs from its actual protocol operation");
        }
        Ok(())
    }

    pub fn build_selection_inputs(
        &self,
        expression: ExpressionHandle,
    ) -> Result<Option<&BuildSelectionInputs>, &'static str> {
        if !self
            .expressions
            .is_valid(stored_expression_handle(expression))
        {
            return Err("Build input lookup names a stale expression");
        }
        let inputs = self
            .build_selection_inputs
            .0
            .get(source_span_index(expression))
            .ok_or("expression has no Build input association slot")?;
        let ExpressionNode::Call(call) = self.expression(expression) else {
            return if inputs.is_some() {
                Err("Build input association is attached to a non-call")
            } else {
                Ok(None)
            };
        };
        if !call.build_selection.is_valid() {
            return if inputs.is_some() {
                Err("ordinary call retains a Build input association")
            } else {
                Ok(None)
            };
        }
        let inputs = inputs
            .as_ref()
            .ok_or("Build call has no exact input association")?;
        self.build_selection_call_request(expression, inputs.request)?;
        self.require_build_selection_phase(inputs.request, inputs.phase)?;
        if !inputs.lexical_owner.is_valid()
            || (inputs.phase == BuildSelectionPhase::Preparation && !inputs.inputs.is_empty())
        {
            return Err("Build call has an invalid source input association");
        }
        Ok(Some(inputs))
    }

    pub fn set_source_span(&mut self, handle: ExpressionHandle, source_span: SourceSpan) {
        self.metadata_mut(handle).source_span = source_span;
    }

    pub fn constructed_value_type_reference(
        &self,
        handle: ExpressionHandle,
    ) -> crate::source_state::types::TypeReferenceHandle {
        if !self.expression_is_valid(handle) {
            return crate::source_state::types::TypeReferenceHandle::invalid();
        }
        let reference = self.metadata(handle).constructed_value_type;
        if reference.is_valid() {
            *self.constructed_value_types.get(reference)
        } else {
            crate::source_state::types::TypeReferenceHandle::invalid()
        }
    }

    pub fn set_constructed_value_type_reference(
        &mut self,
        handle: ExpressionHandle,
        type_reference: crate::source_state::types::TypeReferenceHandle,
    ) {
        let position = source_span_index(handle);
        let reference = self.metadata(handle).constructed_value_type;
        if reference.is_valid() {
            *self.constructed_value_types.get_mut(reference) = type_reference;
        } else {
            let reference = self.constructed_value_types.insert(type_reference);
            self.metadata_mut(handle).constructed_value_type = reference;
        }
        self.constructed_value_type_count = self.constructed_value_type_count.max(position + 1);
    }

    pub fn construction_required_type_reference(
        &self,
        handle: ExpressionHandle,
    ) -> crate::source_state::types::TypeReferenceHandle {
        if !self.expression_is_valid(handle) {
            return crate::source_state::types::TypeReferenceHandle::invalid();
        }
        let reference = self.metadata(handle).construction_required_type;
        if reference.is_valid() {
            *self.construction_required_types.get(reference)
        } else {
            crate::source_state::types::TypeReferenceHandle::invalid()
        }
    }

    pub fn set_construction_required_type_reference(
        &mut self,
        handle: ExpressionHandle,
        type_reference: crate::source_state::types::TypeReferenceHandle,
    ) {
        let position = source_span_index(handle);
        let reference = self.metadata(handle).construction_required_type;
        if reference.is_valid() {
            *self.construction_required_types.get_mut(reference) = type_reference;
        } else {
            let reference = self.construction_required_types.insert(type_reference);
            self.metadata_mut(handle).construction_required_type = reference;
        }
        self.construction_required_type_count =
            self.construction_required_type_count.max(position + 1);
    }

    pub fn attach_authored_selection_occurrences(
        &mut self,
        handle: ExpressionHandle,
        occurrences: impl IntoIterator<Item = AuthoredDeclarationSelectionOccurrenceId>,
    ) {
        let mut combined: Option<Vec<AuthoredDeclarationSelectionOccurrenceId>> = None;
        let mut existing_slots: Option<Box<[Option<usize>]>> = None;
        let mut combined_slots: Option<Box<[Option<usize>]>> = None;
        let existing_span = self.metadata(handle).authored_selection_occurrences;
        for occurrence in occurrences {
            if let Some(combined) = &mut combined {
                push_unique_typed_occurrence(combined, &mut combined_slots, occurrence);
            } else {
                let existing = self
                    .authored_selection_occurrence_ids
                    .span_or_empty(existing_span);
                let already_present = if existing.len() > TYPED_OCCURRENCE_INLINE_LIMIT {
                    let slots = existing_slots
                        .get_or_insert_with(|| build_typed_stored_occurrence_slots(existing));
                    typed_stored_occurrence_slots_contains(existing, slots, occurrence)
                } else {
                    existing
                        .iter()
                        .any(|stored| stored.occurrence() == occurrence)
                };
                if already_present {
                    continue;
                }
                let mut next = Vec::with_capacity(existing.len() + 1);
                next.extend(existing.iter().map(|stored| stored.occurrence()));
                next.push(occurrence);
                if next.len() > TYPED_OCCURRENCE_INLINE_LIMIT {
                    combined_slots = Some(build_typed_occurrence_slots(&next));
                }
                combined = Some(next);
            }
        }
        let Some(combined) = combined else {
            return;
        };

        let retained = self.authored_selection_occurrence_ids.insert_many(
            combined
                .into_iter()
                .map(StoredAuthoredSelectionOccurrenceId::new),
        );
        self.metadata_mut(handle).authored_selection_occurrences = retained;
    }

    /// A copied expression that selects its own declaration names its own
    /// occurrence in place of the one the template shares with every copy.
    pub fn replace_authored_selection_occurrence(
        &mut self,
        handle: ExpressionHandle,
        shared: AuthoredDeclarationSelectionOccurrenceId,
        own: AuthoredDeclarationSelectionOccurrenceId,
    ) {
        if shared == own {
            return;
        }
        let span = self.metadata(handle).authored_selection_occurrences;
        if span.is_empty() {
            return;
        }
        let existing = self.authored_selection_occurrence_ids.span_or_empty(span);
        let Some(first_match) = existing
            .iter()
            .position(|stored| stored.occurrence() == shared)
        else {
            return;
        };
        let own_stored = StoredAuthoredSelectionOccurrenceId::new(own);
        let mut replaced = Vec::with_capacity(existing.len());
        replaced.extend_from_slice(&existing[..first_match]);
        for &stored in &existing[first_match..] {
            replaced.push(if stored.occurrence() == shared {
                own_stored
            } else {
                stored
            });
        }
        let retained = self.authored_selection_occurrence_ids.insert_many(replaced);
        self.metadata_mut(handle).authored_selection_occurrences = retained;
    }

    pub fn authored_selection_occurrences(
        &self,
        handle: ExpressionHandle,
    ) -> impl ExactSizeIterator<Item = AuthoredDeclarationSelectionOccurrenceId> + '_ {
        self.authored_selection_occurrence_ids
            .span_or_empty(self.metadata(handle).authored_selection_occurrences)
            .iter()
            .copied()
            .map(StoredAuthoredSelectionOccurrenceId::occurrence)
    }

    pub fn executable_domain_tests(&self, expression: ExpressionHandle) -> &[ExecutableDomainTest] {
        self.executable_domain_test_rows
            .span_or_empty(self.metadata(expression).executable_domain_tests)
    }

    pub fn retain_executable_domain_test(
        &mut self,
        expression: ExpressionHandle,
        test: ExecutableDomainTest,
    ) {
        if !self.executable_domain_tests(expression).contains(&test) {
            let mut tests = self.metadata(expression).executable_domain_tests;
            self.executable_domain_test_rows
                .append_to_span(&mut tests, test);
            self.metadata_mut(expression).executable_domain_tests = tests;
        }
    }

    pub(crate) fn replace_executable_domain_tests(
        &mut self,
        expression: ExpressionHandle,
        tests: impl IntoIterator<Item = ExecutableDomainTest>,
    ) {
        let tests = self.executable_domain_test_rows.insert_many(tests);
        self.metadata_mut(expression).executable_domain_tests = tests;
    }

    pub fn set_resolved_domain_cast(
        &mut self,
        expression: ExpressionHandle,
        plan: ResolvedDomainCast,
    ) -> ResolvedDomainCastHandle {
        let handle = self.resolved_domain_casts.insert(plan);
        self.metadata_mut(expression).resolved_domain_cast = handle;
        handle
    }

    pub fn resolved_domain_cast(
        &self,
        expression: ExpressionHandle,
    ) -> Option<&ResolvedDomainCast> {
        let handle = self.metadata(expression).resolved_domain_cast;
        handle
            .is_valid()
            .then(|| self.resolved_domain_casts.get(handle))
    }

    pub fn resolved_domain_cast_mut(
        &mut self,
        expression: ExpressionHandle,
    ) -> Option<&mut ResolvedDomainCast> {
        let handle = self.metadata(expression).resolved_domain_cast;
        handle
            .is_valid()
            .then(|| self.resolved_domain_casts.get_mut(handle))
    }

    pub fn insert_expression_handles(
        &mut self,
        expressions: impl IntoIterator<Item = ExpressionHandle>,
    ) -> HandleSpan<ExpressionHandle> {
        self.expression_handles.insert_many(expressions)
    }

    crate::source_state::span_columns! {
        expression_handles(ExpressionHandle)
            reserve reserve_expression_handles("expression handle span count overflow")
            set set_expression_handle_at_offset
            push push_expression_handle;
        struct_fields(TableStructLiteralField)
            reserve reserve_struct_fields("struct literal field span count overflow")
            set set_struct_field_at_offset
            push push_struct_field;
        name_path_members(Identifier)
            reserve reserve_name_path_members("name path member span count overflow")
            set set_name_path_member_at_offset
            push push_name_path_member;
        name_path_member_symbols(SymbolHandle)
            reserve reserve_name_path_member_symbols("name path member symbol span count overflow")
            set set_name_path_member_symbol_at_offset
            push push_name_path_member_symbol;
    }

    pub fn insert_struct_fields(
        &mut self,
        fields: impl IntoIterator<Item = TableStructLiteralField>,
    ) -> HandleSpan<TableStructLiteralField> {
        self.struct_fields.insert_many(fields)
    }

    pub fn expression_handle_at_offset(
        &self,
        expressions: HandleSpan<ExpressionHandle>,
        offset: u32,
    ) -> ExpressionHandle {
        *self.expression_handles.get(expressions.handle_at(offset))
    }

    pub fn struct_field_at_offset(
        &self,
        fields: HandleSpan<TableStructLiteralField>,
        offset: u32,
    ) -> &TableStructLiteralField {
        self.struct_fields.get(fields.handle_at(offset))
    }

    pub fn expression_mut(&mut self, handle: ExpressionHandle) -> &mut ExpressionNode {
        &mut self
            .expressions
            .get_mut(stored_expression_handle(handle))
            .node
    }

    #[inline]
    pub fn expression(&self, handle: ExpressionHandle) -> &ExpressionNode {
        &self.expressions.get(stored_expression_handle(handle)).node
    }

    expression_node_accessors! {
        name_path_node(Name) -> TableNamePath;

        range_node(Range) -> TableRangeExpression;

        call_node(Call) -> TableCallExpression;

        member_node(Member) -> TableMemberExpression;

        indexed_node(Indexed) -> TableIndexedExpression;

        cast_node(Cast) -> TableCastExpression;

        binary_node(Binary) -> TableBinaryExpression;

        boolean_node(Boolean) -> bool;

        match_node(Match) -> TableMatchExpression;

        array_literal_node(ArrayLiteral) -> HandleSpan<ExpressionHandle>;

        struct_literal_node(StructLiteral) -> TableStructLiteral;

        string_node(String) -> source_text::SourceBytes;

        unary_node(Unary) -> TableUnaryExpression;

        integer_node(Integer) -> IntegerLiteral;

    }

    #[inline]
    pub fn expression_is_valid(&self, handle: ExpressionHandle) -> bool {
        self.expressions.is_valid(stored_expression_handle(handle))
    }

    pub fn borrow_expression(&self, handle: ExpressionHandle) -> Option<&TableBorrowExpression> {
        let ExpressionNode::Borrow(borrow) = self.expression(handle) else {
            return None;
        };
        Some(borrow)
    }

    pub fn authored_length_receiver(
        &self,
        expression: ExpressionHandle,
    ) -> Option<ExpressionHandle> {
        let member = self.member_node(expression)?;
        if member.case_variant.is_some() {
            return None;
        }
        // A selected operation has already acquired its meaning. An
        // unresolved occurrence can still request source completion,
        // but its spelling alone supplies no selected operation.
        match member.selection {
            MemberSelection::CollectionMeasure(CollectionMeasure::Length) => Some(member.receiver),
            MemberSelection::Unresolved
                if CollectionMeasure::from_authored_spelling(member.member.as_str())
                    == Some(CollectionMeasure::Length) =>
            {
                Some(member.receiver)
            }
            _ => None,
        }
    }

    pub fn name_path_string(&self, span: HandleSpan<Identifier>) -> String {
        self.name_path_members(span).joined_path()
    }

    pub fn iter_expressions(&self) -> impl Iterator<Item = (ExpressionHandle, &ExpressionNode)> {
        self.expression_roots
            .iter()
            .map(|(_, handle)| (*handle, self.expression(*handle)))
    }

    /// Include nested rows so handle-indexed consumers can authenticate
    /// expressions that are absent from the root traversal.
    pub fn iter_backing_expressions(
        &self,
    ) -> impl Iterator<Item = (ExpressionHandle, &ExpressionNode)> {
        self.expressions
            .iter()
            .map(|(handle, row)| (expression_handle(handle), &row.node))
    }

    fn root_handles_from(
        roots: &Arena<ExpressionHandle>,
        start_arena_index: usize,
    ) -> impl Iterator<Item = ExpressionHandle> + '_ {
        let start_root =
            roots.partition_point(|handle| (handle.arena_index() as usize) < start_arena_index);
        roots
            .iter_from(start_root)
            .map(|(_, handle)| *handle)
            .filter(move |handle| handle.arena_index() as usize >= start_arena_index)
    }

    pub fn iter_expressions_from(
        &self,
        start_arena_index: usize,
    ) -> impl Iterator<Item = (ExpressionHandle, &ExpressionNode)> + '_ {
        Self::root_handles_from(&self.expression_roots, start_arena_index)
            .map(|handle| (handle, self.expression(handle)))
    }

    // A copied body counts backing rows. A removed root still occupies its
    // original slot, so counting visible roots would cross into the next body.
    fn root_handles_in_range(
        roots: &Arena<ExpressionHandle>,
        first: usize,
        count: usize,
    ) -> impl Iterator<Item = ExpressionHandle> + '_ {
        let end = first.saturating_add(count);
        Self::root_handles_from(roots, first)
            .take_while(move |handle| (handle.arena_index() as usize) < end)
    }

    pub fn iter_expressions_in_range(
        &self,
        first: usize,
        count: usize,
    ) -> impl Iterator<Item = (ExpressionHandle, &ExpressionNode)> + '_ {
        Self::root_handles_in_range(&self.expression_roots, first, count)
            .map(|handle| (handle, self.expression(handle)))
    }

    /// Select by target before requesting mutable storage. Unmatched calls
    /// can stay on shared pages and need no temporary list of handles.
    pub fn update_selected_calls_in_range<Selection>(
        &mut self,
        first: usize,
        count: usize,
        mut select: impl FnMut(SymbolHandle) -> Option<Selection>,
        mut update: impl FnMut(&mut TableCallExpression, Selection),
    ) {
        for handle in Self::root_handles_in_range(&self.expression_roots, first, count) {
            let stored = stored_expression_handle(handle);
            if let ExpressionNode::Call(call) = &self.expressions.get(stored).node
                && let Some(selection) = select(call.target_symbol)
                && let ExpressionNode::Call(call) = &mut self.expressions.get_mut(stored).node
            {
                update(call, selection);
            }
        }
    }

    /// Keep the unowned expression roots `retain` accepts. It reads the
    /// table as it was before any root left.
    pub fn retain_expression_roots(
        &mut self,
        mut retain: impl FnMut(&Self, ExpressionHandle) -> bool,
    ) {
        let original_len = self.expression_roots.len();
        if original_len == 0 {
            return;
        }
        let table = &*self;
        let mut retained: Option<Vec<ExpressionHandle>> = None;
        for (index, (_, &handle)) in table.expression_roots.iter().enumerate() {
            if retain(table, handle) {
                if let Some(kept) = &mut retained {
                    kept.push(handle);
                }
            } else if retained.is_none() {
                let mut kept = Vec::with_capacity(original_len - 1);
                kept.extend(
                    table
                        .expression_roots
                        .iter()
                        .take(index)
                        .map(|(_, &prior)| prior),
                );
                retained = Some(kept);
            }
        }
        let Some(retained) = retained else {
            return;
        };
        self.expression_roots.reset_retain_capacity();
        self.expression_roots.insert_many(retained);
    }

    #[inline]
    pub fn expression_handles(&self, span: HandleSpan<ExpressionHandle>) -> &[ExpressionHandle] {
        self.expression_handles.span_or_empty(span)
    }

    #[inline]
    pub fn struct_fields(
        &self,
        span: HandleSpan<TableStructLiteralField>,
    ) -> &[TableStructLiteralField] {
        self.struct_fields.span_or_empty(span)
    }

    #[inline]
    pub fn single_name_member(
        &self,
        expression: ExpressionHandle,
    ) -> Option<(&TableNamePath, &Identifier)> {
        let path = self.name_path_node(expression)?;
        if path.static_application.is_valid() {
            return None;
        }
        let [name] = self.name_path_members(path.members) else {
            return None;
        };
        Some((path, name))
    }

    pub fn name_path_members(&self, span: HandleSpan<Identifier>) -> &[Identifier] {
        self.name_path_members.span_or_empty(span)
    }

    pub(crate) fn checked_name_path_members(
        &self,
        span: HandleSpan<Identifier>,
    ) -> Option<&[Identifier]> {
        self.name_path_members.span(span)
    }

    #[inline]
    pub fn name_path_member_symbols(&self, span: HandleSpan<SymbolHandle>) -> &[SymbolHandle] {
        self.name_path_member_symbols.span_or_empty(span)
    }

    pub fn name_path_is_single_member(&self, path: &TableNamePath) -> bool {
        !path.static_application.is_valid()
            && path.symbol.is_valid()
            && path.head_symbol == path.symbol
            && self.name_path_members(path.members).len() == 1
    }

    pub fn names_reserved_result(&self, expression: ExpressionHandle) -> bool {
        let Some(path) = self.name_path_node(expression) else {
            return false;
        };
        !path.static_application.is_valid()
            && !path.symbol.is_valid()
            && !path.head_symbol.is_valid()
            && matches!(self.name_path_members(path.members), [name] if name.is_reserved_result())
            && self
                .name_path_member_symbols(path.member_symbols)
                .iter()
                .all(|symbol| !symbol.is_valid())
    }

    pub fn names_parameter(
        &self,
        expression: ExpressionHandle,
        parameter: &crate::source_state::signature::StateParameter,
    ) -> bool {
        let Some(path) = self.name_path_node(expression) else {
            return false;
        };
        if path.static_application.is_valid() {
            return false;
        }
        let [name] = self.name_path_members(path.members) else {
            return false;
        };
        (parameter.symbol.is_valid()
            && (path.symbol == parameter.symbol || path.head_symbol == parameter.symbol))
            || name.as_str() == parameter.name.as_str()
    }
}

const TYPED_OCCURRENCE_INLINE_LIMIT: usize = 16;

fn typed_occurrence_hash(ordinal: u64) -> usize {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one(ordinal) as usize
}

fn typed_occurrence_slot_capacity(entry_count: usize) -> usize {
    entry_count
        .saturating_mul(2)
        .max(TYPED_OCCURRENCE_INLINE_LIMIT * 2)
        .next_power_of_two()
}

fn insert_typed_occurrence_slot(slots: &mut [Option<usize>], hash: usize, entry_index: usize) {
    let mask = slots.len() - 1;
    let mut slot_position = hash & mask;
    while slots[slot_position].is_some() {
        slot_position = (slot_position + 1) & mask;
    }
    slots[slot_position] = Some(entry_index);
}

fn build_typed_stored_occurrence_slots(
    existing: &[StoredAuthoredSelectionOccurrenceId],
) -> Box<[Option<usize>]> {
    let mut slots = vec![None; typed_occurrence_slot_capacity(existing.len())].into_boxed_slice();
    for (entry_index, stored) in existing.iter().enumerate() {
        insert_typed_occurrence_slot(
            &mut slots,
            typed_occurrence_hash(stored.occurrence().ordinal()),
            entry_index,
        );
    }
    slots
}

fn typed_stored_occurrence_slots_contains(
    existing: &[StoredAuthoredSelectionOccurrenceId],
    slots: &[Option<usize>],
    occurrence: AuthoredDeclarationSelectionOccurrenceId,
) -> bool {
    let mask = slots.len() - 1;
    let mut slot_position = typed_occurrence_hash(occurrence.ordinal()) & mask;
    while let Some(entry_index) = slots[slot_position] {
        if existing[entry_index].occurrence() == occurrence {
            return true;
        }
        slot_position = (slot_position + 1) & mask;
    }
    false
}

fn build_typed_occurrence_slots(
    items: &[AuthoredDeclarationSelectionOccurrenceId],
) -> Box<[Option<usize>]> {
    let mut slots = vec![None; typed_occurrence_slot_capacity(items.len())].into_boxed_slice();
    for (entry_index, item) in items.iter().enumerate() {
        insert_typed_occurrence_slot(
            &mut slots,
            typed_occurrence_hash(item.ordinal()),
            entry_index,
        );
    }
    slots
}

fn push_unique_typed_occurrence(
    items: &mut Vec<AuthoredDeclarationSelectionOccurrenceId>,
    slots: &mut Option<Box<[Option<usize>]>>,
    occurrence: AuthoredDeclarationSelectionOccurrenceId,
) {
    if slots.is_none() && items.len() > TYPED_OCCURRENCE_INLINE_LIMIT {
        *slots = Some(build_typed_occurrence_slots(items));
    }
    if let Some(table) = slots.as_mut() {
        let hash = typed_occurrence_hash(occurrence.ordinal());
        let mask = table.len() - 1;
        let mut slot_position = hash & mask;
        while let Some(entry_index) = table[slot_position] {
            if items[entry_index] == occurrence {
                return;
            }
            slot_position = (slot_position + 1) & mask;
        }
        let entry_index = items.len();
        items.push(occurrence);
        if items.len() * 2 >= table.len() {
            *table = build_typed_occurrence_slots(items);
        } else {
            insert_typed_occurrence_slot(table, hash, entry_index);
        }
    } else if !items.contains(&occurrence) {
        items.push(occurrence);
        if items.len() > TYPED_OCCURRENCE_INLINE_LIMIT {
            *slots = Some(build_typed_occurrence_slots(items));
        }
    }
}
