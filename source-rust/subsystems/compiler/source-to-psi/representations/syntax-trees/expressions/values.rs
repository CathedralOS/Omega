// Support module defining `ExpressionTable`, `ExpressionNode`, and expression/pattern/call payload records.

use crate::FloatSpelling;
use crate::identifier::Identifier;
use crate::paged_roster::paged_roster;
use arena::{ArenaSpanInserter, Handle, HandleSpan, PagedArenaFrontier};
use numeric_literals::IntegerLiteral;
use source_text::SourceSpan;

pub type ExpressionHandle = Handle<ExpressionNode>;
mod columns;
pub use columns::{CallRow, ExpressionKind};

#[derive(Clone, Copy, Default)]
pub struct ExpressionFrontier(PagedArenaFrontier<ExpressionKind>);
impl ExpressionFrontier {
    pub fn contains(&self, handle: ExpressionHandle) -> bool {
        self.0.contains(coordinate(handle))
    }
}
fn coordinate<Row>(handle: ExpressionHandle) -> Handle<Row> {
    Handle::from_parts(handle.arena_index(), handle.generation())
}

/// A page normally belongs to one source. Keep the full source identity once per
/// 64 offsets and record only exceptions for synthetic or cross-file expressions.
#[derive(
    Debug,
    Default,
    Clone,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
struct SpanSources {
    primary: source_text::SourceId,
    exceptions: Vec<(u8, source_text::SourceId)>,
}

impl SpanSources {
    fn coordinate(handle: ExpressionHandle) -> (Handle<Self>, u8) {
        let slot = handle.arena_index() - 1;
        (
            Handle::from_parts(slot / 64 + 1, handle.generation()),
            (slot % 64) as u8,
        )
    }

    fn source(&self, offset: u8) -> source_text::SourceId {
        self.exceptions
            .iter()
            .find(|(position, _)| *position == offset)
            .map_or(self.primary, |&(_, source)| source)
    }

    fn set(&mut self, offset: u8, source: source_text::SourceId) {
        if let Some(position) = self.exceptions.iter().position(|&(slot, _)| slot == offset) {
            if source == self.primary {
                self.exceptions.swap_remove(position);
            } else {
                self.exceptions[position].1 = source;
            }
        } else if source != self.primary {
            self.exceptions.push((offset, source));
        }
    }
}

/// Cold, checked byte offsets. Source identities are stored separately above.
#[derive(
    Debug,
    Clone,
    Copy,
    Default,
    PartialEq,
    Eq,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
struct CompactSourceSpan {
    start: u32,
    end: u32,
}

impl CompactSourceSpan {
    #[inline(always)]
    fn from_source_span(span: SourceSpan) -> Self {
        Self {
            start: u32::try_from(span.span.start).expect("expression span start fits in u32"),
            end: u32::try_from(span.span.end).expect("expression span end fits in u32"),
        }
    }

    #[inline(always)]
    const fn to_source_span(self, source_id: source_text::SourceId) -> SourceSpan {
        SourceSpan::new(
            source_id,
            source_text::Span::new(self.start as usize, self.end as usize),
        )
    }
}

paged_roster! {
    pub struct ExpressionTable => pub(crate) ExpressionTableAppendCheckpoint {
        arena kinds: ExpressionKind,
        arena payload_indices: u32,
        arena expressions: ExpressionNode,
        arena source_spans: CompactSourceSpan,
        arena span_sources: SpanSources,
        arena expression_handles: ExpressionHandle,
        arena identifier_path_members: Identifier,
        arena struct_fields: TableStructLiteralField,
        arena match_arms: TableMatchArm,
        arena match_patterns: MatchPattern,
        arena match_capture_handles: Handle<MatchSubjectCapture>,
        arena match_fields: TableMatchField,
        arena match_subjects: MatchSubjectCapture,
        arena static_members: StaticMachineArgument,
        arena members: TableMemberExpression,
        arena casts: TableCastExpression,
        arena struct_literals: TableStructLiteral,
        arena memberships: TableMembershipExpression,
    }
}

impl ExpressionTable {
    pub fn insert_static_member(
        &mut self,
        member: StaticMachineArgument,
    ) -> Handle<StaticMachineArgument> {
        self.static_members.insert(member)
    }

    pub fn static_member(
        &self,
        member: Handle<StaticMachineArgument>,
    ) -> Option<&StaticMachineArgument> {
        Self::static_member_in(&self.static_members, member)
    }

    fn static_member_in(
        members: &arena::PagedArenaSet<StaticMachineArgument>,
        member: Handle<StaticMachineArgument>,
    ) -> Option<&StaticMachineArgument> {
        members.is_valid(member).then(|| members.get(member))
    }

    pub fn static_member_mut(
        &mut self,
        member: Handle<StaticMachineArgument>,
    ) -> Option<&mut StaticMachineArgument> {
        if self.static_members.is_valid(member) {
            Some(self.static_members.get_mut(member))
        } else {
            None
        }
    }

    pub fn insert_match_arms(
        &mut self,
        arms: impl IntoIterator<Item = TableMatchArm>,
    ) -> HandleSpan<TableMatchArm> {
        self.match_arms.insert_many(arms)
    }

    pub fn match_arms(&self, arms: HandleSpan<TableMatchArm>) -> &[TableMatchArm] {
        self.match_arms.span_or_empty(arms)
    }

    /// Start with the original span and detach it on the first changed arm.
    pub fn rewrite_match_arm(
        &mut self,
        original: HandleSpan<TableMatchArm>,
        arms: &mut HandleSpan<TableMatchArm>,
        offset: u32,
        arm: TableMatchArm,
    ) {
        let slot = rewrite_slot(&mut self.match_arms, original, arms, offset);
        self.set_match_arm(slot, arm);
    }

    pub(crate) fn set_match_arm(&mut self, slot: Handle<TableMatchArm>, arm: TableMatchArm) {
        *self.match_arms.get_mut(slot) = arm;
    }

    pub fn insert_match_patterns(
        &mut self,
        patterns: impl IntoIterator<Item = MatchPattern>,
    ) -> HandleSpan<MatchPattern> {
        self.match_patterns.insert_many(patterns)
    }

    pub fn match_patterns(&self, patterns: HandleSpan<MatchPattern>) -> &[MatchPattern] {
        self.match_patterns.span_or_empty(patterns)
    }

    /// Start with the original span and detach it on the first changed pattern.
    pub fn rewrite_match_pattern(
        &mut self,
        original: HandleSpan<MatchPattern>,
        patterns: &mut HandleSpan<MatchPattern>,
        offset: u32,
        pattern: MatchPattern,
    ) {
        let slot = rewrite_slot(&mut self.match_patterns, original, patterns, offset);
        self.set_match_pattern(slot, pattern);
    }

    pub(crate) fn set_match_pattern(&mut self, slot: Handle<MatchPattern>, pattern: MatchPattern) {
        *self.match_patterns.get_mut(slot) = pattern;
    }

    pub fn insert_match_captures(
        &mut self,
        captures: impl IntoIterator<Item = Handle<MatchSubjectCapture>>,
    ) -> HandleSpan<Handle<MatchSubjectCapture>> {
        self.match_capture_handles.insert_many(captures)
    }

    pub fn match_captures(&self, dispatch: TableMatchExpression) -> &[Handle<MatchSubjectCapture>] {
        self.match_capture_handles(dispatch.subjects)
    }

    pub fn match_capture_handles(
        &self,
        subjects: HandleSpan<Handle<MatchSubjectCapture>>,
    ) -> &[Handle<MatchSubjectCapture>] {
        self.match_capture_handles.span_or_empty(subjects)
    }

    /// Keep the original handle span until the first changed subject.
    pub fn rewrite_match_capture(
        &mut self,
        original: HandleSpan<Handle<MatchSubjectCapture>>,
        subjects: &mut HandleSpan<Handle<MatchSubjectCapture>>,
        offset: u32,
        capture: Handle<MatchSubjectCapture>,
    ) {
        let slot = rewrite_slot(&mut self.match_capture_handles, original, subjects, offset);
        self.set_match_capture(slot, capture);
    }

    pub(crate) fn set_match_capture(
        &mut self,
        slot: Handle<Handle<MatchSubjectCapture>>,
        capture: Handle<MatchSubjectCapture>,
    ) {
        *self.match_capture_handles.get_mut(slot) = capture;
    }

    pub fn insert_match_fields(
        &mut self,
        fields: impl IntoIterator<Item = TableMatchField>,
    ) -> HandleSpan<TableMatchField> {
        self.match_fields.insert_many(fields)
    }

    /// Build one pattern in place. A failed parse discards its entire prefix.
    pub fn try_insert_match_fields<E>(
        &mut self,
        write: impl FnOnce(&mut ArenaSpanInserter<'_, TableMatchField>) -> Result<(), E>,
    ) -> Result<HandleSpan<TableMatchField>, E> {
        self.match_fields.try_insert_many_with(write)
    }

    pub fn match_field(&self, field: Handle<TableMatchField>) -> &TableMatchField {
        self.match_fields.get(field)
    }

    pub fn rewrite_match_field_equality(
        &mut self,
        original: HandleSpan<TableMatchField>,
        fields: &mut HandleSpan<TableMatchField>,
        offset: u32,
        value: ExpressionHandle,
    ) {
        let slot = rewrite_slot(&mut self.match_fields, original, fields, offset);
        self.set_match_field_equality(slot, value);
    }

    pub(crate) fn set_match_field_equality(
        &mut self,
        field: Handle<TableMatchField>,
        value: ExpressionHandle,
    ) {
        let MatchFieldAction::Equal(operand) = &mut self.match_fields.get_mut(field).action else {
            unreachable!("only equality fields have an expression to remap");
        };
        *operand = value;
    }

    pub fn match_fields(&self, fields: HandleSpan<TableMatchField>) -> &[TableMatchField] {
        self.match_fields.span_or_empty(fields)
    }

    pub fn match_subject_values(
        &self,
        dispatch: TableMatchExpression,
    ) -> impl Iterator<Item = ExpressionHandle> + '_ {
        self.match_captures(dispatch)
            .iter()
            .map(|&capture| self.match_subject(capture).subject)
    }

    pub fn match_row_dependencies(
        &self,
        arm: &TableMatchArm,
    ) -> impl Iterator<Item = ExpressionHandle> + '_ {
        self.match_patterns(arm.patterns)
            .iter()
            .flat_map(|&pattern| self.match_pattern_dependencies(pattern))
            .chain(arm.guard.is_valid().then_some(arm.guard))
    }

    pub fn match_pattern_dependencies(
        &self,
        pattern: MatchPattern,
    ) -> impl Iterator<Item = ExpressionHandle> + '_ {
        let (head, fields, guard) = match pattern {
            MatchPattern::Value(value) => (value, HandleSpan::empty(), ExpressionHandle::invalid()),
            MatchPattern::Destructure(pattern) => (pattern.head, pattern.fields, pattern.guard),
            MatchPattern::Wildcard => (
                ExpressionHandle::invalid(),
                HandleSpan::empty(),
                ExpressionHandle::invalid(),
            ),
        };
        head.is_valid()
            .then_some(head)
            .into_iter()
            .chain(
                self.match_fields(fields)
                    .iter()
                    .filter_map(|field| match &field.action {
                        MatchFieldAction::Equal(value) => Some(*value),
                        MatchFieldAction::Bind(_) | MatchFieldAction::Waive => None,
                    }),
            )
            .chain(guard.is_valid().then_some(guard))
    }

    pub fn insert_match_subject(
        &mut self,
        subject: ExpressionHandle,
    ) -> Handle<MatchSubjectCapture> {
        self.match_subjects.insert(MatchSubjectCapture {
            purpose: SubjectCapturePurpose::Match,
            subject,
        })
    }

    pub fn insert_transition_subject(
        &mut self,
        subject: ExpressionHandle,
    ) -> Handle<MatchSubjectCapture> {
        self.insert_transition_subjects([subject]).start()
    }

    /// Append the whole dispatch after parsing its subjects. Nested matches
    /// have already inserted their own captures and cannot split this span.
    pub fn insert_transition_subjects(
        &mut self,
        subjects: impl IntoIterator<Item = ExpressionHandle>,
    ) -> HandleSpan<MatchSubjectCapture> {
        self.match_subjects
            .insert_many(subjects.into_iter().map(|subject| MatchSubjectCapture {
                purpose: SubjectCapturePurpose::Transition,
                subject,
            }))
    }

    pub fn transition_subject_values(
        &self,
        captures: HandleSpan<MatchSubjectCapture>,
    ) -> impl ExactSizeIterator<Item = ExpressionHandle> + '_ {
        self.match_subjects
            .span_or_empty(captures)
            .iter()
            .map(|capture| {
                debug_assert_eq!(capture.purpose, SubjectCapturePurpose::Transition);
                capture.subject
            })
    }

    pub fn set_transition_subject(
        &mut self,
        capture: Handle<MatchSubjectCapture>,
        subject: ExpressionHandle,
    ) {
        let captured = self.match_subjects.get_mut(capture);
        debug_assert_eq!(captured.purpose, SubjectCapturePurpose::Transition);
        captured.subject = subject;
    }

    pub fn match_subject(&self, capture: Handle<MatchSubjectCapture>) -> &MatchSubjectCapture {
        self.match_subjects.get(capture)
    }

    pub fn new() -> Self {
        Self::new_with_generation(1)
    }

    pub(crate) fn reserve_for_source_bytes(&mut self, source_bytes: usize) {
        // The 90th percentile in source/ is one expression per 14 bytes and one
        // path identifier per ~32 bytes.
        let expressions = source_bytes / 14;
        self.kinds.reserve(expressions);
        self.payload_indices.reserve(expressions);
        self.expressions.reserve(expressions);
        self.source_spans.reserve(expressions);
        self.expression_handles.reserve(source_bytes / 40);
        self.identifier_path_members.reserve(source_bytes / 32);
        self.members.reserve(source_bytes / 64);
        self.casts.reserve(source_bytes / 256);
        self.struct_literals.reserve(source_bytes / 256);
        if source_bytes >= 8192 {
            self.struct_fields.reserve(source_bytes / 512);
            self.match_arms.reserve(source_bytes / 256);
            self.match_patterns.reserve(source_bytes / 256);
            self.match_fields.reserve(source_bytes / 512);
            self.match_subjects.reserve(source_bytes / 512);
            self.match_capture_handles.reserve(source_bytes / 512);
        }
    }

    #[inline]
    pub fn insert_member(
        &mut self,
        member: TableMemberExpression,
    ) -> Handle<TableMemberExpression> {
        self.members.insert(member)
    }

    #[inline]
    pub fn insert_member_expression(
        &mut self,
        member: TableMemberExpression,
        source_span: SourceSpan,
    ) -> ExpressionHandle {
        let handle = self.members.insert(member);
        self.insert_spanned(ExpressionNode::Member(handle), source_span)
    }

    #[inline]
    pub fn member(&self, handle: Handle<TableMemberExpression>) -> &TableMemberExpression {
        self.members.get(handle)
    }

    #[inline]
    pub fn member_mut(
        &mut self,
        handle: Handle<TableMemberExpression>,
    ) -> &mut TableMemberExpression {
        self.members.get_mut(handle)
    }

    #[inline]
    pub fn insert_cast(&mut self, cast: TableCastExpression) -> Handle<TableCastExpression> {
        self.casts.insert(cast)
    }

    #[inline]
    pub fn insert_cast_expression(
        &mut self,
        cast: TableCastExpression,
        source_span: SourceSpan,
    ) -> ExpressionHandle {
        let handle = self.casts.insert(cast);
        self.insert_spanned(ExpressionNode::Cast(handle), source_span)
    }

    #[inline]
    pub fn cast(&self, handle: Handle<TableCastExpression>) -> &TableCastExpression {
        self.casts.get(handle)
    }

    #[inline]
    pub fn insert_struct_literal(
        &mut self,
        literal: TableStructLiteral,
    ) -> Handle<TableStructLiteral> {
        self.struct_literals.insert(literal)
    }

    #[inline]
    pub fn insert_struct_literal_expression(
        &mut self,
        literal: TableStructLiteral,
        source_span: SourceSpan,
    ) -> ExpressionHandle {
        let handle = self.struct_literals.insert(literal);
        self.insert_spanned(ExpressionNode::StructLiteral(handle), source_span)
    }

    #[inline]
    pub fn struct_literal(&self, handle: Handle<TableStructLiteral>) -> &TableStructLiteral {
        self.struct_literals.get(handle)
    }

    #[inline]
    pub fn insert_membership(
        &mut self,
        membership: TableMembershipExpression,
    ) -> Handle<TableMembershipExpression> {
        self.memberships.insert(membership)
    }

    #[inline]
    pub fn insert_membership_expression(
        &mut self,
        membership: TableMembershipExpression,
        source_span: SourceSpan,
    ) -> ExpressionHandle {
        let handle = self.memberships.insert(membership);
        self.insert_spanned(ExpressionNode::Membership(handle), source_span)
    }

    #[inline]
    pub fn membership(
        &self,
        handle: Handle<TableMembershipExpression>,
    ) -> &TableMembershipExpression {
        self.memberships.get(handle)
    }

    #[inline]
    pub fn insert(
        &mut self,
        expression: ExpressionNode<std::sync::Arc<TableCallExpression>>,
    ) -> ExpressionHandle {
        self.insert_spanned(expression.into_stored(), SourceSpan::default())
    }

    #[inline]
    pub fn insert_spanned(
        &mut self,
        expression: ExpressionNode,
        source_span: SourceSpan,
    ) -> ExpressionHandle {
        let offsets = CompactSourceSpan::from_source_span(source_span);
        let kind = expression.kind();
        let payload = self.store_payload(kind, expression);
        let slot = self.kinds.append(kind);
        let handle = Handle::from_parts(slot.arena_index(), slot.generation());
        let index = self.payload_indices.append(payload);
        debug_assert_eq!(index.arena_index(), handle.arena_index());
        // `source_spans` runs in lockstep with `kinds` so `source_span_handle`
        // can reuse the exact `(arena_index, generation)` coordinates without a map.
        let span_handle = self.source_spans.append(offsets);
        let (group, offset) = SpanSources::coordinate(handle);
        if offset == 0 {
            let inserted = self.span_sources.append(SpanSources {
                primary: source_span.source_id,
                exceptions: Vec::new(),
            });
            debug_assert_eq!(inserted, group);
        } else {
            self.set_span_source(handle, source_span.source_id);
        }
        debug_assert_eq!(span_handle.arena_index(), handle.arena_index());
        debug_assert_eq!(span_handle.generation(), handle.generation());
        handle
    }

    #[inline]
    pub fn source_span(&self, handle: ExpressionHandle) -> SourceSpan {
        if !handle.is_valid() {
            return SourceSpan::default();
        }
        let (group, offset) = SpanSources::coordinate(handle);
        self.source_spans
            .get(source_span_handle(handle))
            .to_source_span(self.span_sources.get(group).source(offset))
    }

    fn set_span_source(&mut self, handle: ExpressionHandle, source: source_text::SourceId) {
        let (group, offset) = SpanSources::coordinate(handle);
        if self.span_sources.get(group).source(offset) != source {
            self.span_sources.get_mut(group).set(offset, source);
        }
    }

    #[inline]
    pub fn set_source_span(&mut self, handle: ExpressionHandle, source_span: SourceSpan) {
        self.source_spans.set_if_changed(
            source_span_handle(handle),
            CompactSourceSpan::from_source_span(source_span),
        );
        self.set_span_source(handle, source_span.source_id);
    }

    #[inline]
    pub fn append_expression_handle(
        &mut self,
        expression: ExpressionHandle,
    ) -> Handle<ExpressionHandle> {
        self.expression_handles.append(expression)
    }

    #[inline]
    pub fn insert_expression_handles(
        &mut self,
        expressions: impl IntoIterator<Item = ExpressionHandle>,
    ) -> HandleSpan<ExpressionHandle> {
        self.expression_handles.insert_many(expressions)
    }

    pub fn rewrite_expression_handle(
        &mut self,
        original: HandleSpan<ExpressionHandle>,
        expressions: &mut HandleSpan<ExpressionHandle>,
        offset: u32,
        value: ExpressionHandle,
    ) {
        let slot = rewrite_slot(&mut self.expression_handles, original, expressions, offset);
        self.set_expression_handle(slot, value);
    }

    pub(crate) fn set_expression_handle(
        &mut self,
        slot: Handle<ExpressionHandle>,
        expression: ExpressionHandle,
    ) {
        *self.expression_handles.get_mut(slot) = expression;
    }

    pub fn insert_struct_fields(
        &mut self,
        fields: impl IntoIterator<Item = TableStructLiteralField>,
    ) -> HandleSpan<TableStructLiteralField> {
        self.struct_fields.insert_many(fields)
    }

    pub fn rewrite_struct_field_value(
        &mut self,
        original: HandleSpan<TableStructLiteralField>,
        fields: &mut HandleSpan<TableStructLiteralField>,
        offset: u32,
        value: ExpressionHandle,
    ) {
        let slot = rewrite_slot(&mut self.struct_fields, original, fields, offset);
        self.set_struct_field_value(slot, value);
    }

    pub(crate) fn set_struct_field_value(
        &mut self,
        slot: Handle<TableStructLiteralField>,
        value: ExpressionHandle,
    ) {
        self.struct_fields.get_mut(slot).value = value;
    }

    /// Retain the selected path without staging it outside the syntax arena.
    pub fn insert_selected_members(
        &mut self,
        selection: &StaticMachineArgument,
    ) -> HandleSpan<Identifier> {
        self.identifier_path_members
            .insert_many(selection.selected_members_in(&self.static_members).cloned())
    }

    /// Evidence terms share the expression identifier pages with paths.
    /// Publish the entire lane only after its closing parenthesis is read.
    pub fn try_insert_evidence_arguments<E>(
        &mut self,
        write: impl FnOnce(&mut ArenaSpanInserter<'_, Identifier>) -> Result<(), E>,
    ) -> Result<HandleSpan<Identifier>, E> {
        self.identifier_path_members.try_insert_many_with(write)
    }

    pub fn evidence_arguments(&self, span: HandleSpan<Identifier>) -> &[Identifier] {
        self.identifier_path_members.span_or_empty(span)
    }

    #[inline]
    pub fn append_identifier_path_member(&mut self, member: Identifier) -> Handle<Identifier> {
        self.identifier_path_members.append(member)
    }

    #[inline]
    pub fn append_identifier_path_member_to_span(
        &mut self,
        span: &mut HandleSpan<Identifier>,
        member: Identifier,
    ) {
        self.identifier_path_members.append_to_span(span, member);
    }

    pub fn contains_expression(&self, handle: ExpressionHandle) -> bool {
        self.kinds.is_valid(coordinate(handle))
    }

    #[inline]
    pub fn call(&self, handle: ExpressionHandle) -> &TableCallExpression {
        let ExpressionNode::Call(call) = self.expression(handle) else {
            unreachable!("a call handle must point to a call expression");
        };
        call
    }

    #[inline]
    pub fn expression(&self, handle: ExpressionHandle) -> &ExpressionNode {
        // Synthetic calls use the arena's invalid-handle sentinel for an absent callee.
        if !handle.is_valid() {
            return self.expressions.get(handle);
        }
        let index = *self.payload_indices.get(coordinate(handle));
        if index == 0 {
            return self.kind(handle).constant();
        }
        self.expressions
            .get(Handle::from_parts(index, handle.generation()))
    }

    /// Recover an authored name with its argument lists and selected members.
    pub fn applied_name(&self, handle: ExpressionHandle) -> Option<StaticMachineArgument> {
        if !self.contains_expression(handle) {
            return None;
        }
        let ExpressionNode::Name {
            members,
            application: Some(application),
        } = self.expression(handle)
        else {
            return None;
        };
        Some(StaticMachineArgument {
            path: self.identifier_path_members(*members).into(),
            application: Some(application.clone()),
            ..Default::default()
        })
    }

    #[inline]
    pub fn expression_handles(&self, span: HandleSpan<ExpressionHandle>) -> &[ExpressionHandle] {
        self.expression_handles.span_or_empty(span)
    }

    pub fn struct_fields(
        &self,
        span: HandleSpan<TableStructLiteralField>,
    ) -> &[TableStructLiteralField] {
        self.struct_fields.span_or_empty(span)
    }

    #[inline]
    pub fn identifier_path_members(&self, span: HandleSpan<Identifier>) -> &[Identifier] {
        self.identifier_path_members.span_or_empty(span)
    }

    /// A name can share its initial members with a call receiver. A nested
    /// declaration can qualify the full name without qualifying that receiver.
    pub fn qualify_path_head(&mut self, expression: ExpressionHandle, head: Identifier) {
        let index = *self.payload_indices.get(coordinate(expression));
        match self
            .expressions
            .get_mut(Handle::from_parts(index, expression.generation()))
        {
            ExpressionNode::Name { members, .. } => {
                let mut qualified =
                    HandleSpan::from_parts(self.identifier_path_members.append(head), 1);
                for handle in members.suffix(1).handles() {
                    let member = self.identifier_path_members.get(handle).clone();
                    qualified.push_contiguous(self.identifier_path_members.append(member));
                }
                *members = qualified;
            }
            ExpressionNode::Membership(membership_handle) => {
                let domain_start = self.memberships.get(*membership_handle).domain.start();
                *self.identifier_path_members.get_mut(domain_start) = head;
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => {
                unreachable!("only names and memberships have a qualifiable expression path")
            }
        }
    }

    pub fn iter_expressions(&self) -> impl Iterator<Item = (ExpressionHandle, &ExpressionNode)> {
        self.kinds.iter().map(|(slot, _)| {
            let handle = Handle::from_parts(slot.arena_index(), slot.generation());
            (handle, self.expression(handle))
        })
    }

    pub fn replace_expression(&mut self, handle: ExpressionHandle, node: ExpressionNode) {
        let kind = node.kind();
        let index = *self.payload_indices.get(coordinate(handle));
        if index != 0 {
            *self
                .expressions
                .get_mut(Handle::from_parts(index, handle.generation())) = node;
        } else if !kind.is_constant() {
            assert_eq!(handle.generation(), self.kinds.current_generation());
            let index = self.store_payload(kind, node);
            *self.payload_indices.get_mut(coordinate(handle)) = index;
        }
        *self.kinds.get_mut(coordinate(handle)) = kind;
    }

    pub fn set_call_acknowledgement(
        &mut self,
        expression: ExpressionHandle,
        acknowledgement: language_core::CallOperationalAcknowledgement,
    ) -> bool {
        // Read through the shared page first so non-call handles and unchanged
        // acknowledgements do not trigger copy-on-write page detachment.
        let ExpressionNode::Call(call) = self.expression(expression) else {
            return false;
        };
        if call.operational_acknowledgement == acknowledgement {
            return true;
        }
        let ExpressionNode::Call(call) = self.payload_mut(expression) else {
            unreachable!("call kind was checked before acquiring the mutable page")
        };
        call.update(|row| row.operational_acknowledgement = acknowledgement);
        true
    }

    pub fn set_call_runtime_invoke(&mut self, expression: ExpressionHandle) -> SetInvokeResult {
        let ExpressionNode::Call(call) = self.expression(expression) else {
            return SetInvokeResult::NotACall;
        };
        if call.is_runtime_invoke {
            return SetInvokeResult::Duplicate;
        }
        let ExpressionNode::Call(call) = self.payload_mut(expression) else {
            unreachable!("call kind was checked before acquiring the mutable page")
        };
        call.update(|row| row.is_runtime_invoke = true);
        SetInvokeResult::Set
    }

    pub fn expression_count(&self) -> usize {
        self.kinds.len()
    }

    pub fn dense_expression_index(&self) -> crate::DenseHandleIndex<ExpressionNode> {
        crate::DenseHandleIndex::from_columns(&self.kinds)
    }

    pub fn frontier(&self) -> ExpressionFrontier {
        ExpressionFrontier(self.kinds.frontier())
    }
}

// Copy-on-write span detachment: the first mutation clones `original` into a
// fresh contiguous span; subsequent mutations to the same row update in place.
// Finish the whole row before descending into another expression so nested
// rewrites can append to the same page without splitting this span.
fn rewrite_slot<T: Clone + Default>(
    arena: &mut arena::PagedArenaSet<T>,
    original: HandleSpan<T>,
    rewritten: &mut HandleSpan<T>,
    offset: u32,
) -> Handle<T> {
    if *rewritten == original {
        arena.reserve(original.len());
        let start = arena.frontier();
        for handle in original.handles() {
            arena.append(arena.get(handle).clone());
        }
        *rewritten = arena.span_since(start);
    }
    rewritten.handle_at(offset)
}

#[inline(always)]
fn source_span_handle(handle: ExpressionHandle) -> Handle<CompactSourceSpan> {
    Handle::from_parts(handle.arena_index(), handle.generation())
}

impl Default for ExpressionTable {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(
    Debug,
    Clone,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub enum ExpressionNode<Call: crate::SyntaxRelocate + crate::SyntaxEquivalent = CallRow> {
    Match(TableMatchExpression),
    Block(TableBlockExpression),
    SavedSubject(TableSavedSubject),
    ArrayLiteral(HandleSpan<ExpressionHandle>),
    Atomic(TableAtomicExpression),
    Binary(TableBinaryExpression),
    Boolean(bool),
    Cast(Handle<TableCastExpression>),
    Call(Call),
    Float(FloatSpelling),
    UndeterminedNaN(numeric_literals::FloatFormat),
    Indexed(TableIndexedExpression),
    Integer(IntegerLiteral),
    Membership(Handle<TableMembershipExpression>),
    Member(Handle<TableMemberExpression>),
    Borrow(TableBorrowExpression),
    // A declaration query needs each owner's and member's chosen type,
    // constant and lifetime arguments without invoking the declaration.
    Name {
        members: HandleSpan<Identifier>,
        application: Option<std::sync::Arc<StaticSymbolApplication>>,
    },
    Range(TableRangeExpression),
    RequirementBinding(std::sync::Arc<TableRequirementBinding>),
    StructLiteral(Handle<TableStructLiteral>),
    String(source_text::SourceBytes),
    Unary(TableUnaryExpression),
    TypeExpression(crate::types::TypeReferenceHandle),
    ZeroValue(crate::types::TypeReferenceHandle),
}

#[derive(
    Debug,
    Clone,
    Copy,
    PartialEq,
    Eq,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TableBorrowExpression {
    pub target: ExpressionHandle,
    pub access: language_core::ReferenceAccess,
}

#[derive(
    Debug,
    Clone,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TableRequirementBinding {
    pub machine: ExpressionHandle,
    pub trait_name: Identifier,
    pub trait_lifetime_arguments: Vec<Identifier>,
    pub trait_arguments: HandleSpan<crate::types::TypeReferenceHandle>,
    pub requirement: Identifier,
}

#[derive(
    Debug,
    Clone,
    Copy,
    PartialEq,
    Eq,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TableAtomicExpression {
    pub value: ExpressionHandle,
    pub result: ExpressionHandle,
    pub ordering: language_core::atomic::AtomicOrderingPlan,
    pub result_custody: language_core::atomic::AtomicExpressionResultCustody,
}

impl Default for ExpressionNode {
    fn default() -> Self {
        Self::Integer(IntegerLiteral::zero())
    }
}

#[derive(
    Debug,
    Clone,
    Copy,
    PartialEq,
    Eq,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TableBinaryExpression {
    pub left: ExpressionHandle,
    pub operator: BinaryOperator,
    pub right: ExpressionHandle,
    /// The policy an operator suffix chose for this one operation
    /// (`+%`, `+|`, `+!`); `Exact` for the bare operator.
    pub policy: numerics::arithmetic::ArithmeticDomain,
    /// `true` when the parser formed this subtraction from prefix negation
    /// `-right`; `left` is then the implied zero. Operator selection reads
    /// it to select a declared one-operand `-` (expressions.md, "Operator
    /// families"); with no such declaration the meaning stays `0 - right`.
    pub negation: bool,
}

#[derive(
    Debug,
    Clone,
    Copy,
    PartialEq,
    Eq,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TableUnaryExpression {
    pub operator: UnaryOperator,
    pub operand: ExpressionHandle,
}

#[derive(
    Debug,
    Clone,
    Copy,
    PartialEq,
    Eq,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TableCastExpression {
    pub value: ExpressionHandle,
    pub target_type: crate::types::TypeReferenceHandle,
    pub target_label: HandleSpan<Identifier>,
    pub domain: numerics::arithmetic::ArithmeticDomain,
    pub semantic_domain: HandleSpan<Identifier>,
    pub semantic_domain_arguments: HandleSpan<crate::types::TypeReferenceHandle>,
    pub form: language_core::cast_form::CastForm,
}

impl Default for TableCastExpression {
    fn default() -> Self {
        Self {
            value: ExpressionHandle::invalid(),
            target_type: crate::types::TypeReferenceHandle::invalid(),
            target_label: HandleSpan::empty(),
            domain: numerics::arithmetic::ArithmeticDomain::Exact,
            semantic_domain: HandleSpan::empty(),
            semantic_domain_arguments: HandleSpan::empty(),
            form: Default::default(),
        }
    }
}

#[derive(
    Debug,
    Clone,
    Copy,
    PartialEq,
    Eq,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TableIndexedExpression {
    pub collection: ExpressionHandle,
    pub index: ExpressionHandle,
}

#[derive(
    Debug,
    Clone,
    Copy,
    PartialEq,
    Eq,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TableRangeExpression {
    pub start: ExpressionHandle,
    pub end: ExpressionHandle,
    pub end_inclusive: bool,
}

#[derive(
    Debug,
    Clone,
    Copy,
    Default,
    PartialEq,
    Eq,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TableMembershipExpression {
    pub value: ExpressionHandle,
    pub domain: HandleSpan<Identifier>,
    pub domain_arguments: HandleSpan<crate::types::TypeReferenceHandle>,
}

#[derive(
    Debug,
    Clone,
    Default,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TableMemberExpression {
    pub receiver: ExpressionHandle,
    pub access_source_span: SourceSpan,
    pub qualifier: Option<std::sync::Arc<Identifier>>,
    pub member: Identifier,
    /// Set on the read a positional pattern generates for one binding: the
    /// field at this place in the receiver's declaration order. `member` is
    /// then empty, because the pattern wrote a binding name and no field
    /// name, and a lookup by name must find nothing.
    pub position: Option<u32>,
    pub case_variant: Option<std::sync::Arc<Identifier>>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SetInvokeResult {
    Set,
    Duplicate,
    NotACall,
}

#[derive(
    Debug,
    Clone,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TableCallExpression {
    pub callee: ExpressionHandle, // Full authored callee expression, or invalid for synthetic static calls.
    pub receiver: ExpressionHandle, // Method/static receiver expression, or invalid for bare calls.
    pub target: Identifier,       // Final invoked member or function name.
    pub target_is_static: bool, // `true` for `Owner::call(...)`; `false` for receiver-dot or bare calls.
    pub is_runtime_invoke: bool, // `true` when authored with explicit `invoke callee(args)` syntax.
    pub lifetime_arguments: std::sync::Arc<[Identifier]>, // Explicit `'a` arguments on the call site.
    pub machine_arguments: std::sync::Arc<[StaticMachineArgument]>, // Explicit type/const/evidence arguments on `::<...>`.
    pub arguments: HandleSpan<ExpressionHandle>, // Value arguments in authored order.
    pub evidence_arguments: HandleSpan<Identifier>, // Proof-lane evidence arguments supplied to the call.
    pub operational_acknowledgement: language_core::CallOperationalAcknowledgement, // Caller-acknowledged suspend/block modalities.
}

#[derive(
    Debug,
    Clone,
    Default,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct StaticMachineArgument {
    pub type_reference: crate::types::TypeReferenceHandle, // Valid when the argument is a structural type rather than a path/const/projection.
    pub path: std::sync::Arc<[Identifier]>, // Scoped name segments before any `::<...>` application.
    pub application: Option<std::sync::Arc<StaticSymbolApplication>>, // Present when `path` carries generic/lifetime arguments or a chained member.
    pub const_literal: Option<numeric_literals::IntegerLiteral>, // Present when the argument is a bare integer constant.
    pub evidence_projection: Option<EvidenceProjection>, // Present when projecting a member from an evidence term (`term.member`).
}

impl StaticMachineArgument {
    pub fn path_mut(&mut self) -> &mut [Identifier] {
        if std::sync::Arc::get_mut(&mut self.path).is_none() {
            self.path = std::sync::Arc::from(self.path.to_vec());
        }
        std::sync::Arc::get_mut(&mut self.path).expect("uniquely owned static argument path")
    }

    /// Walk the written path in order, including members after an argument list.
    pub fn selected_members<'a>(
        &'a self,
        syntax: &'a crate::SyntaxTrees,
    ) -> impl Iterator<Item = &'a Identifier> + Clone {
        self.selected_members_in(&syntax.expressions.static_members)
    }

    fn selected_members_in<'a>(
        &'a self,
        members: &'a arena::PagedArenaSet<Self>,
    ) -> impl Iterator<Item = &'a Identifier> + Clone {
        std::iter::successors(Some(self), move |part| {
            let member = part.application.as_ref()?.member;
            ExpressionTable::static_member_in(members, member)
        })
        .flat_map(|part| part.path.iter())
    }

    /// The identifiers of a scoped selection, including members after each application.
    pub fn selected_name(&self, syntax: &crate::SyntaxTrees) -> Option<Identifier> {
        // A single path can share its spelling. Linked paths skip the
        // intervening applications and need a separate joined name.
        if self
            .application
            .as_ref()
            .is_none_or(|application| !application.member.is_valid())
            && let [first, .., last] = self.path.as_ref()
            && first.source_span().source_id == last.source_span().source_id
        {
            return Some(Identifier::from_path(syntax, &self.path));
        }
        let mut members = self.selected_members(syntax).peekable();
        let first = members.next()?;
        if members.peek().is_none() {
            return Some(first.clone());
        }
        let mut span = first.source_span();
        let first_text = first.as_str(syntax);
        let size = first_text.len()
            + members
                .clone()
                .map(|member| "::".len() + member.as_str(syntax).len())
                .sum::<usize>();
        let mut name = String::with_capacity(size);
        name.push_str(first_text);
        for member in members {
            name.push_str("::");
            name.push_str(member.as_str(syntax));
            span.span.end = member.source_span().span.end;
        }
        Some(Identifier::new(name, span))
    }
}

#[derive(
    Debug,
    Clone,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct StaticSymbolApplication {
    pub member: Handle<StaticMachineArgument>, // Chained `::Member` after `::<...>`, or invalid when this application terminates the path.
    pub lifetime_arguments: std::sync::Arc<[Identifier]>, // Explicit lifetime arguments in authored order.
    pub arguments: std::sync::Arc<[StaticMachineArgument]>, // Explicit type/const/evidence arguments in authored order.
}

#[derive(
    Debug,
    Clone,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct EvidenceProjection {
    pub term: Identifier,
    pub member: Identifier,
}

#[derive(
    Debug,
    Clone,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TableStructLiteral {
    /// A final source `..` requests ordinary zero values for missing runtime fields.
    pub zero_omitted_fields: bool,
    pub application_type: crate::types::TypeReferenceHandle,
    pub constructor_name: Identifier,
    pub fields: HandleSpan<TableStructLiteralField>,
}

impl Default for TableStructLiteral {
    fn default() -> Self {
        Self {
            zero_omitted_fields: false,
            application_type: Default::default(),
            constructor_name: Identifier::generated(""),
            fields: HandleSpan::empty(),
        }
    }
}

#[derive(
    Debug,
    Clone,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TableStructLiteralField {
    pub qualifier: Option<Identifier>,
    pub name: Identifier,
    pub value: ExpressionHandle,
}

impl Default for TableStructLiteralField {
    fn default() -> Self {
        Self {
            qualifier: None,
            name: Identifier::generated(""),
            value: ExpressionHandle::invalid(),
        }
    }
}

#[derive(
    Debug, Clone, Copy, PartialEq, Eq, record_storage::Record, syntax_trees_derive::SyntaxRelocate,
)]
pub enum BinaryOperator {
    Add,
    And,
    BitwiseAnd,
    BitwiseOr,
    BitwiseXor,
    Divide,
    Equal,
    Greater,
    GreaterOrEqual,
    Less,
    LessOrEqual,
    Modulo,
    Multiply,
    NotEqual,
    Or,
    ShiftLeft,
    ShiftRight,
    Subtract,
}

#[derive(
    Debug, Clone, Copy, PartialEq, Eq, record_storage::Record, syntax_trees_derive::SyntaxRelocate,
)]
pub enum UnaryOperator {
    BitwiseNot,
    LogicalNot,
    Dereference,
}

#[derive(
    Debug,
    Clone,
    Copy,
    Default,
    PartialEq,
    Eq,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TableMatchExpression {
    /// One capture per subject, in the order its expression is evaluated.
    pub subjects: HandleSpan<Handle<MatchSubjectCapture>>,
    pub arms: HandleSpan<TableMatchArm>,
}

/// A block-valued dispatch arm, `0 -> { let port: u32 = 1; port }`
/// (patterns.md: "a comma separates each arm from the next, including after
/// a block-valued arm"). Its statements run in order in the block's own
/// scope; `tail` then supplies the arm's value. A block without a tail
/// completes with Unit. The statements are ordinary body statements, held in
/// `StatementTable::block_statements` because the enclosing body's statement
/// span is still being built when the block is parsed.
#[derive(
    Debug,
    Clone,
    Copy,
    Default,
    PartialEq,
    Eq,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TableBlockExpression {
    pub statements: HandleSpan<crate::statement::StatementHandle>, // Stored in `StatementTable::block_statements`, not the enclosing body span.
    pub tail: ExpressionHandle, // Invalid when the block has no tail expression and evaluates to Unit.
}

#[derive(
    Debug,
    Clone,
    Copy,
    Default,
    PartialEq,
    Eq,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub enum SubjectCapturePurpose {
    #[default]
    Match,
    Transition,
}

#[derive(
    Debug,
    Clone,
    Copy,
    Default,
    PartialEq,
    Eq,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct MatchSubjectCapture {
    pub purpose: SubjectCapturePurpose,
    pub subject: ExpressionHandle,
}

#[derive(
    Debug,
    Clone,
    Copy,
    Default,
    PartialEq,
    Eq,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TableSavedSubject {
    pub component: language_core::PatternComponent,
    pub capture: Handle<MatchSubjectCapture>,
    pub pattern_head: ExpressionHandle,
}

#[derive(
    Debug,
    Clone,
    Copy,
    Default,
    PartialEq,
    Eq,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TableMatchArm {
    /// Component patterns follow subject order. A whole-row wildcard and a
    /// subjectless arm have no component patterns.
    pub patterns: HandleSpan<MatchPattern>,
    pub guard: ExpressionHandle, // Invalid when the arm has no `if` guard.
    pub value: ExpressionHandle, // Result expression evaluated when the arm matches.
    pub source_span: SourceSpan,
}

#[derive(
    Debug,
    Clone,
    Copy,
    Default,
    PartialEq,
    Eq,
    record_storage::Record,
    syntax_trees_derive::SyntaxRelocate,
    syntax_trees_derive::PlainSyntaxEquivalent,
)]
/// A component tests one captured subject. The row owns its guard.
pub enum MatchPattern {
    Value(ExpressionHandle),
    Destructure(TableDestructurePattern),
    #[default]
    Wildcard,
}

#[derive(
    Debug,
    Clone,
    Copy,
    Default,
    PartialEq,
    Eq,
    record_storage::Record,
    syntax_trees_derive::SyntaxRelocate,
)]
pub struct TableDestructurePattern {
    /// The authored identifier binding the whole subject of an irrefutable arm.
    pub subject_binding: ExpressionHandle,
    pub application_type: crate::types::TypeReferenceHandle,
    pub head: ExpressionHandle,
    pub fields: HandleSpan<TableMatchField>,
    pub has_rest: bool,
    pub guard: ExpressionHandle,
    pub proof_selectors: HandleSpan<crate::statement::TableOutcomeProofSelector>,
}

#[derive(
    Debug,
    Clone,
    Default,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TableMatchField {
    pub component: language_core::PatternComponent,
    /// A named row keeps its field name in `member`. A positional row and a
    /// final `..` keep only the source span of what was written there:
    /// `member` is empty for a position and spells `..` for the rest, so
    /// neither can be mistaken for a field name.
    pub selector: language_core::PatternSelector,
    pub member: Identifier,
    pub action: MatchFieldAction,
}

#[derive(
    Debug,
    Clone,
    Default,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub enum MatchFieldAction {
    Bind(Identifier),
    Equal(ExpressionHandle),
    #[default]
    Waive,
}

pub(crate) mod display;

#[cfg(test)]
mod tests;
