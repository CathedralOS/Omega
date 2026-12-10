//! Copy an expression graph between tables, preserving shared children within the copy.
use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::values::expression::{
    ExpressionHandle, ExpressionNode, ExpressionTable, MatchPattern, TableAtomicExpression,
    TableBinaryExpression, TableBorrowExpression, TableCallExpression, TableCastExpression,
    TableIndexedExpression, TableMatchArm, TableMatchExpression, TableMemberExpression,
    TableMembershipExpression, TableNamePath, TableRangeExpression, TableStructLiteral,
    TableStructLiteralField, TableUnaryExpression,
};
use arena::{Handle, HandleSpan};

const SMALL_COPY_MAP_INLINE: usize = 16;

trait HandleOrder: Copy + Eq {
    fn order_key(self) -> (u32, u32);
}

impl<T> HandleOrder for Handle<T> {
    #[inline]
    fn order_key(self) -> (u32, u32) {
        (self.arena_index(), self.generation())
    }
}

enum SmallHandleMap<H> {
    Inline {
        entries: [(H, H); SMALL_COPY_MAP_INLINE],
        len: usize,
    },
    Spilled(Vec<(H, H)>),
}

impl<H: HandleOrder> SmallHandleMap<H> {
    fn new(empty: H) -> Self {
        Self::Inline {
            entries: [(empty, empty); SMALL_COPY_MAP_INLINE],
            len: 0,
        }
    }

    fn get(&self, key: H) -> Option<H> {
        match self {
            Self::Inline { entries, len } => entries[..*len]
                .iter()
                .find_map(|(original, copied)| (*original == key).then_some(*copied)),
            Self::Spilled(entries) => entries
                .binary_search_by_key(&key.order_key(), |&(original, _)| original.order_key())
                .ok()
                .map(|slot| entries[slot].1),
        }
    }

    fn insert(&mut self, key: H, value: H) {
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
                    let mut spilled = Vec::with_capacity(SMALL_COPY_MAP_INLINE * 2);
                    spilled.extend_from_slice(&entries[..*len]);
                    spilled.push((key, value));
                    spilled.sort_unstable_by_key(|&(original, _)| original.order_key());
                    *self = Self::Spilled(spilled);
                }
            }
            Self::Spilled(entries) => {
                match entries
                    .binary_search_by_key(&key.order_key(), |&(original, _)| original.order_key())
                {
                    Ok(slot) => entries[slot].1 = value,
                    Err(slot) => entries.insert(slot, (key, value)),
                }
            }
        }
    }
}

struct CopyGraph {
    expressions: SmallHandleMap<ExpressionHandle>,
    subjects: SmallHandleMap<Handle<super::MatchSubjectCapture>>,
}

impl Default for CopyGraph {
    fn default() -> Self {
        Self {
            expressions: SmallHandleMap::new(Handle::invalid()),
            subjects: SmallHandleMap::new(Handle::invalid()),
        }
    }
}
use symbols::SymbolHandle;

#[derive(Clone, Copy)]
pub(crate) enum ExpressionSource<'source> {
    Own,
    Table(&'source ExpressionTable),
}

impl<'source> ExpressionSource<'source> {
    pub(crate) fn table<'table>(
        self,
        destination: &'table ExpressionTable,
    ) -> &'table ExpressionTable
    where
        'source: 'table,
    {
        match self {
            Self::Own => destination,
            Self::Table(source) => source,
        }
    }

    pub(crate) fn copy_into(
        self,
        destination: &mut ExpressionTable,
        expression: ExpressionHandle,
    ) -> ExpressionHandle {
        destination.copy_subtree(self, expression)
    }
}

impl ExpressionTable {
    pub fn copy_from(
        &mut self,
        source: &ExpressionTable,
        expression: ExpressionHandle,
    ) -> ExpressionHandle {
        self.copy_subtree(ExpressionSource::Table(source), expression)
    }

    pub fn copy_from_self(&mut self, expression: ExpressionHandle) -> ExpressionHandle {
        self.copy_subtree(ExpressionSource::Own, expression)
    }

    fn copy_subtree(
        &mut self,
        source: ExpressionSource<'_>,
        expression: ExpressionHandle,
    ) -> ExpressionHandle {
        self.copy_graph(source, expression, &mut CopyGraph::default())
    }

    fn copy_graph(
        &mut self,
        source: ExpressionSource<'_>,
        expression: ExpressionHandle,
        copies: &mut CopyGraph,
    ) -> ExpressionHandle {
        if !expression.is_valid() {
            return expression;
        }
        if let Some(copied) = copies.expressions.get(expression) {
            return copied;
        }
        let origin = source.table(self);
        let source_span = origin.source_span(expression);
        let unresolved_name = origin.unresolved_name(expression);
        let materialization_source = origin.materialization_source(expression);
        let mut inline_occurrences = [None; 4];
        let mut inline_occurrence_len = 0usize;
        let mut extra_occurrences = Vec::new();
        for occurrence in origin.authored_selection_occurrences(expression) {
            if inline_occurrence_len < inline_occurrences.len() {
                inline_occurrences[inline_occurrence_len] = Some(occurrence);
                inline_occurrence_len += 1;
            } else {
                extra_occurrences.push(occurrence);
            }
        }
        let authored_exposure = origin.authored_expression_exposure(expression);
        let compiler_partition = origin.compiler_selection_partition(expression);
        let copied = match origin.expression(expression).clone() {
            ExpressionNode::Match(dispatch) => {
                let originals = source.table(self).match_captures(dispatch).to_vec();
                let captures = originals
                    .into_iter()
                    .map(|capture| self.copy_match_subject(source, capture, copies))
                    .collect::<Vec<_>>();
                let subjects = self.insert_match_captures(captures);
                let source_arms = source.table(self).match_arms(dispatch.arms).to_vec();
                let mut arms = Vec::with_capacity(source_arms.len());
                for arm in source_arms {
                    let components = source.table(self).match_patterns(arm.patterns).to_vec();
                    let patterns = components
                        .into_iter()
                        .map(|component| match component {
                            MatchPattern::Value(value) => {
                                MatchPattern::Value(self.copy_graph(source, value, copies))
                            }
                            MatchPattern::Wildcard => MatchPattern::Wildcard,
                            MatchPattern::Destructure(pattern) => MatchPattern::Destructure(
                                self.copy_destructure_pattern(source, pattern, copies),
                            ),
                        })
                        .collect::<Vec<_>>();
                    arms.push(TableMatchArm {
                        patterns: self.insert_match_patterns(patterns),
                        guard: self.copy_graph(source, arm.guard, copies),
                        value: self.copy_graph(source, arm.value, copies),
                        source_span: arm.source_span,
                    });
                }
                let arms = self.insert_match_arms(arms);
                self.insert(ExpressionNode::Match(TableMatchExpression {
                    subjects,
                    arms,
                }))
            }
            // The statements belong to the body statement tables, which this
            // expression copy does not own; the copy names the same ones.
            ExpressionNode::Block(block) => {
                let tail = self.copy_graph(source, block.tail, copies);
                self.insert(ExpressionNode::Block(super::TableBlockExpression {
                    tail,
                    ..block
                }))
            }
            ExpressionNode::SavedSubject(saved) => {
                let copied_capture = copies.subjects.get(saved.capture);
                if copied_capture.is_none() && matches!(source, ExpressionSource::Own) {
                    self.insert(ExpressionNode::SavedSubject(saved))
                } else {
                    let capture = self.copy_match_subject(source, saved.capture, copies);
                    let pattern_head = self.copy_graph(source, saved.pattern_head, copies);
                    self.insert(ExpressionNode::SavedSubject(super::TableSavedSubject {
                        component: saved.component,
                        capture,
                        pattern_head,
                    }))
                }
            }
            ExpressionNode::ArrayLiteral(values) => {
                let values = self.copy_expression_span(source, values, copies);
                self.insert(ExpressionNode::ArrayLiteral(values))
            }
            ExpressionNode::Atomic(atomic) => {
                let value = self.copy_graph(source, atomic.value, copies);
                let result = self.copy_optional_subtree(source, atomic.result, copies);
                self.insert(ExpressionNode::Atomic(TableAtomicExpression {
                    value,
                    result,
                    ordering: atomic.ordering,
                    result_custody: atomic.result_custody,
                }))
            }
            ExpressionNode::Binary(binary) => {
                let left = self.copy_graph(source, binary.left, copies);
                let right = self.copy_graph(source, binary.right, copies);
                self.insert(ExpressionNode::Binary(TableBinaryExpression {
                    policy: binary.policy,
                    negation: binary.negation,
                    left,
                    operator: binary.operator,
                    right,
                }))
            }
            ExpressionNode::Boolean(value) => self.insert(ExpressionNode::Boolean(value)),
            ExpressionNode::Cast(cast) => {
                let value = self.copy_graph(source, cast.value, copies);
                let target_label = self.copy_name_path_members(source, cast.target_label);
                let semantic_domain = self.copy_name_path_members(source, cast.semantic_domain);
                self.insert(ExpressionNode::Cast(TableCastExpression {
                    value,
                    target_type: cast.target_type,
                    target_label,
                    domain: cast.domain,
                    semantic_domain,
                    semantic_domain_arguments: cast.semantic_domain_arguments,
                    semantic_domain_symbol: cast.semantic_domain_symbol,
                    form: cast.form,
                }))
            }
            ExpressionNode::Call(call) => {
                let callee = self.copy_optional_subtree(source, call.callee, copies);
                let receiver = self.copy_optional_subtree(source, call.receiver, copies);
                let arguments = self.copy_expression_span(source, call.arguments, copies);
                let machine_arguments = call
                    .machine_arguments
                    .iter()
                    .map(|argument| match source {
                        ExpressionSource::Own => self.copy_static_argument_from_self(argument),
                        ExpressionSource::Table(table) => {
                            self.copy_static_argument_from(table, argument)
                        }
                    })
                    .collect();
                self.insert(ExpressionNode::Call(Box::new(TableCallExpression {
                    callee,
                    target_is_static: call.target_is_static,
                    authored_call_binding: call.authored_call_binding,
                    receiver,
                    target_symbol: call.target_symbol,
                    callback_result_relation: call.callback_result_relation,
                    target: call.target,
                    requirement_application: call.requirement_application,
                    lifetime_arguments: call.lifetime_arguments,
                    machine_arguments,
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
                let collection = self.copy_graph(source, indexed.collection, copies);
                let index = self.copy_graph(source, indexed.index, copies);
                self.insert(ExpressionNode::Indexed(TableIndexedExpression {
                    collection,
                    index,
                }))
            }
            ExpressionNode::Integer(value) => self.insert(ExpressionNode::Integer(value)),
            ExpressionNode::Membership(membership) => {
                let value = self.copy_graph(source, membership.value, copies);
                let domain = self.copy_name_path_members(source, membership.domain);
                self.insert(ExpressionNode::Membership(TableMembershipExpression {
                    is_pattern: membership.is_pattern,
                    value,
                    domain,
                    domain_arguments: membership.domain_arguments,
                    domain_symbol: membership.domain_symbol,
                    case_type_symbol: membership.case_type_symbol,
                    case_symbol: membership.case_symbol,
                }))
            }
            ExpressionNode::Member(member) => {
                let receiver = self.copy_graph(source, member.receiver, copies);
                self.insert(ExpressionNode::Member(TableMemberExpression {
                    receiver,
                    member_symbol: member.member_symbol,
                    qualifier: member.qualifier,
                    qualifier_symbol: member.qualifier_symbol,
                    member: member.member,
                    position: member.position,
                    case_variant: member.case_variant,
                }))
            }
            ExpressionNode::Borrow(borrow) => {
                let target = self.copy_graph(source, borrow.target, copies);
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
                        ExpressionSource::Own => self.copy_static_argument_from_self(&argument),
                        ExpressionSource::Table(table) => {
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
                let start = self.copy_optional_subtree(source, range.start, copies);
                let end = self.copy_optional_subtree(source, range.end, copies);
                self.insert(ExpressionNode::Range(TableRangeExpression {
                    start,
                    end,
                    end_inclusive: range.end_inclusive,
                }))
            }
            ExpressionNode::RequirementBinding(binding) => {
                let machine = self.copy_graph(source, binding.machine, copies);
                self.insert(ExpressionNode::RequirementBinding(Box::new(
                    crate::expression::TableRequirementBinding {
                        machine,
                        trait_name: binding.trait_name,
                        trait_symbol: binding.trait_symbol,
                        declaring_trait_symbol: binding.declaring_trait_symbol,
                        trait_lifetime_arguments: binding.trait_lifetime_arguments,
                        trait_arguments: binding.trait_arguments,
                        requirement: binding.requirement,
                        requirement_symbol: binding.requirement_symbol,
                    },
                )))
            }
            ExpressionNode::StructLiteral(literal) => {
                let fields = self.copy_struct_literal_fields(source, literal.fields, copies);
                self.insert(ExpressionNode::StructLiteral(Box::new(
                    TableStructLiteral {
                        zero_omitted_fields: literal.zero_omitted_fields,
                        application_type: literal.application_type,
                        type_name: literal.type_name,
                        type_symbol: literal.type_symbol,
                        case_name: literal.case_name,
                        case_symbol: literal.case_symbol,
                        fields,
                    },
                )))
            }
            ExpressionNode::String(value) => self.insert(ExpressionNode::String(value)),
            ExpressionNode::Unary(unary) => {
                let operand = self.copy_graph(source, unary.operand, copies);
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
        if let Some(exposure) = authored_exposure {
            self.set_authored_expression_exposure(copied, exposure);
        }
        if let Some(partition) = compiler_partition {
            self.set_compiler_selection_partition(copied, partition);
        }
        if inline_occurrence_len > 0 {
            self.attach_authored_selection_occurrences(
                copied,
                inline_occurrences[..inline_occurrence_len]
                    .iter()
                    .flatten()
                    .copied()
                    .chain(extra_occurrences),
            );
        }
        copies.expressions.insert(expression, copied);
        if materialization_source.is_valid() {
            let authored = self.copy_graph(source, materialization_source, copies);
            self.retain_materialization_source(copied, authored);
        }
        copied
    }

    fn copy_optional_subtree(
        &mut self,
        source: ExpressionSource<'_>,
        expression: ExpressionHandle,
        copies: &mut CopyGraph,
    ) -> ExpressionHandle {
        if expression.is_valid() {
            self.copy_graph(source, expression, copies)
        } else {
            ExpressionHandle::invalid()
        }
    }

    fn copy_expression_span(
        &mut self,
        source: ExpressionSource<'_>,
        expressions: HandleSpan<ExpressionHandle>,
        copies: &mut CopyGraph,
    ) -> HandleSpan<ExpressionHandle> {
        let expressions = source.table(self).expression_handles(expressions).to_vec();
        self.copy_expression_list(source, &expressions, copies)
    }

    fn copy_expression_list(
        &mut self,
        source: ExpressionSource<'_>,
        expressions: &[ExpressionHandle],
        copies: &mut CopyGraph,
    ) -> HandleSpan<ExpressionHandle> {
        let span = self.reserve_expression_handles(
            expressions
                .len()
                .try_into()
                .expect("expression handle span count overflow"),
        );

        for (offset, expression) in expressions.iter().enumerate() {
            let expression = self.copy_graph(source, *expression, copies);
            self.set_expression_handle_at_offset(
                span,
                offset
                    .try_into()
                    .expect("expression handle span count overflow"),
                expression,
            );
        }

        span
    }

    /// A record pattern's field roster: it names no expression, so
    /// the rows copy as they stand.
    pub(crate) fn copy_pattern_fields(
        &mut self,
        source: ExpressionSource<'_>,
        fields: HandleSpan<super::TableMatchField>,
    ) -> HandleSpan<super::TableMatchField> {
        let fields = source.table(self).match_fields(fields).to_vec();
        self.insert_match_fields(fields)
    }

    pub(crate) fn copy_transition_pattern(
        &mut self,
        source: ExpressionSource<'_>,
        retained: crate::source_resolved::statement::TransitionPattern,
    ) -> crate::source_resolved::statement::TransitionPattern {
        let copies = &mut CopyGraph::default();
        let subject = self.copy_graph(source, retained.subject, copies);
        let capture = self.copy_match_subject(source, retained.capture, copies);
        let pattern = self.copy_destructure_pattern(source, retained.pattern, copies);
        crate::source_resolved::statement::TransitionPattern {
            is_structural: retained.is_structural,
            subject,
            capture,
            pattern,
        }
    }

    fn copy_match_subject(
        &mut self,
        source: ExpressionSource<'_>,
        capture: Handle<super::MatchSubjectCapture>,
        copies: &mut CopyGraph,
    ) -> Handle<super::MatchSubjectCapture> {
        if !capture.is_valid() {
            return capture;
        }
        if let Some(copied) = copies.subjects.get(capture) {
            return copied;
        }
        let subject = source.table(self).match_subject(capture).subject;
        let subject = self.copy_graph(source, subject, copies);
        let copied = match source.table(self).match_subject(capture).purpose {
            super::SubjectCapturePurpose::Match => self.insert_match_subject(subject),
            super::SubjectCapturePurpose::Transition => self.insert_transition_subject(subject),
        };
        copies.subjects.insert(capture, copied);
        copied
    }

    fn copy_destructure_pattern(
        &mut self,
        source: ExpressionSource<'_>,
        pattern: super::TableDestructurePattern,
        copies: &mut CopyGraph,
    ) -> super::TableDestructurePattern {
        let head = self.copy_graph(source, pattern.head, copies);
        let mut fields = source.table(self).match_fields(pattern.fields).to_vec();
        for field in &mut fields {
            if let super::MatchFieldAction::Equal(value) = &mut field.action {
                *value = self.copy_graph(source, *value, copies);
            }
        }
        let fields = self.insert_match_fields(fields);
        let guard = self.copy_graph(source, pattern.guard, copies);
        let condition = self.copy_graph(source, pattern.condition, copies);
        let selectors = source
            .table(self)
            .match_proof_selectors(pattern.proof_selectors)
            .to_vec();
        let proof_selectors = self.insert_match_proof_selectors(selectors);
        super::TableDestructurePattern {
            subject_binding: self.copy_graph(source, pattern.subject_binding, copies),
            application_type: pattern.application_type,
            head,
            fields,
            has_rest: pattern.has_rest,
            guard,
            condition,
            proof_selectors,
        }
    }

    fn copy_name_path_members(
        &mut self,
        source: ExpressionSource<'_>,
        members: HandleSpan<DiagnosticName>,
    ) -> HandleSpan<DiagnosticName> {
        let members = source.table(self).name_path_members(members).to_vec();
        self.spans.name_path_members.insert_many(members)
    }

    fn copy_name_path_member_symbols(
        &mut self,
        source: ExpressionSource<'_>,
        member_symbols: HandleSpan<SymbolHandle>,
    ) -> HandleSpan<SymbolHandle> {
        let member_symbols = source
            .table(self)
            .name_path_member_symbols(member_symbols)
            .to_vec();
        self.spans
            .name_path_member_symbols
            .insert_many(member_symbols)
    }

    fn copy_struct_literal_fields(
        &mut self,
        source: ExpressionSource<'_>,
        fields: HandleSpan<TableStructLiteralField>,
        copies: &mut CopyGraph,
    ) -> HandleSpan<TableStructLiteralField> {
        let fields = source.table(self).struct_fields(fields).to_vec();
        let span = self.reserve_struct_fields(
            fields
                .len()
                .try_into()
                .expect("struct literal field span count overflow"),
        );

        for (offset, field) in fields.into_iter().enumerate() {
            let value = self.copy_graph(source, field.value, copies);
            self.set_struct_field_at_offset(
                span,
                offset
                    .try_into()
                    .expect("struct literal field span count overflow"),
                TableStructLiteralField {
                    qualifier: field.qualifier,
                    qualifier_symbol: field.qualifier_symbol,
                    name: field.name,
                    field_symbol: field.field_symbol,
                    value,
                },
            );
        }

        span
    }
}
