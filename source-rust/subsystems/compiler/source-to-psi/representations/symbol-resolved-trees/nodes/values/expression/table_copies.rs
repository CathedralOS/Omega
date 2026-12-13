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
const SMALL_COPY_MAP_SPILL_INITIAL_SLOTS: usize = 64;

#[inline]
fn handle_slot_hash(arena_index: u32, generation: u32) -> u64 {
    let low = arena_index as u64;
    let gen_part = generation as u64;
    let mixed_a = low ^ (low << 17) ^ (low >> 7) ^ (gen_part << 29) ^ (gen_part >> 3);
    let mixed_b = mixed_a ^ (mixed_a >> 33);
    mixed_b ^ (mixed_b >> 16)
}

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
    Spilled {
        slots: Vec<Option<(H, H)>>,
        count: usize,
    },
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
            Self::Spilled { slots, .. } => {
                let (arena_index, generation) = key.order_key();
                let mask = slots.len() - 1;
                let mut slot_index = (handle_slot_hash(arena_index, generation) as usize) & mask;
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

    fn upsert_into_slots(slots: &mut [Option<(H, H)>], key: H, value: H) -> bool {
        let (arena_index, generation) = key.order_key();
        let mask = slots.len() - 1;
        let mut slot_index = (handle_slot_hash(arena_index, generation) as usize) & mask;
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

    fn rehash_slots(slots: &mut Vec<Option<(H, H)>>, new_slot_count: usize) {
        let mut next_slots = vec![None; new_slot_count];
        let mask = new_slot_count - 1;
        for (key, value) in slots.drain(..).flatten() {
            let (arena_index, generation) = key.order_key();
            let mut slot_index = (handle_slot_hash(arena_index, generation) as usize) & mask;
            while next_slots[slot_index].is_some() {
                slot_index = (slot_index + 1) & mask;
            }
            next_slots[slot_index] = Some((key, value));
        }
        *slots = next_slots;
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
        let copied = match *origin.expression(expression) {
            ExpressionNode::Match(dispatch) => {
                let subjects = self.copy_match_captures(source, dispatch, copies);
                let arms = self.copy_match_arms(source, dispatch.arms, copies);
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
            ExpressionNode::Call(ref call) => {
                let call_callee = call.callee;
                let call_receiver = call.receiver;
                let call_arguments = call.arguments;
                let has_machine_arguments = !call.machine_arguments.is_empty();
                let callee = self.copy_optional_subtree(source, call_callee, copies);
                let receiver = self.copy_optional_subtree(source, call_receiver, copies);
                let arguments = self.copy_expression_span(source, call_arguments, copies);
                let machine_arguments = if !has_machine_arguments {
                    Box::default()
                } else {
                    match source {
                        ExpressionSource::Table(table) => {
                            let ExpressionNode::Call(call) = table.expression(expression) else {
                                unreachable!("source call expression remains current")
                            };
                            call.machine_arguments
                                .iter()
                                .map(|argument| self.copy_static_argument_from(table, argument))
                                .collect()
                        }
                        ExpressionSource::Own => {
                            let ExpressionNode::Call(call) = self.expression(expression) else {
                                unreachable!("own call expression remains current")
                            };
                            let originals = call.machine_arguments.clone();
                            originals
                                .iter()
                                .map(|argument| self.copy_static_argument_from_self(argument))
                                .collect()
                        }
                    }
                };
                let ExpressionNode::Call(call) = source.table(self).expression(expression) else {
                    unreachable!("source call expression remains current")
                };
                let node = ExpressionNode::Call(Box::new(TableCallExpression {
                    callee,
                    target_is_static: call.target_is_static,
                    authored_call_binding: call.authored_call_binding,
                    receiver,
                    target_symbol: call.target_symbol,
                    callback_result_relation: call.callback_result_relation,
                    target: call.target.clone(),
                    requirement_application: call.requirement_application,
                    lifetime_arguments: call.lifetime_arguments.clone(),
                    machine_arguments,
                    arguments,
                    evidence_arguments: call.evidence_arguments.clone(),
                    operational_acknowledgement: call.operational_acknowledgement,
                }));
                self.insert(node)
            }
            ExpressionNode::Float(ref value) => {
                let value = value.clone();
                self.insert(ExpressionNode::Float(value))
            }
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
            ExpressionNode::Integer(ref value) => {
                let value = value.clone();
                self.insert(ExpressionNode::Integer(value))
            }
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
            ExpressionNode::Member(ref member) => {
                let member_receiver = member.receiver;
                let receiver = self.copy_graph(source, member_receiver, copies);
                let ExpressionNode::Member(member) = source.table(self).expression(expression)
                else {
                    unreachable!("source member expression remains current")
                };
                let node = ExpressionNode::Member(TableMemberExpression {
                    receiver,
                    member_symbol: member.member_symbol,
                    qualifier: member.qualifier.clone(),
                    qualifier_symbol: member.qualifier_symbol,
                    member: member.member.clone(),
                    position: member.position,
                    case_variant: member.case_variant.clone(),
                });
                self.insert(node)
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
                    let copied = match source {
                        ExpressionSource::Table(table) => {
                            let argument = table.static_member(path.static_application).expect(
                                "declaration application belongs to its source expression table",
                            );
                            self.copy_static_argument_from(table, argument)
                        }
                        ExpressionSource::Own => {
                            let argument = self
                                .static_member(path.static_application)
                                .expect("declaration application belongs to its source expression table")
                                .clone();
                            self.copy_static_argument_from_self(&argument)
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
            ExpressionNode::RequirementBinding(ref binding) => {
                let binding_machine = binding.machine;
                let machine = self.copy_graph(source, binding_machine, copies);
                let ExpressionNode::RequirementBinding(binding) =
                    source.table(self).expression(expression)
                else {
                    unreachable!("source requirement binding remains current")
                };
                let node = ExpressionNode::RequirementBinding(Box::new(
                    crate::expression::TableRequirementBinding {
                        machine,
                        trait_name: binding.trait_name.clone(),
                        trait_symbol: binding.trait_symbol,
                        declaring_trait_symbol: binding.declaring_trait_symbol,
                        trait_lifetime_arguments: binding.trait_lifetime_arguments.clone(),
                        trait_arguments: binding.trait_arguments,
                        requirement: binding.requirement.clone(),
                        requirement_symbol: binding.requirement_symbol,
                    },
                ));
                self.insert(node)
            }
            ExpressionNode::StructLiteral(ref literal) => {
                let literal_fields = literal.fields;
                let fields = self.copy_struct_literal_fields(source, literal_fields, copies);
                let ExpressionNode::StructLiteral(literal) =
                    source.table(self).expression(expression)
                else {
                    unreachable!("source struct literal remains current")
                };
                let node = ExpressionNode::StructLiteral(Box::new(TableStructLiteral {
                    zero_omitted_fields: literal.zero_omitted_fields,
                    application_type: literal.application_type,
                    type_name: literal.type_name.clone(),
                    type_symbol: literal.type_symbol,
                    case_name: literal.case_name.clone(),
                    case_symbol: literal.case_symbol,
                    fields,
                }));
                self.insert(node)
            }
            ExpressionNode::String(ref value) => {
                let value = value.clone();
                self.insert(ExpressionNode::String(value))
            }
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
        if source_span != Default::default() {
            self.set_source_span(copied, source_span);
        }
        if unresolved_name != Default::default() {
            self.set_unresolved_name(copied, unresolved_name);
        }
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

    fn copy_match_captures(
        &mut self,
        source: ExpressionSource<'_>,
        dispatch: TableMatchExpression,
        copies: &mut CopyGraph,
    ) -> HandleSpan<Handle<super::MatchSubjectCapture>> {
        if dispatch.subjects.is_empty() {
            return HandleSpan::empty();
        }
        match source {
            ExpressionSource::Table(table) => {
                let originals = table.match_captures(dispatch);
                if originals.is_empty() {
                    return HandleSpan::empty();
                }
                let captures = originals
                    .iter()
                    .map(|&capture| self.copy_match_subject(source, capture, copies))
                    .collect::<Vec<_>>();
                self.insert_match_captures(captures)
            }
            ExpressionSource::Own => {
                let originals = self.match_captures(dispatch).to_vec();
                if originals.is_empty() {
                    return HandleSpan::empty();
                }
                let captures = originals
                    .into_iter()
                    .map(|capture| self.copy_match_subject(source, capture, copies))
                    .collect::<Vec<_>>();
                self.insert_match_captures(captures)
            }
        }
    }

    fn copy_match_arms(
        &mut self,
        source: ExpressionSource<'_>,
        arms_span: HandleSpan<TableMatchArm>,
        copies: &mut CopyGraph,
    ) -> HandleSpan<TableMatchArm> {
        if arms_span.is_empty() {
            return HandleSpan::empty();
        }
        match source {
            ExpressionSource::Table(table) => {
                let source_arms = table.match_arms(arms_span);
                if source_arms.is_empty() {
                    return HandleSpan::empty();
                }
                let mut arms = Vec::with_capacity(source_arms.len());
                for &arm in source_arms {
                    let patterns = self.copy_match_arm_patterns(source, arm.patterns, copies);
                    arms.push(TableMatchArm {
                        patterns,
                        guard: self.copy_graph(source, arm.guard, copies),
                        value: self.copy_graph(source, arm.value, copies),
                        source_span: arm.source_span,
                    });
                }
                self.insert_match_arms(arms)
            }
            ExpressionSource::Own => {
                let source_arms = self.match_arms(arms_span).to_vec();
                if source_arms.is_empty() {
                    return HandleSpan::empty();
                }
                let mut arms = Vec::with_capacity(source_arms.len());
                for arm in source_arms {
                    let patterns = self.copy_match_arm_patterns(source, arm.patterns, copies);
                    arms.push(TableMatchArm {
                        patterns,
                        guard: self.copy_graph(source, arm.guard, copies),
                        value: self.copy_graph(source, arm.value, copies),
                        source_span: arm.source_span,
                    });
                }
                self.insert_match_arms(arms)
            }
        }
    }

    fn copy_match_arm_patterns(
        &mut self,
        source: ExpressionSource<'_>,
        patterns_span: HandleSpan<MatchPattern>,
        copies: &mut CopyGraph,
    ) -> HandleSpan<MatchPattern> {
        if patterns_span.is_empty() {
            return HandleSpan::empty();
        }
        match source {
            ExpressionSource::Table(table) => {
                let components = table.match_patterns(patterns_span);
                if components.is_empty() {
                    return HandleSpan::empty();
                }
                let patterns = components
                    .iter()
                    .map(|&component| match component {
                        MatchPattern::Value(value) => {
                            MatchPattern::Value(self.copy_graph(source, value, copies))
                        }
                        MatchPattern::Wildcard => MatchPattern::Wildcard,
                        MatchPattern::Destructure(pattern) => MatchPattern::Destructure(
                            self.copy_destructure_pattern(source, pattern, copies),
                        ),
                    })
                    .collect::<Vec<_>>();
                self.insert_match_patterns(patterns)
            }
            ExpressionSource::Own => {
                let components = self.match_patterns(patterns_span).to_vec();
                if components.is_empty() {
                    return HandleSpan::empty();
                }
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
                self.insert_match_patterns(patterns)
            }
        }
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
        if expressions.is_empty() {
            return HandleSpan::empty();
        }
        match source {
            ExpressionSource::Table(table) => {
                self.copy_expression_list(source, table.expression_handles(expressions), copies)
            }
            ExpressionSource::Own => {
                let expressions = self.expression_handles(expressions).to_vec();
                self.copy_expression_list(source, &expressions, copies)
            }
        }
    }

    fn copy_expression_list(
        &mut self,
        source: ExpressionSource<'_>,
        expressions: &[ExpressionHandle],
        copies: &mut CopyGraph,
    ) -> HandleSpan<ExpressionHandle> {
        if expressions.is_empty() {
            return HandleSpan::empty();
        }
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
        if fields.is_empty() {
            return HandleSpan::empty();
        }
        match source {
            ExpressionSource::Table(table) => {
                self.insert_match_fields(table.match_fields(fields).iter().cloned())
            }
            ExpressionSource::Own => {
                let fields = self.match_fields(fields).to_vec();
                self.insert_match_fields(fields)
            }
        }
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
        let captured = source.table(self).match_subject(capture);
        let subject = captured.subject;
        let purpose = captured.purpose;
        let subject = self.copy_graph(source, subject, copies);
        let copied = match purpose {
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
        let fields = if pattern.fields.is_empty() {
            HandleSpan::empty()
        } else {
            let mut fields = source.table(self).match_fields(pattern.fields).to_vec();
            for field in &mut fields {
                if let super::MatchFieldAction::Equal(value) = &mut field.action {
                    *value = self.copy_graph(source, *value, copies);
                }
            }
            self.insert_match_fields(fields)
        };
        let guard = self.copy_graph(source, pattern.guard, copies);
        let condition = self.copy_graph(source, pattern.condition, copies);
        let proof_selectors = if pattern.proof_selectors.is_empty() {
            HandleSpan::empty()
        } else {
            match source {
                ExpressionSource::Table(table) => self.insert_match_proof_selectors(
                    table
                        .match_proof_selectors(pattern.proof_selectors)
                        .iter()
                        .cloned(),
                ),
                ExpressionSource::Own => {
                    let selectors = self.match_proof_selectors(pattern.proof_selectors).to_vec();
                    self.insert_match_proof_selectors(selectors)
                }
            }
        };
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
        if members.is_empty() {
            return HandleSpan::empty();
        }
        match source {
            ExpressionSource::Table(table) => self
                .spans
                .name_path_members
                .insert_many(table.name_path_members(members).iter().cloned()),
            ExpressionSource::Own => {
                let members = self.name_path_members(members).to_vec();
                self.spans.name_path_members.insert_many(members)
            }
        }
    }

    fn copy_name_path_member_symbols(
        &mut self,
        source: ExpressionSource<'_>,
        member_symbols: HandleSpan<SymbolHandle>,
    ) -> HandleSpan<SymbolHandle> {
        if member_symbols.is_empty() {
            return HandleSpan::empty();
        }
        match source {
            ExpressionSource::Table(table) => self.spans.name_path_member_symbols.insert_many(
                table
                    .name_path_member_symbols(member_symbols)
                    .iter()
                    .copied(),
            ),
            ExpressionSource::Own => {
                let member_symbols = self.name_path_member_symbols(member_symbols).to_vec();
                self.spans
                    .name_path_member_symbols
                    .insert_many(member_symbols)
            }
        }
    }

    fn copy_struct_literal_fields(
        &mut self,
        source: ExpressionSource<'_>,
        fields: HandleSpan<TableStructLiteralField>,
        copies: &mut CopyGraph,
    ) -> HandleSpan<TableStructLiteralField> {
        if fields.is_empty() {
            return HandleSpan::empty();
        }
        match source {
            ExpressionSource::Table(table) => {
                let source_fields = table.struct_fields(fields);
                if source_fields.is_empty() {
                    return HandleSpan::empty();
                }
                let span = self.reserve_struct_fields(
                    source_fields
                        .len()
                        .try_into()
                        .expect("struct literal field span count overflow"),
                );
                for (offset, field) in source_fields.iter().enumerate() {
                    let value = self.copy_graph(source, field.value, copies);
                    self.set_struct_field_at_offset(
                        span,
                        offset
                            .try_into()
                            .expect("struct literal field span count overflow"),
                        TableStructLiteralField {
                            qualifier: field.qualifier.clone(),
                            qualifier_symbol: field.qualifier_symbol,
                            name: field.name.clone(),
                            field_symbol: field.field_symbol,
                            value,
                        },
                    );
                }
                span
            }
            ExpressionSource::Own => {
                let fields = self.struct_fields(fields).to_vec();
                if fields.is_empty() {
                    return HandleSpan::empty();
                }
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
    }
}

#[cfg(test)]
mod small_handle_map_tests {
    use super::{ExpressionHandle, SMALL_COPY_MAP_INLINE, SmallHandleMap};
    use arena::Handle;

    #[test]
    fn small_handle_map_spills_to_open_addressed_table_and_overwrites_cleanly() {
        let mut map: SmallHandleMap<ExpressionHandle> = SmallHandleMap::new(Handle::invalid());
        for i in 1..=(SMALL_COPY_MAP_INLINE as u32) {
            let k = Handle::from_parts(i, 1);
            let v = Handle::from_parts(i * 10, 1);
            map.insert(k, v);
            assert_eq!(map.get(k), Some(v));
        }
        assert!(matches!(map, SmallHandleMap::Inline { .. }));

        // Spill and force multiple rehashes.
        for i in 1..=80u32 {
            let k = Handle::from_parts(100 + i, 2);
            let v = Handle::from_parts(1000 + i, 2);
            map.insert(k, v);
            assert_eq!(map.get(k), Some(v));
        }
        assert!(matches!(
            map,
            SmallHandleMap::Spilled { count, ref slots } if count == SMALL_COPY_MAP_INLINE + 80 && slots.len() >= 256
        ));

        // Overwrite an existing spilled entry without growing count.
        let existing_key = Handle::from_parts(1, 1);
        let updated_val = Handle::from_parts(9999, 3);
        map.insert(existing_key, updated_val);
        assert_eq!(map.get(existing_key), Some(updated_val));
        assert!(matches!(
            map,
            SmallHandleMap::Spilled { count, .. } if count == SMALL_COPY_MAP_INLINE + 80
        ));
        assert_eq!(map.get(Handle::from_parts(999, 9)), None);
    }
}
