// Rewrites match-arm expressions, blocks, and nested dispatches so destructured
// pattern bindings read from their saved subject captures while respecting inner shadowing.

use arena::{Handle, HandleSpan};
use std::borrow::Cow;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{
    ExpressionHandle, ExpressionNode, MatchFieldAction, MatchPattern, MatchSubjectCapture,
    StaticMachineArgument, TableAtomicExpression, TableBinaryExpression, TableBlockExpression,
    TableBorrowExpression, TableCastExpression, TableDestructurePattern, TableIndexedExpression,
    TableMatchExpression, TableMatchField, TableMemberExpression, TableMembershipExpression,
    TableRangeExpression, TableSavedSubject, TableStructLiteral, TableUnaryExpression,
};
use syntax_trees::identifier::Identifier;
use syntax_trees::types::{TypeReferenceHandle, TypeReferenceNode};

fn bare_binding(trees: &SyntaxTrees, head: ExpressionHandle) -> Option<&str> {
    if !head.is_valid() {
        return None;
    }
    let ExpressionNode::Name {
        members,
        application: None,
    } = trees.expressions.expression(head)
    else {
        return None;
    };
    let [name] = trees.expressions.identifier_path_members(*members) else {
        return None;
    };
    Some(name.as_str(trees))
}

// When an outer rewrite replaces a nested `match`'s subject expression, we
// allocate a fresh `MatchSubjectCapture` and push the parallel `original -> rewritten`
// mapping onto this stack-allocated scope chain so `SavedSubject` reads inside
// that match's arms point to the rewritten capture.
enum CaptureScope<'outer> {
    Empty,
    Match {
        original: HandleSpan<Handle<MatchSubjectCapture>>,
        rewritten: HandleSpan<Handle<MatchSubjectCapture>>, // Same length as `original`; unchanged slots hold the original handle.
        outer: &'outer Self,
    },
}

impl CaptureScope<'_> {
    fn is_empty(&self) -> bool {
        matches!(self, Self::Empty)
    }

    fn copied_capture(
        &self,
        trees: &SyntaxTrees,
        target: Handle<MatchSubjectCapture>,
    ) -> Handle<MatchSubjectCapture> {
        if !target.is_valid() {
            return Handle::invalid();
        }
        let mut scope = self;
        while let Self::Match {
            original,
            rewritten,
            outer,
        } = scope
        {
            let sources = trees.expressions.match_capture_handles(*original);
            if let Some(index) = sources.iter().rposition(|&source| source == target) {
                let copy = trees.expressions.match_capture_handles(*rewritten)[index];
                if copy != target {
                    return copy;
                }
            }
            scope = outer;
        }
        Handle::invalid()
    }
}

/// Keep one compact reference per active binding. The syntax tree already
/// owns the spelling, selector and member span for each pattern row.
#[derive(Clone, Copy)]
pub(crate) struct BoundField {
    pub(crate) subject: ExpressionHandle, // `ExpressionNode::SavedSubject` for the owning pattern component.
    source: BindingSource,
}

#[derive(Clone, Copy)]
enum BindingSource {
    Whole(ExpressionHandle),
    Field(Handle<TableMatchField>),
}

impl BoundField {
    pub(crate) fn for_pattern(
        trees: &SyntaxTrees,
        subject: ExpressionHandle,
        pattern: &TableDestructurePattern,
    ) -> impl Iterator<Item = Self> {
        let whole = pattern.subject_binding.is_valid().then_some(Self {
            subject,
            source: BindingSource::Whole(pattern.subject_binding),
        });
        whole
            .into_iter()
            .chain(pattern.fields.handles().filter_map(move |handle| {
                let field = trees.expressions.match_field(handle);
                matches!(field.action, MatchFieldAction::Bind(_)).then_some(Self {
                    subject,
                    source: BindingSource::Field(handle),
                })
            }))
    }

    pub(crate) fn name(self, trees: &SyntaxTrees) -> &str {
        match self.source {
            BindingSource::Whole(name) => {
                bare_binding(trees, name).expect("a whole binding has one name")
            }
            BindingSource::Field(handle) => {
                let MatchFieldAction::Bind(binding) = &trees.expressions.match_field(handle).action
                else {
                    unreachable!("only bound fields enter a row's scope")
                };
                binding.as_str(trees)
            }
        }
    }

    fn read(self, trees: &mut SyntaxTrees) -> ExpressionNode {
        match self.source {
            BindingSource::Whole(_) => {
                let ExpressionNode::SavedSubject(saved) =
                    trees.expressions.expression(self.subject)
                else {
                    unreachable!("pattern aliases read a saved subject")
                };
                ExpressionNode::SavedSubject(*saved)
            }
            BindingSource::Field(handle) => {
                let field = trees.expressions.match_field(handle);
                let position = match field.selector {
                    language_core::PatternSelector::Name => None,
                    language_core::PatternSelector::Position(position) => Some(position),
                    language_core::PatternSelector::Rest => {
                        unreachable!("a rest marker never binds")
                    }
                };
                let member = field.member.clone();
                let member_handle = trees.expressions.insert_member(TableMemberExpression {
                    receiver: self.subject,
                    access_source_span: Default::default(),
                    qualifier: None,
                    member,
                    position,
                    case_variant: None,
                });
                ExpressionNode::Member(member_handle)
            }
        }
    }
}

/// A pattern keeps the argument-bearing carrier and the separately selected
/// member path. A case binder and its projections refer to the same head.
pub(crate) fn retain_applied_head(
    syntax: &mut SyntaxTrees,
    path: StaticMachineArgument,
) -> (HandleSpan<Identifier>, TypeReferenceHandle) {
    let span = syntax.expressions.insert_selected_members(&path);
    let carrier = syntax
        .type_references
        .insert(TypeReferenceNode::ConstructorCarrier(std::sync::Arc::new(
            path,
        )));
    (span, carrier)
}

// Check each outer binding once. Keep borrowing a contiguous range until
// a gap forces compaction, then reuse that storage for later declarations.
fn filter_shadowed_bindings<T: Copy>(
    visible: &mut Cow<'_, [T]>,
    mut is_shadowed: impl FnMut(&T) -> bool,
) {
    let fields = match visible {
        Cow::Owned(fields) => {
            fields.retain(|field| !is_shadowed(field));
            return;
        }
        Cow::Borrowed(fields) => *fields,
    };
    let mut survivors = fields
        .iter()
        .enumerate()
        .filter(|(_, field)| !is_shadowed(field));
    let Some((start, _)) = survivors.next() else {
        *visible = Cow::Borrowed(&[]);
        return;
    };
    let mut end = start + 1;
    while let Some((index, field)) = survivors.next() {
        if index != end {
            let mut compacted = Vec::with_capacity(end - start + (fields.len() - index));
            compacted.extend_from_slice(&fields[start..end]);
            compacted.push(*field);
            compacted.extend(survivors.map(|(_, field)| *field));
            *visible = Cow::Owned(compacted);
            return;
        }
        end += 1;
    }
    *visible = Cow::Borrowed(&fields[start..end]);
}

#[inline(always)]
fn name_bloom_bits(bytes: &[u8]) -> u64 {
    let len = bytes.len();
    let first = bytes.first().copied().unwrap_or(0) as u64;
    let last = bytes.last().copied().unwrap_or(0) as u64;
    let mid = bytes.get(len >> 1).copied().unwrap_or(0) as u64;
    let hash1 = first.wrapping_mul(0x9e37_79b1)
        ^ (len as u64).wrapping_mul(0x517c_c1b7)
        ^ last.wrapping_mul(0x27d4_eb2f);
    let hash2 = mid.wrapping_mul(0x85eb_ca6b)
        ^ (len as u64).wrapping_mul(0xc2b2_ae35)
        ^ first.rotate_left(7);
    (1u64 << (hash1 & 63)) | (1u64 << (hash2 & 63))
}

#[inline(always)]
fn name_first8(bytes: &[u8]) -> u64 {
    if bytes.len() >= 8 {
        return u64::from_le_bytes([
            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
        ]);
    }
    let mut word = [0u8; 8];
    word[..bytes.len()].copy_from_slice(bytes);
    u64::from_le_bytes(word)
}

#[derive(Clone, Copy)]
struct BindingKey {
    first8: u64,
    len: u32,
}

const INLINE_BINDING_KEYS: usize = 16;

struct BindingFilter {
    bloom: u64,
    keys: [BindingKey; INLINE_BINDING_KEYS],
    inline_count: usize,
}

impl BindingFilter {
    #[inline]
    fn from_bindings(trees: &SyntaxTrees, fields: &[BoundField]) -> Self {
        let mut bloom = 0u64;
        let mut keys = [BindingKey { first8: 0, len: 0 }; INLINE_BINDING_KEYS];
        let inline_count = if fields.len() <= INLINE_BINDING_KEYS {
            fields.len()
        } else {
            0
        };
        for (index, field) in fields.iter().enumerate() {
            let bytes = field.name(trees).as_bytes();
            bloom |= name_bloom_bits(bytes);
            if inline_count != 0 {
                keys[index] = BindingKey {
                    first8: name_first8(bytes),
                    len: bytes.len() as u32,
                };
            }
        }
        Self {
            bloom,
            keys,
            inline_count,
        }
    }

    #[inline(always)]
    fn matches_name(
        &self,
        trees: &SyntaxTrees,
        fields: &[BoundField],
        member_name: &str,
    ) -> Option<BoundField> {
        let bytes = member_name.as_bytes();
        let bits = name_bloom_bits(bytes);
        if (self.bloom & bits) != bits {
            return None;
        }
        let len = bytes.len() as u32;
        let first8 = name_first8(bytes);
        if self.inline_count != 0 && fields.len() == self.inline_count {
            for index in 0..fields.len() {
                let key = self.keys[index];
                if key.len == len
                    && key.first8 == first8
                    && (len <= 8 || fields[index].name(trees) == member_name)
                {
                    return Some(fields[index]);
                }
            }
            return None;
        }
        fields
            .iter()
            .copied()
            .find(|field| field.name(trees) == member_name)
    }
}

/// Resolve an arm's payload aliases together. Each alias names its own
/// completed subject, including when several components bind fields.
pub(crate) fn rewrite_row_bindings(
    syntax_trees: &mut SyntaxTrees,
    expression: ExpressionHandle,
    bindings: &[BoundField],
) -> ExpressionHandle {
    if bindings.is_empty() {
        return expression;
    }
    let filter = BindingFilter::from_bindings(syntax_trees, bindings);
    rewrite_expression_filtered(
        syntax_trees,
        expression,
        bindings,
        &filter,
        &CaptureScope::Empty,
    )
}

#[inline]
fn rewrite_expression(
    syntax_trees: &mut SyntaxTrees,
    expression: ExpressionHandle,
    fields: &[BoundField],
    captures: &CaptureScope<'_>,
) -> ExpressionHandle {
    if fields.is_empty() && captures.is_empty() {
        return expression;
    }
    let filter = BindingFilter::from_bindings(syntax_trees, fields);
    rewrite_expression_filtered(syntax_trees, expression, fields, &filter, captures)
}

fn rewrite_expression_filtered(
    syntax_trees: &mut SyntaxTrees,
    expression: ExpressionHandle,
    fields: &[BoundField],
    filter: &BindingFilter,
    captures: &CaptureScope<'_>,
) -> ExpressionHandle {
    if fields.is_empty() && captures.is_empty() {
        return expression;
    }

    // Left-associative operators and repeated postfixes have no grammar
    // nesting limit. Walk their first operand down, then rebuild in source
    // order. Nested scopes and sibling operands own a suffix of the stack.
    thread_local! {
        static PARENTS: std::cell::RefCell<Vec<ExpressionHandle>> = const { std::cell::RefCell::new(Vec::new()) };
    }
    let mut current = expression;
    let base = PARENTS.with_borrow_mut(|parents| {
        let base = parents.len();
        let expressions = &syntax_trees.expressions;
        loop {
            let child = match expressions.expression(current) {
                ExpressionNode::Binary(binary) => binary.left,
                ExpressionNode::Unary(unary) => unary.operand,
                ExpressionNode::Borrow(borrow) => borrow.target,
                ExpressionNode::Indexed(indexed) => indexed.collection,
                ExpressionNode::Member(member) => expressions.member(*member).receiver,
                ExpressionNode::Cast(cast) => expressions.cast(*cast).value,
                ExpressionNode::Membership(membership) => expressions.membership(*membership).value,
                ExpressionNode::Call(call) if call.callee.is_valid() => call.callee,
                ExpressionNode::Call(call)
                    if !call.target_is_static && call.receiver.is_valid() =>
                {
                    call.receiver
                }
                ExpressionNode::Call(_)
                | ExpressionNode::Boolean(_)
                | ExpressionNode::Float(_)
                | ExpressionNode::UndeterminedNaN(_)
                | ExpressionNode::Integer(_)
                | ExpressionNode::String(_)
                | ExpressionNode::TypeExpression(_)
                | ExpressionNode::RequirementBinding(_)
                | ExpressionNode::ZeroValue(_)
                | ExpressionNode::SavedSubject(_)
                | ExpressionNode::Name { .. }
                | ExpressionNode::Match(_)
                | ExpressionNode::Block(_)
                | ExpressionNode::Atomic(_)
                | ExpressionNode::ArrayLiteral(_)
                | ExpressionNode::Range(_)
                | ExpressionNode::StructLiteral(_) => break,
            };
            parents.push(current);
            current = child;
        }
        base
    });
    let mut child = ExpressionHandle::invalid();
    loop {
        child = rewrite_node(syntax_trees, current, child, fields, filter, captures);
        let Some(parent) = PARENTS.with_borrow_mut(|parents| {
            if parents.len() > base {
                parents.pop()
            } else {
                None
            }
        }) else {
            return child;
        };
        current = parent;
    }
}

fn rewrite_node(
    syntax_trees: &mut SyntaxTrees,
    expression: ExpressionHandle,
    child: ExpressionHandle,
    fields: &[BoundField],
    filter: &BindingFilter,
    captures: &CaptureScope<'_>,
) -> ExpressionHandle {
    enum RewritePlan {
        Identity,
        Match(syntax_trees::expression::TableMatchExpression),
        Block(TableBlockExpression),
        SavedSubject(TableSavedSubject),
        Atomic(TableAtomicExpression),
        ArrayLiteral(HandleSpan<ExpressionHandle>),
        Binary(TableBinaryExpression),
        Call {
            callee: ExpressionHandle,
            receiver: ExpressionHandle,
            arguments: HandleSpan<ExpressionHandle>,
            target_is_static: bool,
        },
        Cast(TableCastExpression),
        Indexed(TableIndexedExpression),
        Membership(TableMembershipExpression),
        Member {
            receiver: ExpressionHandle,
        },
        Borrow(TableBorrowExpression),
        Name(BoundField),
        Range(TableRangeExpression),
        StructLiteral(HandleSpan<syntax_trees::expression::TableStructLiteralField>),
        Unary(TableUnaryExpression),
    }

    let plan = match syntax_trees.expressions.expression(expression) {
        ExpressionNode::Boolean(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::String(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::ZeroValue(_) => RewritePlan::Identity,
        ExpressionNode::SavedSubject(saved) => {
            let copied = captures.copied_capture(syntax_trees, saved.capture);
            if copied.is_valid() {
                RewritePlan::SavedSubject(TableSavedSubject {
                    component: saved.component,
                    capture: copied,
                    pattern_head: saved.pattern_head,
                })
            } else {
                RewritePlan::Identity
            }
        }
        ExpressionNode::Name {
            members: path,
            application: path_application,
        } => {
            if path_application.is_some() {
                RewritePlan::Identity
            } else if let Some(matched) =
                single_destructured_field_name(syntax_trees, *path, fields, filter)
            {
                RewritePlan::Name(matched)
            } else {
                RewritePlan::Identity
            }
        }
        ExpressionNode::Match(dispatch) => RewritePlan::Match(*dispatch),
        ExpressionNode::Block(block) => RewritePlan::Block(*block),
        ExpressionNode::Atomic(atomic) => RewritePlan::Atomic(*atomic),
        ExpressionNode::ArrayLiteral(values) => RewritePlan::ArrayLiteral(*values),
        ExpressionNode::Binary(binary) => RewritePlan::Binary(*binary),
        ExpressionNode::Call(call) => RewritePlan::Call {
            callee: call.callee,
            receiver: call.receiver,
            arguments: call.arguments,
            target_is_static: call.target_is_static,
        },
        ExpressionNode::Cast(cast_handle) => {
            RewritePlan::Cast(*syntax_trees.expressions.cast(*cast_handle))
        }
        ExpressionNode::Indexed(indexed) => RewritePlan::Indexed(*indexed),
        ExpressionNode::Membership(membership_handle) => {
            RewritePlan::Membership(*syntax_trees.expressions.membership(*membership_handle))
        }
        ExpressionNode::Member(member_handle) => RewritePlan::Member {
            receiver: syntax_trees.expressions.member(*member_handle).receiver,
        },
        ExpressionNode::Borrow(inner) => RewritePlan::Borrow(*inner),
        ExpressionNode::Range(range) => RewritePlan::Range(*range),
        ExpressionNode::StructLiteral(struct_literal_handle) => RewritePlan::StructLiteral(
            syntax_trees
                .expressions
                .struct_literal(*struct_literal_handle)
                .fields,
        ),
        ExpressionNode::Unary(unary) => RewritePlan::Unary(*unary),
    };

    let rewritten = match plan {
        RewritePlan::Identity => return expression,
        RewritePlan::Match(dispatch) => {
            // Sibling subjects all resolve in the outer scope. Only the arms
            // see the completed mapping, including any nested matches.
            let subjects = rewrite_match_subjects(syntax_trees, dispatch, fields, filter, captures);
            let scope;
            let captures = if subjects == dispatch.subjects {
                captures
            } else {
                scope = CaptureScope::Match {
                    original: dispatch.subjects,
                    rewritten: subjects,
                    outer: captures,
                };
                &scope
            };
            let mut arms = dispatch.arms;
            for arm_index in 0..dispatch.arms.count() {
                let original =
                    syntax_trees.expressions.match_arms(dispatch.arms)[arm_index as usize];
                let mut arm = original;
                let mut visible = Cow::Borrowed(fields);
                for pattern_index in 0..original.patterns.count() {
                    let mut pattern = syntax_trees.expressions.match_patterns(original.patterns)
                        [pattern_index as usize];
                    if rewrite_arm_pattern(
                        syntax_trees,
                        &mut pattern,
                        fields,
                        &mut visible,
                        captures,
                    ) {
                        syntax_trees.expressions.rewrite_match_pattern(
                            original.patterns,
                            &mut arm.patterns,
                            pattern_index,
                            pattern,
                        );
                    }
                }
                arm.guard = if visible.len() == fields.len() && matches!(visible, Cow::Borrowed(_))
                {
                    rewrite_optional_expression_filtered(
                        syntax_trees,
                        arm.guard,
                        fields,
                        filter,
                        captures,
                    )
                } else {
                    rewrite_optional_expression(syntax_trees, arm.guard, visible.as_ref(), captures)
                };
                arm.value = if visible.len() == fields.len() && matches!(visible, Cow::Borrowed(_))
                {
                    rewrite_expression_filtered(syntax_trees, arm.value, fields, filter, captures)
                } else {
                    rewrite_expression(syntax_trees, arm.value, visible.as_ref(), captures)
                };
                if arm != original {
                    syntax_trees.expressions.rewrite_match_arm(
                        dispatch.arms,
                        &mut arms,
                        arm_index,
                        arm,
                    );
                }
            }
            if subjects == dispatch.subjects && arms == dispatch.arms {
                return expression;
            }
            ExpressionNode::Match(TableMatchExpression { subjects, arms })
        }
        RewritePlan::Block(block) => {
            let Some(rewritten_block) =
                rewrite_block_statements(syntax_trees, block, fields, filter, captures)
            else {
                return expression;
            };
            rewritten_block
        }
        RewritePlan::SavedSubject(saved) => ExpressionNode::SavedSubject(saved),
        RewritePlan::Atomic(atomic) => {
            let value =
                rewrite_expression_filtered(syntax_trees, atomic.value, fields, filter, captures);
            let result = rewrite_optional_expression_filtered(
                syntax_trees,
                atomic.result,
                fields,
                filter,
                captures,
            );
            if value == atomic.value && result == atomic.result {
                return expression;
            }
            ExpressionNode::Atomic(TableAtomicExpression {
                value,
                result,
                ordering: atomic.ordering,
                result_custody: atomic.result_custody,
            })
        }
        RewritePlan::ArrayLiteral(values) => {
            let rewritten_values =
                rewrite_expression_span(syntax_trees, values, fields, filter, captures);
            if rewritten_values == values {
                return expression;
            }
            ExpressionNode::ArrayLiteral(rewritten_values)
        }
        RewritePlan::Binary(binary) => {
            let left = child;
            let right =
                rewrite_expression_filtered(syntax_trees, binary.right, fields, filter, captures);
            if left == binary.left && right == binary.right {
                return expression;
            }
            ExpressionNode::Binary(TableBinaryExpression {
                policy: binary.policy,
                negation: binary.negation,
                left,
                operator: binary.operator,
                right,
            })
        }
        RewritePlan::Call {
            callee,
            receiver,
            arguments,
            target_is_static,
        } => {
            let new_callee = if callee.is_valid() { child } else { callee };
            let new_receiver = if target_is_static || !receiver.is_valid() {
                receiver
            } else if callee.is_valid() {
                rewrite_expression_filtered(syntax_trees, receiver, fields, filter, captures)
            } else {
                child
            };
            let new_arguments =
                rewrite_expression_span(syntax_trees, arguments, fields, filter, captures);
            if new_callee == callee && new_receiver == receiver && new_arguments == arguments {
                return expression;
            }
            let ExpressionNode::Call(mut call) =
                syntax_trees.expressions.expression(expression).clone()
            else {
                unreachable!("call rewrite plan must match Call expression")
            };
            let call_ref = std::sync::Arc::make_mut(&mut call);
            call_ref.callee = new_callee;
            call_ref.receiver = new_receiver;
            call_ref.arguments = new_arguments;
            ExpressionNode::Call(call)
        }
        RewritePlan::Cast(cast) => {
            let value = child;
            if value == cast.value {
                return expression;
            }
            let cast_handle = syntax_trees
                .expressions
                .insert_cast(TableCastExpression { value, ..cast });
            ExpressionNode::Cast(cast_handle)
        }
        RewritePlan::Indexed(indexed) => {
            let collection = child;
            let index =
                rewrite_expression_filtered(syntax_trees, indexed.index, fields, filter, captures);
            if collection == indexed.collection && index == indexed.index {
                return expression;
            }
            ExpressionNode::Indexed(TableIndexedExpression { collection, index })
        }
        RewritePlan::Membership(membership) => {
            let value = child;
            if value == membership.value {
                return expression;
            }
            let membership_handle =
                syntax_trees
                    .expressions
                    .insert_membership(TableMembershipExpression {
                        value,
                        ..membership
                    });
            ExpressionNode::Membership(membership_handle)
        }
        RewritePlan::Member { receiver } => {
            let new_receiver = child;
            if new_receiver == receiver {
                return expression;
            }
            let ExpressionNode::Member(member_handle) =
                syntax_trees.expressions.expression(expression)
            else {
                unreachable!("member rewrite plan must match Member expression")
            };
            let mut member = syntax_trees.expressions.member(*member_handle).clone();
            member.receiver = new_receiver;
            let rewritten_handle = syntax_trees.expressions.insert_member(member);
            ExpressionNode::Member(rewritten_handle)
        }
        RewritePlan::Borrow(inner) => {
            let target = child;
            if target == inner.target {
                return expression;
            }
            ExpressionNode::Borrow(TableBorrowExpression {
                target,
                access: inner.access,
            })
        }
        RewritePlan::Name(bound) => bound.read(syntax_trees),
        RewritePlan::Range(range) => {
            let start = rewrite_optional_expression_filtered(
                syntax_trees,
                range.start,
                fields,
                filter,
                captures,
            );
            let end = rewrite_optional_expression_filtered(
                syntax_trees,
                range.end,
                fields,
                filter,
                captures,
            );
            if start == range.start && end == range.end {
                return expression;
            }
            ExpressionNode::Range(TableRangeExpression {
                start,
                end,
                end_inclusive: range.end_inclusive,
            })
        }
        RewritePlan::StructLiteral(fields_span) => {
            let mut new_fields = fields_span;
            for offset in 0..fields_span.count() {
                let original_value =
                    syntax_trees.expressions.struct_fields(fields_span)[offset as usize].value;
                let rewritten_value = rewrite_expression_filtered(
                    syntax_trees,
                    original_value,
                    fields,
                    filter,
                    captures,
                );
                if rewritten_value != original_value {
                    syntax_trees.expressions.rewrite_struct_field_value(
                        fields_span,
                        &mut new_fields,
                        offset,
                        rewritten_value,
                    );
                }
            }
            if new_fields == fields_span {
                return expression;
            }
            let ExpressionNode::StructLiteral(struct_literal_handle) =
                syntax_trees.expressions.expression(expression)
            else {
                unreachable!("struct literal rewrite plan must match StructLiteral expression")
            };
            let struct_literal = syntax_trees
                .expressions
                .struct_literal(*struct_literal_handle);
            let rewritten_literal = TableStructLiteral {
                zero_omitted_fields: struct_literal.zero_omitted_fields,
                application_type: struct_literal.application_type,
                constructor_name: struct_literal.constructor_name.clone(),
                fields: new_fields,
            };
            let rewritten_handle = syntax_trees
                .expressions
                .insert_struct_literal(rewritten_literal);
            ExpressionNode::StructLiteral(rewritten_handle)
        }
        RewritePlan::Unary(unary) => {
            let operand = child;
            if operand == unary.operand {
                return expression;
            }
            ExpressionNode::Unary(TableUnaryExpression {
                operator: unary.operator,
                operand,
            })
        }
    };

    let source_span = syntax_trees.expressions.source_span(expression);
    let rewritten = syntax_trees.expressions.insert(rewritten);
    syntax_trees
        .expressions
        .set_source_span(rewritten, source_span);
    rewritten
}

fn rewrite_match_subjects(
    trees: &mut SyntaxTrees,
    dispatch: TableMatchExpression,
    fields: &[BoundField],
    filter: &BindingFilter,
    captures: &CaptureScope<'_>,
) -> HandleSpan<Handle<MatchSubjectCapture>> {
    let mut subjects = dispatch.subjects;
    for offset in 0..dispatch.subjects.count() {
        let capture = trees.expressions.match_captures(dispatch)[offset as usize];
        let original = trees.expressions.match_subject(capture).subject;
        let rewritten = rewrite_expression_filtered(trees, original, fields, filter, captures);
        if rewritten != original {
            let replacement = trees.expressions.insert_match_subject(rewritten);
            trees.expressions.rewrite_match_capture(
                dispatch.subjects,
                &mut subjects,
                offset,
                replacement,
            );
        }
    }
    subjects
}

/// A pattern binding is visible throughout a block arm, so each statement and
/// the final value read it from the saved subject. The block owns its
/// statements, so they are rewritten in place. A block-local `let` that
/// reuses a binding's name is the declaration error resolution reports; from
/// that statement on the name is left as written rather than read from the
/// subject.
fn rewrite_block_statements(
    syntax_trees: &mut SyntaxTrees,
    block: TableBlockExpression,
    fields: &[BoundField],
    filter: &BindingFilter,
    captures: &CaptureScope<'_>,
) -> Option<ExpressionNode> {
    use syntax_trees::statement::{StatementNode, TableAssignment};
    let mut visible = Cow::Borrowed(fields);
    for offset in 0..block.statements.len() {
        if visible.is_empty() && captures.is_empty() {
            break;
        }
        let statement = syntax_trees.statements.block_statements(block.statements)[offset];
        enum StmtPlan {
            Skip,
            LocalData { initial_value: ExpressionHandle },
            Assignment(TableAssignment),
            Call(ExpressionHandle),
            Expression(ExpressionHandle),
            Dispatch(arena::Handle<syntax_trees::statement::TableDispatch>),
        }
        let plan = match syntax_trees.statements.statement(statement) {
            StatementNode::LocalData(local_handle) => StmtPlan::LocalData {
                initial_value: syntax_trees
                    .statements
                    .local_data(*local_handle)
                    .initial_value,
            },
            StatementNode::Assignment(assignment) => StmtPlan::Assignment(*assignment),
            StatementNode::Call(call) => StmtPlan::Call(call.expression),
            StatementNode::Expression(expression) => StmtPlan::Expression(*expression),
            StatementNode::Dispatch(dispatch) => StmtPlan::Dispatch(*dispatch),
            StatementNode::Assembly(_)
            | StatementNode::RootBinding(_)
            | StatementNode::AssemblyFact(_)
            | StatementNode::ProofOutputBindingStatement(_)
            | StatementNode::Transition(_)
            | StatementNode::AuthoredAssembly(_) => StmtPlan::Skip,
        };
        match plan {
            StmtPlan::Skip => {}
            StmtPlan::LocalData { initial_value } => {
                let new_initial =
                    if visible.len() == fields.len() && matches!(visible, Cow::Borrowed(_)) {
                        rewrite_optional_expression_filtered(
                            syntax_trees,
                            initial_value,
                            fields,
                            filter,
                            captures,
                        )
                    } else {
                        rewrite_optional_expression(
                            syntax_trees,
                            initial_value,
                            visible.as_ref(),
                            captures,
                        )
                    };
                if new_initial != initial_value {
                    let StatementNode::LocalData(local_handle) =
                        syntax_trees.statements.statement(statement)
                    else {
                        unreachable!()
                    };
                    let mut local = syntax_trees.statements.local_data(*local_handle).clone();
                    local.initial_value = new_initial;
                    let rewritten_handle = syntax_trees.statements.insert_local_data(local);
                    syntax_trees
                        .statements
                        .replace_statement(statement, StatementNode::LocalData(rewritten_handle));
                }
                if !visible.is_empty()
                    && let StatementNode::LocalData(local_handle) =
                        syntax_trees.statements.statement(statement)
                {
                    let name = syntax_trees
                        .statements
                        .local_data(*local_handle)
                        .name
                        .as_str(syntax_trees);
                    filter_shadowed_bindings(&mut visible, |field| {
                        field.name(syntax_trees) == name
                    });
                }
            }
            StmtPlan::Assignment(assignment) => {
                let target = if visible.len() == fields.len() && matches!(visible, Cow::Borrowed(_))
                {
                    rewrite_expression_filtered(
                        syntax_trees,
                        assignment.target,
                        fields,
                        filter,
                        captures,
                    )
                } else {
                    rewrite_expression(syntax_trees, assignment.target, visible.as_ref(), captures)
                };
                let value = if visible.len() == fields.len() && matches!(visible, Cow::Borrowed(_))
                {
                    rewrite_expression_filtered(
                        syntax_trees,
                        assignment.value,
                        fields,
                        filter,
                        captures,
                    )
                } else {
                    rewrite_expression(syntax_trees, assignment.value, visible.as_ref(), captures)
                };
                if target != assignment.target || value != assignment.value {
                    syntax_trees.statements.replace_statement(
                        statement,
                        StatementNode::Assignment(TableAssignment { target, value }),
                    );
                }
            }
            StmtPlan::Call(call_expression) => {
                let new_expr = if visible.len() == fields.len()
                    && matches!(visible, Cow::Borrowed(_))
                {
                    rewrite_expression_filtered(
                        syntax_trees,
                        call_expression,
                        fields,
                        filter,
                        captures,
                    )
                } else {
                    rewrite_expression(syntax_trees, call_expression, visible.as_ref(), captures)
                };
                if new_expr != call_expression {
                    let StatementNode::Call(mut call) =
                        *syntax_trees.statements.statement(statement)
                    else {
                        unreachable!()
                    };
                    call.expression = new_expr;
                    syntax_trees
                        .statements
                        .replace_statement(statement, StatementNode::Call(call));
                }
            }
            StmtPlan::Expression(expr) => {
                let new_expr =
                    if visible.len() == fields.len() && matches!(visible, Cow::Borrowed(_)) {
                        rewrite_expression_filtered(syntax_trees, expr, fields, filter, captures)
                    } else {
                        rewrite_expression(syntax_trees, expr, visible.as_ref(), captures)
                    };
                if new_expr != expr {
                    syntax_trees
                        .statements
                        .replace_statement(statement, StatementNode::Expression(new_expr));
                }
            }
            StmtPlan::Dispatch(dispatch) => {
                rewrite_dispatch_statement(syntax_trees, dispatch, visible.as_ref(), captures);
            }
        }
    }
    let tail = rewrite_optional_expression(syntax_trees, block.tail, visible.as_ref(), captures);
    if tail == block.tail {
        return None;
    }
    Some(ExpressionNode::Block(TableBlockExpression {
        statements: block.statements,
        tail,
    }))
}

/// Pattern tests read the enclosing scope. Only the guard and arm body see
/// the names introduced by the whole subject, fields and proof selectors.
fn rewrite_arm_pattern(
    trees: &mut SyntaxTrees,
    pattern: &mut MatchPattern,
    outer: &[BoundField],
    visible: &mut Cow<'_, [BoundField]>,
    captures: &CaptureScope<'_>,
) -> bool {
    let pattern = match pattern {
        MatchPattern::Wildcard => return false,
        MatchPattern::Value(value) => {
            let rewritten = rewrite_expression(trees, *value, outer, captures);
            let changed = rewritten != *value;
            *value = rewritten;
            return changed;
        }
        MatchPattern::Destructure(pattern) => pattern,
    };

    if !visible.is_empty() {
        let whole = bare_binding(trees, pattern.subject_binding);
        let members = trees.expressions.match_fields(pattern.fields);
        let selectors = trees
            .statements
            .outcome_proof_selectors(pattern.proof_selectors);
        filter_shadowed_bindings(visible, |field| {
            let name = field.name(trees);
            whole == Some(name)
                || members.iter().any(|member| {
                    matches!(&member.action, MatchFieldAction::Bind(binding)
                        if binding.as_str(trees) == name)
                })
                || selectors
                    .iter()
                    .any(|selector| selector.binding.as_str(trees) == name)
        });
    }

    let original_fields = pattern.fields;
    for offset in 0..original_fields.count() {
        let handle = original_fields.handle_at(offset);
        let MatchFieldAction::Equal(expected) = trees.expressions.match_field(handle).action else {
            continue;
        };
        let rewritten = rewrite_expression(trees, expected, outer, captures);
        if rewritten != expected {
            trees.expressions.rewrite_match_field_equality(
                original_fields,
                &mut pattern.fields,
                offset,
                rewritten,
            );
        }
    }
    let guard = rewrite_optional_expression(trees, pattern.guard, visible.as_ref(), captures);
    let changed = guard != pattern.guard || pattern.fields != original_fields;
    pattern.guard = guard;
    changed
}

// The block owns the dispatch and its targets. Keep their handles stable
// while rewriting the expressions they reference, just like local statements.
fn rewrite_dispatch_statement(
    trees: &mut SyntaxTrees,
    dispatch: Handle<syntax_trees::statement::TableDispatch>,
    fields: &[BoundField],
    captures: &CaptureScope<'_>,
) {
    use syntax_trees::statement::TransitionGuardNode;

    let subjects = trees.statements.dispatch(dispatch).subjects;
    for offset in 0..subjects.count() {
        let original = trees.statements.expression_handles(subjects)[offset as usize];
        let rewritten = rewrite_expression(trees, original, fields, captures);
        if rewritten != original {
            trees
                .tables
                .set_dispatch_subject(dispatch, offset, rewritten);
        }
    }

    for arm_index in 0..trees.statements.dispatch(dispatch).arms.len() {
        let mut visible = Cow::Borrowed(fields);
        let arm = &trees.statements.dispatch(dispatch).arms[arm_index];
        let guard = arm.guard;
        let target = arm.target;
        for pattern_index in 0..arm.patterns.len() {
            let mut pattern =
                trees.statements.dispatch(dispatch).arms[arm_index].patterns[pattern_index].pattern;
            if rewrite_arm_pattern(trees, &mut pattern, fields, &mut visible, captures) {
                trees
                    .statements
                    .dispatch_arm_mut(dispatch, arm_index)
                    .patterns_mut()[pattern_index]
                    .pattern = pattern;
            }
        }
        if let TransitionGuardNode::When(condition) = guard {
            let rewritten = rewrite_expression(trees, condition, visible.as_ref(), captures);
            if rewritten != condition {
                trees.statements.dispatch_arm_mut(dispatch, arm_index).guard =
                    TransitionGuardNode::When(rewritten);
            }
        }
        if let Some(value) = trees.statements.transition_target(target).expression() {
            let rewritten = rewrite_expression(trees, value, visible.as_ref(), captures);
            if rewritten != value {
                trees
                    .statements
                    .set_transition_target_expression(target, rewritten);
            }
        }
    }
}

#[inline]
fn rewrite_optional_expression_filtered(
    syntax_trees: &mut SyntaxTrees,
    expression: ExpressionHandle,
    fields: &[BoundField],
    filter: &BindingFilter,
    captures: &CaptureScope<'_>,
) -> ExpressionHandle {
    if !expression.is_valid() {
        expression
    } else {
        rewrite_expression_filtered(syntax_trees, expression, fields, filter, captures)
    }
}

#[inline]
fn rewrite_optional_expression(
    syntax_trees: &mut SyntaxTrees,
    expression: ExpressionHandle,
    fields: &[BoundField],
    captures: &CaptureScope<'_>,
) -> ExpressionHandle {
    if expression.is_valid() {
        rewrite_expression(syntax_trees, expression, fields, captures)
    } else {
        expression
    }
}

fn rewrite_expression_span(
    syntax_trees: &mut SyntaxTrees,
    expressions: HandleSpan<ExpressionHandle>,
    fields: &[BoundField],
    filter: &BindingFilter,
    captures: &CaptureScope<'_>,
) -> HandleSpan<ExpressionHandle> {
    if expressions.is_empty() || (fields.is_empty() && captures.is_empty()) {
        return expressions;
    }
    let mut rewritten = expressions;
    for offset in 0..expressions.count() {
        let original = syntax_trees.expressions.expression_handles(expressions)[offset as usize];
        let next = rewrite_expression_filtered(syntax_trees, original, fields, filter, captures);
        if next != original {
            syntax_trees.expressions.rewrite_expression_handle(
                expressions,
                &mut rewritten,
                offset,
                next,
            );
        }
    }
    rewritten
}

#[inline]
fn single_destructured_field_name(
    syntax_trees: &SyntaxTrees,
    path: HandleSpan<Identifier>,
    fields: &[BoundField],
    filter: &BindingFilter,
) -> Option<BoundField> {
    if fields.is_empty() || path.len() != 1 {
        return None;
    }
    let [member] = syntax_trees.expressions.identifier_path_members(path) else {
        return None;
    };
    filter.matches_name(syntax_trees, fields, member.as_str(syntax_trees))
}

#[cfg(test)]
mod tests {
    use super::{CaptureScope, Cow, Handle, SyntaxTrees, filter_shadowed_bindings};

    #[test]
    fn capture_lookup_respects_nested_scopes_and_generations() {
        let mut trees = SyntaxTrees::default();
        let target = Handle::from_parts(3, 1);
        let other_page = Handle::from_parts(3, 2);
        let outer_copy = Handle::from_parts(20, 7);
        let other_copy = Handle::from_parts(20, 8);
        let inner_copy = Handle::from_parts(30, 7);
        let outer = CaptureScope::Match {
            original: trees
                .expressions
                .insert_match_captures([target, other_page]),
            rewritten: trees
                .expressions
                .insert_match_captures([outer_copy, other_copy]),
            outer: &CaptureScope::Empty,
        };
        let inner = CaptureScope::Match {
            original: trees
                .expressions
                .insert_match_captures([target, other_page]),
            rewritten: trees
                .expressions
                .insert_match_captures([inner_copy, other_page]),
            outer: &outer,
        };
        assert_eq!(inner.copied_capture(&trees, target), inner_copy);
        assert_eq!(inner.copied_capture(&trees, other_page), other_copy);
        assert_eq!(outer.copied_capture(&trees, target), outer_copy);
        assert!(!inner.copied_capture(&trees, Handle::invalid()).is_valid());
        assert!(
            !inner
                .copied_capture(&trees, Handle::from_parts(9, 1))
                .is_valid()
        );
        assert!(
            !CaptureScope::Empty
                .copied_capture(&trees, target)
                .is_valid()
        );
    }

    #[test]
    fn shadowing_checks_each_binding_once_and_borrows_contiguous_survivors() {
        let fields = [0usize, 1, 2, 3];
        for hidden in 0..16 {
            let mut visible = Cow::Borrowed(fields.as_slice());
            let mut checks = [0; 4];
            filter_shadowed_bindings(&mut visible, |&index| {
                checks[index] += 1;
                hidden & (1 << index) != 0
            });
            let expected: Vec<_> = fields
                .into_iter()
                .filter(|&index| hidden & (1 << index) == 0)
                .collect();
            assert_eq!(checks, [1; 4]);
            assert_eq!(visible.as_ref(), expected);
            let contiguous = expected.windows(2).all(|pair| pair[0] + 1 == pair[1]);
            assert_eq!(matches!(visible, Cow::Borrowed(_)), contiguous);
        }
    }

    #[test]
    fn successive_shadows_reuse_the_compacted_binding_storage() {
        let mut visible = Cow::Borrowed([0, 1, 2, 3].as_slice());
        filter_shadowed_bindings(&mut visible, |&index| index == 1);
        let storage = visible.as_ptr();
        filter_shadowed_bindings(&mut visible, |&index| index == 0);
        assert_eq!(visible.as_ref(), [2, 3]);
        assert_eq!(visible.as_ptr(), storage);
    }
}
