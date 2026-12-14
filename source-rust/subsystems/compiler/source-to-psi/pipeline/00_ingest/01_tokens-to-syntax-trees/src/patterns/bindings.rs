use arena::{Handle, HandleSpan};
use std::borrow::Cow;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{
    ExpressionHandle, ExpressionNode, MatchSubjectCapture, StaticMachineArgument,
    TableAtomicExpression, TableBinaryExpression, TableBlockExpression, TableBorrowExpression,
    TableCastExpression, TableIndexedExpression, TableMemberExpression, TableMembershipExpression,
    TableRangeExpression, TableSavedSubject, TableStructLiteral, TableUnaryExpression,
};
use syntax_trees::identifier::Identifier;
use syntax_trees::types::{TypeReferenceHandle, TypeReferenceNode};

pub(crate) fn bare_binding(trees: &SyntaxTrees, head: ExpressionHandle) -> Option<Identifier> {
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
    Some(name.clone())
}

#[derive(Clone, Copy)]
struct CaptureCopyEntry {
    source_capture: Handle<MatchSubjectCapture>,
    copied_capture: Handle<MatchSubjectCapture>,
}

type SubjectCopies = Vec<CaptureCopyEntry>;

fn lookup_copied_capture(
    captures: &[CaptureCopyEntry],
    target: Handle<MatchSubjectCapture>,
) -> Handle<MatchSubjectCapture> {
    if !target.is_valid() {
        return Handle::invalid();
    }
    for entry in captures.iter().rev() {
        if entry.source_capture == target {
            return entry.copied_capture;
        }
    }
    Handle::invalid()
}

#[derive(Clone)]
pub(crate) struct DestructureBinding {
    pub(crate) component: language_core::PatternComponent,
    pub(crate) binding: Identifier,
    pub(crate) member: Option<Identifier>,
    /// Set when a positional pattern introduced the binding: each use reads
    /// the field at this place, and `member` names no field.
    pub(crate) position: Option<u32>,
    pub(crate) case_variant: Option<Identifier>,
}

/// A pattern keeps the argument-bearing carrier and the separately selected
/// member path. A case binder and its projections refer to the same head.
pub(crate) fn retain_applied_head(
    syntax: &mut SyntaxTrees,
    path: StaticMachineArgument,
) -> (HandleSpan<Identifier>, TypeReferenceHandle) {
    let members = path.selected_members(syntax).cloned().collect::<Vec<_>>();
    let mut span = HandleSpan::empty();
    for member in members {
        syntax
            .expressions
            .append_identifier_path_member_to_span(&mut span, member);
    }
    let carrier = syntax
        .type_references
        .insert(TypeReferenceNode::ConstructorCarrier(Box::new(path)));
    (span, carrier)
}

pub(crate) struct DestructureBindings {
    pub(crate) subject: ExpressionHandle,
    pub(crate) fields: Vec<DestructureBinding>,
}

type BoundField<'a> = (ExpressionHandle, &'a DestructureBinding);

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

/// Resolve an arm's payload aliases together. Each alias names its own
/// completed subject, including when several components bind fields.
pub(crate) fn rewrite_row_bindings(
    syntax_trees: &mut SyntaxTrees,
    expression: ExpressionHandle,
    bindings: &[DestructureBindings],
) -> ExpressionHandle {
    let total: usize = bindings.iter().map(|group| group.fields.len()).sum();
    if total == 0 {
        return expression;
    }
    let mut captures = Vec::new();
    if total <= 8 {
        let Some(first) = bindings
            .iter()
            .find_map(|group| group.fields.first().map(|field| (group.subject, field)))
        else {
            return expression;
        };
        let mut inline_fields = [first; 8];
        let mut count = 0usize;
        for group in bindings {
            for field in &group.fields {
                inline_fields[count] = (group.subject, field);
                count += 1;
            }
        }
        rewrite_expression(
            syntax_trees,
            expression,
            &inline_fields[..count],
            &mut captures,
        )
    } else {
        let mut fields = Vec::with_capacity(total);
        for group in bindings {
            for field in &group.fields {
                fields.push((group.subject, field));
            }
        }
        rewrite_expression(syntax_trees, expression, &fields, &mut captures)
    }
}

fn rewrite_expression(
    syntax_trees: &mut SyntaxTrees,
    expression: ExpressionHandle,
    fields: &[BoundField<'_>],
    captures: &mut SubjectCopies,
) -> ExpressionHandle {
    if fields.is_empty() && captures.is_empty() {
        return expression;
    }

    enum RewritePlan<'fields> {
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
        Name(BoundField<'fields>),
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
            let copied = lookup_copied_capture(captures, saved.capture);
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
                single_destructured_field_name(syntax_trees, *path, fields)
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
        ExpressionNode::Cast(cast) => RewritePlan::Cast(*cast),
        ExpressionNode::Indexed(indexed) => RewritePlan::Indexed(*indexed),
        ExpressionNode::Membership(membership) => RewritePlan::Membership(*membership),
        ExpressionNode::Member(member) => RewritePlan::Member {
            receiver: member.receiver,
        },
        ExpressionNode::Borrow(inner) => RewritePlan::Borrow(*inner),
        ExpressionNode::Range(range) => RewritePlan::Range(*range),
        ExpressionNode::StructLiteral(struct_literal) => {
            RewritePlan::StructLiteral(struct_literal.fields)
        }
        ExpressionNode::Unary(unary) => RewritePlan::Unary(*unary),
    };

    let rewritten = match plan {
        RewritePlan::Identity => return expression,
        RewritePlan::Match(dispatch) => {
            use syntax_trees::expression::{MatchFieldAction, MatchPattern, TableMatchExpression};
            let outer_captures = captures.len();
            captures.reserve(dispatch.subjects.len());
            for index in 0..dispatch.subjects.len() {
                let capture = syntax_trees.expressions.match_captures(dispatch)[index];
                let original = syntax_trees.expressions.match_subject(capture).subject;
                let rewritten = rewrite_expression(syntax_trees, original, fields, captures);
                // Sibling subjects still resolve against the enclosing scope.
                // Publish this match's mappings only after its last subject.
                captures.push(CaptureCopyEntry {
                    source_capture: Handle::invalid(),
                    copied_capture: syntax_trees.expressions.insert_match_subject(rewritten),
                });
            }
            let copies = &mut captures[outer_captures..];
            for (entry, &source) in copies
                .iter_mut()
                .zip(syntax_trees.expressions.match_captures(dispatch))
            {
                entry.source_capture = source;
            }
            let subjects = syntax_trees
                .expressions
                .insert_match_captures(copies.iter().map(|entry| entry.copied_capture));
            let mut arms = syntax_trees.expressions.match_arms(dispatch.arms).to_vec();
            for arm in &mut arms {
                let mut patterns = syntax_trees
                    .expressions
                    .match_patterns(arm.patterns)
                    .to_vec();
                let mut visible = Cow::Borrowed(fields);
                let mut patterns_changed = false;
                for pattern in &mut patterns {
                    match pattern {
                        MatchPattern::Value(value) => {
                            let rewritten =
                                rewrite_expression(syntax_trees, *value, fields, captures);
                            if rewritten != *value {
                                *value = rewritten;
                                patterns_changed = true;
                            }
                        }
                        MatchPattern::Wildcard => {}
                        MatchPattern::Destructure(pattern) => {
                            let has_equal = {
                                let members = syntax_trees.expressions.match_fields(pattern.fields);
                                if !visible.is_empty() {
                                    let whole = bare_binding(syntax_trees, pattern.subject_binding);
                                    let whole_name =
                                        whole.as_ref().map(|inner| inner.as_str(syntax_trees));
                                    let selectors = syntax_trees
                                        .statements
                                        .outcome_proof_selectors(pattern.proof_selectors);
                                    filter_shadowed_bindings(&mut visible, |(_, outer)| {
                                        let name = outer.binding.as_str(syntax_trees);
                                        whole_name == Some(name)
                                            || members.iter().any(|inner| {
                                                matches!(
                                                    &inner.action,
                                                    MatchFieldAction::Bind(binding)
                                                        if binding.as_str(syntax_trees) == name
                                                )
                                            })
                                            || selectors.iter().any(|selector| {
                                                selector.binding.as_str(syntax_trees) == name
                                            })
                                    });
                                }
                                members.iter().any(|member| {
                                    matches!(member.action, MatchFieldAction::Equal(_))
                                })
                            };
                            if has_equal {
                                let mut members = syntax_trees
                                    .expressions
                                    .match_fields(pattern.fields)
                                    .to_vec();
                                let mut members_changed = false;
                                for member in &mut members {
                                    if let MatchFieldAction::Equal(expected) = &mut member.action {
                                        let rewritten = rewrite_expression(
                                            syntax_trees,
                                            *expected,
                                            fields,
                                            captures,
                                        );
                                        if rewritten != *expected {
                                            *expected = rewritten;
                                            members_changed = true;
                                        }
                                    }
                                }
                                if members_changed {
                                    pattern.fields =
                                        syntax_trees.expressions.insert_match_fields(members);
                                    patterns_changed = true;
                                }
                            }
                        }
                    }
                }
                if patterns_changed {
                    arm.patterns = syntax_trees.expressions.insert_match_patterns(patterns);
                }
                arm.guard = rewrite_optional_expression(
                    syntax_trees,
                    arm.guard,
                    visible.as_ref(),
                    captures,
                );
                arm.value = rewrite_expression(syntax_trees, arm.value, visible.as_ref(), captures);
            }
            captures.truncate(outer_captures);
            let arms = syntax_trees.expressions.insert_match_arms(arms);
            ExpressionNode::Match(TableMatchExpression { subjects, arms })
        }
        RewritePlan::Block(block) => {
            let Some(rewritten_block) =
                rewrite_block_statements(syntax_trees, block, fields, captures)
            else {
                return expression;
            };
            rewritten_block
        }
        RewritePlan::SavedSubject(saved) => ExpressionNode::SavedSubject(saved),
        RewritePlan::Atomic(atomic) => {
            let value = rewrite_expression(syntax_trees, atomic.value, fields, captures);
            let result = rewrite_optional_expression(syntax_trees, atomic.result, fields, captures);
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
            let rewritten_values = rewrite_expression_span(syntax_trees, values, fields, captures);
            if rewritten_values == values {
                return expression;
            }
            ExpressionNode::ArrayLiteral(rewritten_values)
        }
        RewritePlan::Binary(binary) => {
            let left = rewrite_expression(syntax_trees, binary.left, fields, captures);
            let right = rewrite_expression(syntax_trees, binary.right, fields, captures);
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
            let new_callee = rewrite_optional_expression(syntax_trees, callee, fields, captures);
            let new_receiver = if !target_is_static {
                rewrite_optional_expression(syntax_trees, receiver, fields, captures)
            } else {
                receiver
            };
            let new_arguments = rewrite_expression_span(syntax_trees, arguments, fields, captures);
            if new_callee == callee && new_receiver == receiver && new_arguments == arguments {
                return expression;
            }
            let ExpressionNode::Call(mut call) =
                syntax_trees.expressions.expression(expression).clone()
            else {
                unreachable!("call rewrite plan must match Call expression")
            };
            call.callee = new_callee;
            call.receiver = new_receiver;
            call.arguments = new_arguments;
            ExpressionNode::Call(call)
        }
        RewritePlan::Cast(cast) => {
            let value = rewrite_expression(syntax_trees, cast.value, fields, captures);
            if value == cast.value {
                return expression;
            }
            ExpressionNode::Cast(TableCastExpression { value, ..cast })
        }
        RewritePlan::Indexed(indexed) => {
            let collection = rewrite_expression(syntax_trees, indexed.collection, fields, captures);
            let index = rewrite_expression(syntax_trees, indexed.index, fields, captures);
            if collection == indexed.collection && index == indexed.index {
                return expression;
            }
            ExpressionNode::Indexed(TableIndexedExpression { collection, index })
        }
        RewritePlan::Membership(membership) => {
            let value = rewrite_expression(syntax_trees, membership.value, fields, captures);
            if value == membership.value {
                return expression;
            }
            ExpressionNode::Membership(TableMembershipExpression {
                value,
                ..membership
            })
        }
        RewritePlan::Member { receiver } => {
            let new_receiver = rewrite_expression(syntax_trees, receiver, fields, captures);
            if new_receiver == receiver {
                return expression;
            }
            let ExpressionNode::Member(mut member) =
                syntax_trees.expressions.expression(expression).clone()
            else {
                unreachable!("member rewrite plan must match Member expression")
            };
            member.receiver = new_receiver;
            ExpressionNode::Member(member)
        }
        RewritePlan::Borrow(inner) => {
            let target = rewrite_expression(syntax_trees, inner.target, fields, captures);
            if target == inner.target {
                return expression;
            }
            ExpressionNode::Borrow(TableBorrowExpression {
                target,
                access: inner.access,
            })
        }
        RewritePlan::Name((subject, bound)) => {
            match (bound.member.clone(), bound.component) {
                (Some(member), language_core::PatternComponent::Fields) => {
                    ExpressionNode::Member(TableMemberExpression {
                        receiver: subject,
                        access_source_span: Default::default(),
                        qualifier: None,
                        member,
                        position: bound.position,
                        case_variant: bound.case_variant.clone().map(Box::new),
                    })
                }
                (_, component) => {
                    // Both the whole binding and its case view reuse the
                    // dispatch capture. Neither evaluates the subject again.
                    let ExpressionNode::SavedSubject(mut saved) =
                        *syntax_trees.expressions.expression(subject)
                    else {
                        unreachable!("pattern aliases are produced from a saved subject")
                    };
                    saved.component = component;
                    ExpressionNode::SavedSubject(saved)
                }
            }
        }
        RewritePlan::Range(range) => {
            let start = rewrite_optional_expression(syntax_trees, range.start, fields, captures);
            let end = rewrite_optional_expression(syntax_trees, range.end, fields, captures);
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
            let mut updated_fields: Option<Vec<syntax_trees::expression::TableStructLiteralField>> =
                None;
            for offset in 0..fields_span.len() {
                let original_value =
                    syntax_trees.expressions.struct_fields(fields_span)[offset].value;
                let rewritten_value =
                    rewrite_expression(syntax_trees, original_value, fields, captures);
                if let Some(ref mut struct_fields) = updated_fields {
                    struct_fields[offset].value = rewritten_value;
                } else if rewritten_value != original_value {
                    let mut struct_fields =
                        syntax_trees.expressions.struct_fields(fields_span).to_vec();
                    struct_fields[offset].value = rewritten_value;
                    updated_fields = Some(struct_fields);
                }
            }
            let Some(struct_fields) = updated_fields else {
                return expression;
            };
            let new_fields = syntax_trees.expressions.insert_struct_fields(struct_fields);
            let ExpressionNode::StructLiteral(struct_literal) =
                syntax_trees.expressions.expression(expression)
            else {
                unreachable!("struct literal rewrite plan must match StructLiteral expression")
            };
            ExpressionNode::StructLiteral(TableStructLiteral {
                zero_omitted_fields: struct_literal.zero_omitted_fields,
                application_type: struct_literal.application_type,
                constructor_name: struct_literal.constructor_name.clone(),
                fields: new_fields,
            })
        }
        RewritePlan::Unary(unary) => {
            let operand = rewrite_expression(syntax_trees, unary.operand, fields, captures);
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

/// A pattern binding is visible throughout a block arm, so each statement and
/// the final value read it from the saved subject. The block owns its
/// statements, so they are rewritten in place. A block-local `let` that
/// reuses a binding's name is the declaration error resolution reports; from
/// that statement on the name is left as written rather than read from the
/// subject.
fn rewrite_block_statements(
    syntax_trees: &mut SyntaxTrees,
    block: TableBlockExpression,
    fields: &[BoundField<'_>],
    captures: &mut SubjectCopies,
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
            StatementNode::LocalData(local) => StmtPlan::LocalData {
                initial_value: local.initial_value,
            },
            StatementNode::Assignment(assignment) => StmtPlan::Assignment(*assignment),
            StatementNode::Call(call) => StmtPlan::Call(call.expression),
            StatementNode::Expression(expression) => StmtPlan::Expression(*expression),
            StatementNode::Dispatch(dispatch) => StmtPlan::Dispatch(*dispatch),
            _ => StmtPlan::Skip,
        };
        match plan {
            StmtPlan::Skip => {}
            StmtPlan::LocalData { initial_value } => {
                let new_initial = rewrite_optional_expression(
                    syntax_trees,
                    initial_value,
                    visible.as_ref(),
                    captures,
                );
                if new_initial != initial_value {
                    let StatementNode::LocalData(mut local) =
                        syntax_trees.statements.statement(statement).clone()
                    else {
                        unreachable!()
                    };
                    local.initial_value = new_initial;
                    syntax_trees
                        .statements
                        .replace_statement(statement, StatementNode::LocalData(local));
                }
                if !visible.is_empty()
                    && let StatementNode::LocalData(local) =
                        syntax_trees.statements.statement(statement)
                {
                    let name = local.name.as_str(syntax_trees);
                    filter_shadowed_bindings(&mut visible, |(_, field)| {
                        field.binding.as_str(syntax_trees) == name
                    });
                }
            }
            StmtPlan::Assignment(assignment) => {
                let target =
                    rewrite_expression(syntax_trees, assignment.target, visible.as_ref(), captures);
                let value =
                    rewrite_expression(syntax_trees, assignment.value, visible.as_ref(), captures);
                if target != assignment.target || value != assignment.value {
                    syntax_trees.statements.replace_statement(
                        statement,
                        StatementNode::Assignment(TableAssignment { target, value }),
                    );
                }
            }
            StmtPlan::Call(call_expression) => {
                let new_expr =
                    rewrite_expression(syntax_trees, call_expression, visible.as_ref(), captures);
                if new_expr != call_expression {
                    let StatementNode::Call(mut call) =
                        syntax_trees.statements.statement(statement).clone()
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
                let new_expr = rewrite_expression(syntax_trees, expr, visible.as_ref(), captures);
                if new_expr != expr {
                    syntax_trees
                        .statements
                        .replace_statement(statement, StatementNode::Expression(new_expr));
                }
            }
            StmtPlan::Dispatch(dispatch) => {
                let new_dispatch =
                    rewrite_dispatch_statement(syntax_trees, dispatch, visible.as_ref(), captures);
                if new_dispatch != dispatch {
                    syntax_trees
                        .statements
                        .replace_statement(statement, StatementNode::Dispatch(new_dispatch));
                }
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

fn rewrite_dispatch_statement(
    syntax_trees: &mut SyntaxTrees,
    dispatch: arena::Handle<syntax_trees::statement::TableDispatch>,
    fields: &[BoundField<'_>],
    captures: &mut SubjectCopies,
) -> arena::Handle<syntax_trees::statement::TableDispatch> {
    use syntax_trees::expression::{MatchFieldAction, MatchPattern};
    use syntax_trees::statement::{
        DispatchArm, DispatchPattern, TableDispatch, TransitionGuardNode, TransitionTargetNode,
    };
    let original = syntax_trees.statements.dispatch(dispatch).clone();
    let mut updated_subjects: Option<Vec<ExpressionHandle>> = None;
    for offset in 0..original.subjects.len() {
        let original_subject = syntax_trees
            .statements
            .expression_handles(original.subjects)[offset];
        let rewritten_subject =
            rewrite_expression(syntax_trees, original_subject, fields, captures);
        if let Some(ref mut subjects) = updated_subjects {
            subjects[offset] = rewritten_subject;
        } else if rewritten_subject != original_subject {
            let mut subjects = syntax_trees
                .statements
                .expression_handles(original.subjects)
                .to_vec();
            subjects[offset] = rewritten_subject;
            updated_subjects = Some(subjects);
        }
    }
    let mut dispatch_changed = updated_subjects.is_some();
    let subjects = match updated_subjects {
        Some(subjects) => syntax_trees.statements.insert_expression_handles(subjects),
        None => original.subjects,
    };
    let mut arms = Vec::with_capacity(original.arms.len());
    for arm in original.arms.iter() {
        let mut visible = Cow::Borrowed(fields);
        let mut patterns = Vec::with_capacity(arm.patterns.len());
        for entry in arm.patterns.iter() {
            let pattern = match entry.pattern {
                MatchPattern::Value(value) => {
                    let new_value =
                        rewrite_expression(syntax_trees, value, visible.as_ref(), captures);
                    dispatch_changed |= new_value != value;
                    MatchPattern::Value(new_value)
                }
                MatchPattern::Destructure(mut destructure) => {
                    if !visible.is_empty() {
                        let match_fields =
                            syntax_trees.expressions.match_fields(destructure.fields);
                        filter_shadowed_bindings(&mut visible, |(_, field)| {
                            let outer_name = field.binding.as_str(syntax_trees);
                            match_fields.iter().any(|inner| {
                                matches!(
                                    &inner.action,
                                    MatchFieldAction::Bind(name)
                                        if name.as_str(syntax_trees) == outer_name
                                )
                            })
                        });
                    }
                    let new_guard = rewrite_optional_expression(
                        syntax_trees,
                        destructure.guard,
                        visible.as_ref(),
                        captures,
                    );
                    dispatch_changed |= new_guard != destructure.guard;
                    destructure.guard = new_guard;
                    MatchPattern::Destructure(destructure)
                }
                MatchPattern::Wildcard => MatchPattern::Wildcard,
            };
            patterns.push(DispatchPattern {
                pattern,
                capture: entry.capture,
            });
        }
        let patterns = patterns.into_boxed_slice();
        let guard = match arm.guard {
            TransitionGuardNode::Always => TransitionGuardNode::Always,
            TransitionGuardNode::When(guard) => {
                let new_guard = rewrite_expression(syntax_trees, guard, visible.as_ref(), captures);
                dispatch_changed |= new_guard != guard;
                TransitionGuardNode::When(new_guard)
            }
        };
        let target = match *syntax_trees.statements.transition_target(arm.target) {
            TransitionTargetNode::Terminal => arm.target,
            TransitionTargetNode::Value(value) => {
                let new_value = rewrite_expression(syntax_trees, value, visible.as_ref(), captures);
                if new_value == value {
                    arm.target
                } else {
                    dispatch_changed = true;
                    syntax_trees
                        .statements
                        .insert_transition_target(TransitionTargetNode::Value(new_value))
                }
            }
            TransitionTargetNode::Named(value) => {
                let new_value = rewrite_expression(syntax_trees, value, visible.as_ref(), captures);
                if new_value == value {
                    arm.target
                } else {
                    dispatch_changed = true;
                    syntax_trees
                        .statements
                        .insert_transition_target(TransitionTargetNode::Named(new_value))
                }
            }
        };
        arms.push(DispatchArm {
            patterns,
            guard,
            target,
            source_span: arm.source_span,
        });
    }
    if !dispatch_changed {
        return dispatch;
    }
    syntax_trees.statements.insert_dispatch(TableDispatch {
        subjects_span: original.subjects_span,
        subjects,
        arms: arms.into_boxed_slice(),
        source_span: original.source_span,
    })
}

fn rewrite_optional_expression(
    syntax_trees: &mut SyntaxTrees,
    expression: ExpressionHandle,
    fields: &[BoundField<'_>],
    captures: &mut SubjectCopies,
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
    fields: &[BoundField<'_>],
    captures: &mut SubjectCopies,
) -> HandleSpan<ExpressionHandle> {
    if expressions.is_empty() || (fields.is_empty() && captures.is_empty()) {
        return expressions;
    }
    let mut rewritten: Option<Vec<ExpressionHandle>> = None;
    for offset in 0..expressions.len() {
        let original = syntax_trees.expressions.expression_handles(expressions)[offset];
        let next = rewrite_expression(syntax_trees, original, fields, captures);
        if let Some(ref mut values) = rewritten {
            values[offset] = next;
        } else if next != original {
            let mut values = syntax_trees
                .expressions
                .expression_handles(expressions)
                .to_vec();
            values[offset] = next;
            rewritten = Some(values);
        }
    }
    match rewritten {
        Some(values) => syntax_trees.expressions.insert_expression_handles(values),
        None => expressions,
    }
}

fn single_destructured_field_name<'fields>(
    syntax_trees: &SyntaxTrees,
    path: HandleSpan<Identifier>,
    fields: &[BoundField<'fields>],
) -> Option<BoundField<'fields>> {
    if fields.is_empty() || path.len() != 1 {
        return None;
    }
    let [member] = syntax_trees.expressions.identifier_path_members(path) else {
        return None;
    };
    let member_name = member.as_str(syntax_trees);
    fields
        .iter()
        .copied()
        .find(|(_, field)| field.binding.as_str(syntax_trees) == member_name)
}

#[cfg(test)]
mod tests {
    use super::{CaptureCopyEntry, Cow, Handle, filter_shadowed_bindings, lookup_copied_capture};

    #[test]
    fn capture_lookup_respects_active_and_pending_scopes() {
        let target = Handle::from_arena_index(3);
        let outer = Handle::from_arena_index(20);
        let inner = Handle::from_arena_index(30);
        let mut captures = [
            CaptureCopyEntry {
                source_capture: target,
                copied_capture: outer,
            },
            CaptureCopyEntry {
                source_capture: Handle::invalid(),
                copied_capture: inner,
            },
        ];
        assert!(!lookup_copied_capture(&captures, Handle::invalid()).is_valid());
        assert_eq!(lookup_copied_capture(&captures, target), outer);
        captures[1].source_capture = target;
        assert_eq!(lookup_copied_capture(&captures, target), inner);
        assert_eq!(lookup_copied_capture(&captures[..1], target), outer);
        assert!(!lookup_copied_capture(&captures, Handle::from_parts(3, 2)).is_valid());
        assert!(!lookup_copied_capture(&[], target).is_valid());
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
