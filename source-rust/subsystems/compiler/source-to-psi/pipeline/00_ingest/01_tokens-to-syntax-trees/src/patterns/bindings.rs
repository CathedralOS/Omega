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

#[derive(Clone, Copy)]
struct CaptureCopyEntry {
    source_capture: Handle<MatchSubjectCapture>,
    copied_capture: Handle<MatchSubjectCapture>,
}

type SubjectCopies = Vec<CaptureCopyEntry>;

fn lookup_copied_capture(
    captures: &[CaptureCopyEntry],
    target_capture: Handle<MatchSubjectCapture>,
) -> Handle<MatchSubjectCapture> {
    if !target_capture.is_valid() {
        return Handle::invalid();
    }
    for entry in captures.iter().rev() {
        if entry.source_capture == target_capture {
            return entry.copied_capture;
        }
    }
    Handle::invalid()
}

/// Keep one compact reference per active binding. The syntax tree already
/// owns the spelling, selector and member span for each pattern row.
#[derive(Clone, Copy)]
pub(crate) struct BoundField {
    pub(crate) subject: ExpressionHandle,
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

    fn read(self, trees: &SyntaxTrees) -> ExpressionNode {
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
                ExpressionNode::Member(TableMemberExpression {
                    receiver: self.subject,
                    access_source_span: Default::default(),
                    qualifier: None,
                    member: field.member.clone(),
                    position,
                    case_variant: None,
                })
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
        .insert(TypeReferenceNode::ConstructorCarrier(Box::new(path)));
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

/// Resolve an arm's payload aliases together. Each alias names its own
/// completed subject, including when several components bind fields.
pub(crate) fn rewrite_row_bindings(
    syntax_trees: &mut SyntaxTrees,
    expression: ExpressionHandle,
    bindings: &[BoundField],
) -> ExpressionHandle {
    rewrite_expression(
        syntax_trees,
        expression,
        bindings,
        &mut SubjectCopies::new(),
    )
}

fn rewrite_expression(
    syntax_trees: &mut SyntaxTrees,
    expression: ExpressionHandle,
    fields: &[BoundField],
    captures: &mut SubjectCopies,
) -> ExpressionHandle {
    if fields.is_empty() && captures.is_empty() {
        return expression;
    }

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
            let outer_captures = captures.len();
            let subjects = rewrite_match_subjects(syntax_trees, dispatch, fields, captures);
            let mut changed_arms = None;
            for arm_index in 0..dispatch.arms.len() {
                let original = syntax_trees.expressions.match_arms(dispatch.arms)[arm_index];
                let mut arm = original;
                let mut visible = Cow::Borrowed(fields);
                let mut changed_patterns = None;
                for index in 0..arm.patterns.len() {
                    let mut pattern = syntax_trees.expressions.match_patterns(arm.patterns)[index];
                    if rewrite_arm_pattern(
                        syntax_trees,
                        &mut pattern,
                        fields,
                        &mut visible,
                        captures,
                    ) {
                        let patterns = changed_patterns.get_or_insert_with(|| {
                            syntax_trees
                                .expressions
                                .match_patterns(arm.patterns)
                                .to_vec()
                        });
                        patterns[index] = pattern;
                    }
                }
                if let Some(patterns) = changed_patterns {
                    arm.patterns = syntax_trees.expressions.insert_match_patterns(patterns);
                }
                arm.guard = rewrite_optional_expression(
                    syntax_trees,
                    arm.guard,
                    visible.as_ref(),
                    captures,
                );
                arm.value = rewrite_expression(syntax_trees, arm.value, visible.as_ref(), captures);
                if arm != original {
                    let arms = changed_arms.get_or_insert_with(|| {
                        syntax_trees.expressions.match_arms(dispatch.arms).to_vec()
                    });
                    arms[arm_index] = arm;
                }
            }
            captures.truncate(outer_captures);
            let arms = match changed_arms {
                Some(arms) => syntax_trees.expressions.insert_match_arms(arms),
                None if subjects == dispatch.subjects => return expression,
                None => dispatch.arms,
            };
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
        RewritePlan::Name(bound) => bound.read(syntax_trees),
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

/// Keep the original capture span until a subject actually reads an outer
/// binding. Siblings resolve in the enclosing scope, so pending copies have
/// invalid source handles until the last subject has been rewritten.
fn rewrite_match_subjects(
    trees: &mut SyntaxTrees,
    dispatch: TableMatchExpression,
    fields: &[BoundField],
    captures: &mut SubjectCopies,
) -> HandleSpan<Handle<MatchSubjectCapture>> {
    let base = captures.len();
    for index in 0..dispatch.subjects.len() {
        let capture = trees.expressions.match_captures(dispatch)[index];
        let original = trees.expressions.match_subject(capture).subject;
        let rewritten = rewrite_expression(trees, original, fields, captures);
        if rewritten == original {
            continue;
        }
        if captures.len() == base {
            let subjects = trees.expressions.match_captures(dispatch);
            captures.extend(subjects.iter().map(|&source| CaptureCopyEntry {
                source_capture: Handle::invalid(),
                copied_capture: source,
            }));
        }
        captures[base + index].copied_capture = trees.expressions.insert_match_subject(rewritten);
    }
    let copies = &mut captures[base..];
    if copies.is_empty() {
        return dispatch.subjects;
    }
    for (entry, &source) in copies
        .iter_mut()
        .zip(trees.expressions.match_captures(dispatch))
    {
        if entry.copied_capture != source {
            entry.source_capture = source;
        }
    }
    trees
        .expressions
        .insert_match_captures(copies.iter().map(|entry| entry.copied_capture))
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
                    filter_shadowed_bindings(&mut visible, |field| {
                        field.name(syntax_trees) == name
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

/// Pattern tests read the enclosing scope. Only the guard and arm body see
/// the names introduced by the whole subject, fields and proof selectors.
fn rewrite_arm_pattern(
    trees: &mut SyntaxTrees,
    pattern: &mut MatchPattern,
    outer: &[BoundField],
    visible: &mut Cow<'_, [BoundField]>,
    captures: &mut SubjectCopies,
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

    let mut changed_fields = None;
    for (index, handle) in pattern.fields.handles().enumerate() {
        let MatchFieldAction::Equal(expected) = trees.expressions.match_field(handle).action else {
            continue;
        };
        let rewritten = rewrite_expression(trees, expected, outer, captures);
        if rewritten != expected {
            let fields = changed_fields
                .get_or_insert_with(|| trees.expressions.match_fields(pattern.fields).to_vec());
            fields[index].action = MatchFieldAction::Equal(rewritten);
        }
    }
    let guard = rewrite_optional_expression(trees, pattern.guard, visible.as_ref(), captures);
    let changed = guard != pattern.guard || changed_fields.is_some();
    pattern.guard = guard;
    if let Some(fields) = changed_fields {
        pattern.fields = trees.expressions.insert_match_fields(fields);
    }
    changed
}

fn rewrite_dispatch_statement(
    syntax_trees: &mut SyntaxTrees,
    dispatch: arena::Handle<syntax_trees::statement::TableDispatch>,
    fields: &[BoundField],
    captures: &mut SubjectCopies,
) -> arena::Handle<syntax_trees::statement::TableDispatch> {
    use syntax_trees::statement::{TransitionGuardNode, TransitionTargetNode};
    let mut rewritten = syntax_trees.statements.dispatch(dispatch).clone();
    let mut updated_subjects: Option<Vec<ExpressionHandle>> = None;
    for offset in 0..rewritten.subjects.len() {
        let original_subject = syntax_trees
            .statements
            .expression_handles(rewritten.subjects)[offset];
        let rewritten_subject =
            rewrite_expression(syntax_trees, original_subject, fields, captures);
        if let Some(ref mut subjects) = updated_subjects {
            subjects[offset] = rewritten_subject;
        } else if rewritten_subject != original_subject {
            let mut subjects = syntax_trees
                .statements
                .expression_handles(rewritten.subjects)
                .to_vec();
            subjects[offset] = rewritten_subject;
            updated_subjects = Some(subjects);
        }
    }
    let mut dispatch_changed = updated_subjects.is_some();
    if let Some(subjects) = updated_subjects {
        rewritten.subjects = syntax_trees.statements.insert_expression_handles(subjects);
    }
    for arm in &mut rewritten.arms {
        let mut visible = Cow::Borrowed(fields);
        for entry in &mut arm.patterns {
            dispatch_changed |= rewrite_arm_pattern(
                syntax_trees,
                &mut entry.pattern,
                fields,
                &mut visible,
                captures,
            );
        }
        if let TransitionGuardNode::When(guard) = &mut arm.guard {
            let updated = rewrite_expression(syntax_trees, *guard, visible.as_ref(), captures);
            dispatch_changed |= updated != *guard;
            *guard = updated;
        }
        let mut target = syntax_trees
            .statements
            .transition_target(arm.target)
            .clone();
        match &mut target {
            TransitionTargetNode::Terminal => {}
            TransitionTargetNode::Value(value) | TransitionTargetNode::Named(value) => {
                let updated = rewrite_expression(syntax_trees, *value, visible.as_ref(), captures);
                if updated != *value {
                    *value = updated;
                    dispatch_changed = true;
                    arm.target = syntax_trees.statements.insert_transition_target(target);
                }
            }
        }
    }
    if dispatch_changed {
        syntax_trees.statements.insert_dispatch(rewritten)
    } else {
        dispatch
    }
}

fn rewrite_optional_expression(
    syntax_trees: &mut SyntaxTrees,
    expression: ExpressionHandle,
    fields: &[BoundField],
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
    fields: &[BoundField],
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

fn single_destructured_field_name(
    syntax_trees: &SyntaxTrees,
    path: HandleSpan<Identifier>,
    fields: &[BoundField],
) -> Option<BoundField> {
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
        .find(|field| field.name(syntax_trees) == member_name)
}

#[cfg(test)]
mod tests {
    use super::{CaptureCopyEntry, Cow, Handle, filter_shadowed_bindings, lookup_copied_capture};

    #[test]
    fn capture_lookup_respects_active_and_pending_scopes() {
        let target = Handle::from_parts(3, 1);
        let other_page = Handle::from_parts(3, 2);
        let outer = Handle::from_parts(20, 7);
        let other_copy = Handle::from_parts(20, 8);
        let inner = Handle::from_parts(30, 7);
        let mut captures = [
            CaptureCopyEntry {
                source_capture: target,
                copied_capture: outer,
            },
            CaptureCopyEntry {
                source_capture: other_page,
                copied_capture: other_copy,
            },
            CaptureCopyEntry {
                source_capture: Handle::invalid(),
                copied_capture: inner,
            },
        ];
        assert_eq!(
            lookup_copied_capture(&captures, Handle::invalid()),
            Handle::invalid()
        );
        assert_eq!(lookup_copied_capture(&captures, target), outer);
        captures[2].source_capture = target;
        assert_eq!(lookup_copied_capture(&captures, target), inner);
        assert_eq!(lookup_copied_capture(&captures, other_page), other_copy);
        assert_eq!(lookup_copied_capture(&captures[..2], target), outer);
        assert_eq!(
            lookup_copied_capture(&captures[..1], other_page),
            Handle::invalid()
        );
        assert_eq!(lookup_copied_capture(&[], target), Handle::invalid());
        assert_eq!(
            lookup_copied_capture(&captures, Handle::from_parts(9, 1)),
            Handle::invalid()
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
