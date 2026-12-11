use arena::{Handle, HandleSpan};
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

type SubjectCopies = Vec<(Handle<MatchSubjectCapture>, Handle<MatchSubjectCapture>)>;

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
    let mut fields = Vec::with_capacity(total);
    for group in bindings {
        for field in &group.fields {
            fields.push((group.subject, field));
        }
    }
    rewrite_expression(syntax_trees, expression, &fields, &mut Vec::new())
}

fn rewrite_expression(
    syntax_trees: &mut SyntaxTrees,
    expression: ExpressionHandle,
    fields: &[BoundField<'_>],
    captures: &mut SubjectCopies,
) -> ExpressionHandle {
    match syntax_trees.expressions.expression(expression) {
        ExpressionNode::Boolean(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::String(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::ZeroValue(_) => return expression,
        ExpressionNode::SavedSubject(saved) => {
            let remapped = captures
                .iter()
                .rev()
                .find_map(|(source, copied)| (*source == saved.capture).then_some(*copied));
            if remapped.is_none() {
                return expression;
            }
        }
        ExpressionNode::Name {
            members: path,
            application: path_application,
        } if path_application.is_some()
            || single_destructured_field_name(syntax_trees, *path, fields).is_none() =>
        {
            return expression;
        }
        _ => {}
    }

    let rewritten = match syntax_trees.expressions.expression(expression).clone() {
        ExpressionNode::Match(dispatch) => {
            use syntax_trees::expression::{MatchFieldAction, MatchPattern, TableMatchExpression};
            let originals = syntax_trees.expressions.match_captures(dispatch).to_vec();
            let outer_captures = captures.len();
            let mut copies = Vec::with_capacity(originals.len());
            for capture in originals {
                let original = syntax_trees.expressions.match_subject(capture).subject;
                let rewritten = rewrite_expression(syntax_trees, original, fields, captures);
                let copy = syntax_trees.expressions.insert_match_subject(rewritten);
                copies.push((capture, copy));
            }
            let subjects = syntax_trees
                .expressions
                .insert_match_captures(copies.iter().map(|&(_, copy)| copy));
            captures.extend(copies);
            let mut arms = syntax_trees.expressions.match_arms(dispatch.arms).to_vec();
            for arm in &mut arms {
                let mut patterns = syntax_trees
                    .expressions
                    .match_patterns(arm.patterns)
                    .to_vec();
                let mut visible = fields.to_vec();
                for pattern in &mut patterns {
                    match pattern {
                        MatchPattern::Value(value) => {
                            *value = rewrite_expression(syntax_trees, *value, fields, captures);
                        }
                        MatchPattern::Wildcard => {}
                        MatchPattern::Destructure(pattern) => {
                            let mut members = syntax_trees
                                .expressions
                                .match_fields(pattern.fields)
                                .to_vec();
                            let whole = bare_binding(syntax_trees, pattern.subject_binding);
                            visible.retain(|(_, outer)| {
                                let name = outer.binding.as_str(syntax_trees);
                                !whole.as_ref().is_some_and(|inner| inner.as_str(syntax_trees) == name)
                                    && !members.iter().any(|inner| matches!(&inner.action, MatchFieldAction::Bind(binding) if binding.as_str(syntax_trees) == name))
                                    && !syntax_trees.statements.outcome_proof_selectors(pattern.proof_selectors).iter().any(|selector| selector.binding.as_str(syntax_trees) == name)
                            });
                            for member in &mut members {
                                if let MatchFieldAction::Equal(expected) = &mut member.action {
                                    *expected = rewrite_expression(
                                        syntax_trees,
                                        *expected,
                                        fields,
                                        captures,
                                    );
                                }
                            }
                            pattern.fields = syntax_trees.expressions.insert_match_fields(members);
                        }
                    }
                }
                arm.patterns = syntax_trees.expressions.insert_match_patterns(patterns);
                arm.guard =
                    rewrite_optional_expression(syntax_trees, arm.guard, &visible, captures);
                arm.value = rewrite_expression(syntax_trees, arm.value, &visible, captures);
            }
            captures.truncate(outer_captures);
            let arms = syntax_trees.expressions.insert_match_arms(arms);
            ExpressionNode::Match(TableMatchExpression { subjects, arms })
        }
        ExpressionNode::Block(block) => {
            rewrite_block_statements(syntax_trees, block, fields, captures)
        }
        ExpressionNode::SavedSubject(saved) => ExpressionNode::SavedSubject(TableSavedSubject {
            component: saved.component,
            capture: captures
                .iter()
                .rev()
                .find_map(|(source, copied)| (*source == saved.capture).then_some(*copied))
                .unwrap_or(saved.capture),
            pattern_head: saved.pattern_head,
        }),
        ExpressionNode::Atomic(atomic) => ExpressionNode::Atomic(TableAtomicExpression {
            value: rewrite_expression(syntax_trees, atomic.value, fields, captures),
            result: if atomic.result.is_valid() {
                rewrite_expression(syntax_trees, atomic.result, fields, captures)
            } else {
                ExpressionHandle::invalid()
            },
            ordering: atomic.ordering,
            result_custody: atomic.result_custody,
        }),
        ExpressionNode::ArrayLiteral(values) => {
            let mut rewritten_values = syntax_trees.expressions.expression_handles(values).to_vec();
            for value in &mut rewritten_values {
                *value = rewrite_expression(syntax_trees, *value, fields, captures);
            }
            ExpressionNode::ArrayLiteral(
                syntax_trees
                    .expressions
                    .insert_expression_handles(rewritten_values),
            )
        }
        ExpressionNode::Binary(binary) => ExpressionNode::Binary(TableBinaryExpression {
            policy: binary.policy,
            negation: binary.negation,
            left: rewrite_expression(syntax_trees, binary.left, fields, captures),
            operator: binary.operator,
            right: rewrite_expression(syntax_trees, binary.right, fields, captures),
        }),
        ExpressionNode::Call(mut call) => {
            call.callee = rewrite_optional_expression(syntax_trees, call.callee, fields, captures);
            if !call.target_is_static {
                call.receiver =
                    rewrite_optional_expression(syntax_trees, call.receiver, fields, captures);
            }
            call.arguments =
                rewrite_expression_span(syntax_trees, call.arguments, fields, captures);
            ExpressionNode::Call(call)
        }
        ExpressionNode::Cast(cast) => ExpressionNode::Cast(TableCastExpression {
            value: rewrite_expression(syntax_trees, cast.value, fields, captures),
            target_type: cast.target_type,
            target_label: cast.target_label,
            domain: cast.domain,
            semantic_domain: cast.semantic_domain,
            semantic_domain_arguments: cast.semantic_domain_arguments,
            form: cast.form,
        }),
        ExpressionNode::Indexed(indexed) => ExpressionNode::Indexed(TableIndexedExpression {
            collection: rewrite_expression(syntax_trees, indexed.collection, fields, captures),
            index: rewrite_expression(syntax_trees, indexed.index, fields, captures),
        }),
        ExpressionNode::Membership(membership) => {
            ExpressionNode::Membership(TableMembershipExpression {
                value: rewrite_expression(syntax_trees, membership.value, fields, captures),
                domain: membership.domain,
                domain_arguments: membership.domain_arguments,
            })
        }
        ExpressionNode::Member(member) => ExpressionNode::Member(TableMemberExpression {
            receiver: rewrite_expression(syntax_trees, member.receiver, fields, captures),
            access_source_span: member.access_source_span,
            qualifier: member.qualifier,
            member: member.member,
            position: member.position,
            case_variant: member.case_variant,
        }),
        ExpressionNode::Borrow(inner) => ExpressionNode::Borrow(TableBorrowExpression {
            target: rewrite_expression(syntax_trees, inner.target, fields, captures),
            access: inner.access,
        }),
        ExpressionNode::Name {
            members: path,
            application: path_application,
        } => {
            if let Some((subject, bound)) = path_application
                .is_none()
                .then(|| single_destructured_field_name(syntax_trees, path.to_owned(), fields))
                .flatten()
            {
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
            } else {
                unreachable!("unmatched Name returns early before cloning")
            }
        }
        ExpressionNode::Range(range) => ExpressionNode::Range(TableRangeExpression {
            start: rewrite_optional_expression(syntax_trees, range.start, fields, captures),
            end: rewrite_optional_expression(syntax_trees, range.end, fields, captures),
            end_inclusive: range.end_inclusive,
        }),
        ExpressionNode::StructLiteral(struct_literal) => {
            let mut struct_fields = syntax_trees
                .expressions
                .struct_fields(struct_literal.fields)
                .to_vec();
            for field in &mut struct_fields {
                field.value = rewrite_expression(syntax_trees, field.value, fields, captures);
            }
            ExpressionNode::StructLiteral(TableStructLiteral {
                zero_omitted_fields: struct_literal.zero_omitted_fields,
                application_type: struct_literal.application_type,
                constructor_name: struct_literal.constructor_name,
                fields: syntax_trees.expressions.insert_struct_fields(struct_fields),
            })
        }
        ExpressionNode::Unary(unary) => ExpressionNode::Unary(TableUnaryExpression {
            operator: unary.operator,
            operand: rewrite_expression(syntax_trees, unary.operand, fields, captures),
        }),
        ExpressionNode::Boolean(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::String(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::ZeroValue(_) => {
            unreachable!("leaf expressions return early before cloning")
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
) -> ExpressionNode {
    use syntax_trees::statement::{StatementNode, TableAssignment};
    let mut visible = fields.to_vec();
    let statements = syntax_trees
        .statements
        .block_statements(block.statements)
        .to_vec();
    for statement in statements {
        let rewritten = match syntax_trees.statements.statement(statement).clone() {
            StatementNode::LocalData(mut local) => {
                local.initial_value = rewrite_optional_expression(
                    syntax_trees,
                    local.initial_value,
                    &visible,
                    captures,
                );
                let name = local.name.as_str(syntax_trees);
                visible.retain(|(_, field)| field.binding.as_str(syntax_trees) != name);
                StatementNode::LocalData(local)
            }
            StatementNode::Assignment(assignment) => StatementNode::Assignment(TableAssignment {
                target: rewrite_expression(syntax_trees, assignment.target, &visible, captures),
                value: rewrite_expression(syntax_trees, assignment.value, &visible, captures),
            }),
            StatementNode::Call(mut call) => {
                call.expression =
                    rewrite_expression(syntax_trees, call.expression, &visible, captures);
                StatementNode::Call(call)
            }
            StatementNode::Expression(expression) => StatementNode::Expression(rewrite_expression(
                syntax_trees,
                expression,
                &visible,
                captures,
            )),
            StatementNode::Dispatch(dispatch) => StatementNode::Dispatch(
                rewrite_dispatch_statement(syntax_trees, dispatch, &visible, captures),
            ),
            other => other,
        };
        syntax_trees
            .statements
            .replace_statement(statement, rewritten);
    }
    ExpressionNode::Block(TableBlockExpression {
        statements: block.statements,
        tail: rewrite_optional_expression(syntax_trees, block.tail, &visible, captures),
    })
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
    let mut subjects = syntax_trees
        .statements
        .expression_handles(original.subjects)
        .to_vec();
    for subject_expression in &mut subjects {
        *subject_expression =
            rewrite_expression(syntax_trees, *subject_expression, fields, captures);
    }
    let subjects = syntax_trees.statements.insert_expression_handles(subjects);
    let mut arms = Vec::with_capacity(original.arms.len());
    for arm in original.arms.iter() {
        let mut visible = fields.to_vec();
        let mut patterns = Vec::with_capacity(arm.patterns.len());
        for entry in arm.patterns.iter() {
            let pattern = match entry.pattern {
                MatchPattern::Value(value) => {
                    MatchPattern::Value(rewrite_expression(syntax_trees, value, &visible, captures))
                }
                MatchPattern::Destructure(mut destructure) => {
                    let match_fields = syntax_trees.expressions.match_fields(destructure.fields);
                    visible.retain(|(_, field)| {
                        let outer_name = field.binding.as_str(syntax_trees);
                        !match_fields.iter().any(|inner| {
                            matches!(
                                &inner.action,
                                MatchFieldAction::Bind(name)
                                    if name.as_str(syntax_trees) == outer_name
                            )
                        })
                    });
                    destructure.guard = rewrite_optional_expression(
                        syntax_trees,
                        destructure.guard,
                        &visible,
                        captures,
                    );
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
            TransitionGuardNode::When(guard) => TransitionGuardNode::When(rewrite_expression(
                syntax_trees,
                guard,
                &visible,
                captures,
            )),
        };
        let target = match syntax_trees
            .statements
            .transition_target(arm.target)
            .clone()
        {
            TransitionTargetNode::Terminal => arm.target,
            TransitionTargetNode::Value(value) => {
                let value = rewrite_expression(syntax_trees, value, &visible, captures);
                syntax_trees
                    .statements
                    .insert_transition_target(TransitionTargetNode::Value(value))
            }
            TransitionTargetNode::Named(value) => {
                let value = rewrite_expression(syntax_trees, value, &visible, captures);
                syntax_trees
                    .statements
                    .insert_transition_target(TransitionTargetNode::Named(value))
            }
        };
        arms.push(DispatchArm {
            patterns,
            guard,
            target,
            source_span: arm.source_span,
        });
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
    if expressions.is_empty() {
        return expressions;
    }
    let mut rewritten = syntax_trees
        .expressions
        .expression_handles(expressions)
        .to_vec();
    for expression in &mut rewritten {
        *expression = rewrite_expression(syntax_trees, *expression, fields, captures);
    }
    syntax_trees
        .expressions
        .insert_expression_handles(rewritten)
}

fn single_destructured_field_name<'fields>(
    syntax_trees: &SyntaxTrees,
    path: HandleSpan<Identifier>,
    fields: &[BoundField<'fields>],
) -> Option<BoundField<'fields>> {
    let members = syntax_trees.expressions.identifier_path_members(path);
    let [member] = members else {
        return None;
    };
    fields
        .iter()
        .copied()
        .find(|(_, field)| field.binding.as_str(syntax_trees) == member.as_str(syntax_trees))
}
