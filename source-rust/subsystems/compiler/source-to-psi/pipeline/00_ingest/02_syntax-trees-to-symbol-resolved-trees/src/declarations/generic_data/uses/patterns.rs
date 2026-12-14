/* Membership and sum-pattern relabeling. */
use super::super::{
    ExpressionNode, HandleSpan, Identifier, SyntaxTrees, TypeReferenceHandle, TypeReferenceNode,
};
use crate::declarations::constructor_aliases::constructor_path_name;
use crate::declarations::generic_data::uses::{
    closed_constructor_carrier, collect_statement_expression_handles, concrete_state_local_types,
    constructor_carrier_span, expected_instance, selected_constructor,
};

use crate::declarations::generic_data::Instantiation;

use crate::declarations::declaration_selection;
use syntax_trees::expression::TableMembershipExpression;
use syntax_trees::item::ItemHandle;

/*
    Destructure syntax lowers to `subject in Base::Case` before this pass. When
    the subject is a state parameter or local with an exact synthesized type,
    that annotation selects the corresponding closed case identity even when
    another closed instance of the same generic sum exists in the program.
*/
pub(in crate::declarations::generic_data) fn relabel_closed_sum_memberships_from_local_types(
    syntax: &mut SyntaxTrees,
    instances: &[Instantiation],
    selection: Option<&declaration_selection::ConstantSelection>,
    declarations: &[ItemHandle],
) {
    let mut active = Vec::new();
    for (state, local_types, statements) in concrete_state_local_types(syntax, declarations) {
        for (position, statement) in statements.iter().enumerate() {
            let transition = match syntax.statements.statement(*statement) {
                syntax_trees::statement::StatementNode::Transition(transition) => Some(*transition),
                _ => None,
            };
            if let Some(transition) = transition
                && !transition.patterns.is_empty()
            {
                let frontier = super::ConstructorFrontier {
                    parameters: state.parameters,
                    prior_statements: &statements[..position],
                };
                for ordinal in 0..transition.patterns.len() {
                    let mut retained =
                        syntax.statements.transition_patterns(transition.patterns)[ordinal];
                    if !retained.is_structural
                        && let ExpressionNode::Name {
                            members: path,
                            application: path_application,
                        } = syntax.expressions.expression(retained.pattern.head)
                        && path_application.is_none()
                        && frontier.captures(syntax, *path)
                    {
                        continue;
                    }
                    active.clear();
                    let expected = subject_annotation(
                        syntax,
                        retained.subject,
                        &local_types,
                        &statements,
                        &mut active,
                    );
                    let authored_application = retained.pattern.application_type;
                    relabel_pattern(
                        syntax,
                        instances,
                        selection,
                        expected,
                        &mut retained.pattern,
                    );
                    if retained.pattern.application_type != authored_application {
                        *syntax.statements.transition_pattern_mut(
                            transition.patterns.handle_at(ordinal as u32),
                        ) = retained;
                    }
                }
            }
        }
        let mut reachable = crate::tables::HandleSet::new();
        for statement in &statements {
            collect_statement_expression_handles(syntax, *statement, &mut reachable);
        }
        if reachable.is_empty() {
            continue;
        }
        let mut reachable = reachable.into_iter().collect::<Vec<_>>();
        if reachable.len() > 1
            && !reachable.is_sorted_by_key(|handle| (handle.generation(), handle.arena_index()))
        {
            reachable.sort_unstable_by_key(|handle| (handle.generation(), handle.arena_index()));
        }
        for expression in reachable.iter().copied() {
            let ExpressionNode::Match(dispatch) = *syntax.expressions.expression(expression) else {
                continue;
            };
            let has_destructure = syntax
                .expressions
                .match_arms(dispatch.arms)
                .iter()
                .any(|arm| {
                    syntax
                        .expressions
                        .match_patterns(arm.patterns)
                        .iter()
                        .any(|pattern| {
                            matches!(
                                pattern,
                                syntax_trees::expression::MatchPattern::Destructure(_)
                            )
                        })
                });
            if !has_destructure {
                continue;
            }
            let expected = syntax
                .expressions
                .match_captures(dispatch)
                .iter()
                .map(|&capture| {
                    active.clear();
                    subject_annotation(
                        syntax,
                        syntax.expressions.match_subject(capture).subject,
                        &local_types,
                        &statements,
                        &mut active,
                    )
                })
                .collect::<Vec<_>>();
            let mut arms = syntax.expressions.match_arms(dispatch.arms).to_vec();
            let mut changed_application = false;
            for arm in &mut arms {
                let arm_has_destructure = syntax
                    .expressions
                    .match_patterns(arm.patterns)
                    .iter()
                    .any(|pattern| {
                        matches!(
                            pattern,
                            syntax_trees::expression::MatchPattern::Destructure(_)
                        )
                    });
                if !arm_has_destructure {
                    continue;
                }
                let mut patterns = syntax.expressions.match_patterns(arm.patterns).to_vec();
                let mut changed = false;
                for (component, &expected) in patterns.iter_mut().zip(&expected) {
                    if let syntax_trees::expression::MatchPattern::Destructure(pattern) = component
                    {
                        let authored = pattern.application_type;
                        relabel_pattern(syntax, instances, selection, expected, pattern);
                        changed |= authored != pattern.application_type;
                    }
                }
                if changed {
                    arm.patterns = syntax.expressions.insert_match_patterns(patterns);
                    changed_application = true;
                }
            }
            if !changed_application {
                continue;
            }
            let arms = syntax.expressions.insert_match_arms(arms);
            syntax.expressions.replace_expression(
                expression,
                ExpressionNode::Match(syntax_trees::expression::TableMatchExpression {
                    arms,
                    ..dispatch
                }),
            );
        }
        let replacements = reachable
            .into_iter()
            .filter_map(|handle| {
                let expression = syntax.expressions.expression(handle);
                let ExpressionNode::Membership(membership) = expression else {
                    return None;
                };
                if !membership.domain_arguments.is_empty() {
                    return None;
                }
                let closed = match syntax.expressions.expression(membership.value) {
                    ExpressionNode::Name {
                        members: subject_path,
                        application: subject_path_application,
                    } if subject_path_application.is_none() => {
                        let [subject] = syntax
                            .expressions
                            .identifier_path_members(subject_path.to_owned())
                        else {
                            return None;
                        };
                        local_types.get(subject.as_str(syntax))?
                    }
                    _ => return None,
                };
                let closed = membership_subject_type(syntax, *closed);
                if !closed.is_valid() {
                    return None;
                }
                let instance = expected_instance(syntax, instances, selection, closed)?;
                let name = constructor_path_name(syntax, membership.domain)?;
                let (owner, case) = selected_constructor(syntax, selection, &name)?;
                if owner != instance.template {
                    return None;
                }
                let case = case?;
                let closed = closed_constructor_carrier(syntax, selection, instance, &name, true)?;
                Some((
                    handle,
                    membership.value,
                    closed,
                    constructor_carrier_span(syntax, membership.domain)?,
                    case,
                ))
            })
            .collect::<Vec<_>>();
        for (handle, value, closed, carrier_span, case) in replacements {
            let domain = closed_sum_path(syntax, closed, carrier_span, case);
            syntax.expressions.replace_expression(
                handle,
                ExpressionNode::Membership(TableMembershipExpression {
                    value,
                    domain,
                    domain_arguments: arena::HandleSpan::empty(),
                }),
            );
        }
    }
}

fn membership_subject_type(
    syntax: &SyntaxTrees,
    mut reference: TypeReferenceHandle,
) -> TypeReferenceHandle {
    for _ in 0..syntax.type_references.type_reference_count() {
        if !reference.is_valid() {
            return reference;
        }
        reference = match syntax.type_references.type_reference(reference) {
            TypeReferenceNode::Reference { referee, .. } => *referee,
            TypeReferenceNode::Constrained { base_type, .. } => *base_type,
            _ => return reference,
        };
    }
    TypeReferenceHandle::default()
}

pub(in crate::declarations::generic_data) fn named_type_name(
    syntax: &SyntaxTrees,
    type_reference: TypeReferenceHandle,
) -> Option<String> {
    let type_reference = match syntax.tables.type_references.type_reference(type_reference) {
        TypeReferenceNode::Constrained { base_type, .. } => *base_type,
        TypeReferenceNode::Named(_) => type_reference,
        _ => return None,
    };
    match syntax.tables.type_references.type_reference(type_reference) {
        TypeReferenceNode::Named(name) => Some(name.as_str(syntax).to_owned()),
        _ => None,
    }
}

pub(in crate::declarations::generic_data) fn closed_sum_path(
    syntax: &mut SyntaxTrees,
    closed: Identifier,
    carrier_span: source_text::SourceSpan,
    case: Identifier,
) -> HandleSpan<Identifier> {
    let mut path = HandleSpan::empty();
    let closed = Identifier::new(closed.as_str(syntax), carrier_span);
    syntax
        .expressions
        .append_identifier_path_member_to_span(&mut path, closed);
    syntax
        .expressions
        .append_identifier_path_member_to_span(&mut path, case);
    path
}

/*
    Read only declared source carriers and completed dispatch-local aliases.
    This supplies type inference, never a value, case fact or access grant.
*/
fn subject_annotation(
    syntax: &SyntaxTrees,
    expression: syntax_trees::expression::ExpressionHandle,
    types: &super::super::SortedMap<String, TypeReferenceHandle>,
    statements: &[syntax_trees::statement::StatementHandle],
    active: &mut Vec<syntax_trees::expression::ExpressionHandle>,
) -> Option<TypeReferenceHandle> {
    if active.contains(&expression) {
        return None;
    }
    active.push(expression);
    let result = match syntax.expressions.expression(expression) {
        ExpressionNode::Name {
            members: path,
            application: path_application,
        } if path_application.is_none() => {
            if let [name] = syntax.expressions.identifier_path_members(*path) {
                if let Some(reference) = types
                    .get(name.as_str(syntax))
                    .filter(|reference| reference.is_valid())
                {
                    Some(membership_subject_type(syntax, *reference))
                } else {
                    statements.iter().find_map(|statement| {
                        let syntax_trees::statement::StatementNode::LocalData(local) =
                            syntax.statements.statement(*statement)
                        else {
                            return None;
                        };
                        (local.role == language_core::LocalBindingRole::DispatchSubject
                            && local.name.as_str(syntax) == name.as_str(syntax))
                        .then(|| {
                            subject_annotation(
                                syntax,
                                local.initial_value,
                                types,
                                statements,
                                active,
                            )
                        })
                        .flatten()
                    })
                }
            } else {
                None
            }
        }
        ExpressionNode::SavedSubject(saved) => subject_annotation(
            syntax,
            syntax.expressions.match_subject(saved.capture).subject,
            types,
            statements,
            active,
        ),
        ExpressionNode::Borrow(borrow) => {
            subject_annotation(syntax, borrow.target, types, statements, active)
        }
        ExpressionNode::StructLiteral(literal) if literal.application_type.is_valid() => {
            Some(membership_subject_type(syntax, literal.application_type))
        }
        _ => None,
    };
    active.pop();
    result
}

fn relabel_pattern(
    syntax: &mut SyntaxTrees,
    instances: &[Instantiation],
    selection: Option<&declaration_selection::ConstantSelection>,
    subject: Option<TypeReferenceHandle>,
    pattern: &mut syntax_trees::expression::TableDestructurePattern,
) {
    let expected = if pattern.application_type.is_valid() {
        pattern.application_type
    } else if let Some(subject) = subject {
        subject
    } else {
        return;
    };
    let head = pattern.head;
    if !head.is_valid() {
        return;
    }
    let ExpressionNode::Name {
        members: path,
        application: path_application,
    } = syntax.expressions.expression(head)
    else {
        return;
    };
    if path_application.is_some() {
        return;
    }
    let original_path = path.to_owned();
    let Some(name) = constructor_path_name(syntax, original_path) else {
        return;
    };
    let Some(instance) = expected_instance(syntax, instances, selection, expected) else {
        return;
    };
    let alias =
        super::alias_constructors::select(syntax, selection, expected, instance, &name, false);
    let (carrier, case, application) = if let Some(alias) = alias {
        (alias.carrier, alias.case, alias.application)
    } else {
        let Some((owner, case)) = selected_constructor(syntax, selection, &name) else {
            return;
        };
        if owner != instance.template {
            return;
        }
        let Some(carrier) =
            closed_constructor_carrier(syntax, selection, instance, &name, case.is_some())
        else {
            return;
        };
        (carrier, case, Default::default())
    };
    let selected = if let Some(case) = case {
        closed_sum_path(
            syntax,
            carrier,
            constructor_carrier_span(syntax, original_path).unwrap_or(name.source_span()),
            case,
        )
    } else {
        let start = syntax.expressions.append_identifier_path_member(carrier);
        HandleSpan::from_parts(start, 1)
    };
    syntax.expressions.replace_expression(
        head,
        ExpressionNode::Name {
            members: selected,
            application: None,
        },
    );
    if !pattern.application_type.is_valid() && application.is_valid() {
        pattern.application_type = application;
    }
}
