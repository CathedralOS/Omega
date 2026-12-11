use super::{TypeIdentityContext, atom, bare, compound, normalize_index_expression};
use crate::source_state::TypedTrees;
use crate::source_state::expression::{
    ExpressionHandle, MatchFieldAction, MatchPattern, TableMatchExpression, TableSavedSubject,
};
use application_identity::type_identity::vocabulary::FieldActionForm;
use application_identity::type_identity::vocabulary::IndexForm;
use application_identity::type_identity::vocabulary::Label;
use application_identity::type_identity::vocabulary::PatternForm;

fn unavailable(context: &TypeIdentityContext<'_>) -> String {
    if let Some(invalid) = context.invalid_index_argument {
        invalid.set(true);
    }
    if let Some(invalid) = context.invalid_application {
        invalid.set(true);
    }
    if let Some(invalid) = context.missing_exact_nominal_owner {
        invalid.set(true);
    }
    bare(IndexForm::UnboundMatchSubject)
}

pub(crate) fn normalize_match(
    program: &TypedTrees,
    expression: ExpressionHandle,
    dispatch: &TableMatchExpression,
    context: &TypeIdentityContext<'_>,
) -> String {
    let table = &program.expression_table;
    let captures = table.match_captures(*dispatch);
    if captures.is_empty() {
        return unavailable(context);
    }
    let mut scope = Vec::with_capacity(context.match_subjects.len() + captures.len());
    scope.extend_from_slice(context.match_subjects);
    let subjects = if let &[capture] = captures {
        if !table.contains_value_capture(capture) || scope.contains(&capture) {
            return unavailable(context);
        }
        let completed = table.value_capture(capture);
        if completed.definition != expression || !table.expression_is_valid(completed.subject) {
            return unavailable(context);
        }
        let subject = normalize_index_expression(program, completed.subject, context);
        scope.push(capture);
        subject
    } else {
        let mut values = Vec::with_capacity(captures.len());
        for &capture in captures {
            if !table.contains_value_capture(capture) || scope.contains(&capture) {
                return unavailable(context);
            }
            let completed = table.value_capture(capture);
            if completed.definition != expression || !table.expression_is_valid(completed.subject) {
                return unavailable(context);
            }
            values.push(normalize_index_expression(
                program,
                completed.subject,
                context,
            ));
            scope.push(capture);
        }
        compound(Label::Subjects, values)
    };
    let nested = TypeIdentityContext {
        match_subjects: &scope,
        ..*context
    };
    let rows = table.match_arms(dispatch.arms).iter().map(|arm| {
        let components = table.match_patterns(arm.patterns);
        if !components.is_empty() && components.len() != captures.len() {
            return unavailable(&nested);
        }
        let mut guard = arm.guard;
        let pattern = match components {
            [] => bare(PatternForm::Wildcard),
            [MatchPattern::Destructure(pattern)]
                if guard.is_valid() && !pattern.guard.is_valid() =>
            {
                // Keep the identity of existing single-subject destructuring arms.
                let mut pattern = *pattern;
                pattern.guard = guard;
                guard = ExpressionHandle::invalid();
                normalize_pattern(program, MatchPattern::Destructure(pattern), &nested)
            }
            [one] => normalize_pattern(program, *one, &nested),
            many => compound(
                PatternForm::Components,
                many.iter()
                    .map(|&pattern| normalize_pattern(program, pattern, &nested)),
            ),
        };
        let pattern = if guard.is_valid() {
            compound(
                PatternForm::Guarded,
                [pattern, normalize_index_expression(program, guard, &nested)],
            )
        } else {
            pattern
        };
        compound(
            Label::Arm,
            [
                pattern,
                normalize_index_expression(program, arm.value, &nested),
            ],
        )
    });
    compound(IndexForm::Match, std::iter::once(subjects).chain(rows))
}

fn normalize_pattern(
    program: &TypedTrees,
    component: MatchPattern,
    context: &TypeIdentityContext<'_>,
) -> String {
    let table = &program.expression_table;
    match component {
        MatchPattern::Value(value) => normalize_index_expression(program, value, context),
        MatchPattern::Wildcard => bare(PatternForm::Wildcard),
        MatchPattern::Destructure(pattern) => {
            let fields = table.match_fields(pattern.fields).iter().map(|field| {
                let action = match &field.action {
                    MatchFieldAction::Bind(_) => bare(
                        if field.component == language_core::PatternComponent::Case {
                            FieldActionForm::BindCase
                        } else {
                            FieldActionForm::Bind
                        },
                    ),
                    MatchFieldAction::Equal(value) => compound(
                        FieldActionForm::Equal,
                        [normalize_index_expression(program, *value, context)],
                    ),
                    MatchFieldAction::Waive => bare(
                        if field.component == language_core::PatternComponent::Case {
                            FieldActionForm::WaiveCase
                        } else {
                            FieldActionForm::Waive
                        },
                    ),
                };
                compound(
                    Label::Field,
                    [
                        atom(
                            Label::Name,
                            &context.name(program, field.field_symbol, field.member.as_str()),
                        ),
                        action,
                    ],
                )
            });
            let selectors = table
                .match_proof_selectors(pattern.proof_selectors)
                .iter()
                .enumerate()
                .map(|(ordinal, selector)| {
                    compound(
                        Label::ProofSelector,
                        [
                            atom(Label::Field, selector.output_field.as_str()),
                            atom(Label::Binding, &ordinal.to_string()),
                        ],
                    )
                });
            compound(
                PatternForm::Destructure,
                [
                    normalize_index_expression(program, pattern.head, context),
                    compound(Label::Fields, fields),
                    atom(Label::Rest, if pattern.has_rest { "yes" } else { "no" }),
                    if pattern.guard.is_valid() {
                        normalize_index_expression(program, pattern.guard, context)
                    } else {
                        bare(Label::NoGuard)
                    },
                    compound(Label::ProofSelectors, selectors),
                ],
            )
        }
    }
}

pub(crate) fn normalize_saved_subject(
    program: &TypedTrees,
    saved: &TableSavedSubject,
    context: &TypeIdentityContext<'_>,
) -> String {
    let table = &program.expression_table;
    if !table.contains_value_capture(saved.capture)
        || (saved.pattern_head.is_valid() && !table.expression_is_valid(saved.pattern_head))
    {
        return unavailable(context);
    }
    let Some(depth) = context
        .match_subjects
        .iter()
        .rev()
        .position(|capture| *capture == saved.capture)
    else {
        return unavailable(context);
    };
    if !saved.pattern_head.is_valid() {
        return if saved.component == language_core::PatternComponent::Fields {
            compound(
                IndexForm::SavedSubject,
                [atom(Label::Depth, &depth.to_string())],
            )
        } else {
            unavailable(context)
        };
    }
    let identity = compound(
        IndexForm::SavedSubject,
        [
            atom(Label::Depth, &depth.to_string()),
            normalize_index_expression(program, saved.pattern_head, context),
        ],
    );
    if saved.component == language_core::PatternComponent::Case {
        compound(IndexForm::CaseComponent, [identity])
    } else {
        identity
    }
}
