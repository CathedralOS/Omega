use crate::expressions::exhaustiveness::closed_boolean_guard;
use crate::lowerer::Lowerer;
use crate::source_resolved as resolved;
use crate::source_state as typed;
use crate::tables::{resolved_statements, statement_table_mut};
use diagnostics::Diagnostic;

use super::arguments::{
    lower_statement_argument_span, lower_statement_expression, lower_statement_path_members,
};

pub(crate) fn lower_transition_statement(
    lowerer: &mut Lowerer,
    transition: &resolved::statement::TableTransition,
    closes_run: bool,
) -> Result<typed::statement::TableTransition, Diagnostic> {
    let patterns = if transition.patterns.is_empty() {
        arena::HandleSpan::empty()
    } else {
        let lowered_patterns = resolved_statements(lowerer.source_trees)
            .transition_patterns(transition.patterns)
            .iter()
            // A whole-subject binding has already become a reference to
            // the saved dispatch value. Its optional guard is on the edge.
            .filter(|pattern| !pattern.pattern.subject_binding.is_valid())
            .map(|pattern| {
                crate::expressions::expression::table::lowerer::ExpressionTableLowerer::for_body(
                    lowerer,
                )
                .lower_transition_pattern(*pattern)
            })
            .collect::<Result<Vec<_>, _>>()?;
        if lowered_patterns.is_empty() {
            arena::HandleSpan::empty()
        } else {
            statement_table_mut(&mut lowerer.typed_trees)
                .insert_transition_patterns(lowered_patterns)
        }
    };
    let proof_selectors = if transition.proof_selectors.is_empty() {
        arena::HandleSpan::empty()
    } else {
        statement_table_mut(&mut lowerer.typed_trees).insert_outcome_proof_selectors(
            resolved_statements(lowerer.source_trees)
                .outcome_proof_selectors(transition.proof_selectors)
                .iter()
                .map(|selector| typed::statement::OutcomeProofSelector {
                    output_field: crate::lowerer::name::lower_name(&selector.output_field),
                    binding: crate::lowerer::name::lower_name(&selector.binding),
                }),
        )
    };
    Ok(typed::statement::TableTransition {
        patterns,
        has_row_guard: transition.has_row_guard,
        subject_count: transition.subject_count,
        ends_dispatch: transition.ends_dispatch,
        target: lower_transition_target(lowerer, transition.target)?,
        continuation: transition
            .continuation
            .is_valid()
            .then(|| lower_transition_target(lowerer, transition.continuation))
            .transpose()?
            .unwrap_or_else(typed::statement::TransitionTargetHandle::invalid),
        guard: lower_transition_guard(
            lowerer,
            &transition.guard,
            closes_run && !transition.continuation.is_valid(),
        )?,
        proof_selectors,
        exit: match transition.exit {
            resolved::statement::TransitionExit::Ordinary => {
                typed::statement::TransitionExit::Ordinary
            }
            resolved::statement::TransitionExit::Crash(cause) => {
                typed::statement::TransitionExit::Crash(match cause {
                    resolved::signature::CrashCause::Trap => typed::signature::CrashCause::Trap,
                    resolved::signature::CrashCause::Abort => typed::signature::CrashCause::Abort,
                })
            }
        },
        source_span: transition.source_span,
    })
}

fn lower_transition_guard(
    lowerer: &mut Lowerer,
    guard: &resolved::statement::TransitionGuardNode,
    closes_run: bool,
) -> Result<typed::statement::TransitionGuardNode, Diagnostic> {
    match guard {
        resolved::statement::TransitionGuardNode::Always => {
            Ok(typed::statement::TransitionGuardNode::Always)
        }
        resolved::statement::TransitionGuardNode::When(expression)
            if closes_run
                && closed_boolean_guard(lowerer.source_trees, *expression) == Some(true) =>
        {
            Ok(typed::statement::TransitionGuardNode::Always)
        }
        resolved::statement::TransitionGuardNode::When(expression) => {
            Ok(typed::statement::TransitionGuardNode::When(
                lower_statement_expression(lowerer, *expression)?,
            ))
        }
    }
}

fn lower_transition_target(
    lowerer: &mut Lowerer,
    target: resolved::statement::TransitionTargetHandle,
) -> Result<typed::statement::TransitionTargetHandle, Diagnostic> {
    let target = match resolved_statements(lowerer.source_trees).transition_target(target) {
        resolved::statement::TransitionTargetNode::Named {
            path,
            arguments,
            evidence_arguments,
            source_span,
            authored_call_selection,
            operational_acknowledgement,
        } => {
            let lowered_arguments = lower_statement_argument_span(lowerer, *arguments)?;
            let lowered_evidence = if evidence_arguments.is_empty() {
                Box::default()
            } else {
                evidence_arguments
                    .iter()
                    .map(crate::lowerer::name::lower_name)
                    .collect::<Vec<_>>()
                    .into_boxed_slice()
            };

            typed::statement::TransitionTargetNode::Named {
                static_machine_parameter: symbols::SymbolHandle::invalid(),
                path: typed::statement::TableNamePath {
                    unresolved_name: path.unresolved_name,
                    receiver_symbol: path.receiver_symbol,
                    members: lower_statement_path_members(lowerer, path.members),
                    head_symbol: path.head_symbol,
                    symbol: path.symbol,
                },
                arguments: lowered_arguments,
                evidence_arguments: lowered_evidence,
                source_span: *source_span,
                authored_call_selection: *authored_call_selection,
                operational_acknowledgement: *operational_acknowledgement,
            }
        }
        resolved::statement::TransitionTargetNode::Value(expression) => {
            typed::statement::TransitionTargetNode::Value(lower_statement_expression(
                lowerer,
                *expression,
            )?)
        }
        resolved::statement::TransitionTargetNode::Terminal => {
            typed::statement::TransitionTargetNode::Terminal
        }
    };

    Ok(statement_table_mut(&mut lowerer.typed_trees).insert_transition_target(target))
}
