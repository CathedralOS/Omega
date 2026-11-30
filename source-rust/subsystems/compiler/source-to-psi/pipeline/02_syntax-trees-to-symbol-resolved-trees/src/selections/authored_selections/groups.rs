//! Group authored expression selection candidates across compiler-rewritten
//! copies and attach resolved or late-bound occurrences to each expression.

use super::candidates::{
    SortedExpressionHandles, contract_clause_expression_handles, expression_candidates,
    record_diagnostic,
};
use super::statements::existing_occurrence;
use super::{
    CandidateGroup, CandidateTarget, OperatorQuestion, StaticArgumentStep, original_call_target,
    reconcile_copy_targets,
};
use crate::declaration_selection::{
    AuthoredDeclarationSelectionExposure as Exposure, AuthoredDeclarationSelectionKind as Kind,
    ResolvedAuthoredCallBinding,
};
use crate::names::type_predicates::type_operand_nodes;
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_resolved::expression::{ExpressionHandle, ExpressionNode};
use crate::source_selections::AuthoredDeclarationSelectionOccurrenceId;
use crate::tables::body_expressions;
use arena::HandleKeyMap as HashMap;
use diagnostics::Diagnostic;

/*
    Mint the initializer's own constructor/field occurrences before substitution.
    A live use later carries these declaration-side occurrences alongside its
    separate constant selection, without inventing consumer-side constructor use.
*/
pub(crate) fn finalize_constant_expression_selections(
    program: &mut SymbolResolvedTrees,
    initializers: impl IntoIterator<Item = ExpressionHandle>,
) -> Result<(), Diagnostic> {
    let expressions = initializers
        .into_iter()
        .filter_map(|expression| {
            body_expressions(program)
                .authored_expression_exposure(expression)
                .map(|exposure| (expression, exposure))
        })
        .collect();
    finalize_expression_groups(program, expressions, ExpressionOrigin::Authored, 0)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ExpressionOrigin {
    Authored,
    AliasExpansion,
}

/// Expressions projected from an alias reuse its original selections. The
/// copied call has no public or private exposure of its own.
pub(super) fn attach_projected_alias_calls(
    program: &mut SymbolResolvedTrees,
    projected: &[ExpressionHandle],
    first_signature_contract: usize,
) -> Result<(), Diagnostic> {
    let table = body_expressions(program);
    let mut expressions = Vec::new();
    for &expression in projected {
        let ExpressionNode::Call(call) = table.expression(expression) else {
            continue;
        };
        if call.target_symbol.is_valid()
            && let Some(source) = existing_occurrence(
                program,
                call.target.source_span(),
                Kind::Call,
                None,
                table.compiler_selection_partition(expression),
                CandidateTarget::Resolved(call.target_symbol),
            )?
            && source.target().as_resolved().is_some()
        {
            expressions.push((expression, source.exposure()));
        }
    }
    if expressions.is_empty() {
        return Ok(());
    }
    finalize_expression_groups(
        program,
        expressions,
        ExpressionOrigin::AliasExpansion,
        first_signature_contract,
    )
}

pub(super) fn finalize_expression_groups(
    program: &mut SymbolResolvedTrees,
    authored_expressions: Vec<(ExpressionHandle, Exposure)>,
    origin: ExpressionOrigin,
    first_signature_contract: usize,
) -> Result<(), Diagnostic> {
    if authored_expressions.is_empty() {
        return Ok(());
    }
    let contract_clause_expressions =
        contract_clause_expression_handles(program, first_signature_contract);
    let mut operand_nodes = Vec::new();
    for &(expression, _) in &authored_expressions {
        if crate::names::type_predicates::is_type_predicate(program, expression)
            && let ExpressionNode::Binary(binary) =
                program.tables.bodies.expressions.expression(expression)
        {
            type_operand_nodes(program, binary.left, &mut operand_nodes);
            type_operand_nodes(program, binary.right, &mut operand_nodes);
        }
    }
    let type_operands = SortedExpressionHandles::from_handles(operand_nodes);
    let mut groups: Vec<CandidateGroup> = Vec::new();
    let mut group_index: HashMap<_, usize> = HashMap::default();
    for (expression, exposure) in authored_expressions {
        let compiler_partition = body_expressions(program).compiler_selection_partition(expression);
        for candidate in expression_candidates(
            program,
            expression,
            &type_operands,
            &contract_clause_expressions,
        )? {
            if origin == ExpressionOrigin::AliasExpansion {
                let source = body_expressions(program).source_span(expression);
                if !matches!(candidate.target, CandidateTarget::Resolved(_))
                    || source.source_id != candidate.source_span.source_id
                    || source.span.start > candidate.source_span.span.start
                    || source.span.end < candidate.source_span.span.end
                {
                    continue;
                }
            }
            let top_level_static_argument_position = match candidate.argument_path.as_deref() {
                Some([StaticArgumentStep::Argument(position)])
                    if matches!(
                        program.tables.bodies.expressions.expression(expression),
                        ExpressionNode::Call(_)
                    ) =>
                {
                    Some(*position)
                }
                _ => None,
            };
            let key = (
                candidate.source_span,
                exposure,
                candidate.kind,
                compiler_partition,
                (candidate.kind == Kind::Operator)
                    .then(|| {
                        OperatorQuestion::of(
                            body_expressions(program).expression(candidate.expression),
                        )
                    })
                    .flatten(),
            );
            if let Some(group) = group_index.get(&key).map(|&index| &mut groups[index]) {
                if group.top_level_static_argument_position != top_level_static_argument_position {
                    return Err(Diagnostic::error("compiler-derived copies of a static operand disagree on its authored call position")
                        .with_source_span(candidate.source_span));
                }
                group.target = reconcile_copy_targets(
                    program,
                    candidate.source_span,
                    candidate.kind,
                    group.target,
                    candidate.target,
                )?;
                if !group.expressions.contains(&candidate.expression) {
                    group.expressions.push(candidate.expression);
                }
                if let Some(path) = &candidate.argument_path
                    && !group
                        .arguments
                        .contains(&(candidate.expression, path.clone()))
                {
                    group.arguments.push((candidate.expression, path.clone()));
                }
            } else {
                group_index.insert(key, groups.len());
                groups.push(CandidateGroup {
                    source_span: candidate.source_span,
                    exposure,
                    kind: candidate.kind,
                    compiler_partition,
                    target: candidate.target,
                    expressions: vec![candidate.expression],
                    arguments: candidate
                        .argument_path
                        .map(|path| vec![(candidate.expression, path)])
                        .unwrap_or_default(),
                    top_level_static_argument_position,
                });
            }
        }
    }

    for group in groups {
        let retained = if origin == ExpressionOrigin::AliasExpansion || group.kind == Kind::Call {
            existing_occurrence(
                program,
                group.source_span,
                group.kind,
                Some(group.exposure),
                group.compiler_partition,
                group.target,
            )?
        } else {
            None
        };
        let occurrence = if let Some(row) = retained {
            if origin == ExpressionOrigin::AliasExpansion {
                if row.target().as_resolved().is_none() {
                    continue;
                }
                if row.top_level_static_argument_position()
                    != group.top_level_static_argument_position
                {
                    return Err(Diagnostic::error(
                        "an alias expansion changed the position of an authored static operand",
                    )
                    .with_source_span(group.source_span));
                }
            }
            row.occurrence_id()
        } else if origin == ExpressionOrigin::AliasExpansion {
            continue;
        } else {
            match group.target {
                CandidateTarget::Resolved(symbol) => program
                    .record_resolved_authored_declaration_selection_in_partition(
                        group.source_span,
                        group.exposure,
                        group.kind,
                        group.compiler_partition,
                        symbol,
                    ),
                CandidateTarget::LateBound(binding) => program
                    .record_late_bound_authored_declaration_selection_in_partition(
                        group.source_span,
                        group.exposure,
                        group.kind,
                        group.compiler_partition,
                        binding,
                    ),
            }
            .map_err(record_diagnostic)?
        };
        if let Some(position) = group.top_level_static_argument_position {
            program
                .retain_top_level_static_argument_position(occurrence, position)
                .map_err(|error| {
                    Diagnostic::error(format!(
                        "failed to retain static operand position: {error:?}"
                    ))
                    .with_source_span(group.source_span)
                })?;
        }
        let group_call_target = if group.kind == Kind::Call {
            program
                .authored_declaration_selections()
                .get(occurrence)
                .ok_or_else(|| Diagnostic::error("reconciled call group lost its occurrence"))?
                .target()
                .as_resolved()
                .map(|selected| selected.selected_symbol())
        } else {
            None
        };
        for (expression, path) in group.arguments {
            attach_expression_static_argument(program, expression, &path, occurrence)?;
        }
        for expression in group.expressions {
            program
                .tables
                .bodies
                .expressions
                .attach_authored_selection_occurrences(expression, [occurrence]);
            if group.kind == Kind::Call {
                if let (Some(selected), ExpressionNode::Call(call)) = (
                    group_call_target,
                    program.tables.bodies.expressions.expression_mut(expression),
                ) && !call.target_symbol.is_valid()
                {
                    call.target_symbol = selected;
                }
                let original = original_call_target(program, expression)?;
                if let (Some(original), ExpressionNode::Call(call)) = (
                    original,
                    program.tables.bodies.expressions.expression_mut(expression),
                ) {
                    call.authored_call_binding = Some(ResolvedAuthoredCallBinding {
                        selected: call.target_symbol,
                        original,
                    });
                }
            }
        }
    }

    Ok(())
}

pub(super) fn attach_static_argument(
    table: &mut crate::source_resolved::expression::ExpressionTable,
    argument: &mut crate::source_resolved::expression::StaticMachineArgument,
    path: &[StaticArgumentStep],
    occurrence: AuthoredDeclarationSelectionOccurrenceId,
) -> Result<(), Diagnostic> {
    let Some((step, tail)) = path.split_first() else {
        argument.authored_selection = Some(occurrence);
        argument.authored_selection_target = argument.symbol.is_valid().then_some(argument.symbol);
        return Ok(());
    };
    let application = argument
        .application
        .as_mut()
        .ok_or_else(|| Diagnostic::error("static input address lost its application"))?;
    match step {
        StaticArgumentStep::Argument(position) => {
            let child = application
                .arguments
                .get_mut(*position)
                .ok_or_else(|| Diagnostic::error("static input address lost its argument"))?;
            attach_static_argument(table, child, tail, occurrence)
        }
        StaticArgumentStep::Member => {
            let mut child = table
                .static_member(application.member)
                .ok_or_else(|| Diagnostic::error("static input address lost its member"))?
                .clone();
            attach_static_argument(table, &mut child, tail, occurrence)?;
            *table.static_member_mut(application.member).ok_or_else(|| {
                Diagnostic::error("static input member changed during attachment")
            })? = child;
            Ok(())
        }
    }
}

fn attach_expression_static_argument(
    program: &mut SymbolResolvedTrees,
    expression: ExpressionHandle,
    path: &[StaticArgumentStep],
    occurrence: AuthoredDeclarationSelectionOccurrenceId,
) -> Result<(), Diagnostic> {
    let Some((StaticArgumentStep::Argument(position), tail)) = path.split_first() else {
        return Err(Diagnostic::error(
            "static input has no original argument address",
        ));
    };
    let table = &mut program.tables.bodies.expressions;
    match table.expression(expression).clone() {
        ExpressionNode::Call(mut call) => {
            let argument = call
                .machine_arguments
                .get_mut(*position)
                .ok_or_else(|| Diagnostic::error("static call lost its addressed argument"))?;
            attach_static_argument(table, argument, tail, occurrence)?;
            *table.expression_mut(expression) = ExpressionNode::Call(call);
        }
        ExpressionNode::Name(name) if *position == 0 => {
            let mut argument = table
                .static_member(name.static_application)
                .ok_or_else(|| Diagnostic::error("static name lost its exact application"))?
                .clone();
            attach_static_argument(table, &mut argument, tail, occurrence)?;
            *table
                .static_member_mut(name.static_application)
                .ok_or_else(|| {
                    Diagnostic::error("static name application changed during attachment")
                })? = argument;
        }
        _ => {
            return Err(Diagnostic::error(
                "static input address has no call or applied name owner",
            ));
        }
    }
    Ok(())
}
