/*
Entry points for typing one expression from a resolved expression table.

Each entry builds an `ExpressionTableLowerer` (in `table`) and lowers one
expression handle and its operands into the typed trees. They differ in
their inputs:

- `lower_expression_handle` reads the package's body expression table
  through the `Lowerer` and carries its current equality scope, so `==`
  can find an operand's data type. Declaration and statement lowering use
  it.
- `lower_expression_handle_from_table` and
  `lower_expression_handle_from_table_with_symbol_substitution` take any
  expression table, with or without the resolved program; the second can
  substitute one resolved binder with a typed expression. Type references and
  constraints use them.
- `lower_expression_handle_from_table_in_fact_position` lowers a proof
  fact with its proposition-placement diagnostics. Comparisons keep their
  selected executable meaning in this context too.

`lower_static_machine_argument` lowers a static machine argument with its
type reference and nested application arguments; machine, trait and call
lowering use it, and so does `table`.

Children: `table` holds the expression-table lowerer; `domain_membership`,
`name_paths` and `operators` lower membership tests, name paths and binary
operators for it.
*/

use crate::declaration_selection::AuthoredDeclarationSelectionExposure as SelectionExposure;
use crate::lowerer::Lowerer;
use crate::source_resolved as resolved;
use crate::source_state as typed;
use crate::tables::resolved_expressions;
use diagnostics::Diagnostic;

pub(crate) mod domain_membership;
pub(crate) mod name_paths;
pub(crate) mod native_code_layout;
pub(crate) mod operators;
#[path = "table/table.rs"]
pub(crate) mod table;
pub(crate) use table::declared_receiver_method_target;

/// Lowers an expression a machine body evaluates. Only these may use a
/// suffixed policy operator.
pub(crate) fn lower_executable_expression_handle(
    lowerer: &mut Lowerer,
    expression: resolved::expression::ExpressionHandle,
) -> Result<typed::expression::ExpressionHandle, Diagnostic> {
    table::lowerer::ExpressionTableLowerer::for_body(lowerer).lower(expression)
}

pub(crate) fn lower_expression_handle(
    lowerer: &mut Lowerer,
    expression: resolved::expression::ExpressionHandle,
) -> Result<typed::expression::ExpressionHandle, Diagnostic> {
    let Lowerer {
        typed_trees,
        source_trees,
        source_owner,
        admits_contract_policy_operators,
        ..
    } = lowerer;
    let source = &source_trees.tables.bodies.expressions;
    table::lower_scoped_expression(
        source_trees,
        source,
        typed_trees,
        expression,
        *source_owner,
        *admits_contract_policy_operators,
    )
}

pub(crate) fn lower_expression_handle_from_table_with_symbol_substitution(
    program: Option<&resolved::SymbolResolvedTrees>,
    source: &resolved::expression::ExpressionTable,
    target: &mut typed::TypedTrees,
    expression: resolved::expression::ExpressionHandle,
    symbol_substitution: Option<(symbols::SymbolHandle, typed::expression::ExpressionHandle)>,
) -> Result<typed::expression::ExpressionHandle, Diagnostic> {
    table::lower_expression_handle_from_table_with_symbol_substitution(
        program,
        source,
        target,
        expression,
        symbol_substitution,
    )
}

/// Lower an expression in proof-fact position. Erased propositions retain
/// their placement checks; comparisons use the ordinary selection rules.
pub(crate) fn lower_expression_handle_from_table_in_fact_position(
    program: &resolved::SymbolResolvedTrees,
    source: &resolved::expression::ExpressionTable,
    target: &mut typed::TypedTrees,
    expression: resolved::expression::ExpressionHandle,
) -> Result<typed::expression::ExpressionHandle, Diagnostic> {
    table::lower_expression_handle_from_table_in_fact_position(program, source, target, expression)
}

pub(crate) fn lower_static_machine_argument(
    program: Option<&resolved::SymbolResolvedTrees>,
    target: &mut typed::TypedTrees,
    exposure: Option<SelectionExposure>,
    argument: &resolved::expression::StaticMachineArgument,
) -> Result<typed::expression::StaticMachineArgument, Diagnostic> {
    lower_static_machine_argument_with_occurrences(program, target, exposure, argument, &[])
}

// The conformance owns the applied trait arguments. The selected machine
// remains an ordinary declaration, so only its projected uses get a route.
fn projected_requirement_binding(
    target: &typed::TypedTrees,
    argument: &resolved::expression::StaticMachineArgument,
) -> Result<Option<Box<typed::callable_values::ExplicitRequirementBinding>>, Diagnostic> {
    let Some(projection) = argument.projected_requirement.as_deref() else {
        return Ok(None);
    };
    let lost = || {
        Diagnostic::error("static callback lost its selected conformance row")
            .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
    };
    let conformance = target
        .conformance_by_symbol(projection.conformance)
        .ok_or_else(lost)?;
    let row = conformance
        .rows
        .iter()
        .find(|row| row.requirement == projection.requirement)
        .filter(|row| !row.source.owns_realization() && row.realization_state == argument.symbol)
        .ok_or_else(lost)?;
    let trait_arguments = target
        .type_reference_table
        .type_reference_handles(conformance.arguments)
        .to_vec();
    Ok(Some(Box::new(
        typed::callable_values::ExplicitRequirementBinding {
            trait_symbol: conformance.trait_symbol,
            declaring_trait_symbol: row.declaring_trait,
            requirement_symbol: row.requirement,
            trait_arguments,
        },
    )))
}

pub(crate) fn lower_static_machine_argument_with_occurrences(
    program: Option<&resolved::SymbolResolvedTrees>,
    target: &mut typed::TypedTrees,
    exposure: Option<SelectionExposure>,
    argument: &resolved::expression::StaticMachineArgument,
    occurrences: &[crate::source_selections::AuthoredDeclarationSelectionOccurrenceId],
) -> Result<typed::expression::StaticMachineArgument, Diagnostic> {
    let authored_selection =
        static_machine_argument_selection(target, exposure, argument, occurrences)?;
    let type_reference = if argument.type_reference.is_valid() {
        let program = program.ok_or_else(|| {
            Diagnostic::error("structural static type argument requires its resolved program")
                .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
        })?;
        crate::types::type_reference::lower_type_reference_into_trees_with_exposure(
            program,
            target,
            program.child_type_reference(argument.type_reference),
            exposure,
        )?
    } else {
        typed::types::TypeReferenceHandle::invalid()
    };
    let mut selected = typed::expression::StaticMachineArgument {
        authored_machine_application: Default::default(),
        authored_selection,
        type_reference,
        path: if argument.path.is_empty() {
            Box::default()
        } else {
            argument
                .path
                .iter()
                .map(crate::lowerer::name::lower_name)
                .collect::<Vec<_>>()
                .into_boxed_slice()
        },
        application: argument
            .application
            .as_ref()
            .map(|application| {
                Ok::<_, Diagnostic>(Box::new(typed::expression::StaticSymbolApplication {
                    member: if application.member.is_valid() {
                        let owner = program.ok_or_else(|| {
                            Diagnostic::error(
                                "qualified static member requires its resolved source program",
                            )
                            .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
                        })?;
                        let source = resolved_expressions(owner)
                            .static_member(application.member)
                            .ok_or_else(|| {
                                Diagnostic::error(
                                    "qualified static member has no owning resolved record",
                                )
                                .with_refusal_kind(
                                    diagnostics::TypingRefusalKind::TypingStateDefect,
                                )
                            })?;
                        let member = lower_static_machine_argument_with_occurrences(
                            program,
                            target,
                            exposure,
                            source,
                            occurrences,
                        )?;
                        target.expression_table.insert_static_member(member)
                    } else {
                        arena::Handle::invalid()
                    },
                    lifetime_arguments: if application.lifetime_arguments.is_empty() {
                        Box::default()
                    } else {
                        application
                            .lifetime_arguments
                            .iter()
                            .map(crate::lowerer::name::lower_name)
                            .collect::<Vec<_>>()
                            .into_boxed_slice()
                    },
                    arguments: if application.arguments.is_empty() {
                        Box::default()
                    } else {
                        application
                            .arguments
                            .iter()
                            .map(|argument| {
                                lower_static_machine_argument_with_occurrences(
                                    program,
                                    target,
                                    exposure,
                                    argument,
                                    occurrences,
                                )
                            })
                            .collect::<Result<Vec<_>, Diagnostic>>()?
                            .into_boxed_slice()
                    },
                }))
            })
            .transpose()?,
        const_literal: argument.const_literal.clone(),
        evidence_projection: argument.evidence_projection.as_ref().map(|projection| {
            typed::expression::EvidenceProjection {
                term: crate::lowerer::name::lower_name(&projection.term),
                member: crate::lowerer::name::lower_name(&projection.member),
                term_symbol: projection.term_symbol,
            }
        }),
        requirement_binding: projected_requirement_binding(target, argument)?,
        symbol: argument.symbol,
    };
    if selected.type_reference.is_valid()
        && let typed::types::TypeReferenceNode::ConstExpression(expression) = target
            .type_reference_table
            .type_reference(selected.type_reference)
        && target.expression_table.expression_is_valid(*expression)
        && let typed::expression::ExpressionNode::MachineValue(bound) =
            target.expression_table.expression(*expression)
        && bound.requirement_binding.is_some()
    {
        let mut unwrapped = bound.selected.clone();
        unwrapped.requirement_binding = bound.requirement_binding.clone();
        unwrapped.authored_machine_application = bound.application;
        unwrapped.type_reference = typed::types::TypeReferenceHandle::invalid();
        unwrapped.authored_selection = static_argument_selection_at_span(
            target,
            exposure,
            target.expression_table.source_span(*expression),
            argument.authored_selection,
            argument.authored_selection_target,
            unwrapped.symbol,
            occurrences,
        )?;
        return Ok(unwrapped);
    }
    if selected.symbol.is_valid() {
        let mut captured =
            crate::signatures::lexical_context::captured_arguments(program, selected.symbol);
        if !captured.is_empty() {
            let application = selected.application.get_or_insert_with(|| {
                Box::new(typed::expression::StaticSymbolApplication {
                    member: arena::Handle::invalid(),
                    lifetime_arguments: Box::default(),
                    arguments: Box::default(),
                })
            });
            captured.extend(std::mem::take(&mut application.arguments));
            application.arguments = captured.into_boxed_slice();
        }
    }
    // Keep the applied type on the operand so every receiving binder reads the same reference.
    if !selected.type_reference.is_valid()
        && selected
            .application
            .as_ref()
            .is_some_and(|application| !application.member.is_valid())
        && selected.symbol.is_valid()
        && (target.symbols.get(selected.symbol).kind == symbols::SymbolKind::Data
            || target.symbols.integer_family(selected.symbol).is_some())
    {
        let type_reference = target
            .static_operand_type_reference(&selected)
            .map_err(|reason| {
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
            })?;
        selected = typed::expression::StaticMachineArgument {
            type_reference,
            ..typed::expression::StaticMachineArgument::default()
        };
    }
    if selected.type_reference.is_valid()
        && (target
            .static_const_literal_from_type_reference(selected.type_reference)
            .is_some()
            || matches!(target.type_reference_table.type_reference(selected.type_reference), typed::types::TypeReferenceNode::Named { symbol, .. } if !symbol.is_valid()))
    {
        selected = target
            .static_operand_from_type_reference(selected.type_reference)
            .map_err(|reason| {
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
            })?;
    }
    Ok(selected)
}

fn static_machine_argument_selection(
    target: &typed::TypedTrees,
    exposure: Option<SelectionExposure>,
    argument: &resolved::expression::StaticMachineArgument,
    occurrences: &[crate::source_selections::AuthoredDeclarationSelectionOccurrenceId],
) -> Result<Option<crate::source_selections::AuthoredDeclarationSelectionOccurrenceId>, Diagnostic>
{
    if !argument.symbol.is_valid()
        || !matches!(
            target.symbols.get(argument.symbol).kind,
            symbols::SymbolKind::Machine
                | symbols::SymbolKind::State
                | symbols::SymbolKind::Const
                | symbols::SymbolKind::Conformance
        )
    {
        return Ok(None);
    }
    let Some((first, last)) = argument.path.first().zip(argument.path.last()) else {
        return Ok(None);
    };
    if !first.is_source_backed() || !last.is_source_backed() {
        return Ok(None);
    }
    let first = first.source_span();
    let last = last.source_span();
    if first.source_id != last.source_id || first.span.start >= last.span.end {
        return Err(
            Diagnostic::error("internal compiler error: static machine argument does not map to a single source occurrence")
                .with_refusal_kind(diagnostics::TypingRefusalKind::AuthoredSelectionCustodyInvalid),
        );
    }
    let span = source_text::SourceSpan::new(
        first.source_id,
        source_text::Span::new(first.span.start, last.span.end),
    );
    static_argument_selection_at_span(
        target,
        exposure,
        span,
        argument.authored_selection,
        argument.authored_selection_target,
        argument.symbol,
        occurrences,
    )
}

fn static_argument_selection_at_span(
    target: &typed::TypedTrees,
    exposure: Option<SelectionExposure>,
    span: source_text::SourceSpan,
    authored_selection: Option<crate::source_selections::AuthoredDeclarationSelectionOccurrenceId>,
    authored_selection_target: Option<symbols::SymbolHandle>,
    target_symbol: symbols::SymbolHandle,
    occurrences: &[crate::source_selections::AuthoredDeclarationSelectionOccurrenceId],
) -> Result<Option<crate::source_selections::AuthoredDeclarationSelectionOccurrenceId>, Diagnostic>
{
    use crate::declaration_selection::AuthoredDeclarationSelectionKind as Kind;
    if span.span.start >= span.span.end {
        return Ok(None);
    }
    let expected_kind =
        if target.symbols.get(target_symbol).kind == symbols::SymbolKind::Conformance {
            Kind::Conformance
        } else {
            Kind::StaticArgument
        };
    let ledger = target.authored_declaration_selections();
    let Some(exposure) = exposure else {
        // A projection has no independent visibility. Only the exact row on
        // both its resolved call and its operand can cross this boundary.
        return Ok(authored_selection.filter(|occurrence| {
            occurrences.contains(occurrence)
                && authored_selection_target == Some(target_symbol)
                && ledger.get(*occurrence).is_some_and(|selection| {
                    selection.source_span() == span
                        && selection.kind() == expected_kind
                        && selection
                            .target()
                            .as_resolved()
                            .is_some_and(|selected| selected.selected_symbol() == target_symbol)
                })
        }));
    };
    let mut attached = occurrences.iter().copied().filter(|occurrence| {
        ledger.get(*occurrence).is_some_and(|selection| {
            selection.source_span() == span
                && selection.exposure() == exposure
                && selection.kind() == expected_kind
        })
    });
    let selected = attached.next();
    if attached.next().is_some() {
        return Err(
            Diagnostic::error("static machine argument has ambiguous attached selections")
                .with_refusal_kind(diagnostics::TypingRefusalKind::AuthoredSelectionCustodyInvalid)
                .with_source_span(span),
        );
    }
    selected.map_or_else(
        || {
            match ledger.source_coordinate_occurrence(span, exposure, expected_kind) {
                Ok(occurrence) => Ok(Some(occurrence)),
                // A selected declaration path also uses this operand form.
                // Only an actual static argument owns StaticArgument/Conformance custody.
                Err(
                    crate::source_selections::AuthoredDeclarationSelectionCoordinateError::Missing,
                ) => Ok(None),
                Err(reason) => Err(Diagnostic::error(format!(
                    "static machine argument lost its authored selection: {reason}"
                ))
                .with_refusal_kind(diagnostics::TypingRefusalKind::AuthoredSelectionCustodyInvalid)
                .with_source_span(span)),
            }
        },
        |occurrence| Ok(Some(occurrence)),
    )
}

pub(crate) fn lower_fact_expression(
    lowerer: &mut Lowerer,
    expression: resolved::expression::ExpressionHandle,
) -> Result<typed::expression::ExpressionHandle, Diagnostic> {
    table::lower_scoped_fact_expression(
        lowerer.source_trees,
        &lowerer.source_trees.tables.bodies.expressions,
        &mut lowerer.typed_trees,
        expression,
        lowerer.admits_contract_policy_operators,
    )
}
#[cfg(test)]
mod static_selection_tests;
