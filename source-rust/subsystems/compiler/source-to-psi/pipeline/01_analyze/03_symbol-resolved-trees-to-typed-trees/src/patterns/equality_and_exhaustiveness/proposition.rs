use crate::expressions::expression::lower_expression_handle_from_table_in_fact_position;
use crate::lowerer::Lowerer;
use crate::lowerer::name::lower_name;
use crate::source_resolved as resolved;
use crate::source_state as typed;
use crate::tables::{expression_table_mut, resolved_expressions};
use diagnostics::Diagnostic;
use resolved::types::TypeReference;
use typed::proposition::PropositionBinderArgumentKind as ArgumentKind;

pub(crate) fn is_proposition_call_target(
    symbols: &crate::source_symbols::SymbolTable,
    target_symbol: symbols::SymbolHandle,
) -> bool {
    target_symbol.is_valid()
        && matches!(
            symbols.get(target_symbol).kind,
            symbols::SymbolKind::Proposition | symbols::SymbolKind::PropositionParameter
        )
}

pub(crate) fn lower_proposition_application(
    lowerer: &mut Lowerer,
    call: &resolved::expression::TableCallExpression,
) -> Result<typed::proposition::PropositionApplication, Diagnostic> {
    let (declaration, proposition_parameter) = if call.target_symbol.is_valid() {
        match lowerer.source_trees.symbols.get(call.target_symbol).kind {
            symbols::SymbolKind::Proposition => (
                lowerer
                    .source_trees
                    .propositions
                    .iter()
                    .find(|proposition| proposition.symbol == call.target_symbol),
                None,
            ),
            symbols::SymbolKind::PropositionParameter => (
                None,
                lowerer
                    .source_trees
                    .tables
                    .declarations
                    .data_type_parameters
                    .iter()
                    .map(|(_, parameter)| parameter)
                    .find(|parameter| {
                        parameter.symbol == call.target_symbol
                            && matches!(
                                parameter.kind,
                                resolved::data::TypeParameterKind::Proposition { .. }
                            )
                    }),
            ),
            _ => (None, None),
        }
    } else {
        (None, None)
    };
    if declaration.is_none() && proposition_parameter.is_none() {
        return Err(Diagnostic::error(format!(
            "proposition application `{}` has no resolved declaration or generic proposition parameter",
            call.target.as_str()
        ))
        .with_refusal_kind(diagnostics::TypingRefusalKind::PropositionApplicationInvalid));
    }
    let binders = declaration
        .map(|declaration| {
            lowerer
                .source_trees
                .tables
                .declarations
                .proposition_binders
                .span_or_empty(declaration.binders)
        })
        .unwrap_or(&[]);
    if binders.len() != call.machine_arguments.len() {
        return Err(Diagnostic::error(format!(
            "proposition `{}` expects {} proof-static binder argument(s), received {}",
            call.target.as_str(),
            binders.len(),
            call.machine_arguments.len()
        ))
        .with_refusal_kind(diagnostics::TypingRefusalKind::PropositionApplicationInvalid));
    }
    let mut typed_binder_arguments = Vec::with_capacity(binders.len());
    for (binder, argument) in binders.iter().zip(&call.machine_arguments) {
        let (kind, symbol) = match &binder.kind {
            resolved::proposition::PropositionBinderKind::Type => {
                if argument.const_literal.is_some() {
                    return Err(Diagnostic::error(format!(
                        "proposition `{}` type binder `{}` received a const literal",
                        call.target.as_str(),
                        binder.name.as_str()
                    ))
                    .with_refusal_kind(
                        diagnostics::TypingRefusalKind::PropositionApplicationInvalid,
                    ));
                }
                let symbol = resolve_proposition_static_path(lowerer, argument);
                if classify_proposition_static_symbol(lowerer, symbol) != Some(ArgumentKind::Type) {
                    return Err(Diagnostic::error(format!(
                        "proposition `{}` type binder `{}` received a non-type argument",
                        call.target.as_str(),
                        binder.name.as_str()
                    ))
                    .with_refusal_kind(
                        diagnostics::TypingRefusalKind::PropositionApplicationInvalid,
                    ));
                }
                (ArgumentKind::Type, symbol)
            }
            resolved::proposition::PropositionBinderKind::Const { type_reference } => {
                let symbol = if argument.const_literal.is_some() {
                    symbols::SymbolHandle::invalid()
                } else {
                    resolve_proposition_static_path(lowerer, argument)
                };
                if let Some(literal) = &argument.const_literal {
                    validate_const_literal_argument(
                        &lowerer.source_trees.symbols,
                        call.target.as_str(),
                        binder.name.as_str(),
                        type_reference,
                        literal,
                    )?;
                } else {
                    let actual = (symbol.is_valid()
                        && lowerer.source_trees.symbols.get(symbol).kind
                            == symbols::SymbolKind::TypeParameter)
                        .then(|| proposition_const_symbol_type(lowerer, symbol))
                        .flatten();
                    let Some(actual) = actual else {
                        return Err(Diagnostic::error(format!(
                            "proposition `{}` const binder `{}` received a non-const argument",
                            call.target.as_str(),
                            binder.name.as_str()
                        ))
                        .with_refusal_kind(
                            diagnostics::TypingRefusalKind::PropositionApplicationInvalid,
                        ));
                    };
                    if !proposition_const_types_match(
                        &lowerer.source_trees.symbols,
                        type_reference,
                        actual,
                    ) {
                        return Err(Diagnostic::error(format!(
                            "proposition `{}` const binder `{}` received a const argument with a different declared type",
                            call.target.as_str(),
                            binder.name.as_str()
                        ))
                        .with_refusal_kind(
                            diagnostics::TypingRefusalKind::PropositionApplicationInvalid,
                        ));
                    }
                }
                (ArgumentKind::Const, symbol)
            }
            resolved::proposition::PropositionBinderKind::Machine => {
                if argument.evidence_projection.is_some() {
                    (ArgumentKind::Machine, symbols::SymbolHandle::invalid())
                } else {
                    let symbol = resolve_proposition_static_path(lowerer, argument);
                    if argument.const_literal.is_some()
                        || classify_proposition_static_symbol(lowerer, symbol)
                            != Some(ArgumentKind::Machine)
                    {
                        return Err(Diagnostic::error(format!(
                            "proposition `{}` machine binder `{}` received a non-machine argument",
                            call.target.as_str(),
                            binder.name.as_str()
                        ))
                        .with_refusal_kind(
                            diagnostics::TypingRefusalKind::PropositionApplicationInvalid,
                        ));
                    }
                    (ArgumentKind::Machine, symbol)
                }
            }
        };
        if symbol.is_valid()
            && lowerer
                .typed_trees
                .type_reference_table
                .find_named_type_reference(symbol)
                .is_none()
        {
            let name = argument.path.last().ok_or_else(|| {
                Diagnostic::error("resolved proposition argument has no source path")
                    .with_refusal_kind(
                        diagnostics::TypingRefusalKind::PropositionApplicationInvalid,
                    )
            })?;
            lowerer.typed_trees.type_reference_table.insert(
                typed::types::TypeReferenceNode::Named {
                    symbol,
                    name: lower_name(name),
                },
            );
        }
        if let Some(literal) = &argument.const_literal {
            let expression = expression_table_mut(&mut lowerer.typed_trees)
                .insert(typed::expression::ExpressionNode::Integer(literal.clone()));
            lowerer
                .typed_trees
                .type_reference_table
                .insert(typed::types::TypeReferenceNode::ConstExpression(expression));
        }
        typed_binder_arguments.push(typed::proposition::PropositionBinderArgument {
            kind,
            path: argument.path.iter().map(lower_name).collect(),
            const_literal: argument.const_literal.clone(),
            evidence_projection: argument.evidence_projection.as_ref().map(|projection| {
                typed::expression::EvidenceProjection {
                    term: lower_name(&projection.term),
                    member: lower_name(&projection.member),
                    term_symbol: projection.term_symbol,
                }
            }),
            symbol,
        });
    }
    let parameters = if let Some(declaration) = declaration {
        lowerer
            .source_trees
            .state_parameters(declaration.parameters)
    } else if let Some(resolved::data::TypeParameterKind::Proposition { contract }) =
        proposition_parameter.map(|parameter| &parameter.kind)
    {
        lowerer.source_trees.state_parameters(contract.parameters)
    } else {
        &[]
    };
    if parameters.len() != call.arguments.len() {
        return Err(Diagnostic::error(format!(
            "proposition `{}` expects {} value argument(s), received {}",
            call.target.as_str(),
            parameters.len(),
            call.arguments.len()
        ))
        .with_refusal_kind(diagnostics::TypingRefusalKind::PropositionApplicationInvalid));
    }

    let arguments = if call.arguments.is_empty() {
        arena::HandleSpan::empty()
    } else {
        let lowered_arguments = resolved_expressions(lowerer.source_trees)
            .expression_handles(call.arguments)
            .iter()
            .map(|argument| {
                lower_expression_handle_from_table_in_fact_position(
                    lowerer.source_trees,
                    &lowerer.source_trees.tables.bodies.expressions,
                    &mut lowerer.typed_trees,
                    *argument,
                )
            })
            .collect::<Result<Vec<_>, _>>()?;
        expression_table_mut(&mut lowerer.typed_trees).insert_expression_handles(lowered_arguments)
    };

    Ok(typed::proposition::PropositionApplication {
        proposition: call.target_symbol,
        name: lower_name(&call.target),
        binder_arguments: typed_binder_arguments.into_boxed_slice(),
        arguments,
    })
}

fn resolve_proposition_static_path(
    lowerer: &Lowerer,
    argument: &resolved::expression::StaticMachineArgument,
) -> symbols::SymbolHandle {
    if argument.symbol.is_valid() {
        return argument.symbol;
    }
    lowerer
        .source_trees
        .symbols
        .find_descendant_by_path(
            lowerer.source_trees.symbols.root(),
            argument.path.iter().map(|member| member.as_str()),
        )
        .unwrap_or_else(symbols::SymbolHandle::invalid)
}

fn classify_proposition_static_symbol(
    lowerer: &Lowerer,
    symbol: symbols::SymbolHandle,
) -> Option<ArgumentKind> {
    if !symbol.is_valid() {
        return None;
    }
    match lowerer.source_trees.symbols.get(symbol).kind {
        symbols::SymbolKind::BuiltinType | symbols::SymbolKind::Data => Some(ArgumentKind::Type),
        symbols::SymbolKind::State
        | symbols::SymbolKind::MachineParameter
        | symbols::SymbolKind::PropositionMachineParameter => Some(ArgumentKind::Machine),
        symbols::SymbolKind::TypeParameter => lowerer
            .source_trees
            .tables
            .declarations
            .proposition_binders
            .iter()
            .map(|(_, binder)| binder)
            .find(|binder| binder.symbol == symbol)
            .map(|binder| match binder.kind {
                resolved::proposition::PropositionBinderKind::Type => ArgumentKind::Type,
                resolved::proposition::PropositionBinderKind::Const { .. } => ArgumentKind::Const,
                resolved::proposition::PropositionBinderKind::Machine => ArgumentKind::Machine,
            })
            .or_else(|| {
                find_data_type_parameter(lowerer, symbol).and_then(|parameter| {
                    match parameter.kind {
                        resolved::data::TypeParameterKind::Type
                        | resolved::data::TypeParameterKind::SomeType => Some(ArgumentKind::Type),
                        resolved::data::TypeParameterKind::Const { .. }
                        | resolved::data::TypeParameterKind::Value { .. } => {
                            Some(ArgumentKind::Const)
                        }
                        resolved::data::TypeParameterKind::Machine { .. } => {
                            Some(ArgumentKind::Machine)
                        }
                        resolved::data::TypeParameterKind::Implementation
                        | resolved::data::TypeParameterKind::Proof { .. }
                        | resolved::data::TypeParameterKind::Proposition { .. } => None,
                    }
                })
            }),
        _ => None,
    }
}

fn validate_const_literal_argument(
    symbols: &crate::source_symbols::SymbolTable,
    proposition: &str,
    binder: &str,
    type_reference: &TypeReference,
    literal: &numeric_literals::IntegerLiteral,
) -> Result<(), Diagnostic> {
    let Some(primitive) = type_reference.primitive_type(symbols) else {
        return Err(Diagnostic::error(format!(
            "proposition `{proposition}` const binder `{binder}` has a non-primitive type and cannot receive integer literal `{}`",
            literal
        ))
        .with_refusal_kind(diagnostics::TypingRefusalKind::PropositionApplicationInvalid));
    };
    if !primitive.accepts_integer_literal() || !integer_literal_fits(literal, primitive) {
        return Err(Diagnostic::error(format!(
            "proposition `{proposition}` const binder `{binder}` cannot receive integer literal `{}` as `{}`",
            literal,
            primitive.name()
        ))
        .with_refusal_kind(diagnostics::TypingRefusalKind::PropositionApplicationInvalid));
    }
    Ok(())
}

fn proposition_const_symbol_type<'a>(
    lowerer: &'a Lowerer,
    symbol: symbols::SymbolHandle,
) -> Option<&'a TypeReference> {
    lowerer
        .source_trees
        .tables
        .declarations
        .proposition_binders
        .iter()
        .map(|(_, binder)| binder)
        .find(|binder| binder.symbol == symbol)
        .and_then(|binder| match &binder.kind {
            resolved::proposition::PropositionBinderKind::Const { type_reference } => {
                Some(type_reference)
            }
            resolved::proposition::PropositionBinderKind::Type
            | resolved::proposition::PropositionBinderKind::Machine => None,
        })
        .or_else(|| {
            find_data_type_parameter(lowerer, symbol).and_then(|parameter| match &parameter.kind {
                resolved::data::TypeParameterKind::Const { type_reference }
                | resolved::data::TypeParameterKind::Value { type_reference } => {
                    Some(type_reference)
                }
                resolved::data::TypeParameterKind::Type
                | resolved::data::TypeParameterKind::SomeType
                | resolved::data::TypeParameterKind::Implementation
                | resolved::data::TypeParameterKind::Machine { .. }
                | resolved::data::TypeParameterKind::Proof { .. }
                | resolved::data::TypeParameterKind::Proposition { .. } => None,
            })
        })
}

fn find_data_type_parameter<'l>(
    lowerer: &'l Lowerer,
    symbol: symbols::SymbolHandle,
) -> Option<&'l resolved::data::TypeParameter> {
    lowerer
        .source_trees
        .tables
        .declarations
        .data_type_parameters
        .iter()
        .map(|(_, parameter)| parameter)
        .find(|parameter| parameter.symbol == symbol)
}

fn proposition_const_types_match(
    symbols: &crate::source_symbols::SymbolTable,
    expected: &TypeReference,
    actual: &TypeReference,
) -> bool {
    match (
        expected.primitive_type(symbols),
        actual.primitive_type(symbols),
    ) {
        (Some(expected), Some(actual)) => expected == actual,
        _ => match (expected, actual) {
            (
                TypeReference::Named {
                    symbol: expected, ..
                },
                TypeReference::Named { symbol: actual, .. },
            ) => expected == actual,
            _ => expected == actual,
        },
    }
}

fn integer_literal_fits(
    literal: &numeric_literals::IntegerLiteral,
    primitive: resolved::types::PrimitiveType,
) -> bool {
    let Some(carrier) = primitive.landed_landing() else {
        return false;
    };
    literal
        .value_bignum()
        .is_some_and(|value| carrier.admits(&value))
}
