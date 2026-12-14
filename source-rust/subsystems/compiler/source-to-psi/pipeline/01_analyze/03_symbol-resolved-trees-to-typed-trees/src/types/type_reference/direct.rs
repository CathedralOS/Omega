use crate::declaration_selection::AuthoredDeclarationSelectionExposure;
use crate::declaration_selection::AuthoredDeclarationSelectionKind;
use crate::source_resolved as resolved;
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_state as typed;
use application_identity::const_value;
use diagnostics::Diagnostic;

use crate::lowerer::name::{lower_name, lower_names};

/*
    A static argument that applies a proposition, as in
    `|proof|::Squash::<same(a, b)>`, names a proposition and is never a
    runtime value, so it is lowered in proof position. Any other static
    argument keeps the ordinary runtime rules.
*/
pub(crate) fn lower_const_argument(
    source_trees: &SymbolResolvedTrees,
    typed_trees: &mut typed::TypedTrees,
    expression: resolved::expression::ExpressionHandle,
) -> Result<typed::expression::ExpressionHandle, Diagnostic> {
    let source = &source_trees.tables.bodies.expressions;
    if let resolved::expression::ExpressionNode::Call(call) = source.expression(expression)
        && (source_trees
            .symbols
            .fixed_core_declaration_for_symbol(call.target_symbol)
            == Some(symbols::FixedCoreDeclaration::Identity)
            || (!call.receiver.is_valid()
                && crate::expressions::proposition::is_proposition_call_target(
                    &source_trees.symbols,
                    call.target_symbol,
                )))
    {
        return crate::expressions::expression::lower_expression_handle_from_table_in_fact_position(
            source_trees,
            source,
            typed_trees,
            expression,
        );
    }
    crate::expressions::expression::lower_expression_handle_from_table_with_symbol_substitution(
        Some(source_trees),
        source,
        typed_trees,
        expression,
        None,
    )
}

/*
    `u<N>` and `i<N>` reach typing only when their width is not a closed
    number: Psi 02 already replaced every closed application by the
    carrier it names. What is left is a width the declaration is generic
    in, which `wiki/spec/language/generics.md` ("Binder forms") admits
    only for a `const` binder: "Value must be statically known within the
    compiled specialization", whereas `N: u64` is "runtime-capable" and
    "a static-only use of a dynamic binder rejects". The name was
    resolved in the scope of the declaration that wrote the type, so a
    runtime value that only shares its spelling with a constant or a
    parameter somewhere else is told apart here by its symbol.

    A width written as an expression is left for the specialization that
    would have to compute it.
*/
fn integer_family_width(
    source_trees: &SymbolResolvedTrees,
    generic: &resolved::types::GenericTypeReference,
    arguments: &[resolved::types::TypeReference],
) -> Result<(), Diagnostic> {
    let Some(sign) = source_trees.symbols.integer_family(generic.base_symbol) else {
        return Ok(());
    };
    let letter = match sign {
        numerics::integer_carrier::IntegerSign::Unsigned => 'u',
        numerics::integer_carrier::IntegerSign::Signed => 'i',
    };
    let [resolved::types::TypeReference::Named { symbol, name, .. }] = arguments else {
        return Ok(());
    };
    let is_const_binder = symbol.is_valid()
        && source_trees.symbols.get(*symbol).kind == symbols::SymbolKind::TypeParameter
        && source_trees
            .tables
            .declarations
            .data_type_parameters
            .iter()
            .any(|(_, parameter)| {
                parameter.symbol == *symbol
                    && matches!(
                        parameter.kind,
                        resolved::data::TypeParameterKind::Const { .. }
                    )
            });
    /* A declared constant whose value Psi 02 did not close is not a runtime value. */
    let is_constant =
        symbol.is_valid() && source_trees.symbols.get(*symbol).kind == symbols::SymbolKind::Const;
    if is_const_binder || is_constant {
        return Ok(());
    }
    Err(Diagnostic::error(format!(
        "width of `{letter}<{name}>` must be a compile-time constant, but `{name}` is a runtime value"
    ))
    .with_refusal_kind(diagnostics::TypingRefusalKind::NonStaticIntegerWidth)
    .with_source_span(generic.base_name.source_span()))
}

pub(crate) fn lower_type_reference_handle_with_context(
    source_trees: &SymbolResolvedTrees,
    origins: Option<&super::generic_origins::GenericOriginIndex>,
    typed_trees: &mut typed::TypedTrees,
    type_reference: &resolved::types::TypeReference,
    exposure: Option<AuthoredDeclarationSelectionExposure>,
) -> Result<typed::types::TypeReferenceHandle, Diagnostic> {
    lower_operand_with_retention(
        source_trees,
        origins,
        typed_trees,
        type_reference,
        exposure,
        None,
        super::OperationRecordRetention::Retain,
    )
}

pub(super) fn lower_application_arguments(
    source: &SymbolResolvedTrees,
    origins: Option<&super::generic_origins::GenericOriginIndex>,
    target: &mut typed::TypedTrees,
    declaration: symbols::SymbolHandle,
    arguments: &[resolved::types::TypeReference],
    exposure: Option<AuthoredDeclarationSelectionExposure>,
) -> Result<Vec<typed::types::TypeReferenceHandle>, Diagnostic> {
    if arguments.is_empty() {
        return Ok(Vec::new());
    }
    let parameters = super::trait_parameters(source, declaration);
    arguments
        .iter()
        .enumerate()
        .map(|(position, argument)| {
            lower_operand_with_retention(
                source,
                origins,
                target,
                argument,
                exposure,
                parameters.get(position),
                super::OperationRecordRetention::Retain,
            )
        })
        .collect()
}

pub(super) fn lower_operand_with_retention(
    source_trees: &SymbolResolvedTrees,
    origins: Option<&super::generic_origins::GenericOriginIndex>,
    typed_trees: &mut typed::TypedTrees,
    type_reference: &resolved::types::TypeReference,
    exposure: Option<AuthoredDeclarationSelectionExposure>,
    parameter: Option<&resolved::data::TypeParameter>,
    retention: super::OperationRecordRetention,
) -> Result<typed::types::TypeReferenceHandle, Diagnostic> {
    // Pinned rustfmt's --file-lines mode repeatedly reindents this nested macro.
    #[rustfmt::skip]
    macro_rules! lower {
        ($reference:expr) => {
            lower_type_reference_handle_with_context(
                source_trees,
                origins,
                typed_trees,
                $reference,
                exposure,
            )
        };
    }
    let result: Result<_, Diagnostic> = match type_reference {
        resolved::types::TypeReference::Reference(reference) => {
            let referee = lower!(source_trees.child_type_reference(reference.referee))?;
            Ok(typed_trees.type_reference_table.insert(
                typed::types::TypeReferenceNode::Reference {
                    referee,
                    access: reference.access,
                    lifetime: reference.lifetime.as_ref().map(lower_name),
                },
            ))
        }
        resolved::types::TypeReference::Constrained(constrained) => {
            let base_type = lower_operand_with_retention(
                source_trees,
                origins,
                typed_trees,
                source_trees.child_type_reference(constrained.base_type),
                exposure,
                None,
                retention,
            )?;
            let constraints = super::constraints::lower_type_constraint_node_span_with_origins(
                source_trees,
                origins,
                typed_trees,
                constrained.constraints,
                exposure,
            )?;
            Ok(typed_trees.type_reference_table.insert(
                typed::types::TypeReferenceNode::Constrained {
                    base_type,
                    constraints,
                },
            ))
        }
        resolved::types::TypeReference::FixedArray(fixed_array) => {
            let element_type = lower!(source_trees.child_type_reference(fixed_array.element_type))?;
            lower_fixed_array_type(
                source_trees,
                origins,
                typed_trees,
                element_type,
                &fixed_array.length,
                exposure,
            )
        }
        resolved::types::TypeReference::Slice(slice) => {
            let element_type = lower!(source_trees.child_type_reference(slice.element_type))?;
            Ok(typed_trees
                .type_reference_table
                .insert(typed::types::TypeReferenceNode::Slice { element_type }))
        }
        // Naming a hidden slot does not turn a bare package into a public
        // application, including when its ordinary lifetimes were elided.
        resolved::types::TypeReference::Generic(generic) if generic.opens_bare_package() => {
            super::lower_named_type_reference(
                source_trees,
                origins,
                typed_trees,
                generic.base_symbol,
                &generic.base_name,
                exposure,
                None,
                retention,
            )
        }
        resolved::types::TypeReference::Generic(generic) => {
            if generic.arguments.is_empty()
                && let Some(application) = super::generic_origins::region_application(
                    source_trees,
                    origins,
                    &generic.base_name,
                    generic.base_symbol,
                    &generic.lifetime_arguments,
                )?
            {
                lower_operand_with_retention(
                    source_trees,
                    origins,
                    typed_trees,
                    application,
                    exposure,
                    None,
                    retention,
                )
            } else {
                let source_arguments = source_trees.child_type_references(generic.arguments);
                let arguments = if source_arguments.is_empty() {
                    arena::HandleSpan::empty()
                } else {
                    integer_family_width(source_trees, generic, source_arguments)?;
                    let lowered_arguments = lower_application_arguments(
                        source_trees,
                        origins,
                        typed_trees,
                        generic.base_symbol,
                        source_arguments,
                        exposure,
                    )?;
                    super::validate_owned_provider_argument(
                        source_trees,
                        typed_trees,
                        generic.base_symbol,
                        generic.base_name.source_span(),
                        &lowered_arguments,
                    )?;
                    typed_trees
                        .type_reference_table
                        .insert_type_reference_handles(lowered_arguments)
                };

                super::retain_type_reference_selection_with_origins(
                    source_trees,
                    origins,
                    typed_trees,
                    &generic.base_name,
                    generic.base_symbol,
                    exposure,
                    AuthoredDeclarationSelectionKind::TypeReference,
                )?;
                if retention == super::OperationRecordRetention::Retain {
                    super::retain_operation_record(source_trees, typed_trees, generic.base_symbol);
                }
                Ok(typed_trees.type_reference_table.insert(
                    typed::types::TypeReferenceNode::Generic {
                        base_symbol: generic.base_symbol,
                        base_name: lower_name(&generic.base_name),
                        lifetime_arguments: lower_names(&generic.lifetime_arguments),
                        arguments,
                    },
                ))
            }
        }
        resolved::types::TypeReference::ConstExpression(expression) => {
            let expression =
                lower_const_argument(source_trees, typed_trees, expression.expression)?;
            Ok(typed_trees
                .type_reference_table
                .insert(typed::types::TypeReferenceNode::ConstExpression(expression)))
        }
        resolved::types::TypeReference::Callable { contract, .. } => {
            let contract = crate::expressions::runtime_callables::lower_contract_reference(
                typed_trees,
                *contract,
            )?;
            Ok(typed_trees
                .type_reference_table
                .insert(typed::types::TypeReferenceNode::Callable { contract }))
        }
        resolved::types::TypeReference::Named { symbol, name, .. } => {
            super::lower_named_type_reference(
                source_trees,
                origins,
                typed_trees,
                *symbol,
                name,
                exposure,
                parameter,
                retention,
            )
        }
        resolved::types::TypeReference::AliasUse {
            expansion,
            application,
            provenance,
            ..
        } => {
            let expansion = lower_operand_with_retention(
                source_trees,
                origins,
                typed_trees,
                expansion,
                None,
                None,
                retention,
            )?;
            let reference = match application.as_ref() {
                resolved::types::TypeReference::Generic(value) => value.base_name.source_span(),
                resolved::types::TypeReference::Named { name, .. } => name.source_span(),
                _ => {
                    return Err(Diagnostic::error(
                        "type alias application lost its source declaration head",
                    )
                    .with_refusal_kind(
                        diagnostics::TypingRefusalKind::TypeAliasApplicationInvalid,
                    ));
                }
            };
            let application = lower_operand_with_retention(
                source_trees,
                origins,
                typed_trees,
                application,
                exposure,
                None,
                retention,
            )?;
            super::alias_uses::retain_application(
                source_trees,
                typed_trees,
                expansion,
                application,
                provenance.declaration_source,
                reference,
            )
        }
        resolved::types::TypeReference::Unit => Ok(typed_trees
            .type_reference_table
            .insert(typed::types::TypeReferenceNode::Unit)),
    };
    let reference = result?;
    super::retain_supplied_operand_owner(
        source_trees,
        typed_trees,
        reference,
        type_reference.supplied_operand_owner(),
        type_reference.operand_lexical_owner(),
    )?;
    super::retain_computed_result_types(&source_trees.symbols, typed_trees, reference, None);
    Ok(reference)
}

/// Check the written extent while its type still belongs to the declaring
/// cohort. An alias can discard the array before anyone requests its layout.
pub(crate) fn check_fixed_array_extent_carriers(
    program: &typed::TypedTrees,
    frontier: usize,
) -> Result<(), Diagnostic> {
    use symbols::BuiltinTypeAtom;
    use typed::data::TypeParameterKind;
    use typed::types::{FixedArrayLength, TypeReferenceNode};

    let types = &program.type_reference_table;
    let expressions = &program.expression_table;
    let symbols = &program.symbols;
    for (_, node) in types.type_reference_rows_from(frontier) {
        let TypeReferenceNode::FixedArray { length, .. } = node else {
            continue;
        };
        let (carrier, site) = match length {
            FixedArrayLength::ConstParameter { symbol, .. } => {
                if !symbols.symbols().nodes().is_valid(*symbol) {
                    continue;
                }
                let site = symbols.symbol_source_span(*symbol).unwrap_or_default();
                let carrier = match symbols.get(*symbol).kind {
                    symbols::SymbolKind::TypeParameter => {
                        let Some(parameter) = program.data_type_parameter_by_symbol(*symbol) else {
                            continue;
                        };
                        let TypeParameterKind::Const { type_reference } = parameter.kind else {
                            return Err(Diagnostic::error(
                                "a fixed-array extent requires a const value",
                            )
                            .with_refusal_kind(
                                diagnostics::TypingRefusalKind::InvalidFixedArrayExtent,
                            )
                            .with_source_span(site));
                        };
                        type_reference
                    }
                    symbols::SymbolKind::Const => {
                        let Some(constant) = program.const_declaration_by_symbol(*symbol) else {
                            continue;
                        };
                        constant.declared_type
                    }
                    _ => continue,
                };
                (carrier, site)
            }
            FixedArrayLength::Expression(argument) => {
                let TypeReferenceNode::ConstExpression(expression) =
                    types.type_reference(*argument)
                else {
                    continue;
                };
                (
                    expressions.constructed_value_type_reference(*expression),
                    expressions.source_span(*expression),
                )
            }
            FixedArrayLength::ConstCall {
                machine,
                source_span,
                ..
            } => {
                if !symbols.symbols().nodes().is_valid(*machine)
                    || symbols.get(*machine).kind != symbols::SymbolKind::Machine
                {
                    continue;
                }
                let Some(state) = program
                    .machine_by_symbol(*machine)
                    .and_then(|machine| program.machine_states(machine).first())
                else {
                    continue;
                };
                (state.return_type, *source_span)
            }
            FixedArrayLength::Literal(_) => continue,
        };
        if !types.contains_type_reference(carrier) {
            continue;
        }
        let carrier = types.unconstrained_type_reference(carrier);
        // An abstract type parameter may acquire its integer carrier on
        // application. A nominal data type keeps its own identity.
        let noninteger = if let Some(head) = types.type_head_symbol(carrier) {
            match symbols.builtin_type_atom(head) {
                Some(atom) => !matches!(
                    atom,
                    BuiltinTypeAtom::Integer(_) | BuiltinTypeAtom::Int | BuiltinTypeAtom::UInt
                ),
                None => {
                    symbols.symbols().nodes().is_valid(head)
                        && matches!(
                            symbols.get(head).kind,
                            symbols::SymbolKind::Data | symbols::SymbolKind::Trait
                        )
                        && program.data_definition_by_symbol(head).is_some()
                }
            }
        } else {
            !matches!(
                types.type_reference(carrier),
                TypeReferenceNode::ConstExpression(_)
            )
        };
        if noninteger {
            return Err(Diagnostic::error(format!(
                "a fixed-array extent requires an integer, found `{}`",
                program.display_type_reference_with_constraints(carrier)
            ))
            .with_refusal_kind(diagnostics::TypingRefusalKind::InvalidFixedArrayExtent)
            .with_source_span(site));
        }
    }
    Ok(())
}

pub(crate) fn lower_fixed_array_type(
    source_trees: &SymbolResolvedTrees,
    origins: Option<&super::generic_origins::GenericOriginIndex>,
    typed_trees: &mut typed::TypedTrees,
    element_type: typed::types::TypeReferenceHandle,
    length: &resolved::types::FixedArrayLength,
    exposure: Option<AuthoredDeclarationSelectionExposure>,
) -> Result<typed::types::TypeReferenceHandle, Diagnostic> {
    let mut origin = None;
    let mut extent_argument = None;
    let length = match length {
        resolved::types::FixedArrayLength::Literal(value) => {
            typed::types::FixedArrayLength::Literal(*value)
        }
        resolved::types::FixedArrayLength::ConstParameter { symbol, name } => {
            /*
                The extent was read in the type's lexical scope, so a
                runtime parameter or local that hides a same-spelled
                constant arrives as itself; an extent is known before the
                program runs, so such a value is refused here.
            */
            use symbols::SymbolKind;
            let kind = symbol
                .is_valid()
                .then(|| source_trees.symbols.get(*symbol).kind);
            if matches!(kind, Some(SymbolKind::Parameter | SymbolKind::Local)) {
                return Err(Diagnostic::error(format!(
                    "the extent of `[_; {name}]` is a runtime value: `{name}` is a parameter or local here, and an array extent is known before the program runs"
                ))
                .with_refusal_kind(diagnostics::TypingRefusalKind::InvalidFixedArrayExtent)
                .with_source_span(name.source_span()));
            }
            // Value lookup also admits machines and named implementations.
            // Neither supplies an integer just by naming it. Calls and other
            // computed extents are expressions and follow their own path.
            if name.is_source_backed()
                && matches!(
                    kind,
                    None | Some(SymbolKind::Machine | SymbolKind::Conformance)
                )
            {
                return Err(Diagnostic::error(format!(
                    "fixed-array length `{name}` must name an integer constant or a const parameter"
                ))
                .with_refusal_kind(diagnostics::TypingRefusalKind::InvalidFixedArrayExtent)
                .with_source_span(name.source_span()));
            }
            if kind == Some(SymbolKind::Const) {
                let declaration =
                    source_trees
                        .roots
                        .const_declaration(*symbol)
                        .ok_or_else(|| {
                            Diagnostic::error("array length constant has no resolved declaration")
                                .with_refusal_kind(
                                    diagnostics::TypingRefusalKind::InvalidFixedArrayExtent,
                                )
                                .with_source_span(name.source_span())
                        })?;
                super::retain_type_reference_selection_with_origins(
                    source_trees,
                    origins,
                    typed_trees,
                    name,
                    *symbol,
                    exposure,
                    AuthoredDeclarationSelectionKind::StaticPathSegment,
                )?;
                origin = Some(typed::types::TypeConstantOrigin {
                    declaration: *symbol,
                    reference: name.source_span(),
                });
                if let Some(evaluated) = &declaration.evaluated_value {
                    let value = evaluated.encoding().and_then(|encoding| {
                        const_value::CanonicalConstValue::new("", encoding, "").decode_encoding()
                    });
                    let Some(const_value::DecodedCanonicalConstValue::Integer { value, .. }) =
                        value
                    else {
                        return Err(Diagnostic::error(format!(
                            "fixed-array length `{name}` requires an evaluated integer constant"
                        ))
                        .with_refusal_kind(diagnostics::TypingRefusalKind::InvalidFixedArrayExtent)
                        .with_source_span(name.source_span()));
                    };
                    usize::try_from(value).map_err(|_| {
                        Diagnostic::error(format!(
                            "fixed-array length `{name}` must be nonnegative and fit the supported array extent"
                        ))
                        .with_refusal_kind(diagnostics::TypingRefusalKind::InvalidFixedArrayExtent)
                        .with_source_span(name.source_span())
                    })?;
                }
            }
            typed::types::FixedArrayLength::ConstParameter {
                symbol: *symbol,
                name: lower_name(name),
            }
        }
        resolved::types::FixedArrayLength::Expression(value) => {
            let argument = lower_type_reference_handle_with_context(
                source_trees,
                origins,
                typed_trees,
                source_trees.child_type_reference(*value),
                exposure,
            )?;
            extent_argument = Some(argument);
            let completed = match typed_trees.type_reference_table.type_reference(argument) {
                typed::types::TypeReferenceNode::ConstExpression(expression)
                    if typed_trees
                        .expression_table
                        .materialization_source(*expression)
                        .is_valid() =>
                {
                    match typed_trees.expression_table.expression(*expression) {
                        typed::expression::ExpressionNode::Integer(literal) => literal
                            .value_u64()
                            .and_then(|value| usize::try_from(value).ok()),
                        _ => None,
                    }
                }
                _ => None,
            };
            completed.map_or(
                typed::types::FixedArrayLength::Expression(argument),
                typed::types::FixedArrayLength::Literal,
            )
        }
        resolved::types::FixedArrayLength::ConstCall { machine, name } => {
            typed::types::FixedArrayLength::ConstCall {
                machine: *machine,
                name: typed::name::Identifier::generated({
                    let authored = source_trees.symbols.source_text(name.source_span());
                    if authored.is_empty() {
                        name.as_str()
                    } else {
                        authored
                    }
                }),
                source_span: name.source_span(),
            }
        }
    };
    let reference =
        typed_trees
            .type_reference_table
            .insert(typed::types::TypeReferenceNode::FixedArray {
                element_type,
                length,
            });
    if let Some(argument) = extent_argument {
        typed_trees
            .type_reference_table
            .retain_array_extent_argument(reference, argument)
            .map_err(|reason| {
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
            })?;
    }
    if let Some(origin) = origin {
        typed_trees
            .type_reference_table
            .attach_constant_origins(reference, [origin])
            .map_err(|reason| {
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
            })?;
    }
    Ok(reference)
}
