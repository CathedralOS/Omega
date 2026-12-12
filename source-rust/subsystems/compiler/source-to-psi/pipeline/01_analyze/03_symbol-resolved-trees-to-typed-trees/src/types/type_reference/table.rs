use super::generic_origins::GenericOriginIndex;
use crate::declaration_selection::AuthoredDeclarationSelectionExposure;
use crate::source_resolved as resolved;
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_state as typed;
use crate::tables::type_references;
use arena::HandleSpan;
use diagnostics::Diagnostic;

use crate::lowerer::name::lower_names;
use crate::types::type_reference::constraints::lower_type_constraint_node_span_from_table;
use crate::types::type_reference::direct::lower_fixed_array_type;

fn lower_type_argument_handles(
    source_trees: &SymbolResolvedTrees,
    origins: Option<&GenericOriginIndex>,
    typed_trees: &mut typed::TypedTrees,
    declaration: symbols::SymbolHandle,
    arguments: HandleSpan<resolved::types::TypeReferenceHandle>,
    exposure: Option<AuthoredDeclarationSelectionExposure>,
) -> Result<HandleSpan<typed::types::TypeReferenceHandle>, Diagnostic> {
    if arguments.is_empty() {
        return Ok(HandleSpan::empty());
    }
    let mut lowered_arguments = HandleSpan::empty();
    let parameters = super::trait_parameters(source_trees, declaration);
    for (position, argument) in type_references(source_trees)
        .type_reference_handles(arguments)
        .iter()
        .enumerate()
    {
        let argument = lower_operand_from_table(
            source_trees,
            origins,
            typed_trees,
            *argument,
            exposure,
            parameters.get(position),
        )?;
        typed_trees
            .type_reference_table
            .push_type_reference_handle(&mut lowered_arguments, argument);
    }
    Ok(lowered_arguments)
}

pub(crate) fn lower_type_reference_handle_from_table_with_context(
    source_trees: &SymbolResolvedTrees,
    origins: Option<&GenericOriginIndex>,
    typed_trees: &mut typed::TypedTrees,
    type_reference: resolved::types::TypeReferenceHandle,
    exposure: Option<AuthoredDeclarationSelectionExposure>,
) -> Result<typed::types::TypeReferenceHandle, Diagnostic> {
    lower_operand_from_table(
        source_trees,
        origins,
        typed_trees,
        type_reference,
        exposure,
        None,
    )
}

fn lower_operand_from_table(
    source_trees: &SymbolResolvedTrees,
    origins: Option<&GenericOriginIndex>,
    typed_trees: &mut typed::TypedTrees,
    type_reference: resolved::types::TypeReferenceHandle,
    exposure: Option<AuthoredDeclarationSelectionExposure>,
    parameter: Option<&resolved::data::TypeParameter>,
) -> Result<typed::types::TypeReferenceHandle, Diagnostic> {
    let result: Result<_, Diagnostic> =
        match type_references(source_trees).type_reference(type_reference) {
            resolved::types::TypeReferenceNode::Reference {
                referee,
                access,
                lifetime,
            } => {
                let referee = lower_type_reference_handle_from_table_with_context(
                    source_trees,
                    origins,
                    typed_trees,
                    *referee,
                    exposure,
                )?;
                Ok(typed_trees.type_reference_table.insert(
                    typed::types::TypeReferenceNode::Reference {
                        referee,
                        access: *access,
                        lifetime: lifetime.as_ref().map(crate::lowerer::name::lower_name),
                    },
                ))
            }
            resolved::types::TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                let base_type = lower_type_reference_handle_from_table_with_context(
                    source_trees,
                    origins,
                    typed_trees,
                    *base_type,
                    exposure,
                )?;
                let constraints = lower_type_constraint_node_span_from_table(
                    source_trees,
                    origins,
                    typed_trees,
                    *constraints,
                    exposure,
                )?;
                Ok(typed_trees.type_reference_table.insert(
                    typed::types::TypeReferenceNode::Constrained {
                        base_type,
                        constraints,
                    },
                ))
            }
            resolved::types::TypeReferenceNode::FixedArray {
                element_type,
                length,
            } => {
                let element_type = lower_type_reference_handle_from_table_with_context(
                    source_trees,
                    origins,
                    typed_trees,
                    *element_type,
                    exposure,
                )?;
                lower_fixed_array_type(
                    source_trees,
                    origins,
                    typed_trees,
                    element_type,
                    length,
                    exposure,
                )
            }
            resolved::types::TypeReferenceNode::Slice { element_type } => {
                let element_type = lower_type_reference_handle_from_table_with_context(
                    source_trees,
                    origins,
                    typed_trees,
                    *element_type,
                    exposure,
                )?;
                Ok(typed_trees
                    .type_reference_table
                    .insert(typed::types::TypeReferenceNode::Slice { element_type }))
            }
            resolved::types::TypeReferenceNode::Generic {
                base_symbol,
                base_name,
                lifetime_arguments,
                arguments,
            } => {
                if arguments.is_empty()
                    && let Some(application) = super::generic_origins::region_application(
                        source_trees,
                        origins,
                        base_name,
                        *base_symbol,
                        lifetime_arguments,
                    )?
                {
                    super::direct::lower_type_reference_handle_with_context(
                        source_trees,
                        origins,
                        typed_trees,
                        application,
                        exposure,
                    )
                } else {
                    let lowered_arguments = lower_type_argument_handles(
                        source_trees,
                        origins,
                        typed_trees,
                        *base_symbol,
                        *arguments,
                        exposure,
                    )?;
                    let lowered_slice = typed_trees
                        .type_reference_table
                        .type_reference_handles(lowered_arguments);
                    super::validate_owned_provider_argument(
                        source_trees,
                        typed_trees,
                        *base_symbol,
                        base_name.source_span(),
                        lowered_slice,
                    )?;

                    super::retain_type_reference_selection_with_origins(
                    source_trees,
                    origins,
                    typed_trees,
                    base_name,
                    *base_symbol,
                    exposure,
                    crate::declaration_selection::AuthoredDeclarationSelectionKind::TypeReference,
                )?;
                    super::retain_operation_record(source_trees, typed_trees, *base_symbol);
                    Ok(typed_trees.type_reference_table.insert(
                        typed::types::TypeReferenceNode::Generic {
                            base_symbol: *base_symbol,
                            base_name: crate::lowerer::name::lower_name(base_name),
                            lifetime_arguments: lower_names(lifetime_arguments),
                            arguments: lowered_arguments,
                        },
                    ))
                }
            }
            resolved::types::TypeReferenceNode::ConstExpression(expression) => {
                let expression =
                    super::direct::lower_const_argument(source_trees, typed_trees, *expression)?;
                Ok(typed_trees
                    .type_reference_table
                    .insert(typed::types::TypeReferenceNode::ConstExpression(expression)))
            }
            resolved::types::TypeReferenceNode::Callable { contract } => {
                let contract = crate::expressions::runtime_callables::lower_contract_reference(
                    typed_trees,
                    *contract,
                )?;
                Ok(typed_trees
                    .type_reference_table
                    .insert(typed::types::TypeReferenceNode::Callable { contract }))
            }
            resolved::types::TypeReferenceNode::Named { symbol, name } => {
                super::lower_named_type_reference(
                    source_trees,
                    origins,
                    typed_trees,
                    *symbol,
                    name,
                    exposure,
                    parameter,
                    super::OperationRecordRetention::Retain,
                )
            }
            resolved::types::TypeReferenceNode::AliasUse {
                expansion,
                application,
                declaration_source,
                ..
            } => {
                let expansion = lower_type_reference_handle_from_table_with_context(
                    source_trees,
                    origins,
                    typed_trees,
                    *expansion,
                    None,
                )?;
                let reference = match type_references(source_trees).type_reference(*application) {
                    resolved::types::TypeReferenceNode::Generic { base_name, .. } => {
                        base_name.source_span()
                    }
                    resolved::types::TypeReferenceNode::Named { name, .. } => name.source_span(),
                    _ => {
                        return Err(Diagnostic::error(
                            "type alias application lost its source declaration head",
                        )
                        .with_refusal_kind(
                            diagnostics::TypingRefusalKind::TypeAliasApplicationInvalid,
                        ));
                    }
                };
                let application = lower_type_reference_handle_from_table_with_context(
                    source_trees,
                    origins,
                    typed_trees,
                    *application,
                    exposure,
                )?;
                super::alias_uses::retain_application(
                    source_trees,
                    typed_trees,
                    expansion,
                    application,
                    *declaration_source,
                    reference,
                )
            }
            resolved::types::TypeReferenceNode::Unit => Ok(typed_trees
                .type_reference_table
                .insert(typed::types::TypeReferenceNode::Unit)),
        };
    let reference = result?;
    super::retain_supplied_operand_owner(
        source_trees,
        typed_trees,
        reference,
        type_references(source_trees).supplied_operand_owner(type_reference),
        type_references(source_trees).operand_lexical_owner(type_reference),
    )?;
    super::retain_computed_result_types(&source_trees.symbols, typed_trees, reference, None);
    Ok(reference)
}
