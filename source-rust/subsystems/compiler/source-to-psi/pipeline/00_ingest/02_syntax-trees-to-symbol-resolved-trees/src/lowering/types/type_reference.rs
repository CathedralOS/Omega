/*
    Type references, constraints, and const-argument slots.

    Normalized const arguments are validated before their expressions lower.
    Dynamic trait references and fixed array lengths lower here as well.
*/

use crate::lowering::expression::lower_expression_into_table;
use crate::lowering::lowerer::Lowerer;
use crate::lowering::name::lower_name;
use crate::lowering::name::lower_names;
use crate::source_resolved::types::{
    ConstrainedTypeReference, ConstrainedTypeReferenceStorage, DomainConstraint, FixedArrayLength,
    FixedArrayTypeReference, FixedArrayTypeReferenceStorage, GenericTypeReference,
    GenericTypeReferenceStorage, PackageOpening, ReferenceTypeReference,
    ReferenceTypeReferenceStorage, SliceTypeReference, SliceTypeReferenceStorage, TypeConstraint,
    TypeReference,
};
use crate::tables::syntax_type_references;
use arena::HandleSpan;
use diagnostics::Diagnostic;
use symbols::SymbolHandle;
use syntax::types::TypeReferenceNode;
use syntax_trees::{self as syntax, SyntaxTrees};

fn peel_plain_wrapper(
    syntax_trees: &SyntaxTrees,
    handle: syntax::types::TypeReferenceHandle,
) -> Option<syntax::types::TypeReferenceHandle> {
    let refs = syntax_type_references(syntax_trees);
    if syntax_trees
        .type_references
        .type_alias_applications(handle)
        .next()
        .is_some()
        || refs.const_argument_normalization(handle).is_some()
        || refs.generic_application_origin(handle).is_valid()
        || refs.pending_const_arguments(handle).next().is_some()
    {
        return None;
    }
    match syntax_trees.type_references.type_reference(handle) {
        TypeReferenceNode::Reference { referee, .. } => Some(*referee),
        TypeReferenceNode::Constrained { base_type, .. } => Some(*base_type),
        TypeReferenceNode::FixedArray { element_type, .. } => Some(*element_type),
        TypeReferenceNode::Slice { element_type } => Some(*element_type),
        _ => None,
    }
}

pub(crate) fn lower_type_reference_handle(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    type_reference: syntax::types::TypeReferenceHandle,
) -> Result<TypeReference, Diagnostic> {
    let mut wrappers = Vec::new();
    let mut current = type_reference;
    while let Some(child) = peel_plain_wrapper(syntax_trees, current) {
        if !lowerer.structural_type_equations_pending {
            crate::declarations::generic_data::validate_materialized_type_equations(
                syntax_trees,
                current,
                lowerer.constant_selection.as_ref(),
            )?;
        }
        wrappers.push(current);
        current = child;
    }
    let mut lowered = lower_type_reference_handle_single(lowerer, syntax_trees, current)?;
    while let Some(wrapper) = wrappers.pop() {
        let child = lowerer.declaration_child_type_references().append(lowered);
        lowered = match syntax_trees.type_references.type_reference(wrapper) {
            TypeReferenceNode::Reference {
                access, lifetime, ..
            } => TypeReference::Reference(ReferenceTypeReference {
                storage: ReferenceTypeReferenceStorage {
                    supplied_operand_owner: Default::default(),
                    referee: child,
                    access: *access,
                    lifetime: lifetime.as_ref().map(|name| lower_name(syntax_trees, name)),
                },
            }),
            TypeReferenceNode::Constrained { constraints, .. } => {
                TypeReference::Constrained(ConstrainedTypeReference {
                    storage: ConstrainedTypeReferenceStorage {
                        supplied_operand_owner: Default::default(),
                        base_type: child,
                        constraints: lower_type_constraint_handles(
                            lowerer,
                            syntax_trees,
                            *constraints,
                        )?,
                    },
                })
            }
            TypeReferenceNode::FixedArray { length, .. } => TypeReference::FixedArray(
                FixedArrayTypeReference::new(FixedArrayTypeReferenceStorage {
                    supplied_operand_owner: Default::default(),
                    element_type: child,
                    length: lower_fixed_array_length(lowerer, syntax_trees, length)?,
                }),
            ),
            TypeReferenceNode::Slice { .. } => TypeReference::Slice(SliceTypeReference {
                storage: SliceTypeReferenceStorage {
                    supplied_operand_owner: Default::default(),
                    element_type: child,
                },
            }),
            _ => unreachable!("peel_plain_wrapper only records single-child type wrappers"),
        };
        let input = syntax_type_references(syntax_trees)
            .supplied_operand_owner(wrapper)
            .map_err(|reason| {
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)
            })?;
        let owner = crate::lowering::operand_owners::retain(lowerer, input);
        lowered.retain_supplied_operand_owner(owner);
    }
    Ok(lowered)
}

fn lower_type_reference_handle_single(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    type_reference: syntax::types::TypeReferenceHandle,
) -> Result<TypeReference, Diagnostic> {
    let mut alias_iter = syntax_trees
        .type_references
        .type_alias_applications(type_reference)
        .peekable();
    if alias_iter.peek().is_none() {
        return lower_type_reference_contents(lowerer, syntax_trees, type_reference);
    }
    let aliases = alias_iter.cloned().collect::<Vec<_>>();
    let prior_exposure = lowerer.current_authored_expression_exposure.take();
    let frontier = lowerer.alias_definition_references.len();
    for alias in &aliases {
        lowerer
            .alias_definition_references
            .extend_from_slice(&alias.definition_references);
    }
    lowerer.alias_expansion_depth += 1;
    let result = lower_type_reference_contents(lowerer, syntax_trees, type_reference);
    lowerer.alias_expansion_depth -= 1;
    lowerer.alias_definition_references.truncate(frontier);
    lowerer.current_authored_expression_exposure = prior_exposure;
    let mut lowered = result?;
    if let TypeReference::Callable { contract, .. } = &lowered {
        let definition_references = &mut lowerer
            .symbol_resolved_trees
            .tables
            .declarations
            .runtime_callable_contracts
            .get_mut(*contract)
            .definition_references;
        for alias in &aliases {
            definition_references.extend_from_slice(&alias.definition_references);
        }
    }
    for alias in aliases {
        let application = lower_alias_application(lowerer, syntax_trees, alias.application)?;
        let expanded_owner = lowered.supplied_operand_owner();
        let supplied_operand_owner = if expanded_owner.is_valid() {
            expanded_owner
        } else {
            application.supplied_operand_owner()
        };
        lowered = TypeReference::AliasUse {
            expansion: Box::new(lowered),
            application: Box::new(application),
            provenance: Box::new(crate::source_resolved::types::AliasUseProvenance {
                declaration_source: alias.declaration,
                definition_references: alias.definition_references,
            }),
            supplied_operand_owner,
        };
    }
    Ok(lowered)
}

fn lower_type_reference_contents(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    type_reference: syntax::types::TypeReferenceHandle,
) -> Result<TypeReference, Diagnostic> {
    lowerer
        .encountered_pending_type_arguments
        .extend(syntax_type_references(syntax_trees).pending_const_arguments(type_reference));
    if !lowerer.structural_type_equations_pending {
        crate::declarations::generic_data::validate_materialized_type_equations(
            syntax_trees,
            type_reference,
            lowerer.constant_selection.as_ref(),
        )?;
    }
    let mut materialization_source =
        crate::source_resolved::expression::ExpressionHandle::invalid();
    let normalization =
        syntax_type_references(syntax_trees).const_argument_normalization(type_reference);
    if let Some(normalization) = normalization {
        crate::constants::validate_normalized_const_argument(
            syntax_trees,
            syntax_trees.type_references.type_reference(type_reference),
            normalization,
        )?;
        crate::constants::validate_normalized_expression(syntax_trees, normalization)?;
        let derived = lowerer
            .derived_const_argument_expressions
            .contains(&normalization.authored_expression);
        if normalization.authored_expression.is_valid()
            && (!derived || normalization.materialized_expression.is_valid())
        {
            let exposure = derived.then(|| lowerer.current_authored_expression_exposure.take());
            let expression = lower_expression_into_table(
                lowerer,
                syntax_trees,
                normalization.authored_expression,
            );
            if let Some(exposure) = exposure {
                lowerer.current_authored_expression_exposure = exposure;
            }
            let expression = expression?;
            lowerer.pending_const_argument_expressions.push(expression);
            materialization_source = expression;
        }
        for origin in
            syntax_type_references(syntax_trees).const_argument_origins(normalization.selections)
        {
            let exposure = if lowerer.derived_const_argument_origins.contains(origin) {
                None
            } else {
                let authored_here = !crate::constants::constant_initializer_owns_selection(
                    syntax_trees,
                    origin.reference,
                );
                Some(if authored_here {
                    lowerer.current_authored_expression_exposure.unwrap_or(
                    crate::declaration_selection::AuthoredDeclarationSelectionExposure::PrivateImplementation,
                )
                } else {
                    crate::declaration_selection::AuthoredDeclarationSelectionExposure::PrivateImplementation
                })
            };
            lowerer.pending_const_argument_selections.push(
                crate::lowering::lowerer::PendingConstArgumentSelection {
                    origin: origin.clone(),
                    exposure,
                    is_argument_value: origin.reference == normalization.reference,
                },
            );
        }
        for reference in syntax_type_references(syntax_trees)
            .const_argument_builtin_operators(normalization.builtin_operators)
        {
            if lowerer
                .derived_const_argument_builtin_operators
                .contains(reference)
            {
                continue;
            }
            use crate::declaration_selection::{
                AuthoredDeclarationSelectionExposure as Exposure,
                AuthoredDeclarationSelectionIntrinsic as Intrinsic,
                AuthoredDeclarationSelectionKind as Kind,
                AuthoredDeclarationSelectionLateBinding as LateBinding,
            };
            let exposure = if crate::constants::constant_initializer_owns_selection(
                syntax_trees,
                *reference,
            ) {
                Exposure::PrivateImplementation
            } else {
                lowerer
                    .current_authored_expression_exposure
                    .unwrap_or(Exposure::PrivateImplementation)
            };
            let occurrence = lowerer
                .symbol_resolved_trees
                .record_late_bound_authored_declaration_selection(
                    *reference,
                    exposure,
                    Kind::Operator,
                    LateBinding::CheckedOperator,
                )
                .map_err(|error| {
                    Diagnostic::error(format!(
                        "internal compiler error: failed to record normalized builtin operator: {error:?}"
                    ))
                    .with_source_span(*reference)
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)
                })?;
            lowerer
                .symbol_resolved_trees
                .finalize_intrinsic_authored_declaration_selection(
                    occurrence,
                    LateBinding::CheckedOperator,
                    Intrinsic::BuiltinOperator,
                )
                .map_err(|error| {
                    Diagnostic::error(format!(
                        "internal compiler error: failed to finalize normalized builtin operator: {error:?}"
                    ))
                    .with_source_span(*reference)
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)
                })?;
        }
    }
    let lowered = if let Some(normalization) =
        normalization.filter(|normalization| normalization.materialized_expression.is_valid())
    {
        let exposure = lowerer.current_authored_expression_exposure.take();
        let value = lower_expression_into_table(
            lowerer,
            syntax_trees,
            normalization.materialized_expression,
        );
        lowerer.current_authored_expression_exposure = exposure;
        let value = value?;
        lowerer.pending_const_argument_expressions.push(value);
        lowerer
            .symbol_resolved_trees
            .tables
            .bodies
            .expressions
            .retain_materialization_source(value, materialization_source);
        let mut lowered = TypeReference::ConstExpression(
            crate::source_resolved::types::ConstExpressionTypeReference::new(value),
        );
        let input = syntax_type_references(syntax_trees)
            .supplied_operand_owner(type_reference)
            .map_err(|reason| {
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)
            })?;
        let owner = crate::lowering::operand_owners::retain(lowerer, input);
        lowered.retain_supplied_operand_owner(owner);
        lowered
    } else {
        lower_type_reference_node(lowerer, syntax_trees, type_reference)?
    };
    let origin = syntax_type_references(syntax_trees).generic_application_origin(type_reference);
    if origin.is_valid() {
        let application = lower_generic_application_origin(lowerer, syntax_trees, origin)?;
        let instance = lowerer
            .declaration_child_type_references()
            .insert(lowered.clone());
        let application = lowerer
            .declaration_child_type_references()
            .insert(application);
        lowerer
            .symbol_resolved_trees
            .tables
            .types
            .generic_application_origins
            .insert(crate::source_resolved::types::GenericApplicationOrigin {
                instance,
                application,
            });
    }
    Ok(lowered)
}

/*
    The original alias head is source formation, not a closed nominal-data
    synthesis request. Arguments still use the ordinary lowering and const
    custody checks; alias-own carrier/bound admission occurs at the use site.
*/
fn lower_alias_application(
    lowerer: &mut Lowerer,
    syntax: &SyntaxTrees,
    reference: syntax::types::TypeReferenceHandle,
) -> Result<TypeReference, Diagnostic> {
    let syntax::types::TypeReferenceNode::Generic {
        base_name,
        lifetime_arguments,
        arguments,
    } = syntax.type_references.type_reference(reference)
    else {
        return lower_type_reference_node(lowerer, syntax, reference);
    };
    let (arguments, receiving_application) = lower_indexed_argument_slice(
        lowerer,
        syntax,
        || lower_name(syntax, base_name),
        syntax.type_references.type_reference_handles(*arguments),
    )?;
    let owner = syntax
        .type_references
        .supplied_operand_owner(reference)
        .map_err(|reason| {
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)
        })?;
    let supplied_operand_owner = crate::lowering::operand_owners::retain(lowerer, owner);
    Ok(TypeReference::Generic(GenericTypeReference::new(
        GenericTypeReferenceStorage {
            supplied_operand_owner,
            openings: HandleSpan::empty(),
            receiving_application,
            base_symbol: SymbolHandle::invalid(),
            base_name: crate::lowering::name::lower_name(syntax, base_name),
            lifetime_arguments: lower_names(syntax, lifetime_arguments),
            arguments,
        },
    )))
}

/*
    An already synthesized instance retains its generic tuple as identity
    metadata, not as an unspecialized application. Its argument types still
    take ordinary lowering and checking; only this outer metadata node bypasses
    the requirement that executable type equations have been specialized.
*/
pub(crate) fn lower_generic_application_origin(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    origin: syntax::types::TypeReferenceHandle,
) -> Result<TypeReference, Diagnostic> {
    if !matches!(
        syntax_trees.type_references.type_reference(origin),
        TypeReferenceNode::Generic { .. }
    ) {
        return Err(
            Diagnostic::error("generic instance origin must retain a generic application")
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect),
        );
    }
    lower_type_reference_node(lowerer, syntax_trees, origin)
}

/// An annotation can open hidden slots without changing the package's public arguments.
fn lower_package_arguments<'a>(
    lowerer: &mut Lowerer,
    syntax: &'a SyntaxTrees,
    base_name: &syntax::identifier::Identifier,
    arguments: HandleSpan<syntax::types::TypeReferenceHandle>,
) -> Result<
    (
        std::borrow::Cow<'a, [syntax::types::TypeReferenceHandle]>,
        HandleSpan<PackageOpening>,
    ),
    Diagnostic,
> {
    use crate::declarations::declaration_selection::package_opening_positions;
    use std::borrow::Cow;

    let supplied = syntax.type_references.type_reference_handles(arguments);
    let is_opening = |argument: &syntax::types::TypeReferenceHandle| {
        matches!(
            syntax.type_references.type_reference(*argument),
            TypeReferenceNode::SomeOpening(_)
        )
    };
    if !supplied.iter().any(is_opening) {
        return Ok((Cow::Borrowed(supplied), HandleSpan::empty()));
    }
    let formals = lowerer
        .constant_selection
        .as_ref()
        .and_then(|selection| {
            selection.generic_parameter_roles(syntax, base_name, &[symbols::SymbolKind::Data])
        })
        .ok_or_else(|| {
            Diagnostic::error("a named opening requires a selected package declaration")
                .with_source_span(base_name.source_span())
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidPackageOpening)
        })?;
    let positions = package_opening_positions(syntax, base_name, &formals, supplied)?;
    let openings = lowerer
        .declaration_child_type_references()
        .package_openings
        .insert_many(
            positions
                .into_iter()
                .map(|(position, name)| PackageOpening {
                    position: position as u32,
                    name: lower_name(syntax, name),
                    symbol: SymbolHandle::invalid(),
                }),
        );
    let public = supplied
        .iter()
        .copied()
        .filter(|argument| !is_opening(argument))
        .collect();
    Ok((Cow::Owned(public), openings))
}

fn lower_type_reference_node(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    type_reference: syntax::types::TypeReferenceHandle,
) -> Result<TypeReference, Diagnostic> {
    let mut lowered = match syntax_trees.type_references.type_reference(type_reference) {
        TypeReferenceNode::Reference {
            referee,
            access,
            lifetime,
        } => Ok(TypeReference::Reference(ReferenceTypeReference {
            storage: ReferenceTypeReferenceStorage {
                supplied_operand_owner: Default::default(),
                referee: lower_type_reference_child(lowerer, syntax_trees, *referee)?,
                access: *access,
                lifetime: lifetime.as_ref().map(|name| lower_name(syntax_trees, name)),
            },
        })),
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => Ok(TypeReference::Constrained(ConstrainedTypeReference {
            storage: ConstrainedTypeReferenceStorage {
                supplied_operand_owner: Default::default(),
                base_type: lower_type_reference_child(lowerer, syntax_trees, *base_type)?,
                constraints: lower_type_constraint_handles(lowerer, syntax_trees, *constraints)?,
            },
        })),
        TypeReferenceNode::FixedArray {
            element_type,
            length,
        } => Ok(TypeReference::FixedArray(FixedArrayTypeReference::new(
            FixedArrayTypeReferenceStorage {
                supplied_operand_owner: Default::default(),
                element_type: lower_type_reference_child(lowerer, syntax_trees, *element_type)?,
                length: lower_fixed_array_length(lowerer, syntax_trees, length)?,
            },
        ))),
        TypeReferenceNode::Slice { element_type } => Ok(TypeReference::Slice(SliceTypeReference {
            storage: SliceTypeReferenceStorage {
                supplied_operand_owner: Default::default(),
                element_type: lower_type_reference_child(lowerer, syntax_trees, *element_type)?,
            },
        })),
        TypeReferenceNode::Generic {
            base_name,
            lifetime_arguments,
            arguments,
        } => {
            let (ordinary, openings) =
                lower_package_arguments(lowerer, syntax_trees, base_name, *arguments)?;
            crate::declarations::generic_data::validate_direct_const_arguments(
                syntax_trees,
                base_name,
                &ordinary,
                lowerer.constant_selection.as_ref(),
            )?;
            let (lowered_arguments, receiving_application) = lower_indexed_argument_slice(
                lowerer,
                syntax_trees,
                || lower_name(syntax_trees, base_name),
                &ordinary,
            )?;
            Ok(TypeReference::Generic(GenericTypeReference::new(
                GenericTypeReferenceStorage {
                    supplied_operand_owner: Default::default(),
                    receiving_application,
                    base_symbol: SymbolHandle::invalid(),
                    base_name: lower_name(syntax_trees, base_name),
                    lifetime_arguments: lower_names(syntax_trees, lifetime_arguments),
                    arguments: lowered_arguments,
                    openings,
                },
            )))
        }
        TypeReferenceNode::ConstructorCarrier(_) | TypeReferenceNode::StaticSelection(_) => Err(
            Diagnostic::error("scoped type selection must resolve to a declared type")
                .with_refusal_kind(
                    diagnostics::ResolutionRefusalKind::InvalidConstructorApplication,
                ),
        ),
        TypeReferenceNode::ConstExpression(expression) => {
            let expression = lower_expression_into_table(lowerer, syntax_trees, *expression)?;
            Ok(TypeReference::ConstExpression(
                crate::source_resolved::types::ConstExpressionTypeReference::new(expression),
            ))
        }
        TypeReferenceNode::Callable { signature } => {
            let contract = lowerer
                .symbol_resolved_trees
                .tables
                .declarations
                .runtime_callable_contracts
                .append(Default::default());
            lowerer.runtime_callable_scopes.retain(contract);
            let exposure = lowerer.current_authored_expression_exposure.unwrap_or(
                crate::declaration_selection::AuthoredDeclarationSelectionExposure::PrivateImplementation,
            );
            let lowered = lowerer.with_authored_expression_exposure(exposure, |lowerer| {
                crate::lowering::state::lower_state_signature_node(
                    lowerer,
                    syntax_trees,
                    syntax_trees.items.state_signature(*signature),
                )
            })?;
            lowerer.runtime_callable_scopes.bind(
                lowered.callable_scope,
                crate::names::runtime_callable_scopes::CallableScopeOwner::Signature(
                    crate::lowering::lowerer::PendingSignatureLocation::RuntimeCallable(contract),
                ),
            );
            let owner = lowered.signature.name.clone();
            lowerer
                .symbol_resolved_trees
                .tables
                .declarations
                .runtime_callable_contracts
                .get_mut(contract)
                .signature = lowered.signature;
            lowerer.pending_signature_service_reaches.push(
                crate::lowering::lowerer::PendingSignatureServiceReach {
                    location: crate::lowering::lowerer::PendingSignatureLocation::RuntimeCallable(
                        contract,
                    ),
                    owner: crate::lowering::lowerer::PendingSignatureOwner::Requirement(owner),
                    reaches:
                        crate::selections::service_reaches::PendingAuthoredServiceReach::Authored {
                            keyword_source_spans: lowered.service_reach_keyword_source_spans,
                            authored: lowered.service_reaches,
                        },
                },
            );
            Ok(TypeReference::Callable {
                contract,
                supplied_operand_owner: Default::default(),
            })
        }
        TypeReferenceNode::Named(name) => Ok(TypeReference::Named {
            supplied_operand_owner: Default::default(),
            symbol: SymbolHandle::invalid(),
            name: lower_name(syntax_trees, name),
        }),
        TypeReferenceNode::SomeOpening(name) => Err(Diagnostic::error(
            "a named opening must refer to the package value's declared `some` position",
        )
        .with_source_span(name.source_span())
        .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidPackageOpening)),
        TypeReferenceNode::Unit => Ok(TypeReference::Unit),
    }?;
    let input = syntax_type_references(syntax_trees)
        .supplied_operand_owner(type_reference)
        .map_err(|reason| {
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)
        })?;
    let owner = crate::lowering::operand_owners::retain(lowerer, input);
    lowered.retain_supplied_operand_owner(owner);
    Ok(lowered)
}

pub(crate) fn lower_fixed_array_length(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    length: &syntax::types::FixedArrayLength,
) -> Result<FixedArrayLength, Diagnostic> {
    Ok(match length {
        syntax::types::FixedArrayLength::Expression(value) => {
            let child = lower_type_reference_child(lowerer, syntax_trees, *value)?;
            if syntax_type_references(syntax_trees)
                .const_argument_normalization(*value)
                .is_some_and(|normalization| !normalization.materialized_expression.is_valid())
                && let Some(name) = syntax_type_references(syntax_trees)
                    .type_reference(*value)
                    .as_named()
            {
                FixedArrayLength::Literal(name.as_str(syntax_trees).parse::<usize>().map_err(
                    |_| {
                        Diagnostic::error("array extent must be a nonnegative host-sized integer")
                            .with_source_span(name.source_span())
                            .with_refusal_kind(
                                diagnostics::ResolutionRefusalKind::InvalidArrayExtent,
                            )
                    },
                )?)
            } else {
                FixedArrayLength::Expression(child)
            }
        }
        syntax::types::FixedArrayLength::Literal(value) => FixedArrayLength::Literal(*value),
        syntax::types::FixedArrayLength::ConstParameter(name) => FixedArrayLength::ConstParameter {
            symbol: SymbolHandle::invalid(),
            name: lower_name(syntax_trees, name),
        },
        syntax::types::FixedArrayLength::ConstCall(name) => FixedArrayLength::ConstCall {
            machine: SymbolHandle::invalid(),
            name: lower_name(syntax_trees, name),
        },
    })
}

fn lower_type_reference_child(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    type_reference: syntax::types::TypeReferenceHandle,
) -> Result<arena::Handle<TypeReference>, Diagnostic> {
    let type_reference = lower_type_reference_handle(lowerer, syntax_trees, type_reference)?;

    Ok(lowerer
        .declaration_child_type_references()
        .append(type_reference))
}

pub(crate) fn lower_child_type_references(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    arguments: HandleSpan<syntax::types::TypeReferenceHandle>,
) -> Result<HandleSpan<TypeReference>, Diagnostic> {
    if arguments.is_empty() {
        return Ok(HandleSpan::empty());
    }
    lower_child_type_slice(
        lowerer,
        syntax_trees,
        syntax_trees
            .type_references
            .type_reference_handles(arguments),
    )
}

fn lower_child_type_slice(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    arguments: &[syntax::types::TypeReferenceHandle],
) -> Result<HandleSpan<TypeReference>, Diagnostic> {
    if arguments.is_empty() {
        return Ok(HandleSpan::empty());
    }
    let mut lowered = Vec::with_capacity(arguments.len());

    for argument in arguments {
        lowered.push(lower_type_reference_handle(
            lowerer,
            syntax_trees,
            *argument,
        )?);
    }

    Ok(lowerer
        .declaration_child_type_references()
        .insert_many(lowered))
}

pub(crate) fn lower_type_constraint_handles(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    constraints: HandleSpan<syntax::types::TypeConstraintNode>,
) -> Result<HandleSpan<TypeConstraint>, Diagnostic> {
    if constraints.is_empty() {
        return Ok(HandleSpan::empty());
    }
    let mut lowered = Vec::with_capacity(constraints.len());

    for constraint in syntax_trees.type_references.constraints(constraints) {
        lowered.push(lower_type_constraint_handle(
            lowerer,
            syntax_trees,
            constraint,
        )?);
    }

    Ok(lowerer
        .symbol_resolved_trees
        .tables
        .types
        .constraints
        .insert_many(lowered))
}

fn lower_type_constraint_handle(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    constraint: &syntax::types::TypeConstraintNode,
) -> Result<TypeConstraint, Diagnostic> {
    match constraint {
        syntax::types::TypeConstraintNode::Named(name) => {
            Ok(TypeConstraint::Named(lower_name(syntax_trees, name)))
        }
        syntax::types::TypeConstraintNode::Domain(domain) => {
            let (arguments, receiving_application) = lower_indexed_argument_slice(
                lowerer,
                syntax_trees,
                || lower_name(syntax_trees, &domain.name),
                syntax_trees
                    .type_references
                    .type_reference_handles(domain.arguments),
            )?;
            Ok(TypeConstraint::Domain(DomainConstraint {
                name: lower_name(syntax_trees, &domain.name),
                arguments,
                receiving_application,
            }))
        }

        syntax::types::TypeConstraintNode::ArithmeticDomain(domain) => {
            Ok(TypeConstraint::ArithmeticDomain(*domain))
        }
    }
}

/*
    Lower one indexed application's argument positions: every argument becomes
    a child type reference, and the const-argument selections the arguments
    retain receive the slot custody that ties each value to the parameter that
    received it. Ordinary data applications, indexed domain constraints and
    membership facts all read their arguments through this one operation.
*/
pub(crate) fn lower_indexed_application_arguments(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    base_name: crate::source_resolved::name::DiagnosticName,
    arguments: HandleSpan<syntax::types::TypeReferenceHandle>,
) -> Result<
    (
        HandleSpan<TypeReference>,
        crate::source_resolved::types::ReceivingApplicationHandle,
    ),
    Diagnostic,
> {
    lower_indexed_argument_slice(
        lowerer,
        syntax_trees,
        || base_name,
        syntax_trees
            .type_references
            .type_reference_handles(arguments),
    )
}

fn lower_indexed_argument_slice(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    base_name: impl FnOnce() -> crate::source_resolved::name::DiagnosticName,
    arguments: &[syntax::types::TypeReferenceHandle],
) -> Result<
    (
        HandleSpan<TypeReference>,
        crate::source_resolved::types::ReceivingApplicationHandle,
    ),
    Diagnostic,
> {
    if arguments.is_empty() {
        return Ok((HandleSpan::empty(), arena::Handle::invalid()));
    }
    let selection_start = lowerer.pending_const_argument_selections.len();
    let lowered = lower_child_type_slice(lowerer, syntax_trees, arguments)?;
    if lowerer.pending_const_argument_selections.len() == selection_start {
        return Ok((lowered, arena::Handle::invalid()));
    }
    let slot_start = lowerer.pending_const_argument_slots.len();
    retain_const_argument_slots(lowerer, syntax_trees, arguments, lowered, selection_start);
    let application = if lowerer.pending_const_argument_slots.len() != slot_start {
        let application = lowerer
            .declaration_child_type_references()
            .receiving_applications
            .insert(crate::source_resolved::types::ReceivingApplication {
                name: base_name(),
                arguments: lowered,
                ..Default::default()
            });
        for slot in &mut lowerer.pending_const_argument_slots[slot_start..] {
            slot.application = application;
        }
        application
    } else {
        arena::Handle::invalid()
    };
    Ok((lowered, application))
}

/*
    Both ordinary data applications and indexed domain constraints own their
    exact argument spans. Carry that relationship privately through resolution;
    source names and equal encoded atoms cannot reconstruct a receiving slot.
*/
pub(in crate::lowering) fn retain_const_argument_slots(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    arguments: &[syntax::types::TypeReferenceHandle],
    lowered_arguments: HandleSpan<TypeReference>,
    selection_start: usize,
) {
    for (ordinal, argument) in arguments.iter().enumerate() {
        let Some(normalization) =
            syntax_type_references(syntax_trees).const_argument_normalization(*argument)
        else {
            continue;
        };
        for selected in
            syntax_type_references(syntax_trees).const_argument_origins(normalization.selections)
        {
            for (selection, pending) in lowerer
                .pending_const_argument_selections
                .iter()
                .enumerate()
                .skip(selection_start)
            {
                if pending.origin == *selected {
                    lowerer.pending_const_argument_slots.push(
                        crate::lowering::lowerer::PendingConstArgumentSlot {
                            selection,
                            application: arena::Handle::invalid(),
                            arguments: lowered_arguments,
                            ordinal,
                        },
                    );
                }
            }
        }
    }
}
