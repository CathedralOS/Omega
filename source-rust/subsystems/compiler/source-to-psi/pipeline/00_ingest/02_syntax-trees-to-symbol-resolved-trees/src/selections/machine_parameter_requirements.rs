/*
    Nominal machine-parameter requirements and trait requirement-identity
    arguments.

    Both resolve once top-level symbols and direct trait requirements exist,
    staged before mutation so one bad binder cannot leave a partially
    normalized program behind.
*/

use crate::selections::signature_free_requirements::{
    SignatureFreeRequirementResolutionError, resolve_signature_free_requirement,
};
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_resolved::data::{MachineParameterContract, TypeParameterKind};
use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::types::TypeReference;
use diagnostics::{Diagnostic, ResolutionRefusalKind};

/*
    Resolve every authored nominal machine-parameter requirement only after
    top-level symbols and direct trait requirements exist. Resolution is
    staged before mutation so one bad binder cannot leave a partially
    normalized program behind.
*/
pub(crate) fn normalize_nominal_machine_parameter_requirements(
    program: &mut SymbolResolvedTrees,
    first_type_parameter: usize,
    pure_body_completion: bool,
) -> Result<(), Vec<Diagnostic>> {
    let mut replacements = Vec::new();

    for (handle, parameter) in program
        .tables
        .declarations
        .data_type_parameters
        .iter_from(first_type_parameter)
    {
        let Some((requirement, trait_arguments, rendered)) =
            super::authored_nominal_requirement(parameter)
        else {
            continue;
        };
        let exact = resolve_signature_free_requirement(program, requirement)
            .map_err(|error| {
                Diagnostic::error(match error {
                    SignatureFreeRequirementResolutionError::InvalidPath => format!(
                        "named machine parameter `{}` requirement `{rendered}` must name an exact `Trait::requirement`",
                        parameter.name
                    ),
                    SignatureFreeRequirementResolutionError::TraitNotUnique => format!(
                        "nominal machine parameter `{}` requirement `{rendered}` does not resolve to one exact trait",
                        parameter.name
                    ),
                    SignatureFreeRequirementResolutionError::RequirementNotUnique => format!(
                        "nominal machine parameter `{}` requirement `{rendered}` does not resolve to one exact trait requirement; signature-free references reject overloads",
                        parameter.name
                    ),
                })
                .with_refusal_kind(
                    diagnostics::ResolutionRefusalKind::InvalidRequirementReference,
                )
            })
            .map_err(|diagnostic| vec![diagnostic])?;
        replacements.push((
            handle,
            exact.trait_definition.symbol,
            exact.requirement.symbol,
            requirement.clone(),
            *trait_arguments,
        ));
    }

    if replacements.is_empty() && pure_body_completion {
        return Ok(());
    }

    for (handle, trait_definition, requirement, authored_path, trait_arguments) in replacements {
        let parameter = program
            .tables
            .declarations
            .data_type_parameters
            .get_mut(handle);
        parameter.kind = TypeParameterKind::Machine {
            contract: MachineParameterContract::Nominal {
                trait_definition,
                requirement,
                authored_path,
                trait_arguments,
            },
        };
    }

    crate::names::assign_nominal_machine_requirement_arguments(program)?;
    Ok(())
}

/// A direct callback belongs to the declaring operation, even if no build
/// selects a native provider for it. Check after nominal normalization so an
/// unresolved owner left as a const type cannot reach signature lowering.
pub(crate) fn validate_native_callback_binders(
    program: &SymbolResolvedTrees,
    first_trait: usize,
) -> Result<(), Diagnostic> {
    let signatures = program
        .traits
        .iter()
        .skip(first_trait)
        .filter(|owner| owner.is_boundary)
        .flat_map(|owner| program.trait_machine_signatures(owner.machines));
    for signature in signatures {
        let callbacks = &signature.native_callback_parameters;
        for (index, callback) in callbacks.iter().enumerate() {
            let name = callback.name.as_str();
            let binder = callback.binder.as_str();
            if program
                .state_parameters(signature.parameters)
                .iter()
                .any(|p| p.name.as_str() == name)
            {
                return Err(Diagnostic::error(format!(
                    "native callback parameter `{name}` repeats a runtime parameter name"
                ))
                .with_refusal_kind(ResolutionRefusalKind::DuplicateParameter)
                .with_source_span(callback.name.source_span()));
            }
            let Some(parameter) = program
                .data_type_parameters(signature.type_parameters)
                .iter()
                .find(|parameter| parameter.name.as_str() == binder)
            else {
                return Err(Diagnostic::error(format!(
                    "native callback parameter `{name}` names unknown machine binder `{binder}`"
                ))
                .with_refusal_kind(ResolutionRefusalKind::InvalidRequirementReference)
                .with_source_span(callback.binder.source_span()));
            };
            if !matches!(
                parameter.kind,
                TypeParameterKind::Machine {
                    contract: MachineParameterContract::Nominal { .. }
                }
            ) {
                let span = match &parameter.kind {
                    TypeParameterKind::Const {
                        type_reference: TypeReference::Named { name, .. },
                    } => name.source_span(),
                    _ => parameter.name.source_span(),
                };
                return Err(Diagnostic::error(format!(
                    "native callback `{name}` needs one exact trait requirement for `{binder}`"
                ))
                .with_refusal_kind(ResolutionRefusalKind::InvalidRequirementReference)
                .with_source_span(span));
            }
            if callbacks[..index]
                .iter()
                .any(|prior| prior.binder.as_str() == binder)
            {
                return Err(Diagnostic::error(format!(
                    "native callback binder `{binder}` is assigned to more than one parameter"
                ))
                .with_refusal_kind(ResolutionRefusalKind::DuplicateParameter)
                .with_source_span(callback.binder.source_span()));
            }
        }
    }
    Ok(())
}

/*
    Bind trait-level requirement-identity arguments after the complete trait
    catalog exists. The generic argument carrier is shared with type arguments,
    but this slot accepts only one exact signature-free `Trait::requirement`
    declaration or a selected free-machine entry. Ordinary types and scalar
    literals cannot supply callable identities.
*/
pub(crate) fn normalize_trait_machine_requirement_arguments(
    program: &mut SymbolResolvedTrees,
    first_conformance: usize,
) -> Result<(), Diagnostic> {
    if program.conformances.len() <= first_conformance {
        return Ok(());
    }
    let mut replacements = Vec::new();

    for conformance in program.conformances.iter().skip(first_conformance) {
        let Some(trait_definition) = program.trait_definition(conformance.trait_symbol) else {
            continue;
        };
        let conformance_parameters = program.data_type_parameters(conformance.type_parameters);
        let parameters = program.trait_type_parameters(trait_definition);
        let arguments = program.child_type_references(conformance.arguments);
        for (index, (parameter, argument)) in parameters.iter().zip(arguments).enumerate() {
            if let TypeParameterKind::Const { type_reference } = &parameter.kind
                && is_callable_info_type_reference(program, type_reference)
            {
                if !is_callable_info_argument(program, conformance_parameters, argument) {
                    return Err(Diagnostic::error(format!(
                        "trait `CallableInfo` argument for `{}` must be a `|reflect|::callable(..)` description",
                        parameter.name
                    ))
                    .with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::NonCallableRequirementArgument,
                    )
                    .with_source_span(conformance.trait_name.source_span()));
                }
                continue;
            }
            if !matches!(
                parameter.kind,
                TypeParameterKind::Machine {
                    contract: MachineParameterContract::RequirementIdentity
                }
            ) {
                continue;
            }
            let TypeReference::Named { symbol, name, .. } = argument else {
                if is_non_callable_argument(program, argument) {
                    return Err(Diagnostic::error(format!(
                        "trait machine requirement argument for `{}` must identify a callable declaration",
                        parameter.name
                    ))
                    .with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::NonCallableRequirementArgument,
                    )
                    .with_source_span(conformance.trait_name.source_span()));
                }
                continue;
            };
            let is_trait_requirement = |candidate: symbols::SymbolHandle| {
                let parent = program.symbols.get(candidate).parent;
                parent.is_valid()
                    && program.trait_definition(parent).is_some_and(|definition| {
                        program
                            .trait_machine_signatures(definition.machines)
                            .iter()
                            .any(|requirement| requirement.symbol == candidate)
                    })
            };
            let exact = if symbol.is_valid()
                && program.symbols.get(*symbol).kind == symbols::SymbolKind::State
                && program
                    .symbols
                    .source_reference_can_see_symbol(name.source_span(), *symbol)
                && !is_trait_requirement(*symbol)
            {
                *symbol
            } else {
                let argument_path: Vec<DiagnosticName> = name
                    .as_str()
                    .split("::")
                    .map(|segment| DiagnosticName::from_str(segment, name.source_span()))
                    .collect();
                resolve_signature_free_requirement(program, &argument_path)
                    .map(|exact| exact.requirement.symbol)
                    .map_err(|error| {
                        Diagnostic::error(format!(
                            "trait machine requirement argument `{}` {}",
                            name.as_str(),
                            requirement_resolution_reason(error)
                        ))
                        .with_refusal_kind(
                            diagnostics::ResolutionRefusalKind::InvalidRequirementReference,
                        )
                    })?
            };
            let handle = conformance
                .arguments
                .handle_at(u32::try_from(index).expect("trait argument index fits u32"));
            replacements.push((handle, exact));
        }
    }

    for (handle, requirement) in replacements {
        let TypeReference::Named { symbol, .. } = program
            .tables
            .declarations
            .child_type_references
            .get_mut(handle)
        else {
            unreachable!("staged requirement-identity argument remains a name")
        };
        *symbol = requirement;
    }
    Ok(())
}

fn is_callable_info_type_reference(
    program: &SymbolResolvedTrees,
    reference: &TypeReference,
) -> bool {
    use language_core::core_vocabulary::{CoreVocabulary, ReflectionDeclaration};
    match reference {
        TypeReference::Named { symbol, .. } => {
            symbol.is_valid()
                && program.symbols.core_vocabulary(*symbol)
                    == Some(CoreVocabulary::Reflection(
                        ReflectionDeclaration::CallableInfo,
                    ))
        }
        TypeReference::Generic(application) => {
            application.base_symbol.is_valid()
                && program.symbols.core_vocabulary(application.base_symbol)
                    == Some(CoreVocabulary::Reflection(
                        ReflectionDeclaration::CallableInfo,
                    ))
        }
        TypeReference::AliasUse { expansion, .. } => {
            is_callable_info_type_reference(program, expansion)
        }
        _ => false,
    }
}

fn is_callable_info_argument(
    program: &SymbolResolvedTrees,
    enclosing_parameters: &[crate::source_resolved::data::TypeParameter],
    argument: &TypeReference,
) -> bool {
    use crate::source_resolved::expression::ExpressionNode;
    use language_core::core_vocabulary::{CoreVocabulary, ReflectionDeclaration};
    let is_forwarded_callable_info_binder = |symbol: symbols::SymbolHandle| {
        symbol.is_valid()
            && enclosing_parameters.iter().any(|parameter| {
                parameter.symbol == symbol
                    && matches!(
                        &parameter.kind,
                        TypeParameterKind::Const { type_reference }
                            if is_callable_info_type_reference(program, type_reference)
                    )
            })
    };
    match argument {
        TypeReference::ConstExpression(value) => {
            match crate::tables::body_expressions(program).expression(value.expression) {
                ExpressionNode::Call(call) => {
                    let mut target = call.target_symbol;
                    if !program.symbols.symbols().nodes().is_valid(target) {
                        return false;
                    }
                    if program.symbols.get(target).kind == symbols::SymbolKind::State {
                        target = program.symbols.get(target).parent;
                    }
                    program.symbols.core_vocabulary(target)
                        == Some(CoreVocabulary::Reflection(ReflectionDeclaration::Callable))
                }
                ExpressionNode::Name(path) if !path.static_application.is_valid() => {
                    is_forwarded_callable_info_binder(path.symbol)
                }
                _ => false,
            }
        }
        TypeReference::Named { symbol, .. } => is_forwarded_callable_info_binder(*symbol),
        TypeReference::AliasUse { expansion, .. } => {
            is_callable_info_argument(program, enclosing_parameters, expansion)
        }
        _ => false,
    }
}

// An application or static expression can still select a declaration during evaluation.
// Source type constructors and plain scalar literals already have a different kind.
fn is_non_callable_argument(program: &SymbolResolvedTrees, argument: &TypeReference) -> bool {
    use crate::source_resolved::expression::ExpressionNode;

    match argument {
        TypeReference::Reference(_)
        | TypeReference::Slice(_)
        | TypeReference::FixedArray(_)
        | TypeReference::Unit
        | TypeReference::Callable { .. } => true,
        TypeReference::Generic(application) => {
            application.base_symbol.is_valid()
                && program.symbols.get(application.base_symbol).kind == symbols::SymbolKind::Data
        }
        TypeReference::ConstExpression(value) => matches!(
            crate::tables::body_expressions(program).expression(value.expression),
            ExpressionNode::Boolean(_)
                | ExpressionNode::Float(_)
                | ExpressionNode::UndeterminedNaN(_)
                | ExpressionNode::Integer(_)
                | ExpressionNode::String(_)
                | ExpressionNode::ArrayLiteral(_)
        ),
        TypeReference::AliasUse { expansion, .. } => is_non_callable_argument(program, expansion),
        TypeReference::Named { .. } | TypeReference::Constrained(_) => false,
    }
}

/* The diagnostic sentences for the shared resolution law's error variants. */
fn requirement_resolution_reason(error: SignatureFreeRequirementResolutionError) -> &'static str {
    match error {
        SignatureFreeRequirementResolutionError::InvalidPath => {
            "expected one exact `Trait::requirement` path"
        }
        SignatureFreeRequirementResolutionError::TraitNotUnique => {
            "path does not resolve to one exact trait"
        }
        SignatureFreeRequirementResolutionError::RequirementNotUnique => {
            "path does not resolve to one exact trait requirement; signature-free references reject overloads"
        }
    }
}
