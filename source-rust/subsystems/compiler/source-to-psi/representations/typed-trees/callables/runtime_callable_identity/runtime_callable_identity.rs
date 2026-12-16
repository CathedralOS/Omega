//! Changing the selected machine must not change a callable type.
//!
//! Compare the signature's own parameters by position while keeping surrounding
//! generic arguments in scope. Structured identities let nested types and
//! contract facts retain their declaration references.

mod contracts;
#[cfg(test)]
mod tests;

pub(crate) use contracts::machine_contract;
#[cfg(test)]
use contracts::nominal_proposition_endpoint;
use contracts::{callbacks, clauses, conformances, invocations, reach, termination};

use crate::source_state::TypedTrees;
use crate::source_state::callable_values::RuntimeCallableContractHandle;
use crate::source_state::contract_structure::{
    self, ContractIdentityContext, DeclaredContractFact, DeclaredContractKind,
};
use crate::source_state::data::{MachineParameterContract, TypeParameterKind};
use crate::source_state::domain::ProofFact;
use crate::source_state::expression::StaticMachineArgument;
use crate::source_state::proposition::PropositionApplication;
use crate::source_state::signature::{
    AuthoredInvocationTarget, SignatureContractKind, StateSignature,
};
use crate::source_state::type_identity::{
    AppliedTypeIdentityScope, IndexIdentityArgument, LifetimeParameterIdentity, TypeIdentityRequest,
};
use crate::source_state::type_system::type_identity::constraint_identity::{atom, compound};
use crate::source_state::type_system::type_identity::identity_context::{
    TypeIdentityContext, normalize_type_reference,
};
use crate::source_state::type_system::type_identity::substitution;
use crate::source_state::types::TypeReferenceHandle;
use application_identity::type_identity::vocabulary::CallableForm;
use application_identity::type_identity::vocabulary::IndexForm;
use application_identity::type_identity::vocabulary::Label;
use application_identity::type_identity::vocabulary::TypeForm;
use std::cell::Cell;
use symbols::SymbolHandle;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RuntimeCallableIdentityError {
    MissingContract,
    MissingSignature,
    RecursiveSignature,
    UnresolvedType,
    UnresolvedSymbol,
    UnresolvedContractFact,
    UnresolvedStaticContract,
    UnresolvedServiceReach,
    UnresolvedInvocation,
    UnresolvedProgress,
}

impl RuntimeCallableIdentityError {
    pub const fn reason(self) -> &'static str {
        match self {
            Self::MissingContract => "callable identity names no retained contract",
            Self::MissingSignature => "callable identity has no complete signature owner",
            Self::RecursiveSignature => "callable identity contains a cyclic signature",
            Self::UnresolvedType => "callable identity contains an unresolved type or lifetime",
            Self::UnresolvedSymbol => "callable identity contains an unresolved declaration",
            Self::UnresolvedContractFact => {
                "callable identity contains an unresolved contract fact"
            }
            Self::UnresolvedStaticContract => {
                "callable identity contains an unresolved static binder contract"
            }
            Self::UnresolvedServiceReach => {
                "callable identity contains an unresolved service ceiling"
            }
            Self::UnresolvedInvocation => {
                "callable identity contains an unresolved invocation target"
            }
            Self::UnresolvedProgress => {
                "callable identity contains an unresolved termination premise"
            }
        }
    }
}

impl std::fmt::Display for RuntimeCallableIdentityError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(self.reason())
    }
}

impl std::error::Error for RuntimeCallableIdentityError {}

type IdentityResult<T> = Result<T, RuntimeCallableIdentityError>;

fn record(role: &str, children: impl IntoIterator<Item = String>) -> String {
    compound(
        CallableForm::Record,
        std::iter::once(atom(Label::Kind, role)).chain(children),
    )
}

fn scalar(role: &str, value: &str) -> String {
    compound(
        CallableForm::Atom,
        [atom(Label::Kind, role), atom(Label::Encoding, value)],
    )
}

fn name(role: &str, value: &str) -> String {
    compound(
        CallableForm::Name,
        [atom(Label::Kind, role), atom(Label::Symbol, value)],
    )
}

fn index(role: &str, value: String) -> String {
    compound(CallableForm::Index, [atom(Label::Kind, role), value])
}

fn typed(role: &str, value: String) -> String {
    compound(CallableForm::Type, [atom(Label::Kind, role), value])
}

fn symbol(
    program: &TypedTrees,
    selected: SymbolHandle,
    context: &TypeIdentityContext<'_>,
) -> IdentityResult<String> {
    if !selected.is_valid() {
        return Err(RuntimeCallableIdentityError::UnresolvedSymbol);
    }
    Ok(context.name(program, selected, ""))
}

/// A signature without `->`, such as `data Step = machine();` or
/// `machine tick() {}`, returns Unit; it has no result type reference. It is
/// spelled as the Unit type is, so `machine()` names the same callable type
/// in an alias and in a selected machine. A result that names a type the
/// table does not hold is still unresolved.
fn result_text(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
    context: &TypeIdentityContext<'_>,
) -> IdentityResult<String> {
    use application_identity::type_identity::vocabulary::Spelled;
    if !reference.is_valid() {
        return Ok(TypeForm::Unit.spelling().to_owned());
    }
    type_text(program, reference, context)
}

fn type_text(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
    context: &TypeIdentityContext<'_>,
) -> IdentityResult<String> {
    if !program.contains_type_reference(reference) {
        return Err(RuntimeCallableIdentityError::UnresolvedType);
    }
    Ok(normalize_type_reference(program, reference, context))
}

pub(crate) fn normalize_contract(
    program: &TypedTrees,
    contract: RuntimeCallableContractHandle,
    context: &TypeIdentityContext<'_>,
) -> IdentityResult<String> {
    with_contract_scope(program, contract, context, |signature, context| {
        let behavioral = normalize_signature(program, signature, context)?;
        let contract = if program.trait_machine_signature(signature.symbol).is_some() {
            record(
                "nominal-requirement",
                [
                    name("requirement", &symbol(program, signature.symbol, context)?),
                    behavioral,
                ],
            )
        } else {
            behavioral
        };
        Ok(compound(TypeForm::Callable, [contract]))
    })
}

fn with_contract_scope<T>(
    program: &TypedTrees,
    contract: RuntimeCallableContractHandle,
    context: &TypeIdentityContext<'_>,
    use_scope: impl FnOnce(&StateSignature, &TypeIdentityContext<'_>) -> IdentityResult<T>,
) -> IdentityResult<T> {
    if !program.runtime_callable_contracts.is_valid(contract) {
        return Err(RuntimeCallableIdentityError::MissingContract);
    }
    let invalid = Cell::new(false);
    let retained = program.runtime_callable_contract(contract);
    let mut owners = context.callable_scope_owners.to_vec();
    owners.push((retained.signature.symbol, retained.lexical_owner));
    let context = TypeIdentityContext {
        structural_callable_identity: true,
        callable_scope_owners: &owners,
        invalid_application: Some(&invalid),
        invalid_index_argument: Some(&invalid),
        missing_exact_nominal_owner: Some(&invalid),
        ..*context
    };
    let signature = &retained.signature;
    let result = use_scope(signature, &context)?;
    if invalid.get() {
        return Err(RuntimeCallableIdentityError::UnresolvedType);
    }
    Ok(result)
}

fn with_signature_scope<T>(
    program: &TypedTrees,
    signature: &StateSignature,
    context: &TypeIdentityContext<'_>,
    use_scope: impl FnOnce(&TypeIdentityContext<'_>) -> IdentityResult<T>,
) -> IdentityResult<T> {
    if !signature.symbol.is_valid() {
        return Err(RuntimeCallableIdentityError::MissingSignature);
    }
    if context
        .active_callable_signatures
        .iter()
        .any(|active| std::ptr::eq(*active, signature))
    {
        return Err(RuntimeCallableIdentityError::RecursiveSignature);
    }
    let generics = program.state_signature_type_parameters(signature);
    let parameters = program.state_signature_parameters(signature);
    if generics
        .iter()
        .any(|parameter| !parameter.symbol.is_valid())
        || parameters
            .iter()
            .any(|parameter| !parameter.symbol.is_valid())
        || signature
            .conformance_bounds
            .iter()
            .any(|bound| !bound.binder.is_valid())
    {
        return Err(RuntimeCallableIdentityError::MissingSignature);
    }
    let own_count = generics.len() + parameters.len() + signature.conformance_bounds.len();
    let mut own_symbols = Vec::with_capacity(own_count);
    own_symbols.extend(generics.iter().map(|parameter| parameter.symbol));
    own_symbols.extend(parameters.iter().map(|parameter| parameter.symbol));
    own_symbols.extend(
        signature
            .conformance_bounds
            .iter()
            .map(|bound| bound.binder),
    );
    let depth = context.active_callable_signatures.len();
    let owned_binders;
    let binders: &[(SymbolHandle, String)] = if own_symbols.is_empty() {
        context.binders
    } else {
        let mut combined = Vec::with_capacity(own_count + context.binders.len());
        combined.extend(
            generics
                .iter()
                .enumerate()
                .map(|(ordinal, parameter)| (parameter.symbol, format!("$C{depth}G{ordinal}"))),
        );
        combined.extend(
            parameters
                .iter()
                .enumerate()
                .map(|(ordinal, parameter)| (parameter.symbol, format!("$C{depth}V{ordinal}"))),
        );
        combined.extend(
            signature
                .conformance_bounds
                .iter()
                .enumerate()
                .map(|(ordinal, bound)| (bound.binder, format!("$C{depth}E{ordinal}"))),
        );
        combined.extend(
            context
                .binders
                .iter()
                .filter(|(symbol, _)| !own_symbols.contains(symbol))
                .cloned(),
        );
        owned_binders = combined;
        &owned_binders
    };
    let owned_substitutions;
    let owned_starts;
    let (substitutions, starts): (&[(SymbolHandle, TypeReferenceHandle)], &[usize]) = if own_symbols
        .is_empty()
        || !context
            .substitutions
            .iter()
            .any(|(symbol, _)| own_symbols.contains(symbol))
    {
        (context.substitutions, context.substitution_scope_starts)
    } else {
        owned_substitutions = context
            .substitutions
            .iter()
            .filter(|(symbol, _)| !own_symbols.contains(symbol))
            .copied()
            .collect::<Vec<_>>();
        owned_starts = context
            .substitution_scope_starts
            .iter()
            .map(|start| {
                context.substitutions[..(*start).min(context.substitutions.len())]
                    .iter()
                    .filter(|(symbol, _)| !own_symbols.contains(symbol))
                    .count()
            })
            .collect::<Vec<_>>();
        (&owned_substitutions, &owned_starts)
    };
    let owned_index_substitutions;
    let index_substitutions = if own_symbols.is_empty()
        || !context
            .index_substitutions
            .iter()
            .any(|(symbol, _)| own_symbols.contains(symbol))
    {
        context.index_substitutions
    } else {
        owned_index_substitutions = context
            .index_substitutions
            .iter()
            .filter(|(symbol, _)| !own_symbols.contains(symbol))
            .copied()
            .collect::<Vec<_>>();
        &owned_index_substitutions
    };
    let owned_scope_arguments;
    let owned_scopes;
    let scopes = if context.application_scopes.is_empty()
        || !context.application_scopes.iter().any(|scope| {
            scope.declaration == signature.symbol
                || (!own_symbols.is_empty()
                    && scope
                        .arguments
                        .iter()
                        .any(|(symbol, _)| own_symbols.contains(symbol)))
        }) {
        context.application_scopes
    } else {
        let kept_scopes: Vec<&AppliedTypeIdentityScope<'_>> = context
            .application_scopes
            .iter()
            .filter(|scope| scope.declaration != signature.symbol)
            .collect();
        owned_scope_arguments = kept_scopes
            .iter()
            .map(|scope| {
                if own_symbols.is_empty() {
                    Vec::new()
                } else {
                    scope
                        .arguments
                        .iter()
                        .filter(|(symbol, _)| !own_symbols.contains(symbol))
                        .copied()
                        .collect::<Vec<_>>()
                }
            })
            .collect::<Vec<_>>();
        owned_scopes = kept_scopes
            .into_iter()
            .zip(&owned_scope_arguments)
            .map(|(scope, arguments)| AppliedTypeIdentityScope {
                arguments: if own_symbols.is_empty() {
                    scope.arguments
                } else {
                    arguments
                },
                ..*scope
            })
            .collect::<Vec<_>>();
        &owned_scopes
    };
    let owned_lifetimes;
    let lifetimes =
        if signature.lifetime_parameters.is_empty()
            && !context
                .lifetime_binders
                .iter()
                .any(|(identity, _)| identity.declaration == signature.symbol)
        {
            context.lifetime_binders
        } else {
            let first_lifetime = context
                .lifetime_binders
                .iter()
                .map(|(_, ordinal)| *ordinal)
                .max()
                .map_or(0, |ordinal| ordinal + 1);
            let mut combined = Vec::with_capacity(
                signature.lifetime_parameters.len() + context.lifetime_binders.len(),
            );
            combined.extend(signature.lifetime_parameters.iter().enumerate().map(
                |(ordinal, _)| {
                    (
                        LifetimeParameterIdentity {
                            declaration: signature.symbol,
                            ordinal,
                        },
                        first_lifetime + ordinal,
                    )
                },
            ));
            combined.extend(
                context
                    .lifetime_binders
                    .iter()
                    .filter(|(identity, _)| identity.declaration != signature.symbol)
                    .copied(),
            );
            owned_lifetimes = combined;
            &owned_lifetimes
        };
    let owned_resolved_lifetimes;
    let resolved_lifetimes = if context.resolved_lifetimes.is_empty()
        || !context
            .resolved_lifetimes
            .iter()
            .any(|(identity, _)| identity.declaration == signature.symbol)
    {
        context.resolved_lifetimes
    } else {
        owned_resolved_lifetimes = context
            .resolved_lifetimes
            .iter()
            .filter(|(identity, _)| identity.declaration != signature.symbol)
            .copied()
            .collect::<Vec<_>>();
        &owned_resolved_lifetimes
    };
    let mut active = Vec::with_capacity(context.active_callable_signatures.len() + 1);
    active.extend_from_slice(context.active_callable_signatures);
    active.push(signature);
    let nested = TypeIdentityContext {
        binders,
        substitutions,
        substitution_scope_starts: starts,
        index_substitutions,
        application_scopes: scopes,
        application_owner: signature.symbol,
        lifetime_binders: lifetimes,
        resolved_lifetimes,
        active_callable_signatures: &active,
        ..*context
    };
    use_scope(&nested)
}

pub(crate) fn normalize_signature(
    program: &TypedTrees,
    signature: &StateSignature,
    context: &TypeIdentityContext<'_>,
) -> IdentityResult<String> {
    with_signature_scope(program, signature, context, |nested| {
        let generics = program.state_signature_type_parameters(signature);
        let parameters = program.state_signature_parameters(signature);
        let depth = nested.active_callable_signatures.len() - 1;
        let static_binders = generics
            .iter()
            .map(|parameter| {
                let kind = match &parameter.kind {
                    TypeParameterKind::Type => scalar("kind", "type"),
                    TypeParameterKind::Implementation => scalar("kind", "implementation"),
                    TypeParameterKind::Const { type_reference } => record(
                        "const",
                        [typed("type", type_text(program, *type_reference, nested)?)],
                    ),
                    TypeParameterKind::Value { type_reference } => record(
                        "value",
                        [typed("type", type_text(program, *type_reference, nested)?)],
                    ),
                    TypeParameterKind::Proof { contract } => record(
                        "proof-binder",
                        [normalize_signature(program, contract, nested)?],
                    ),
                    TypeParameterKind::Machine { contract } => {
                        machine_contract(program, contract, nested)?
                    }
                    TypeParameterKind::Proposition { contract } => {
                        let formals = program.state_parameters.span_or_empty(contract.parameters);
                        let mut local = formals
                            .iter()
                            .enumerate()
                            .map(|(ordinal, formal)| {
                                (formal.symbol, format!("$C{depth}P{ordinal}"))
                            })
                            .collect::<Vec<_>>();
                        local.extend(nested.binders.iter().cloned());
                        let context = TypeIdentityContext {
                            binders: &local,
                            ..*nested
                        };
                        record(
                            "proposition",
                            formals
                                .iter()
                                .map(|formal| parameter_shape(program, formal, &context))
                                .collect::<IdentityResult<Vec<_>>>()?,
                        )
                    }
                };
                let mut values = vec![kind];
                if !nested.callable_operand_shape {
                    values.push(properties(parameter.bounds));
                }
                Ok(record("static-binder", values))
            })
            .collect::<IdentityResult<Vec<_>>>()?;
        let parameter_shapes = parameters
            .iter()
            .map(|parameter| parameter_shape(program, parameter, nested))
            .collect::<IdentityResult<Vec<_>>>()?;
        let mut parts = vec![
            record("static-binders", static_binders),
            record("parameters", parameter_shapes),
            typed(
                "result",
                result_text(program, signature.return_type, nested)?,
            ),
        ];
        if !nested.callable_operand_shape {
            parts.push(scalar(
                "lifetime-binders",
                &signature.lifetime_parameters.len().to_string(),
            ));
            parts.push(conformances(program, signature, nested)?);
            parts.push(clauses(program, signature, nested)?);
            parts.push(reach(program, signature, nested)?);
            parts.push(invocations(program, signature, nested)?);
            parts.push(scalar(
                "suspends",
                if signature.suspends { "yes" } else { "no" },
            ));
            parts.push(scalar(
                "blocks",
                if signature.blocks { "yes" } else { "no" },
            ));
            parts.push(termination(program, signature, nested)?);
            parts.push(callbacks(program, signature, nested)?);
        }
        Ok(record("signature", parts))
    })
}

fn parameter_shape(
    program: &TypedTrees,
    parameter: &crate::source_state::signature::StateParameter,
    context: &TypeIdentityContext<'_>,
) -> IdentityResult<String> {
    Ok(record(
        "parameter",
        [
            scalar("mutable", if parameter.is_mutable { "yes" } else { "no" }),
            scalar("constant", if parameter.is_const { "yes" } else { "no" }),
            scalar(
                "relevance",
                if parameter.relevance.is_erased() {
                    "erased"
                } else {
                    "relevant"
                },
            ),
            typed(
                "type",
                type_text(program, parameter.type_reference, context)?,
            ),
        ],
    ))
}

fn properties(bounds: crate::source_state::data::DataProperties) -> String {
    use language_core::Multiplicity;
    let multiplicity = match bounds.multiplicity {
        Multiplicity::Unrestricted => "copy",
        Multiplicity::Affine => "affine",
        Multiplicity::Linear => "linear",
    };
    // Existing callable identities include the absent source-policy marker.
    record(
        "properties",
        [
            scalar("multiplicity", multiplicity),
            scalar("carry", "omitted"),
        ],
    )
}

pub(crate) fn normalize_machine_value(
    program: &TypedTrees,
    value: &crate::source_state::callable_values::MachineValue,
    context: &TypeIdentityContext<'_>,
) -> IdentityResult<String> {
    use crate::source_state::static_applications::StaticMachineBindingValue;
    let invalid = Cell::new(false);
    let context = &TypeIdentityContext {
        structural_callable_identity: true,
        invalid_application: Some(&invalid),
        invalid_index_argument: Some(&invalid),
        missing_exact_nominal_owner: Some(&invalid),
        ..*context
    };
    if !value.selected.symbol.is_valid() {
        return Err(RuntimeCallableIdentityError::UnresolvedSymbol);
    }
    let mut parts = Vec::with_capacity(if value.application.is_valid() { 7 } else { 4 });
    parts.push(index(
        "selection",
        substitution::index_argument(
            program,
            IndexIdentityArgument::StaticArgument(&value.selected),
            context,
        ),
    ));
    parts.push(typed(
        "contract",
        type_text(program, value.type_reference, context)?,
    ));
    if value.application.is_valid() {
        if !program
            .expression_table
            .static_machine_application_is_valid(value.application)
        {
            return Err(RuntimeCallableIdentityError::UnresolvedStaticContract);
        }
        let application = program
            .expression_table
            .static_machine_application(value.application);
        parts.push(name(
            "declaration",
            &symbol(program, application.binding_declaration, context)?,
        ));
        parts.push(name(
            "entry",
            &symbol(program, application.registration_operation, context)?,
        ));
        let bindings = program
            .static_machine_application_bindings(value.application)
            .iter()
            .enumerate()
            .map(|(ordinal, binding)| {
                let supplied = match &binding.value {
                    StaticMachineBindingValue::Type(reference) => {
                        typed("type", type_text(program, *reference, context)?)
                    }
                    StaticMachineBindingValue::Const(reference) => index(
                        "const",
                        substitution::index_argument(
                            program,
                            IndexIdentityArgument::TypeReference(*reference),
                            context,
                        ),
                    ),
                    StaticMachineBindingValue::Machine(argument)
                    | StaticMachineBindingValue::Conformance(argument) => index(
                        "selection",
                        substitution::index_argument(
                            program,
                            IndexIdentityArgument::StaticArgument(argument),
                            context,
                        ),
                    ),
                    StaticMachineBindingValue::Proof(_)
                    | StaticMachineBindingValue::RuntimeValue { .. } => {
                        return Err(RuntimeCallableIdentityError::UnresolvedStaticContract);
                    }
                };
                Ok(record(
                    "binding",
                    [scalar("ordinal", &ordinal.to_string()), supplied],
                ))
            })
            .collect::<IdentityResult<Vec<_>>>()?;
        parts.push(record("application", bindings));
    }
    match (value.conformance.is_valid(), value.requirement.is_valid()) {
        (true, true) => parts.extend([
            name("conformance", &symbol(program, value.conformance, context)?),
            name("requirement", &symbol(program, value.requirement, context)?),
        ]),
        (false, true) => parts.push(name(
            "requirement",
            &symbol(program, value.requirement, context)?,
        )),
        (false, false) => {}
        (true, false) => return Err(RuntimeCallableIdentityError::UnresolvedStaticContract),
    }
    if invalid.get() {
        return Err(RuntimeCallableIdentityError::UnresolvedType);
    }
    Ok(compound(
        IndexForm::MachineValue,
        [record("machine-selection", parts)],
    ))
}

impl TypedTrees {
    pub fn runtime_machine_value_identity(
        &self,
        value: &crate::source_state::callable_values::MachineValue,
        binders: &[(SymbolHandle, String)],
    ) -> IdentityResult<String> {
        normalize_machine_value(
            self,
            value,
            &TypeIdentityContext {
                binders,
                ..Default::default()
            },
        )
    }

    /// Normalize an operand under this exact signature's own positional
    /// binders while retaining surrounding declaration/application identity.
    #[cfg(test)]
    pub fn runtime_callable_proposition_application(
        &self,
        contract: RuntimeCallableContractHandle,
        application: &PropositionApplication,
        binders: &[(SymbolHandle, String)],
    ) -> IdentityResult<crate::source_state::proposition::NormalizedPropositionApplicationIdentity>
    {
        with_contract_scope(
            self,
            contract,
            &TypeIdentityContext {
                binders,
                ..Default::default()
            },
            |signature, context| {
                with_signature_scope(self, signature, context, |scope| {
                    nominal_proposition_endpoint(self, application, scope, &[])
                })
            },
        )
    }

    pub fn runtime_callable_index_identity(
        &self,
        contract: RuntimeCallableContractHandle,
        argument: IndexIdentityArgument<'_>,
        binders: &[(SymbolHandle, String)],
    ) -> IdentityResult<String> {
        with_contract_scope(
            self,
            contract,
            &TypeIdentityContext {
                binders,
                ..Default::default()
            },
            |signature, context| {
                with_signature_scope(self, signature, context, |scope| {
                    Ok(substitution::index_argument(self, argument, scope))
                })
            },
        )
    }

    pub fn runtime_callable_contract_identity(
        &self,
        contract: RuntimeCallableContractHandle,
        binders: &[(SymbolHandle, String)],
    ) -> IdentityResult<String> {
        normalize_contract(
            self,
            contract,
            &TypeIdentityContext {
                binders,
                ..Default::default()
            },
        )
    }

    pub fn runtime_callable_contract_identity_with_lifetimes(
        &self,
        contract: RuntimeCallableContractHandle,
        binders: &[(SymbolHandle, String)],
        lifetime_binders: &[(LifetimeParameterIdentity, usize)],
    ) -> IdentityResult<String> {
        normalize_contract(
            self,
            contract,
            &TypeIdentityContext {
                binders,
                lifetime_binders,
                ..Default::default()
            },
        )
    }

    /// Normalize the complete contract under exact outer region identities.
    /// Signature-owned binders are masked by the same owner as ordinary types.
    #[cfg(test)]
    pub fn runtime_callable_type_identity_in_region_scope(
        &self,
        request: TypeIdentityRequest<'_>,
        lexical_owner: SymbolHandle,
        lifetime_binders: &[(LifetimeParameterIdentity, usize)],
        resolved_lifetimes: &[(LifetimeParameterIdentity, LifetimeParameterIdentity)],
        exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
    ) -> IdentityResult<String> {
        if lifetime_binders
            .iter()
            .enumerate()
            .any(|(position, (region, ordinal))| {
                crate::source_state::type_identity::lifetime_parameter_name(self, *region).is_none()
                    || lifetime_binders[..position]
                        .iter()
                        .any(|(prior, prior_ordinal)| prior == region && prior_ordinal != ordinal)
            })
            || resolved_lifetimes
                .iter()
                .enumerate()
                .any(|(position, (formal, actual))| {
                    crate::source_state::type_identity::lifetime_parameter_name(self, *formal)
                        .is_none()
                        || crate::source_state::type_identity::lifetime_parameter_name(
                            self, *actual,
                        )
                        .is_none()
                        || resolved_lifetimes[..position]
                            .iter()
                            .any(|(prior, prior_actual)| prior == formal && prior_actual != actual)
                })
        {
            return Err(RuntimeCallableIdentityError::UnresolvedType);
        }
        normalize_type_in_context(
            self,
            request.type_reference,
            &TypeIdentityContext {
                binders: request.binders,
                substitutions: request.substitutions,
                qualification: request.qualification,
                application_owner: lexical_owner,
                application_argument_owner: lexical_owner,
                lifetime_binders,
                resolved_lifetimes,
                exact_toolchain_sources,
                ..Default::default()
            },
            false,
        )
    }

    pub fn runtime_callable_type_identity(
        &self,
        request: TypeIdentityRequest<'_>,
    ) -> IdentityResult<String> {
        runtime_type_identity(self, request, false)
    }

    pub fn runtime_callable_operand_shape(
        &self,
        request: TypeIdentityRequest<'_>,
    ) -> IdentityResult<String> {
        runtime_type_identity(self, request, true)
    }
}

fn runtime_type_identity(
    program: &TypedTrees,
    request: TypeIdentityRequest<'_>,
    operand_shape: bool,
) -> IdentityResult<String> {
    normalize_type_in_context(
        program,
        request.type_reference,
        &TypeIdentityContext {
            binders: request.binders,
            substitutions: request.substitutions,
            qualification: request.qualification,
            ..Default::default()
        },
        operand_shape,
    )
}

pub(crate) fn normalize_type_in_context(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
    context: &TypeIdentityContext<'_>,
    operand_shape: bool,
) -> IdentityResult<String> {
    if !program.contains_type_reference(reference) {
        return Err(RuntimeCallableIdentityError::UnresolvedType);
    }
    let invalid = Cell::new(false);
    let text = normalize_type_reference(
        program,
        reference,
        &TypeIdentityContext {
            callable_operand_shape: operand_shape,
            structural_callable_identity: true,
            invalid_application: Some(&invalid),
            invalid_index_argument: Some(&invalid),
            missing_exact_nominal_owner: Some(&invalid),
            ..*context
        },
    );
    if invalid.get() {
        Err(RuntimeCallableIdentityError::UnresolvedType)
    } else {
        Ok(text)
    }
}
