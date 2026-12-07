/*
    Data definitions: members, type parameters, and generic-instance custody.

    `lower_type_parameters` is shared by every parameterized declaration.
    Generic instances retain the derived const-argument origins of their
    application while their members lower. Whole-data predicates retain their
    ordinary declaration scope through generic substitution.
*/

use crate::declarations::machine_equations::DeclaredTypeOrigin;
use crate::lowering::domain::lower_proof_facts;
use crate::lowering::expression::lower_static_machine_argument;
use crate::lowering::lowerer::Lowerer;
use crate::lowering::lowerer::PendingSignatureLocation;
use crate::lowering::name::lower_name;
use crate::lowering::name::lower_names;
use crate::lowering::type_reference::{
    lower_child_type_references, lower_generic_application_origin, lower_type_reference_handle,
};
use crate::source_resolved::data::{
    DataDefinition, DataDefinitionStorage, DataField, DataMember, DataProperties, DataVariant,
    QuotientDefinition, QuotientEquivalenceSelection, TypeParameter, TypeParameterKind,
};
use crate::tables::syntax_items;
use arena::HandleSpan;
use diagnostics::Diagnostic;
use symbols::SymbolHandle;
use syntax_trees::{self as syntax, SyntaxTrees};

pub(crate) fn lower_data_definition(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    data_definition: &syntax::item::DataDefinition,
) -> Result<DataDefinition, Diagnostic> {
    let prior_origins = lowerer.derived_const_argument_origins.len();
    let prior_expressions = lowerer.derived_const_argument_expressions.len();
    let prior_operators = lowerer.derived_const_argument_builtin_operators.len();
    if let Some(application) = data_definition.generic_instance {
        retain_derived_const_argument_origins(lowerer, syntax_trees, application);
    }
    let result =
        lower_data_definition_with_argument_origins(lowerer, syntax_trees, data_definition);
    lowerer
        .derived_const_argument_origins
        .truncate(prior_origins);
    lowerer
        .derived_const_argument_builtin_operators
        .truncate(prior_operators);
    lowerer
        .derived_const_argument_expressions
        .truncate(prior_expressions);
    result
}

/*
    A substituted argument does not become a new authored occurrence in the
    template's public fields. Exclude only exact occurrences carried by this
    instance's arguments; independent template references still retain exposure.
*/
fn retain_derived_const_argument_origins(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    application: syntax::types::TypeReferenceHandle,
) {
    use syntax::types::TypeReferenceNode;
    let mut pending = vec![application];
    let mut visited = Vec::new();
    while let Some(handle) = pending.pop() {
        if visited.contains(&handle) {
            continue;
        }
        visited.push(handle);
        let table = &syntax_trees.type_references;
        if let Some(normalization) = table.const_argument_normalization(handle) {
            if normalization.authored_expression.is_valid() {
                lowerer
                    .derived_const_argument_expressions
                    .push(normalization.authored_expression);
            }
            lowerer
                .derived_const_argument_origins
                .extend_from_slice(table.const_argument_origins(normalization.selections));
            lowerer
                .derived_const_argument_builtin_operators
                .extend_from_slice(
                    table.const_argument_builtin_operators(normalization.builtin_operators),
                );
        }
        let authored = table.generic_application_origin(handle);
        if authored.is_valid() {
            pending.push(authored);
        }
        match table.type_reference(handle) {
            TypeReferenceNode::Generic { arguments, .. } => {
                pending.extend_from_slice(table.type_reference_handles(*arguments));
            }
            TypeReferenceNode::Reference { referee, .. } => pending.push(*referee),
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                pending.push(*base_type);
                for constraint in table.constraints(*constraints) {
                    if let syntax::types::TypeConstraintNode::Domain(domain) = constraint {
                        pending.extend_from_slice(table.type_reference_handles(domain.arguments));
                    }
                }
            }
            TypeReferenceNode::FixedArray { element_type, .. }
            | TypeReferenceNode::Slice { element_type } => pending.push(*element_type),
            _ => {}
        }
    }
}

fn lower_data_definition_with_argument_origins(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    data_definition: &syntax::item::DataDefinition,
) -> Result<DataDefinition, Diagnostic> {
    let type_parameters =
        lower_type_parameters(lowerer, syntax_trees, data_definition.type_parameters)?;
    // A value binder (`data Index<Limit: u32>`) is an index of the type, not
    // a field: `Index { value: 4u32 }` constructs an `Index<5>`, and the
    // index stays proof-only unless the author stores it (generics.md,
    // "Value binders and const requirements").
    let mut members = HandleSpan::empty();
    for member in syntax_trees.items.data_members(data_definition.members) {
        if matches!(member, syntax::item::DataMember::Retired(_)) {
            continue;
        }
        let authored_type = match member {
            syntax::item::DataMember::Field(field) => Some(field.type_reference),
            _ => None,
        };
        let member = lower_data_member(lowerer, syntax_trees, member)?;
        let handle = lowerer
            .symbol_resolved_trees
            .tables
            .declarations
            .data_members
            .append_to_span(&mut members, member);
        if let Some(authored_type) = authored_type
            && let Some(sources) = &mut lowerer.equation_sources
        {
            sources
                .declared_types
                .push((DeclaredTypeOrigin::Field(handle), authored_type));
        }
    }
    let retired_identities = syntax_items(syntax_trees)
        .data_members(data_definition.members)
        .iter()
        .filter_map(|member| match member {
            syntax::item::DataMember::Retired(identity) => Some(*identity),
            _ => None,
        })
        .collect();
    let quotient = data_definition
        .quotient
        .as_ref()
        .map(|quotient| {
            Ok::<_, Diagnostic>(Box::new(QuotientDefinition {
                carrier: lower_type_reference_handle(lowerer, syntax_trees, quotient.carrier)?,
                relation: lower_names(
                    syntax_trees,
                    syntax_items(syntax_trees).identifier_path_members(quotient.relation),
                ),
                relation_symbol: SymbolHandle::invalid(),
                relation_arguments: lower_child_type_references(
                    lowerer,
                    syntax_trees,
                    quotient.relation_arguments,
                )?,
                equivalence: quotient
                    .equivalence
                    .as_ref()
                    .map(|selection| {
                        Ok::<_, Diagnostic>(QuotientEquivalenceSelection {
                            relation: syntax_items(syntax_trees)
                                .identifier_path_members(selection.relation)
                                .iter()
                                .map(|name| lower_name(syntax_trees, name))
                                .collect(),
                            relation_symbol: SymbolHandle::invalid(),
                            relation_arguments: lower_child_type_references(
                                lowerer,
                                syntax_trees,
                                selection.relation_arguments,
                            )?,
                            trait_name: lower_name(syntax_trees, &selection.trait_name),
                            trait_symbol: SymbolHandle::invalid(),
                            trait_arguments: lower_child_type_references(
                                lowerer,
                                syntax_trees,
                                selection.trait_arguments,
                            )?,
                            conformance_name: lower_name(syntax_trees, &selection.conformance_name),
                            conformance_symbol: SymbolHandle::invalid(),
                            conformance_arguments: lower_child_type_references(
                                lowerer,
                                syntax_trees,
                                selection.conformance_arguments,
                            )?,
                        })
                    })
                    .transpose()?,
            }))
        })
        .transpose()?;
    let type_equations = crate::declarations::generic_data::template_type_equation_offsets(
        syntax_trees,
        data_definition,
        lowerer.constant_selection.as_ref(),
    )?;
    let requires_facts = crate::lowering::domain::lower_proof_facts_excluding(
        lowerer,
        syntax_trees,
        data_definition.requires_facts,
        &type_equations,
    )?;
    let zero_gated = !requires_facts.is_empty();

    Ok(DataDefinition {
        symbol: SymbolHandle::invalid(),
        name: lower_name(syntax_trees, &data_definition.name),
        is_public: data_definition.is_public,
        storage: DataDefinitionStorage {
            predicate_subject_symbol: SymbolHandle::invalid(),
            predicate_subject_type: crate::source_resolved::types::TypeReference::Unit,
            supply_mode: data_definition.supply_mode,
            lifetime_parameters: lower_names(syntax_trees, &data_definition.lifetime_parameters),
            type_parameters,
            conformance_bounds: crate::lowering::machine::lower_generic_conformance_bounds(
                lowerer,
                syntax_trees,
                &data_definition.conformance_bounds,
            )?,
            generic_instance: data_definition
                .generic_instance
                .map(|origin| lower_generic_application_origin(lowerer, syntax_trees, origin))
                .transpose()?,
            properties: DataProperties {
                multiplicity: data_definition.properties.multiplicity,
            },
            cleanup_selection: data_definition
                .cleanup_selection
                .as_ref()
                .map(|selection| {
                    lower_static_machine_argument(lowerer, syntax_trees, selection).map(Box::new)
                })
                .transpose()?,
            quotient,
            requires_facts,
            zero_gated,
            retired_identities,
            members,
        },
    })
}

/*
    R2 rung 2 slice 1: fold one default-domain fact AT THE ZERO VALUE --
    every field name reads 0, literals read themselves, `+ - *` fold,
    comparisons and `&&`/`||` yield 1/0. `None` = outside the fragment.
*/
fn lower_parameter_contract(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    contract: &syntax::item::StateSignature,
) -> Result<crate::lowering::state::LoweredStateSignature, Diagnostic> {
    crate::lowering::state::lower_state_signature_parts(
        lowerer,
        syntax_trees,
        crate::lowering::state::StateSignatureParts {
            name: &contract.name,
            spelling: contract.spelling,
            lifetime_parameters: &contract.lifetime_parameters,
            type_parameters: contract.type_parameters,
            conformance_bounds: &contract.conformance_bounds,
            parameters: contract.parameters,
            native_callback_parameters: &contract.native_callback_parameters,
            return_type_handle: contract.return_type,
            is_default: contract.default_body.is_some(),
            service_reach_is_installation_bound: false,
            service_reach_keyword_source_spans: &contract.service_reach_keyword_source_spans,
            service_reaches: contract.service_reaches,
            invokes: contract.invokes,
            suspends_keyword_source_spans: &contract.suspends_keyword_source_spans,
            blocks_keyword_source_spans: &contract.blocks_keyword_source_spans,
            suspends: contract.suspends,
            blocks: contract.blocks,
            suspend_modality: contract.suspend_modality,
            block_modality: contract.block_modality,
            admitted_same_stack_bytes: contract.admitted_same_stack_bytes,
            contracts: contract.contracts,
            terminates_guarantee: contract.terminates_guarantee,
            contract_axes: contract.contract_axes,
        },
    )
}

pub(crate) fn lower_type_parameters(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    type_parameters: HandleSpan<syntax::item::TypeParameter>,
) -> Result<HandleSpan<TypeParameter>, Diagnostic> {
    let mut lowered = Vec::new();
    for parameter in syntax_trees.items.type_parameters(type_parameters) {
        let (kind, pending_service_reaches) = match &parameter.kind {
            syntax::item::TypeParameterKind::Type => (TypeParameterKind::Type, None),
            syntax::item::TypeParameterKind::SomeType => (TypeParameterKind::SomeType, None),
            syntax::item::TypeParameterKind::Implementation => {
                (TypeParameterKind::Implementation, None)
            }
            syntax::item::TypeParameterKind::Const { type_reference } => (
                TypeParameterKind::Const {
                    type_reference: lower_type_reference_handle(
                        lowerer,
                        syntax_trees,
                        *type_reference,
                    )?,
                },
                None,
            ),
            syntax::item::TypeParameterKind::Value { type_reference } => (
                TypeParameterKind::Value {
                    type_reference: lower_type_reference_handle(
                        lowerer,
                        syntax_trees,
                        *type_reference,
                    )?,
                },
                None,
            ),
            syntax::item::TypeParameterKind::Proof { contract } => {
                let lowered_contract = lower_parameter_contract(lowerer, syntax_trees, contract)?;
                (
                    TypeParameterKind::Proof {
                        contract: Box::new(lowered_contract.signature),
                    },
                    Some((
                        lowered_contract.service_reach_keyword_source_spans,
                        lowered_contract.service_reaches,
                        lowered_contract.callable_scope,
                    )),
                )
            }
            syntax::item::TypeParameterKind::Machine { contract } => {
                let contract = contract.as_ref().ok_or_else(|| {
                    Diagnostic::error(format!(
                        "machine parameter `{}` reached symbol resolution without its mandatory `requires machine` contract",
                        parameter.name.as_str(syntax_trees)
                    ))
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)
                })?;
                match contract {
                    syntax::item::MachineParameterContract::Inferred => (
                        TypeParameterKind::Machine {
                            contract: crate::source_resolved::data::MachineParameterContract::Inferred,
                        },
                        None,
                    ),
                    syntax::item::MachineParameterContract::RequirementIdentity => (
                        TypeParameterKind::Machine {
                            contract: crate::source_resolved::data::MachineParameterContract::RequirementIdentity,
                        },
                        None,
                    ),
                    syntax::item::MachineParameterContract::Structural(contract) => {
                        let lowered_contract = lower_parameter_contract(lowerer, syntax_trees, contract)?;
                        (
                            TypeParameterKind::Machine {
                                contract: crate::source_resolved::data::MachineParameterContract::Structural(
                                    Box::new(lowered_contract.signature),
                                ),
                            },
                            Some((
                                lowered_contract.service_reach_keyword_source_spans,
                                lowered_contract.service_reaches,
                                lowered_contract.callable_scope,
                            )),
                        )
                    }
                    syntax::item::MachineParameterContract::Nominal {
                        requirement,
                        trait_arguments,
                    } => (
                        TypeParameterKind::Machine {
                            contract: crate::source_resolved::data::MachineParameterContract::AuthoredNominal {
                                requirement: lower_names(
                                    syntax_trees,
                                    syntax_trees.items.identifier_path_members(*requirement),
                                ),
                                trait_arguments: crate::lowering::type_reference::lower_child_type_references(
                                    lowerer,
                                    syntax_trees,
                                    *trait_arguments,
                                )?,
                            },
                        },
                        None,
                    ),
                }
            }
            syntax::item::TypeParameterKind::Proposition { contract } => {
                let contract = contract.as_ref().ok_or_else(|| {
                    Diagnostic::error(format!(
                        "internal compiler error: proposition parameter `{}` is missing its declared signature during symbol resolution",
                        parameter.name.as_str(syntax_trees)
                    ))
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)
                })?;
                (
                    TypeParameterKind::Proposition {
                        contract: crate::source_resolved::data::PropositionParameterSignature {
                            name: lower_name(syntax_trees, &contract.name),
                            parameters: crate::lowering::state::lower_state_parameters(
                                lowerer,
                                syntax_trees,
                                contract.parameters,
                            )?,
                            result: lower_type_reference_handle(
                                lowerer,
                                syntax_trees,
                                contract.result,
                            )?,
                        },
                    },
                    None,
                )
            }
        };
        lowered.push((
            TypeParameter {
                symbol: SymbolHandle::invalid(),
                name: lower_name(syntax_trees, &parameter.name),
                kind,
                bounds: DataProperties {
                    multiplicity: parameter.bounds.multiplicity,
                },
            },
            pending_service_reaches,
        ));
    }

    let (parameters, pending_service_reaches): (Vec<_>, Vec<_>) = lowered.into_iter().unzip();
    let span = lowerer
        .symbol_resolved_trees
        .tables
        .declarations
        .data_type_parameters
        .insert_many(parameters);
    for ordinal in 0..span.count() {
        let handle = span.handle_at(ordinal);
        if crate::selections::callable_inference::pending(
            lowerer
                .symbol_resolved_trees
                .tables
                .declarations
                .data_type_parameters
                .get(handle),
        ) {
            lowerer.pending_callable_types.push(handle);
        }
    }
    if !span.is_empty() {
        for (index, authored) in pending_service_reaches.into_iter().enumerate() {
            let Some((keyword_source_spans, authored, callable_scope)) = authored else {
                continue;
            };
            let handle =
                span.handle_at(u32::try_from(index).expect("type-parameter span fits u32"));
            lowerer.runtime_callable_scopes.bind(
                callable_scope,
                crate::names::runtime_callable_scopes::CallableScopeOwner::Signature(
                    PendingSignatureLocation::ParameterContract(handle),
                ),
            );
            let owner = lowerer
                .symbol_resolved_trees
                .tables
                .declarations
                .data_type_parameters
                .get(handle)
                .name
                .clone();
            lowerer.pending_signature_service_reaches.push(
                crate::lowering::lowerer::PendingSignatureServiceReach {
                    location: PendingSignatureLocation::ParameterContract(handle),
                    owner: crate::lowering::lowerer::PendingSignatureOwner::Requirement(owner),
                    reaches:
                        crate::selections::service_reaches::PendingAuthoredServiceReach::Authored {
                            keyword_source_spans,
                            authored,
                        },
                },
            );
        }
    }

    Ok(span)
}

fn lower_data_member(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    member: &syntax::item::DataMember,
) -> Result<DataMember, Diagnostic> {
    match member {
        syntax::item::DataMember::Field(field) => Ok(DataMember::Field(lower_data_field(
            lowerer,
            syntax_trees,
            field,
        )?)),
        syntax::item::DataMember::Variant(variant) => {
            let mut payload = HandleSpan::empty();
            for field in syntax_trees.items.data_payload_fields(variant.payload) {
                let lowered = lower_data_field(lowerer, syntax_trees, field)?;
                let handle = lowerer
                    .symbol_resolved_trees
                    .tables
                    .declarations
                    .data_payload_fields
                    .append_to_span(&mut payload, lowered);
                if let Some(sources) = &mut lowerer.equation_sources {
                    sources
                        .declared_types
                        .push((DeclaredTypeOrigin::Payload(handle), field.type_reference));
                }
            }
            let requires_facts = lower_proof_facts(lowerer, syntax_trees, variant.requires_facts)?;
            Ok(DataMember::Variant(DataVariant {
                identity: variant.identity,
                symbol: SymbolHandle::invalid(),
                name: lower_name(syntax_trees, &variant.name),
                payload,
                requires_facts,
                retired_payload_identities: variant.retired_payload_identities.clone(),
            }))
        }
        syntax::item::DataMember::Retired(_) => unreachable!("retired identities are metadata"),
    }
}

pub(crate) fn lower_data_field(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    field: &syntax::item::DataField,
) -> Result<DataField, Diagnostic> {
    let type_reference = if field.type_reference.is_valid() {
        lower_type_reference_handle(lowerer, syntax_trees, field.type_reference)?
    } else {
        crate::source_resolved::types::TypeReference::Unit
    };
    let mathematical_type = field
        .mathematical_type
        .map(|handle| {
            crate::lowering::declarations::mathematical::lower_mathematical_type(
                lowerer,
                syntax_trees,
                handle,
            )
        })
        .transpose()?;
    Ok(DataField {
        identity: field.identity,
        symbol: SymbolHandle::invalid(),
        name: lower_name(syntax_trees, &field.name),
        relevance: field.relevance,
        type_reference,
        mathematical_type,
    })
}
