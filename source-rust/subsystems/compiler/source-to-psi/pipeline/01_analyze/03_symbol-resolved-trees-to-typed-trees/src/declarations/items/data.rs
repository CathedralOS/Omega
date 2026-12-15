use crate::contracts::proof_facts::lower_proof_facts;
use crate::lowerer::Lowerer;
use crate::lowerer::name::{lower_name, lower_names};
use crate::signatures::type_parameters::lower_type_parameter_span;
use crate::source_resolved as resolved;
use crate::source_state as typed;
use crate::types::type_reference::{lower_type_reference_into_table, retain_static_path_selection};
use arena::HandleSpan;
use diagnostics::Diagnostic;
use typed::data::DataField;

pub(crate) fn lower_data_definition(
    lowerer: &mut Lowerer,
    data_definition: &resolved::data::DataDefinition,
) -> Result<typed::data::DataDefinition, Diagnostic> {
    let exposure = data_definition
        .generic_instance
        .is_none()
        .then_some(lowerer.type_reference_exposure)
        .flatten();
    lowerer.with_type_reference_exposure(exposure, |lowerer| {
        lowerer.with_source_owner(data_definition.symbol, |lowerer| {
            lower_data_definition_contents(lowerer, data_definition)
        })
    })
}

fn lower_data_definition_contents(
    lowerer: &mut Lowerer,
    data_definition: &resolved::data::DataDefinition,
) -> Result<typed::data::DataDefinition, Diagnostic> {
    let mut typed_data_definition = typed::data::DataDefinition {
        symbol: data_definition.symbol,
        name: lower_name(&data_definition.name),
        is_public: data_definition.is_public,
        predicate_subject_symbol: data_definition.predicate_subject_symbol,
        predicate_subject_type: if data_definition.predicate_subject_symbol.is_valid() {
            lowerer.with_type_reference_exposure(None, |lowerer| {
                lower_type_reference_into_table(lowerer, &data_definition.predicate_subject_type)
            })?
        } else {
            typed::types::TypeReferenceHandle::invalid()
        },
        supply_mode: data_definition.supply_mode,
        lifetime_parameters: lower_names(&data_definition.lifetime_parameters),
        type_parameters: HandleSpan::empty(),
        package_parameters: HandleSpan::empty(),
        conformance_bounds: Vec::new(),
        generic_instance: data_definition
            .generic_instance
            .as_ref()
            .map(|origin| lower_type_reference_into_table(lowerer, origin))
            .transpose()?,
        cleanup_selection: None,
        properties: typed::data::DataProperties {
            multiplicity: data_definition.properties.multiplicity,
        },
        quotient: data_definition
            .quotient
            .as_ref()
            .map(|quotient| {
                retain_static_path_selection(
                    &mut lowerer.typed_trees,
                    &quotient.relation,
                    quotient.relation_symbol,
                    lowerer.type_reference_exposure,
                    "quotient relation",
                )?;
                if let Some(selection) = &quotient.equivalence {
                    retain_static_path_selection(
                        &mut lowerer.typed_trees,
                        &selection.relation,
                        selection.relation_symbol,
                        lowerer.type_reference_exposure,
                        "quotient equivalence subject",
                    )?;
                    crate::types::type_reference::retain_type_reference_selection(
                    lowerer.source_trees,
                    &mut lowerer.typed_trees,
                    &selection.trait_name,
                    selection.trait_symbol,
                    lowerer.type_reference_exposure,
                    crate::declaration_selection::AuthoredDeclarationSelectionKind::TypeReference,
                )?;
                }
                let mut arguments = |span: arena::HandleSpan<_>| {
                    if span.is_empty() {
                        return Ok::<_, Diagnostic>(HandleSpan::empty());
                    }
                    let arguments = lowerer
                        .source_trees
                        .child_type_references(span)
                        .iter()
                        .map(|argument| lower_type_reference_into_table(lowerer, argument))
                        .collect::<Result<Vec<_>, _>>()?;
                    Ok::<_, Diagnostic>(
                        lowerer
                            .typed_trees
                            .type_reference_table
                            .insert_type_reference_handles(arguments),
                    )
                };
                let relation_arguments = arguments(quotient.relation_arguments)?;
                let selection_arguments = quotient
                    .equivalence
                    .as_ref()
                    .map(|selection| {
                        Ok::<_, Diagnostic>((
                            arguments(selection.relation_arguments)?,
                            arguments(selection.conformance_arguments)?,
                        ))
                    })
                    .transpose()?;
                Ok::<_, Diagnostic>(Box::new(typed::data::QuotientDefinition {
                    carrier: lower_type_reference_into_table(lowerer, &quotient.carrier)?,
                    relation: lower_names(&quotient.relation),
                    relation_symbol: quotient.relation_symbol,
                    relation_arguments,
                    equivalence: quotient
                        .equivalence
                        .as_ref()
                        .map(|selection| {
                            let trait_arguments =
                                crate::types::type_reference::lower_trait_arguments(
                                    lowerer,
                                    selection.trait_symbol,
                                    selection.trait_arguments,
                                )?;
                            Ok::<_, Diagnostic>(typed::data::QuotientEquivalenceSelection {
                                relation: lower_names(&selection.relation),
                                relation_symbol: selection.relation_symbol,
                                relation_arguments: selection_arguments
                                    .expect("a selection's arguments")
                                    .0,
                                trait_name: lower_name(&selection.trait_name),
                                trait_symbol: selection.trait_symbol,
                                trait_arguments: lowerer
                                    .typed_trees
                                    .type_reference_table
                                    .insert_type_reference_handles(trait_arguments),
                                conformance_name: lower_name(&selection.conformance_name),
                                conformance_symbol: selection.conformance_symbol,
                                conformance_arguments: selection_arguments
                                    .expect("a selection's arguments")
                                    .1,
                            })
                        })
                        .transpose()?,
                }))
            })
            .transpose()?,
        requires_facts: lower_proof_facts(lowerer, data_definition.requires_facts)?,
        zero_gated: data_definition.zero_gated,
        retired_identities: data_definition.retired_identities.clone(),
        members: HandleSpan::empty(),
    };

    if !data_definition.conformance_bounds.is_empty() {
        typed_data_definition.conformance_bounds =
            crate::signatures::evidence::lower_conformance_bounds(
                lowerer,
                &data_definition.conformance_bounds,
            )?;
    }
    if !data_definition.type_parameters.is_empty() {
        let parameters = lowerer
            .source_trees
            .data_type_parameters(data_definition.type_parameters);
        let is_package_parameter = |parameter: &resolved::data::TypeParameter| {
            matches!(parameter.kind, resolved::data::TypeParameterKind::SomeType)
        };
        // SomeType lowers to a plain type. Defer these witnesses so each
        // span retains declaration order and only public rows form the subject.
        typed_data_definition.type_parameters = lower_type_parameter_span(
            lowerer,
            parameters
                .iter()
                .filter(|parameter| !is_package_parameter(parameter)),
        )?;
        if typed_data_definition.type_parameters.len() < parameters.len() {
            typed_data_definition.package_parameters = lower_type_parameter_span(
                lowerer,
                parameters
                    .iter()
                    .filter(|parameter| is_package_parameter(parameter)),
            )?;
        }
    }

    if let Some(selection) = &data_definition.cleanup_selection {
        let subject = if let Some(origin) = typed_data_definition.generic_instance {
            origin
        } else if typed_data_definition.type_parameters.is_empty() {
            lowerer.typed_trees.type_reference_table.insert(
                typed::types::TypeReferenceNode::Named {
                    symbol: typed_data_definition.symbol,
                    name: typed_data_definition.name.clone(),
                },
            )
        } else {
            let tables = &mut lowerer.typed_trees.tables;
            let parameters = tables
                .data_type_parameters
                .span_or_empty(typed_data_definition.type_parameters);
            let type_reference_table = &mut tables.type_reference_table;
            let mut arguments = HandleSpan::empty();
            for parameter in parameters {
                let argument =
                    type_reference_table.insert(typed::types::TypeReferenceNode::Named {
                        symbol: parameter.symbol,
                        name: parameter.name.clone(),
                    });
                type_reference_table.push_type_reference_handle(&mut arguments, argument);
            }
            type_reference_table.insert(typed::types::TypeReferenceNode::Generic {
                base_symbol: typed_data_definition.symbol,
                base_name: typed_data_definition.name.clone(),
                lifetime_arguments: typed_data_definition.lifetime_parameters.clone(),
                arguments,
            })
        };
        typed_data_definition.cleanup_selection = Some(super::domain::lower_cleanup_selection(
            lowerer,
            selection,
            subject,
            typed_data_definition.symbol,
        )?);
    }
    for member in lowerer.source_trees.data_members(data_definition.members) {
        let member = lower_data_member(lowerer, member)?;
        lowerer
            .typed_trees
            .push_data_member(&mut typed_data_definition, member);
    }

    Ok(typed_data_definition)
}

fn lower_data_member(
    lowerer: &mut Lowerer,
    member: &resolved::data::DataMember,
) -> Result<typed::data::DataMember, Diagnostic> {
    match member {
        resolved::data::DataMember::Field(field) => Ok(typed::data::DataMember::Field(
            lower_data_field(lowerer, field)?,
        )),
        resolved::data::DataMember::Variant(variant) => {
            let mut typed_variant = typed::data::DataVariant {
                identity: variant.identity,
                symbol: variant.symbol,
                name: lower_name(&variant.name),
                payload: HandleSpan::empty(),
                requires_facts: lower_proof_facts(lowerer, variant.requires_facts)?,
                retired_payload_identities: variant.retired_payload_identities.clone(),
            };
            let source_trees = lowerer.source_trees;
            for field in source_trees.data_payload_fields(variant.payload) {
                let lowered = lower_data_field(lowerer, field)?;
                lowerer
                    .typed_trees
                    .push_data_payload_field(&mut typed_variant, lowered);
            }
            Ok(typed::data::DataMember::Variant(typed_variant))
        }
    }
}

pub(crate) fn lower_data_field(
    lowerer: &mut Lowerer,
    field: &resolved::data::DataField,
) -> Result<DataField, Diagnostic> {
    let type_reference = lower_type_reference_into_table(lowerer, &field.type_reference)?;
    let mathematical_type = field
        .mathematical_type
        .map(|handle| {
            crate::declarations::items::mathematical::lower_mathematical_type(lowerer, handle)
        })
        .transpose()?;
    Ok(DataField {
        identity: field.identity,
        symbol: field.symbol,
        name: lower_name(&field.name),
        relevance: field.relevance,
        type_reference,
        mathematical_type,
    })
}
