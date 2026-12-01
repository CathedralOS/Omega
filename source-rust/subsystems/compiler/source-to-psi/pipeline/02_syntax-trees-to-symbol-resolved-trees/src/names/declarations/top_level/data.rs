use crate::source_resolved::SymbolResolvedTrees;
use crate::source_symbols::SymbolTable;
use symbols::{SymbolHandle, SymbolKind};

use crate::names::top_level::{SignatureSymbolTables, next_child_of_kind};
use crate::source_resolved::data::DataMember;
use crate::source_resolved::data::TypeParameterKind;
use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::types::GenericTypeReference;
use crate::source_resolved::types::GenericTypeReferenceStorage;
use crate::source_resolved::types::TypeReference;
use std::collections::HashMap;

pub(in crate::names) fn assign_data_symbols(
    program: &mut SymbolResolvedTrees,
    symbols: &SymbolTable,
) {
    let (_, trait_proposition_slots, trait_machine_identity_slots) =
        crate::names::top_level::trait_parameter_tables(program);
    let type_constraints = &program.tables.types.constraints;
    let data_type_parameters = &mut program.tables.declarations.data_type_parameters;
    let data_members = &mut program.tables.declarations.data_members;
    let data_payload_fields = &mut program.tables.declarations.data_payload_fields;
    let mathematical_types = &mut program.tables.declarations.mathematical_types;
    let state_parameters = &mut program.tables.declarations.state_parameters;
    let child_type_references = &mut program.tables.declarations.child_type_references;
    let mut template_subjects: HashMap<String, SymbolHandle> = HashMap::new();
    program
        .roots
        .data_definitions
        .for_each_mut(|data_definition| {
            let data_symbol = data_definition.symbol;
            let mut data_children = symbols.child_handles(data_symbol).into_iter().flatten();

            for type_parameter in
                data_type_parameters.span_mut_or_empty(data_definition.type_parameters)
            {
                let kind = match type_parameter.kind {
                    TypeParameterKind::Implementation => SymbolKind::ConformanceParameter,
                    TypeParameterKind::Machine { .. } => SymbolKind::MachineParameter,
                    _ => SymbolKind::TypeParameter,
                };
                type_parameter.symbol = next_child_of_kind(&mut data_children, symbols, kind);
            }
            let local_type_parameters = data_type_parameters
                .span_or_empty(data_definition.type_parameters)
                .to_vec();

            for bound in &mut data_definition.conformance_bounds {
                bound.binder = local_type_parameters
                    .iter()
                    .find(|parameter| {
                        parameter.name == bound.binder_name
                            && parameter.kind == TypeParameterKind::Implementation
                    })
                    .map_or(SymbolHandle::invalid(), |parameter| parameter.symbol);
            }
            crate::names::top_level::assign_conformance_bound_symbols(
                symbols,
                child_type_references,
                type_constraints,
                &local_type_parameters,
                &mut data_definition.conformance_bounds,
                &trait_proposition_slots,
                &trait_machine_identity_slots,
            );

            for index in 0..data_definition.type_parameters.len() {
                let (parameter_symbol, kind) = {
                    let parameter =
                        &data_type_parameters.span_or_empty(data_definition.type_parameters)[index];
                    (parameter.symbol, parameter.kind.clone())
                };
                let mut tables = SignatureSymbolTables {
                    symbols,
                    data_type_parameters,
                    state_parameters,
                    child_type_references,
                    type_constraints,
                    trait_proposition_slots: &trait_proposition_slots,
                    trait_machine_identity_slots: &trait_machine_identity_slots,
                };
                let resolved = match kind {
                    TypeParameterKind::Proof { mut contract } => {
                        crate::names::top_level::assign_callable_signature_symbols(
                            &mut tables,
                            &mut contract,
                            parameter_symbol,
                            &local_type_parameters,
                        );
                        TypeParameterKind::Proof { contract }
                    }
                    TypeParameterKind::Machine { mut contract } => {
                        tables.assign_parameter_contract_symbols(
                            &mut contract,
                            parameter_symbol,
                            &local_type_parameters,
                        );
                        TypeParameterKind::Machine { contract }
                    }
                    _ => continue,
                };
                data_type_parameters.span_mut_or_empty(data_definition.type_parameters)[index]
                    .kind = resolved;
            }

            for member in data_members.span_mut_or_empty(data_definition.members) {
                match member {
                    DataMember::Field(field) => {
                        field.symbol =
                            next_child_of_kind(&mut data_children, symbols, SymbolKind::Field);
                    }
                    DataMember::Variant(variant) => {
                        variant.symbol =
                            next_child_of_kind(&mut data_children, symbols, SymbolKind::Variant);
                        let mut variant_children =
                            symbols.child_handles(variant.symbol).into_iter().flatten();
                        for field in data_payload_fields.span_mut_or_empty(variant.payload) {
                            field.symbol = next_child_of_kind(
                                &mut variant_children,
                                symbols,
                                SymbolKind::Field,
                            );
                        }
                    }
                }
            }
            data_definition.predicate_subject_symbol = if data_definition.requires_facts.is_empty()
            {
                SymbolHandle::invalid()
            } else if let Some(TypeReference::Generic(origin)) = &data_definition.generic_instance {
                template_subjects
                    .get(origin.base_name.as_str())
                    .copied()
                    .unwrap_or_else(|| {
                        next_child_of_kind(&mut data_children, symbols, SymbolKind::Parameter)
                    })
            } else {
                next_child_of_kind(&mut data_children, symbols, SymbolKind::Parameter)
            };
            for member in data_members.span_or_empty(data_definition.members) {
                if let DataMember::Field(field) = member
                    && let Some(root) = field.mathematical_type
                {
                    for handle in crate::names::mathematical::local_arrow_binders_in_type(
                        root,
                        mathematical_types,
                    ) {
                        let local_symbol =
                            next_child_of_kind(&mut data_children, symbols, SymbolKind::Local);
                        if let crate::source_resolved::mathematical::MathematicalType::Arrow {
                            binder: Some((_, symbol)),
                            ..
                        } = mathematical_types.get_mut(handle)
                        {
                            *symbol = local_symbol;
                        }
                    }
                }
            }
            if data_definition.generic_instance.is_none() {
                template_subjects.insert(
                    data_definition.name.as_str().to_owned(),
                    data_definition.predicate_subject_symbol,
                );
            }
            let public_parameters = local_type_parameters
                .iter()
                .filter(|parameter| !matches!(parameter.kind, TypeParameterKind::SomeType));
            data_definition.predicate_subject_type =
                if !data_definition.predicate_subject_symbol.is_valid()
                    || data_definition.generic_instance.is_some()
                {
                    // An instance takes its subject type when its origin is resolved.
                    TypeReference::Unit
                } else if public_parameters.clone().next().is_none()
                    && data_definition.lifetime_parameters.is_empty()
                {
                    TypeReference::Named {
                        symbol: data_symbol,
                        name: DiagnosticName::generated(data_definition.name.as_str()),
                        supplied_operand_owner: Default::default(),
                    }
                } else {
                    let arguments = public_parameters
                        .map(|parameter| TypeReference::Named {
                            symbol: parameter.symbol,
                            name: DiagnosticName::generated(parameter.name.as_str()),
                            supplied_operand_owner: Default::default(),
                        })
                        .collect::<Vec<_>>();
                    let span = match &data_definition.predicate_subject_type {
                        TypeReference::Generic(previous)
                            if child_type_references.span_or_empty(previous.arguments)
                                == arguments.as_slice() =>
                        {
                            previous.arguments
                        }
                        _ => child_type_references.insert_many(arguments),
                    };
                    TypeReference::Generic(GenericTypeReference {
                        storage: GenericTypeReferenceStorage {
                            base_symbol: data_symbol,
                            base_name: DiagnosticName::generated(data_definition.name.as_str()),
                            lifetime_arguments: data_definition.lifetime_parameters.clone(),
                            arguments: span,
                            ..Default::default()
                        },
                    })
                };
        });
}
