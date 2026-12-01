use crate::source_resolved::SymbolResolvedTrees;
use crate::source_symbols::{SymbolTableAppender, SymbolTableBuilder};
use symbols::{SymbolHandle, SymbolKind};

use super::insert_generic_parameter_children;
use crate::names::symbol_table::names::{symbol_seed, type_parameter_seeds};

pub(in crate::names::symbol_table) fn insert_data_symbol_children(
    builder: &mut impl SymbolTableAppender,
    evidence: &mut crate::names::requirement_namespaces::PendingEvidence,
    program: &SymbolResolvedTrees,
    data_symbol: SymbolHandle,
    data_definition: &crate::source_resolved::data::DataDefinition,
    has_sources: bool,
) {
    let declarations = crate::tables::resolved_declarations(program);
    let mut field_arrow_seeds = Vec::new();
    for member in program.data_members(data_definition.members) {
        if let crate::source_resolved::data::DataMember::Field(field) = member
            && let Some(root) = field.mathematical_type
        {
            for handle in crate::names::mathematical::local_arrow_binders_in_type(
                root,
                &declarations.mathematical_types,
            ) {
                let crate::source_resolved::mathematical::MathematicalType::Arrow {
                    binder: Some((name, _)),
                    ..
                } = declarations.mathematical_types.get(handle)
                else {
                    unreachable!()
                };
                field_arrow_seeds.push(symbol_seed(SymbolKind::Local, name, has_sources));
            }
        }
    }
    let data_children =
        builder.insert_children(
            data_symbol,
            type_parameter_seeds(
                program.data_type_parameters(data_definition.type_parameters),
                false,
                has_sources,
            )
            .chain(program.data_members(data_definition.members).iter().map(
                |member| match member {
                    crate::source_resolved::data::DataMember::Field(field) => {
                        symbol_seed(SymbolKind::Field, &field.name, has_sources)
                    }
                    crate::source_resolved::data::DataMember::Variant(variant) => {
                        symbol_seed(SymbolKind::Variant, &variant.name, has_sources)
                    }
                },
            ))
            .chain((!data_definition.requires_facts.is_empty()).then_some((
                SymbolKind::Parameter,
                symbols::SymbolNameRef::Borrowed("$predicate_subject"),
            )))
            .chain(field_arrow_seeds),
        );

    let mut data_children = SymbolTableBuilder::child_handles(data_children);
    insert_generic_parameter_children(
        builder,
        evidence,
        program,
        program.data_type_parameters(data_definition.type_parameters),
        &data_definition.conformance_bounds,
        &mut data_children,
        has_sources,
    );
    for member in program.data_members(data_definition.members) {
        let Some(member_symbol) = data_children.next() else {
            break;
        };
        let crate::source_resolved::data::DataMember::Variant(variant) = member else {
            continue;
        };
        builder.insert_children(
            member_symbol,
            program
                .data_payload_fields(variant.payload)
                .iter()
                .map(|field| symbol_seed(SymbolKind::Field, &field.name, has_sources)),
        );
    }
}
