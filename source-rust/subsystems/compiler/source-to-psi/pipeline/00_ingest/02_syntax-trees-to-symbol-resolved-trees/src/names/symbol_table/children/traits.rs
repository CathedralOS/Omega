use crate::source_resolved::SymbolResolvedTrees;
use crate::source_symbols::{SymbolTableAppender, SymbolTableBuilder};
use symbols::{SymbolHandle, SymbolKind};

use crate::names::symbol_table::names::symbol_seed;
use crate::source_resolved::data::TypeParameterKind;
use crate::source_resolved::trait_definition::TraitDefinition;

pub(in crate::names::symbol_table) fn insert_trait_symbol_children(
    builder: &mut impl SymbolTableAppender,
    evidence: &mut crate::names::requirement_namespaces::PendingEvidence,
    program: &SymbolResolvedTrees,
    trait_symbol: SymbolHandle,
    trait_definition: &TraitDefinition,
    has_sources: bool,
) {
    let declarations = crate::tables::resolved_declarations(program);
    let mut field_arrow_seeds = Vec::new();
    for field in program.trait_fields(trait_definition.fields) {
        if let Some(root) = field.mathematical_type {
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
    let trait_children = builder.insert_children(
        trait_symbol,
        program
            .trait_type_parameters(trait_definition)
            .iter()
            .map(|parameter| {
                let kind = match parameter.kind {
                    TypeParameterKind::Implementation => SymbolKind::ConformanceParameter,
                    TypeParameterKind::Machine { .. } => SymbolKind::MachineParameter,
                    TypeParameterKind::Proposition { .. } => SymbolKind::PropositionParameter,
                    _ => SymbolKind::TypeParameter,
                };
                symbol_seed(kind, &parameter.name, has_sources)
            })
            .chain(
                program
                    .trait_machine_signatures(trait_definition.machines)
                    .iter()
                    .chain(
                        trait_definition
                            .refinement_clauses
                            .iter()
                            .map(|clause| &clause.signature),
                    )
                    .map(|machine| symbol_seed(SymbolKind::State, &machine.name, has_sources)),
            )
            .chain(
                program
                    .trait_fields(trait_definition.fields)
                    .iter()
                    .map(|field| symbol_seed(SymbolKind::Field, &field.name, has_sources)),
            )
            .chain((!trait_definition.requires_facts.is_empty()).then_some((
                SymbolKind::Parameter,
                symbols::SymbolNameRef::Borrowed("$predicate_subject"),
            )))
            .chain(field_arrow_seeds),
    );

    let mut trait_children = SymbolTableBuilder::child_handles(trait_children);
    super::insert_generic_parameter_children(
        builder,
        evidence,
        program,
        program.trait_type_parameters(trait_definition),
        &trait_definition.conformance_bounds,
        &mut trait_children,
        has_sources,
    );

    for machine in program
        .trait_machine_signatures(trait_definition.machines)
        .iter()
        .chain(
            trait_definition
                .refinement_clauses
                .iter()
                .map(|clause| &clause.signature),
        )
    {
        let Some(machine_symbol) = trait_children.next() else {
            break;
        };
        super::insert_callable_signature_children(
            builder,
            evidence,
            program,
            machine_symbol,
            machine,
            has_sources,
        );
    }
}
