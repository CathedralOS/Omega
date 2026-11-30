use crate::source_resolved::SymbolResolvedTrees;
use crate::source_symbols::{SymbolTableAppender, SymbolTableBuilder};
use symbols::{SymbolHandle, SymbolKind};

use crate::resolution::names::symbol_table::names::{
    operator_symbol_name, operator_symbol_seed, parameter_seeds, symbol_seed,
};

pub(in crate::resolution::names::symbol_table) fn insert_domain_symbol_children(
    builder: &mut impl SymbolTableAppender,
    program: &SymbolResolvedTrees,
    domain_symbol: SymbolHandle,
    domain: &crate::source_resolved::domain::DomainDefinition,
    has_sources: bool,
) {
    let operator_names = program
        .operator_definitions(domain.operators)
        .iter()
        .map(|operator| operator_symbol_name(program, operator))
        .collect::<Vec<_>>();
    let domain_children = builder.insert_children(
        domain_symbol,
        program
            .data_type_parameters(domain.type_parameters)
            .iter()
            .map(|parameter| symbol_seed(SymbolKind::TypeParameter, &parameter.name, has_sources))
            .chain(std::iter::once(symbol_seed(
                SymbolKind::Parameter,
                &domain.subject_name,
                has_sources,
            )))
            .chain(
                operator_names
                    .iter()
                    .zip(program.operator_definitions(domain.operators).iter())
                    .map(|(name, operator)| {
                        operator_symbol_seed(program, operator, name, has_sources)
                    }),
            ),
    );

    for (operator_symbol, operator) in SymbolTableBuilder::child_handles(domain_children)
        .skip(domain.type_parameters.len() + 1)
        .zip(program.operator_definitions(domain.operators).iter())
    {
        insert_operator_symbol_children(builder, program, operator_symbol, operator, has_sources);
    }
}

pub(in crate::resolution::names::symbol_table) fn insert_operator_symbol_children(
    builder: &mut impl SymbolTableAppender,
    program: &SymbolResolvedTrees,
    operator_symbol: SymbolHandle,
    operator: &crate::source_resolved::operator::OperatorDefinition,
    has_sources: bool,
) {
    builder.insert_children(
        operator_symbol,
        program
            .data_type_parameters(operator.type_parameters)
            .iter()
            .map(|parameter| symbol_seed(SymbolKind::TypeParameter, &parameter.name, has_sources))
            .chain(parameter_seeds(
                program.state_parameters(operator.parameters),
                has_sources,
            )),
    );
}
