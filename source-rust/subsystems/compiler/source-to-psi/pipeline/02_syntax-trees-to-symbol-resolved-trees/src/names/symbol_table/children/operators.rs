use crate::source_resolved::SymbolResolvedTrees;
use crate::source_symbols::SymbolTableAppender;
use symbols::{SymbolHandle, SymbolKind};

use crate::names::symbol_table::names::symbol_seed;

pub(in crate::names::symbol_table) fn insert_domain_symbol_children(
    builder: &mut impl SymbolTableAppender,
    program: &SymbolResolvedTrees,
    domain_symbol: SymbolHandle,
    domain: &crate::source_resolved::domain::DomainDefinition,
    has_sources: bool,
) {
    builder.insert_children(
        domain_symbol,
        program
            .data_type_parameters(domain.type_parameters)
            .iter()
            .map(|parameter| symbol_seed(SymbolKind::TypeParameter, &parameter.name, has_sources))
            .chain(std::iter::once(symbol_seed(
                SymbolKind::Parameter,
                &domain.subject_name,
                has_sources,
            ))),
    );
}
