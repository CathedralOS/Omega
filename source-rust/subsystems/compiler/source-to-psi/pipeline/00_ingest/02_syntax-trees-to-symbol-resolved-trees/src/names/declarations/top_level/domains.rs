use crate::source_resolved::SymbolResolvedTrees;
use crate::source_symbols::SymbolTable;
use symbols::SymbolKind;

use crate::names::top_level::next_child_of_kind;

pub(in crate::names) fn assign_domain_symbols(
    program: &mut SymbolResolvedTrees,
    symbols: &SymbolTable,
    domains_start: usize,
) {
    if domains_start >= program.roots.domain_definitions.len() {
        return;
    }
    let roots = &mut program.roots;
    let declarations = &mut program.tables.declarations;
    let data_type_parameters = &mut declarations.data_type_parameters;
    for index in domains_start..roots.domain_definitions.len() {
        let domain = &mut roots.domain_definitions[index];
        let mut domain_children = symbols.child_handles(domain.symbol).into_iter().flatten();
        for parameter in data_type_parameters.span_mut_or_empty(domain.type_parameters) {
            parameter.symbol =
                next_child_of_kind(&mut domain_children, symbols, SymbolKind::TypeParameter);
        }
        domain.subject_symbol =
            next_child_of_kind(&mut domain_children, symbols, SymbolKind::Parameter);
    }
}
