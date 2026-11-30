use crate::source_resolved::SymbolResolvedTrees;
use crate::source_symbols::SymbolTable;
use symbols::SymbolKind;

use crate::resolution::names::top_level::next_child_of_kind;
use crate::source_resolved::proposition::PropositionBinderKind;

pub(in crate::resolution::names) fn assign_proposition_symbols(
    program: &mut SymbolResolvedTrees,
    symbols: &SymbolTable,
) {
    let binders = &mut program.tables.declarations.proposition_binders;
    let parameters = &mut program.tables.declarations.state_parameters;
    let propositions = &mut program.roots.propositions;

    propositions.for_each_mut(|proposition| {
        let mut children = symbols
            .child_handles(proposition.symbol)
            .into_iter()
            .flatten();
        for binder in binders.span_mut_or_empty(proposition.binders) {
            let kind = match binder.kind {
                PropositionBinderKind::Machine => SymbolKind::PropositionMachineParameter,
                _ => SymbolKind::TypeParameter,
            };
            binder.symbol = next_child_of_kind(&mut children, symbols, kind);
        }
        for parameter in parameters.span_mut_or_empty(proposition.parameters) {
            parameter.symbol = next_child_of_kind(&mut children, symbols, SymbolKind::Parameter);
        }
    });
}
