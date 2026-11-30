use crate::resolution::tables::resolved_declarations;
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_symbols::SymbolTableAppender;
use symbols::{SymbolHandle, SymbolKind};

use super::super::names::{parameter_seeds, symbol_seed};
use crate::source_resolved::proposition::PropositionBinderKind;

pub(in crate::resolution::names) fn insert_proposition_symbol_children(
    builder: &mut impl SymbolTableAppender,
    program: &SymbolResolvedTrees,
    proposition_symbol: SymbolHandle,
    proposition: &crate::source_resolved::proposition::PropositionDefinition,
    has_sources: bool,
) {
    builder.insert_children(
        proposition_symbol,
        resolved_declarations(program)
            .proposition_binders
            .span_or_empty(proposition.binders)
            .iter()
            .map(|binder| {
                let kind = match binder.kind {
                    PropositionBinderKind::Machine => SymbolKind::PropositionMachineParameter,
                    _ => SymbolKind::TypeParameter,
                };
                symbol_seed(kind, &binder.name, has_sources)
            })
            .chain(parameter_seeds(
                program.state_parameters(proposition.parameters),
                has_sources,
            )),
    );
}
