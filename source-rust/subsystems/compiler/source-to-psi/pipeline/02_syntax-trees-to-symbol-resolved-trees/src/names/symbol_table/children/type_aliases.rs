/* Alias parameters belong to the source declaration, without runtime children. */

use super::insert_callable_signature_children;
use crate::resolution::names::symbol_table::names::{parameter_seeds, type_parameter_seeds};
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_resolved::data::TypeParameterKind;
use crate::source_resolved::type_aliases::TypeAliasDefinition;
use crate::source_symbols::{SymbolTableAppender, SymbolTableBuilder};
use symbols::SymbolHandle;

pub(in crate::resolution::names::symbol_table) fn insert_type_alias_symbol_children(
    builder: &mut impl SymbolTableAppender,
    evidence: &mut crate::resolution::names::requirement_namespaces::PendingEvidence,
    program: &SymbolResolvedTrees,
    alias_symbol: SymbolHandle,
    alias: &TypeAliasDefinition,
    has_sources: bool,
) {
    let parameters = program.data_type_parameters(alias.type_parameters);
    let children = builder.insert_children(
        alias_symbol,
        type_parameter_seeds(parameters, true, has_sources),
    );
    for (parameter, symbol) in parameters
        .iter()
        .zip(SymbolTableBuilder::child_handles(children))
    {
        if let Some(contract) = parameter.kind.contract_signature() {
            insert_callable_signature_children(
                builder,
                evidence,
                program,
                symbol,
                contract,
                has_sources,
            );
        }
        if let TypeParameterKind::Proposition { contract } = &parameter.kind {
            builder.insert_children(
                symbol,
                parameter_seeds(program.state_parameters(contract.parameters), has_sources),
            );
        }
    }
}
