use crate::source_resolved::SymbolResolvedTrees;
use crate::source_symbols::SymbolTable;
use symbols::SymbolKind;

use crate::names::top_level::next_child_of_kind;
use crate::source_resolved::data::TypeParameterKind;

/*
    Write back the allocated top-level symbol for each mathematical
    `let`/`boundary let`, then its binder and parameter children in the same
    order `insert_mathematical_symbol_children` registered them.
*/
pub(in crate::names) fn assign_mathematical_symbols(
    program: &mut SymbolResolvedTrees,
    symbols: &SymbolTable,
    definitions_start: usize,
) {
    if definitions_start >= program.roots.mathematical_definitions.len() {
        return;
    }
    let binders = &mut program.tables.declarations.data_type_parameters;
    let parameters = &mut program.tables.declarations.mathematical_parameters;
    let types = &mut program.tables.declarations.mathematical_types;
    let definitions = &mut program.roots.mathematical_definitions;

    for index in definitions_start..definitions.len() {
        let definition = &mut definitions[index];
        let mut children = symbols
            .child_handles(definition.symbol)
            .into_iter()
            .flatten();
        for binder in binders.span_mut_or_empty(definition.binders) {
            let kind = match binder.kind {
                TypeParameterKind::Machine { .. } => SymbolKind::MachineParameter,
                _ => SymbolKind::TypeParameter,
            };
            binder.symbol = next_child_of_kind(&mut children, symbols, kind);
        }
        for parameter in parameters.span_mut_or_empty(definition.parameters) {
            parameter.symbol = next_child_of_kind(&mut children, symbols, SymbolKind::Parameter);
        }
        if let crate::source_resolved::mathematical::MathematicalBody::DependentArrow {
            binders: arrow_binders,
            ..
        } = definition.body
        {
            for binder in parameters.span_mut_or_empty(arrow_binders) {
                binder.symbol = next_child_of_kind(&mut children, symbols, SymbolKind::Parameter);
            }
        }
        for handle in crate::names::mathematical::local_arrow_binders(definition, parameters, types)
        {
            if let crate::source_resolved::mathematical::MathematicalType::Arrow {
                binder: Some((_, symbol)),
                ..
            } = types.get_mut(handle)
            {
                *symbol = next_child_of_kind(&mut children, symbols, SymbolKind::Local);
            }
        }
    }
}
