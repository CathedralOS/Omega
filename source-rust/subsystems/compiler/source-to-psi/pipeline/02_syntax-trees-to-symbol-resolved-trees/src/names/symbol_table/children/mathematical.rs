use crate::resolution::tables::resolved_declarations;
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_symbols::SymbolTableAppender;
use symbols::{SymbolHandle, SymbolKind};

use super::super::names::{symbol_seed, type_parameter_seeds};

/*
    Children of a mathematical `let`/`boundary let`: its generic binders in
    authored order, then its ordinary telescope parameters. Universe-shaped
    binders (`u: core::Level`) register as `TypeParameter` like every other
    non-machine binder — their carrier's resolved declaration is what makes
    them levels, a classification the elaboration leg owns.
*/
pub(in crate::resolution::names) fn insert_mathematical_symbol_children(
    builder: &mut impl SymbolTableAppender,
    program: &SymbolResolvedTrees,
    definition_symbol: SymbolHandle,
    definition: &crate::source_resolved::mathematical::MathematicalDefinition,
    has_sources: bool,
) {
    let arrow_binders = match definition.body {
        crate::source_resolved::mathematical::MathematicalBody::DependentArrow {
            binders, ..
        } => resolved_declarations(program)
            .mathematical_parameters
            .span_or_empty(binders),
        _ => &[],
    };
    let declarations = resolved_declarations(program);
    let local_arrows = crate::resolution::names::mathematical::local_arrow_binders(
        definition,
        &declarations.mathematical_parameters,
        &declarations.mathematical_types,
    );
    builder.insert_children(
        definition_symbol,
        type_parameter_seeds(
            resolved_declarations(program)
                .data_type_parameters
                .span_or_empty(definition.binders),
            false,
            has_sources,
        )
        .chain(
            resolved_declarations(program)
                .mathematical_parameters
                .span_or_empty(definition.parameters)
                .iter()
                .chain(arrow_binders.iter())
                .map(|parameter| symbol_seed(SymbolKind::Parameter, &parameter.name, has_sources)),
        )
        .chain(local_arrows.iter().map(|handle| {
            let crate::source_resolved::mathematical::MathematicalType::Arrow {
                binder: Some((name, _)),
                ..
            } = declarations.mathematical_types.get(*handle)
            else {
                unreachable!()
            };
            symbol_seed(SymbolKind::Local, name, has_sources)
        })),
    );
}
