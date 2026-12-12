//! Bind each constant use to the declaration visible at that source location.

use crate::constants::declaration_values::selected_expression_constant;
use crate::source_resolved::SymbolResolvedTrees;
use crate::tables::body_expressions;
use diagnostics::{Diagnostic, ResolutionRefusalKind};
use symbols::SymbolKind;

pub(crate) fn bind_constant_uses(
    program: &mut SymbolResolvedTrees,
    authored: &[crate::lowering::lowerer::PendingAuthoredExpression],
    selections: &mut Vec<crate::lowering::lowerer::PendingConstSelection>,
    mode: crate::lowering::lowerer::ConstResolutionMode,
    validate_declarations: bool,
) -> Result<(), Diagnostic> {
    use crate::source_resolved::expression::ExpressionNode;
    if validate_declarations && !program.roots.const_declarations.is_empty() {
        let declarations = program
            .roots
            .const_declarations
            .iter()
            .map(|declaration| declaration.symbol)
            .collect::<Vec<_>>();
        let mut sorted_declarations = declarations
            .iter()
            .enumerate()
            .map(|(ordinal, &symbol)| (program.symbols.name(symbol), ordinal, symbol))
            .collect::<Vec<_>>();
        if sorted_declarations.len() > 1
            && !sorted_declarations.is_sorted_by_key(|&(name, ordinal, _)| (name, ordinal))
        {
            sorted_declarations.sort_unstable_by_key(|&(name, ordinal, _)| (name, ordinal));
        }
        let mut sorted_namespace_targets: Option<Vec<(&str, symbols::SymbolHandle)>> = None;
        for (ordinal, &symbol) in declarations.iter().enumerate() {
            let symbol_name = program.symbols.name(symbol);
            let run_start = sorted_declarations.partition_point(|&(name, _, _)| name < symbol_name);
            let has_earlier_duplicate = sorted_declarations[run_start..]
                .iter()
                .take_while(|&&(name, _, _)| name == symbol_name)
                .any(|&(_, other_ordinal, other)| {
                    other_ordinal < ordinal
                        && program.symbols.same_symbol_source_package(other, symbol)
                        && !program.symbols.source_scopes_separate(other, symbol)
                });
            if has_earlier_duplicate {
                return Err(Diagnostic::error(format!(
                    "duplicate const `{}`",
                    program.symbols.display_path(symbol, "::")
                ))
                .with_source_span(
                    program
                        .symbols
                        .symbol_source_span(symbol)
                        .unwrap_or_default(),
                )
                .with_refusal_kind(ResolutionRefusalKind::DuplicateConstantDeclaration));
            }
            if let Some((carrier, case)) = symbol_name.rsplit_once("::") {
                let reference = program
                    .symbols
                    .symbol_source_span(symbol)
                    .unwrap_or_default();
                if let Some(data) = program
                    .symbols
                    .find_top_level_by_name_and_kinds_from_source(
                        carrier,
                        &[SymbolKind::Data],
                        reference,
                    )
                    && program
                        .symbols
                        .find_child_by_name_and_kind(data, case, SymbolKind::Variant)
                        .is_some()
                {
                    return Err(Diagnostic::error(format!(
                        "const `{}` collides with the case `{case}`",
                        program.symbols.display_path(symbol, "::")
                    ))
                    .with_source_span(reference)
                    .with_refusal_kind(ResolutionRefusalKind::DuplicateConstantDeclaration));
                }
            } else {
                let namespace_targets = sorted_namespace_targets.get_or_insert_with(|| {
                    let mut targets =
                        Vec::with_capacity(program.data_definitions.len() + program.machines.len());
                    targets.extend(
                        program
                            .data_definitions
                            .iter()
                            .map(|declaration| {
                                (program.symbols.name(declaration.symbol), declaration.symbol)
                            })
                            .chain(program.machines.iter().map(|machine| {
                                (program.symbols.name(machine.symbol), machine.symbol)
                            })),
                    );
                    if targets.len() > 1 && !targets.is_sorted_by_key(|&(name, _)| name) {
                        targets.sort_unstable_by_key(|&(name, _)| name);
                    }
                    targets
                });
                let target_start =
                    namespace_targets.partition_point(|&(name, _)| name < symbol_name);
                if namespace_targets[target_start..]
                    .iter()
                    .take_while(|&&(name, _)| name == symbol_name)
                    .any(|&(_, other)| {
                        program.symbols.same_symbol_source_package(other, symbol)
                            && !program.symbols.source_scopes_separate(other, symbol)
                    })
                {
                    return Err(Diagnostic::error(format!(
                        "free-floating const `{}` collides with a declaration in the same namespace",
                        program.symbols.display_path(symbol, "::")
                    ))
                    .with_source_span(
                        program
                            .symbols
                            .symbol_source_span(symbol)
                            .unwrap_or_default(),
                    )
                    .with_refusal_kind(ResolutionRefusalKind::DuplicateConstantDeclaration));
                }
            }
        }
    }
    for occurrence in authored {
        let Some((reference, selected)) =
            selected_expression_constant(program, occurrence.expression)
        else {
            continue;
        };
        let Some(declaration) = program.roots.const_declaration(selected) else {
            return Err(Diagnostic::error(
                "resolved constant selection has no retained declaration",
            )
            .with_refusal_kind(ResolutionRefusalKind::ConstantCustodyInvalid));
        };
        if !declaration.is_public
            && !program
                .symbols
                .symbol_source_span(selected)
                .is_some_and(|source| program.symbols.same_source_package(reference, source))
        {
            return Err(Diagnostic::error(format!(
                "constant `{}` is private to its declaring package",
                program.symbols.display_path(selected, "::"),
            ))
            .with_source_span(reference)
            .with_refusal_kind(ResolutionRefusalKind::PrivateConstantAccess));
        }
        let initializer = declaration.initializer;
        if mode != crate::lowering::lowerer::ConstResolutionMode::ArgumentSelection
            && declaration.evaluated_value.is_some()
            && (!body_expressions(program).expression_is_valid(initializer)
                || program.tables.bodies.expressions.source_span(initializer)
                    != declaration.initializer_source_span)
        {
            return Err(Diagnostic::error(
                "constant use selected a declaration with a missing or mismatched initializer",
            )
            .with_source_span(reference)
            .with_refusal_kind(ResolutionRefusalKind::ConstantCustodyInvalid));
        }
        // A use keeps the declaration selected in its own scope. Evaluation
        // stores the value on that declaration, including for literal initializers.
        let expressions = &mut program.tables.bodies.expressions;
        let ExpressionNode::Name(path) = expressions.expression_mut(occurrence.expression) else {
            unreachable!("selected_expression_constant only selects name paths");
        };
        path.symbol = selected;
        let member_symbols = path.member_symbols;
        if member_symbols.count() == 1 {
            path.head_symbol = selected;
        }
        let head = path.head_symbol;
        let members = path.members;
        let owner_path = crate::names::qualified_declaration_owners(
            &program.symbols,
            expressions.name_path_members(members),
            head,
        );
        for (index, member) in owner_path.into_iter().enumerate() {
            expressions.set_name_path_member_symbol_at_offset(
                member_symbols,
                index.try_into().expect("name path member count overflow"),
                member,
            );
        }
        expressions.set_name_path_member_symbol_at_offset(
            member_symbols,
            member_symbols.count() - 1,
            selected,
        );
        expressions.set_unresolved_name(occurrence.expression, Default::default());
        selections.push(crate::lowering::lowerer::PendingConstSelection {
            expression: occurrence.expression,
            source_span: reference,
            declaration: selected,
            exposure: occurrence.exposure,
        });
    }
    Ok(())
}
