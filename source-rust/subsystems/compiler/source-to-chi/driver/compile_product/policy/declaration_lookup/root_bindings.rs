// Support resolver that maps each executed Build root binding to its unique visible Product entry machine and refuses duplicate slots.

use crate::compile_product::entries::entry_roots::SideTableRootBinding;
use crate::declaration_selection::ProductEntryBinding;
use crate::declaration_selection::RootBindingSelection;
use diagnostics::{Diagnostic, DriverRefusalKind};
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::item::Item;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

fn rejoin_product_occurrence(
    sources: &crate::source_inputs::SourceMap,
    occurrence: source_text::SourceSpan,
) -> source_text::SourceSpan {
    let selected = sources
        .get(occurrence.source_id)
        .and_then(|original| sources.rejoined_source_id(original));
    selected.map_or(occurrence, |source| {
        source_text::SourceSpan::new(source, occurrence.span)
    })
}

/// Resolves each executed root binding over frozen `SyntaxTrees`,
/// `ResolvedSideTable`, and `SourceMap`.
pub fn collect_root_bindings_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    names: crate::compile_product::ProductNames<'_>,
    executed: &[ProductEntryBinding],
) -> Result<Vec<SideTableRootBinding>, Vec<Diagnostic>> {
    let sources = names.sources;
    let mut bindings: Vec<SideTableRootBinding> = Vec::with_capacity(executed.len());
    let mut diagnostics = Vec::new();
    let mut candidates: Vec<(SymbolId, &str, bool)> = Vec::new();
    let mut machines_by_name = super::RootNameIndex::new();
    if !executed.is_empty() {
        for &handle in syntax.root_item_handles() {
            if let Item::Machine(machine) = syntax.root_item(handle) {
                machines_by_name.insert(machine.name.as_str(syntax), handle);
            }
        }
    }

    for binding in executed {
        let slot = binding.slot.as_ref();
        let (implementation, implementation_symbol) = match &binding.implementation {
            // Described bindings already carry a retained source file and span;
            // rejoin that exact file in Product scope rather than re-resolving
            // by authored package visibility.
            RootBindingSelection::Described(described) => {
                if slot != described.slot.as_ref() {
                    let message = format!(
                        "root binding slot `{slot}` does not match the product description's slot `{}`",
                        described.slot
                    );
                    diagnostics.push(
                        Diagnostic::error(message)
                            .with_refusal_kind(DriverRefusalKind::RootBindingSlotInvalid)
                            .with_source_span(binding.source_span),
                    );
                    continue;
                }
                let expected_name = described.machine_name.as_ref();
                let declaration = &described.declaration;
                let selected_file = crate::compile_product::retained_application::receiving_file(
                    sources,
                    declaration.source(),
                    source_provenance::DependencyScope::Product,
                )
                .map(|file| file.source_id);
                let mut matching_symbols =
                    machines_by_name
                        .iter_named(expected_name)
                        .filter_map(|handle| {
                            let Item::Machine(machine) = syntax.root_item(handle) else {
                                return None;
                            };
                            let span = machine.name.source_span();
                            if declaration.kind() != symbols::SymbolKind::Machine
                                || Some(span.source_id) != selected_file
                                || span.span != declaration.span()
                                || machine.name.as_str(syntax) != expected_name
                            {
                                return None;
                            }
                            resolved.item_symbol(dense_index, handle)
                        });
                let Some(selected) = matching_symbols.next() else {
                    diagnostics.push(
                        Diagnostic::error(format!(
                            "described root binding `{expected_name}` has no selected machine declaration"
                        ))
                        .with_refusal_kind(DriverRefusalKind::RootBindingTargetNotFound)
                        .with_source_span(binding.source_span),
                    );
                    continue;
                };
                if matching_symbols.next().is_some() {
                    diagnostics.push(
                        Diagnostic::error(format!(
                            "described root binding `{expected_name}` is ambiguous within selected sources"
                        ))
                        .with_refusal_kind(DriverRefusalKind::RootBindingTargetAmbiguous)
                        .with_source_span(binding.source_span),
                    );
                    continue;
                }
                (expected_name, selected)
            }
            // Authored paths resolve from the Build call's rejoined source
            // context; cross-package machines must be `public`.
            RootBindingSelection::AuthoredPath(implementation) => {
                let implementation = implementation.as_ref();
                let occurrence = rejoin_product_occurrence(sources, binding.source_span);
                if occurrence.span.start != occurrence.span.end
                    && !sources.source_is_selected(occurrence.source_id)
                {
                    diagnostics.push(
                        Diagnostic::error(
                            "root binding's build source is absent from the selected source context",
                        )
                        .with_refusal_kind(DriverRefusalKind::RootBindingSourceUnselected)
                        .with_source_span(binding.source_span),
                    );
                    continue;
                }
                let owner_package = sources
                    .get(occurrence.source_id)
                    .and_then(|file| file.package_identity);
                let (target, name) = names
                    .resolve(occurrence.source_id, implementation)
                    .map_err(|reason| {
                        vec![
                            Diagnostic::error(reason)
                                .with_refusal_kind(DriverRefusalKind::RootBindingTargetNotFound)
                                .with_source_span(binding.source_span),
                        ]
                    })?;
                candidates.clear();
                let mut saw_any_name_match = false;
                for handle in machines_by_name.iter_named(name) {
                    let Item::Machine(machine) = syntax.root_item(handle) else {
                        continue;
                    };
                    let machine_name = machine.name.as_str(syntax);
                    if machine_name != name
                        || target
                            .is_some_and(|source| source != machine.name.source_span().source_id)
                    {
                        continue;
                    }
                    saw_any_name_match = true;
                    let span = machine.name.source_span();
                    if !sources.source_is_selected(span.source_id) {
                        continue;
                    }
                    let Some(file) = sources.get(span.source_id) else {
                        continue;
                    };
                    if file.dependency_scope != source_provenance::DependencyScope::Product {
                        continue;
                    }
                    let visible_from_owner =
                        file.package_identity == owner_package || machine.is_public;
                    if !visible_from_owner {
                        continue;
                    }
                    if let Some(symbol_id) = resolved.item_symbol(dense_index, handle) {
                        if machine.bodyless && machine.boundary {
                            diagnostics.push(
                                Diagnostic::error(format!(
                                    "mathematical assumption `{machine_name}` has no executable realization and cannot be bound as entry `{slot}`"
                                ))
                                .with_refusal_kind(DriverRefusalKind::RootBindingTargetNotFound)
                                .with_source_span(binding.source_span),
                            );
                            continue;
                        }
                        candidates.push((symbol_id, machine_name, machine.is_public));
                    }
                }
                for &(symbol_id, math_handle) in &resolved.mathematical_definitions {
                    let definition = syntax.root_mathematical_definition(math_handle);
                    let def_name = definition.name.as_str(syntax);
                    let span = definition.name.source_span();
                    if def_name != name || target.is_some_and(|source| source != span.source_id) {
                        continue;
                    }
                    saw_any_name_match = true;
                    if !sources.source_is_selected(span.source_id) {
                        continue;
                    }
                    let Some(file) = sources.get(span.source_id) else {
                        continue;
                    };
                    if file.dependency_scope != source_provenance::DependencyScope::Product {
                        continue;
                    }
                    let visible_from_owner =
                        file.package_identity == owner_package || definition.is_public;
                    if !visible_from_owner {
                        continue;
                    }
                    match definition.body {
                        syntax_trees::item::MathematicalDefinitionBody::Definition(expr)
                            if expr.is_valid() =>
                        {
                            candidates.push((symbol_id, def_name, definition.is_public));
                        }
                        syntax_trees::item::MathematicalDefinitionBody::Assumption => {
                            diagnostics.push(
                                Diagnostic::error(format!(
                                    "mathematical assumption `{def_name}` has no executable realization and cannot be bound as entry `{slot}`"
                                ))
                                .with_refusal_kind(DriverRefusalKind::RootBindingTargetNotFound)
                                .with_source_span(binding.source_span),
                            );
                        }
                        syntax_trees::item::MathematicalDefinitionBody::Definition(_)
                        | syntax_trees::item::MathematicalDefinitionBody::DependentArrow {
                            ..
                        } => {
                            diagnostics.push(
                                Diagnostic::error(format!(
                                    "transparent machine equation `{def_name}` has no executable realization and cannot be bound as entry `{slot}`"
                                ))
                                .with_refusal_kind(DriverRefusalKind::RootBindingTargetNotFound)
                                .with_source_span(binding.source_span),
                            );
                        }
                    }
                }
                if !diagnostics.is_empty() && candidates.is_empty() {
                    continue;
                }
                match candidates.as_slice() {
                    [(symbol_id, _, _)] => (implementation, *symbol_id),
                    [] => {
                        let message = if saw_any_name_match {
                            format!(
                                "root binding names `{implementation}`, which is not a product declaration visible from this build source's package; borrowing Build does not grant the caller's product namespace"
                            )
                        } else {
                            format!(
                                "root binding names unknown entry machine `{implementation}` in this build source's package"
                            )
                        };
                        diagnostics.push(
                            Diagnostic::error(message)
                                .with_refusal_kind(DriverRefusalKind::RootBindingTargetNotFound)
                                .with_source_span(binding.source_span),
                        );
                        continue;
                    }
                    _ => {
                        diagnostics.push(
                            Diagnostic::error(format!(
                                "root binding `{implementation}` is ambiguous within its package"
                            ))
                            .with_refusal_kind(DriverRefusalKind::RootBindingTargetAmbiguous)
                            .with_source_span(binding.source_span),
                        );
                        continue;
                    }
                }
            }
        };
        if let Some(existing) = bindings
            .iter()
            .find(|binding| binding.slot.as_ref() == slot)
        {
            let message = format!(
                "root slot `{slot}` is already bound to `{}`; it cannot also bind `{implementation}`",
                existing.implementation
            );
            diagnostics.push(
                Diagnostic::error(message)
                    .with_refusal_kind(DriverRefusalKind::RootBindingDuplicateSlot)
                    .with_source_span(binding.source_span),
            );
            continue;
        }
        bindings.push(SideTableRootBinding {
            slot: Box::from(slot),
            implementation: Box::from(implementation),
            implementation_symbol,
            source_span: Some(binding.source_span),
        });
    }
    if diagnostics.is_empty() {
        Ok(bindings)
    } else {
        Err(diagnostics)
    }
}
