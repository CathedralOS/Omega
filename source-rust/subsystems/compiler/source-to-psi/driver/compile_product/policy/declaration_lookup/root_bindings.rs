//! Resolve each executed root binding to its exact visible machine. Entry checking
//! later decides whether that machine satisfies its selected slot.

use crate::compile_product::entries::entry_roots::SideTableRootBinding;
use crate::declaration_selection::ProductEntryBinding;
use crate::declaration_selection::RootBindingSelection;
#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::TypedTrees;
use diagnostics::{Diagnostic, DriverRefusalKind};
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::item::Item;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

pub use source_declarations::source_selections::RootBinding;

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

/// Side-table counterpart of [`collect_root_bindings`]: resolves each executed
/// root binding directly over frozen `SyntaxTrees` + `ResolvedSideTable` +
/// `SourceMap`, with zero `TypedTrees` dependency.
pub fn collect_root_bindings_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    executed: &[ProductEntryBinding],
) -> Result<Vec<SideTableRootBinding>, Vec<Diagnostic>> {
    let mut bindings: Vec<SideTableRootBinding> = Vec::with_capacity(executed.len());
    let mut diagnostics = Vec::new();
    let mut candidates: Vec<(SymbolId, &str, bool)> = Vec::new();

    for binding in executed {
        let slot = binding.slot.as_str();
        let (implementation, implementation_symbol) = match &binding.implementation {
            RootBindingSelection::Described(described) => {
                if slot != described.slot {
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
                let expected_name = described.machine_name.as_str();
                let mut matching_symbols =
                    syntax
                        .root_item_handles()
                        .iter()
                        .copied()
                        .filter_map(|handle| {
                            let Item::Machine(machine) = syntax.root_item(handle) else {
                                return None;
                            };
                            let span = machine.name.source_span();
                            if !sources.source_is_selected(span.source_id) {
                                return None;
                            }
                            if machine.name.as_str(syntax) != expected_name {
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
            RootBindingSelection::AuthoredPath(implementation) => {
                let implementation = implementation.as_str();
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
                let probe = super::ProductScope::probe(implementation);
                let unqualified_probe = probe.rsplit("::").next().unwrap_or(probe);
                candidates.clear();
                let mut saw_any_name_match = false;
                for &handle in syntax.root_item_handles() {
                    let Item::Machine(machine) = syntax.root_item(handle) else {
                        continue;
                    };
                    let machine_name = machine.name.as_str(syntax);
                    if machine_name != unqualified_probe {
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
                        candidates.push((symbol_id, machine_name, machine.is_public));
                    }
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
        if let Some(existing) = bindings.iter().find(|binding| binding.slot == slot) {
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
            slot: slot.to_owned(),
            implementation: implementation.to_owned(),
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

#[cfg(feature = "legacy-typed-trees")]
pub fn collect_root_bindings(
    typed: &TypedTrees,
    executed: &[ProductEntryBinding],
) -> Result<Vec<RootBinding>, Vec<Diagnostic>> {
    let mut bindings: Vec<RootBinding> = Vec::with_capacity(executed.len());
    let mut diagnostics = Vec::new();
    let mut candidates = Vec::new();
    for binding in executed {
        let slot = binding.slot.as_str();
        let (implementation, implementation_symbol) = match &binding.implementation {
            RootBindingSelection::Described(described) => {
                if slot != described.slot {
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
                let selected = crate::source_symbols::rejoin_declaration(
                    &described.declaration,
                    &typed.symbols,
                    typed.machines().iter().filter_map(|machine| {
                        typed
                            .symbols
                            .symbol_source_is_selected(machine.symbol)
                            .then_some(machine.symbol)
                    }),
                )
                .map_err(|reason| {
                    vec![
                        Diagnostic::error(reason)
                            .with_refusal_kind(DriverRefusalKind::RootBindingTargetNotFound)
                            .with_source_span(binding.source_span),
                    ]
                })?;
                (described.machine_name.as_str(), selected)
            }
            RootBindingSelection::AuthoredPath(implementation) => {
                let implementation = implementation.as_str();
                let occurrence = typed.symbols.rejoin_product_occurrence(binding.source_span);
                if occurrence.span.start != occurrence.span.end
                    && typed
                        .symbols
                        .source_map()
                        .is_some_and(|sources| !sources.source_is_selected(occurrence.source_id))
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
                let scope = super::ProductScope::new(typed, occurrence, implementation);
                candidates.clear();
                candidates.extend(
                    typed
                        .machines()
                        .iter()
                        .filter(|machine| typed.symbols.symbol_source_is_selected(machine.symbol))
                        .filter(|machine| scope.contains(typed, machine.symbol, machine.is_public)),
                );
                if candidates.len() > 1 {
                    let exact_candidates: Vec<_> = candidates
                        .iter()
                        .copied()
                        .filter(|machine| {
                            typed.symbols.display_path(machine.symbol, "::") == scope.path
                        })
                        .collect();
                    if !exact_candidates.is_empty() {
                        candidates = exact_candidates;
                    }
                }
                match candidates.as_slice() {
                    [machine] => (implementation, machine.symbol),
                    [] => {
                        let probe = super::ProductScope::probe(implementation);
                        let message = if typed.machines().iter().any(|machine| {
                            machine.name.as_str() == probe
                                || typed.symbols.display_path(machine.symbol, "::") == probe
                        }) {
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
        if let Some(existing) = bindings.iter().find(|binding| binding.slot == slot) {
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
        bindings.push(RootBinding {
            slot: slot.to_owned(),
            implementation: implementation.to_owned(),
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

#[cfg(all(test, feature = "legacy-typed-trees"))]
mod tests {
    use super::*;

    fn typed(text: &str) -> (TypedTrees, source_text::SourceId) {
        let mut sources = crate::source_inputs::SourceMap::from_files(Vec::new());
        let source_id = sources
            .add(
                std::path::PathBuf::from("program/main.omg"),
                text.to_owned(),
            )
            .source_id;
        let tokens = crate::test_support::frontend_fixture::Lexer::new(text)
            .tokenize()
            .expect("source lexes");
        let syntax =
            crate::test_support::frontend_fixture::parse_syntax_trees_with_id(source_id, &tokens)
                .expect("source parses");
        let resolved = crate::test_support::resolution::test_support::resolve_complete(
            crate::test_support::resolution::ResolutionRequest {
                syntax,
                sources: Some(std::sync::Arc::new(sources)),
                top_level_bindings: Vec::new(),
                retained_base: None,
            },
        )
        .expect("source resolves");
        let base =
            crate::test_support::typing::lower_symbol_resolved_trees_to_seeded_base(resolved)
                .expect("source types");
        (base.into_typed(), source_id)
    }

    fn binding(typed: &TypedTrees, slot: &str, path: &str) -> ProductEntryBinding {
        // A Build's binding is written in the root package; the entry
        // machine's own declaration is such a place.
        let source_span = typed
            .symbols
            .symbol_source_span(typed.machines()[0].symbol)
            .expect("a declared machine has a span");
        ProductEntryBinding {
            source_span,
            slot: slot.to_owned(),
            implementation: RootBindingSelection::AuthoredPath(path.to_owned()),
        }
    }

    #[test]
    fn a_written_entry_binds_the_machine_it_names_in_its_own_package() {
        let (typed, _) = typed("machine main() { }\nmachine helper() { }\n");
        let helper = typed
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "helper")
            .unwrap()
            .symbol;
        let bound = collect_root_bindings(
            &typed,
            &[binding(&typed, "linux_x86_64::ProgramEntry", "helper")],
        )
        .expect("the package declares `helper`");
        assert_eq!(bound.len(), 1);
        assert_eq!(bound[0].slot, "linux_x86_64::ProgramEntry");
        assert_eq!(bound[0].implementation, "helper");
        assert_eq!(bound[0].implementation_symbol, helper);

        // The twin names a machine the package does not declare.
        let error = collect_root_bindings(
            &typed,
            &[binding(&typed, "linux_x86_64::ProgramEntry", "absent")],
        )
        .unwrap_err();
        assert_eq!(
            error[0].refusal_kind,
            Some(diagnostics::RefusalKind::Driver(
                DriverRefusalKind::RootBindingTargetNotFound
            )),
            "{error:?}"
        );
    }

    #[test]
    fn a_product_schema_description_retains_the_selected_data_declaration() {
        let (typed, _) = typed("data Record {}\nmachine main() {}\n");
        let occurrence = typed
            .symbols
            .symbol_source_span(typed.machines()[0].symbol)
            .unwrap();
        let declarations = crate::ProductDeclarations::new(std::sync::Arc::new(typed));
        let schema = declarations
            .describe_schema(occurrence, b"Record")
            .expect("Record is a visible data declaration");
        let declaration = declarations.typed.data_definitions()[0].symbol;
        assert_eq!(schema.canonical_path, "Record");
        assert_eq!(
            schema.declaration,
            crate::source_symbols::retain_declaration(&declarations.typed.symbols, declaration)
                .unwrap()
        );
        let error = declarations
            .describe_schema(occurrence, b"main")
            .unwrap_err();
        assert!(error.contains("names no data declaration"), "{error}");
    }

    #[test]
    fn a_root_slot_is_bound_once() {
        let (typed, _) = typed("machine main() { }\nmachine helper() { }\n");
        let slot = "linux_x86_64::ProgramEntry";
        let error = collect_root_bindings(
            &typed,
            &[
                binding(&typed, slot, "main"),
                binding(&typed, slot, "helper"),
            ],
        )
        .unwrap_err();
        assert_eq!(
            error[0].refusal_kind,
            Some(diagnostics::RefusalKind::Driver(
                DriverRefusalKind::RootBindingDuplicateSlot
            )),
            "{error:?}"
        );
        // The twin binds two slots, one machine each.
        let bound = collect_root_bindings(
            &typed,
            &[
                binding(&typed, slot, "main"),
                binding(&typed, "windows_x86_64::ProgramEntry", "helper"),
            ],
        )
        .unwrap();
        assert_eq!(bound.len(), 2);
    }

    fn source_generations(
        selected_only: bool,
        rejoin: bool,
    ) -> (TypedTrees, ProductEntryBinding, symbols::SymbolHandle) {
        let text = "machine main() { }\n";
        let (mut typed, original_source) = typed(text);
        let original_machine = typed.machines()[0].clone();
        let original_binding = binding(&typed, "linux_x86_64::ProgramEntry", "main");
        let original_name = typed
            .symbols
            .symbol_source_span(original_machine.symbol)
            .unwrap();
        let mut sources = typed.symbols.source_map().unwrap().as_ref().clone();
        let current_source = sources
            .add(
                std::path::PathBuf::from("program/main.omg"),
                text.to_owned(),
            )
            .source_id;
        if selected_only {
            sources.retain_selected_sources(|file| file.source_id == current_source);
        }
        if rejoin {
            sources
                .retain_source_rejoin(original_source, current_source)
                .unwrap();
        }
        let mut symbols = typed
            .symbols
            .clone()
            .begin_extension(Some(std::sync::Arc::new(sources)), Vec::new());
        let current = symbols.insert_top_level([(
            symbols::SymbolKind::Machine,
            symbols::SymbolNameRef::Source(source_text::SourceSpan::new(
                current_source,
                original_name.span,
            )),
        )])[0];
        typed.symbols = symbols.finish();
        let mut current_machine = original_machine.clone();
        current_machine.symbol = current;
        let row = typed.tables.machines.insert(current_machine);
        typed.roots.machines.push_contiguous(row);
        assert!(typed.symbols.symbol_source_is_selected(current));
        (typed, original_binding, current)
    }

    #[test]
    fn a_root_binding_uses_the_selected_source_generation() {
        let (typed, original_binding, current) = source_generations(true, true);
        let bindings = collect_root_bindings(&typed, &[original_binding]).unwrap();
        assert_eq!(bindings[0].implementation_symbol, current);
    }

    #[test]
    fn selected_declarations_do_not_authorize_an_unjoined_build_occurrence() {
        let (typed, original_binding, _) = source_generations(true, false);
        let errors = collect_root_bindings(&typed, &[original_binding]).unwrap_err();
        assert_eq!(
            errors[0].refusal_kind,
            Some(diagnostics::RefusalKind::Driver(
                DriverRefusalKind::RootBindingSourceUnselected
            )),
            "{errors:?}"
        );
    }

    #[test]
    fn distinct_selected_declarations_remain_ambiguous() {
        let (typed, original_binding, _) = source_generations(false, false);
        let errors = collect_root_bindings(&typed, &[original_binding]).unwrap_err();
        assert_eq!(
            errors[0].refusal_kind,
            Some(diagnostics::RefusalKind::Driver(
                DriverRefusalKind::RootBindingTargetAmbiguous
            )),
            "{errors:?}"
        );
    }

    #[test]
    fn collect_root_bindings_from_side_tables_resolves_and_refuses_duplicates() {
        use std::path::PathBuf;
        use std::sync::Arc;

        let source_text = "machine main() { }\n";
        let mut sources = crate::source_inputs::SourceMap::from_files(Vec::new());
        let source_id = sources
            .add_with_metadata(
                PathBuf::from("src/main.omg"),
                source_text.to_owned(),
                PathBuf::from("src"),
                None,
                source_admission::SourceOrigin::User,
            )
            .source_id;

        let mut syntax = syntax_trees::SyntaxTrees::default();
        let mut scratch = tokens::TokenScratch::default();
        let lexed =
            source_lexer::lex_unit_reusing(source_text, &mut scratch).expect("lex main source");
        source_parser::parse_with_origin(
            &mut syntax,
            source_id,
            Arc::from(source_text),
            Some(true),
            &lexed,
        )
        .expect("parse main source");

        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
            syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax),
        );
        assert!(resolved.is_ok(), "unexpected Stage 02 refusals");

        let span = source_text::SourceSpan::new(source_id, source_text::Span::new(0, 7));
        let binding = ProductEntryBinding {
            slot: "linux_x86_64::ProgramEntry".to_owned(),
            implementation: RootBindingSelection::AuthoredPath("main".to_owned()),
            source_span: span,
        };

        let bindings = collect_root_bindings_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &sources,
            std::slice::from_ref(&binding),
        )
        .expect("main should resolve from side-tables");
        assert_eq!(bindings.len(), 1);
        assert_eq!(bindings[0].slot, "linux_x86_64::ProgramEntry");
        assert_eq!(bindings[0].implementation, "main");

        let duplicate_errors = collect_root_bindings_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &sources,
            &[binding.clone(), binding],
        )
        .unwrap_err();
        assert_eq!(
            duplicate_errors[0].refusal_kind,
            Some(DriverRefusalKind::RootBindingDuplicateSlot.into())
        );

        let missing = ProductEntryBinding {
            slot: "linux_x86_64::ProgramEntry".to_owned(),
            implementation: RootBindingSelection::AuthoredPath("missing_entry".to_owned()),
            source_span: span,
        };
        let missing_errors = collect_root_bindings_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &sources,
            &[missing],
        )
        .unwrap_err();
        assert_eq!(
            missing_errors[0].refusal_kind,
            Some(DriverRefusalKind::RootBindingTargetNotFound.into())
        );
    }
}
