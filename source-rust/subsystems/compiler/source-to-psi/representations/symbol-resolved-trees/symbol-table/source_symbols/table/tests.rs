/*
    Symbol-table unit tests, extracted from `table` so the storage and
    lookup machinery stays the file's headline.
*/

use super::*;

/*
    Module member lookups read each module's roster from the root name
    index. The roster must name exactly what a scan of every module symbol
    and root child names, in the same order, and must follow the
    mutations that clear that index.
*/
#[cfg(test)]
mod module_child_roster_tests {
    use super::{SymbolHandle, SymbolKind, SymbolNameRef, SymbolTable, SymbolTableBuilder};
    use crate::source_inputs::SourceMap;
    use source_admission::SourceOrigin;
    use source_provenance::PackageKeyIdentity;
    use source_text::{SourceId, SourceSpan, Span};
    use std::path::PathBuf;
    use std::sync::Arc;

    fn reference(source: usize) -> SourceSpan {
        SourceSpan::new(SourceId(source), Span::new(0, 4))
    }

    fn scanned_children(symbols: &SymbolTable, module: SymbolHandle) -> Vec<SymbolHandle> {
        symbols
            .module_symbols
            .iter()
            .map(|(_, handle)| *handle)
            .filter(|handle| symbols.get(*handle).parent == module)
            .chain(
                symbols
                    .child_handles(symbols.root)
                    .into_iter()
                    .flatten()
                    .filter(|handle| symbols.symbol_module(*handle) == module),
            )
            .filter(|symbol| symbols.symbol_source_is_selected(*symbol))
            .collect()
    }

    fn assert_rosters_match(symbols: &SymbolTable) -> usize {
        let modules = symbols
            .module_symbols
            .iter()
            .map(|(_, handle)| *handle)
            .collect::<Vec<_>>();
        let mut members = 0;
        for module in modules.iter().copied().chain([symbols.root]) {
            let indexed = symbols.module_children(module);
            assert_eq!(indexed, scanned_children(symbols, module));
            members += indexed.len();
        }
        members
    }

    #[test]
    fn module_rosters_match_a_full_scan_through_index_clearing_mutations() {
        let mut sources = SourceMap::default();
        for source in 0..4 {
            let root = PathBuf::from("package");
            sources.add_with_metadata(
                root.join(format!("source-{source}.omg")),
                String::from("Item"),
                root,
                Some(PackageKeyIdentity::from_digest([1; 32]).expect("nonzero owner")),
                SourceOrigin::User,
            );
        }
        let mut builder = SymbolTableBuilder::with_sources(Some(Arc::new(sources)));
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let declarations = SymbolTableBuilder::child_handles(builder.insert_children(
            root,
            (0..4).map(|source| {
                (
                    SymbolKind::Data,
                    SymbolNameRef::OwnedSource {
                        value: "Item",
                        source_span: reference(source),
                    },
                )
            }),
        ))
        .collect::<Vec<_>>();
        let mut symbols = builder.finish();
        for (source, path) in [
            (0, &["combat", "ai"][..]),
            (1, &["combat"][..]),
            (2, &["combat", "ai"][..]),
        ] {
            symbols
                .register_source_module(
                    SourceId(source),
                    path.iter().map(|name| (*name, reference(source))),
                )
                .expect("one namespace per source");
            assert_rosters_match(&symbols);
        }
        let combat = symbols.source_module(SourceId(1));
        let ai = symbols.source_module(SourceId(0));
        assert!(combat.is_valid() && ai.is_valid() && combat != ai);
        assert_eq!(symbols.source_module(SourceId(2)), ai);
        let combat_members = symbols.module_children(combat);
        assert_eq!(combat_members.first(), Some(&ai));
        assert!(combat_members.contains(&declarations[1]));
        let ai_members = symbols.module_children(ai);
        assert!(ai_members.contains(&declarations[0]) && ai_members.contains(&declarations[2]));
        assert!(!ai_members.contains(&declarations[3]));
        // A generated symbol is its own root, not a root child, so no module
        // lists it; generating one and renaming a member both clear the index.
        let generated =
            symbols.insert_generated_root_from(declarations[2], SymbolKind::Machine, "made");
        assert_rosters_match(&symbols);
        assert!(!symbols.module_children(ai).contains(&generated));
        symbols.rename(declarations[0], "Renamed");
        let members = assert_rosters_match(&symbols);
        assert!(members >= 4, "only {members} module members");
        symbols
            .register_source_module(SourceId(3), [("combat", reference(3))])
            .expect("a fourth file joins the outer module");
        assert_eq!(symbols.source_module(SourceId(3)), combat);
        assert!(symbols.module_children(combat).contains(&declarations[3]));
        assert_rosters_match(&symbols);
    }
}

#[cfg(test)]
mod builtin_function_identity_tests {
    use super::{BuiltinFunction, SymbolKind, SymbolNameRef, SymbolTable, SymbolTableBuilder};
    use crate::source_symbols::{builtin_function_symbols, builtin_type_symbols};

    fn builtin_symbol_table(
        function_symbols: impl IntoIterator<Item = (SymbolKind, SymbolNameRef<'static>)>,
    ) -> SymbolTable {
        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        builder.insert_children(
            root,
            builtin_type_symbols().into_iter().chain(function_symbols),
        );
        builder.finish()
    }

    #[test]
    fn every_installed_builtin_function_round_trips_by_exact_slot() {
        let symbols = builtin_symbol_table(builtin_function_symbols());

        for (function, _) in BuiltinFunction::ALL {
            let symbol = symbols
                .builtin_function_symbol(function)
                .expect("compiler builtin function must occupy its fixed root slot");
            assert_eq!(symbols.builtin_function_for_symbol(symbol), Some(function));
        }
    }

    #[test]
    fn a_fixed_core_declaration_is_its_installed_slot_and_never_a_same_named_one() {
        let authored = (
            SymbolKind::MathematicalDefinition,
            SymbolNameRef::Static("core::Strict"),
        );
        let symbols = builtin_symbol_table(
            builtin_function_symbols()
                .into_iter()
                .chain(crate::source_symbols::fixed_core_declaration_symbols())
                .chain([authored]),
        );
        for declaration in crate::source_symbols::FixedCoreDeclaration::ALL {
            let symbol = symbols
                .fixed_core_declaration_symbol(declaration)
                .expect("fixed core declaration must occupy its root slot");
            assert_eq!(
                symbols.fixed_core_declaration_for_symbol(symbol),
                Some(declaration)
            );
        }
        let same_named = symbols
            .child_handles(symbols.root())
            .expect("root children")
            .last()
            .expect("authored declaration");
        assert_eq!(symbols.name(same_named), "core::Strict");
        assert_eq!(symbols.fixed_core_declaration_for_symbol(same_named), None);
        let function = symbols
            .builtin_function_symbol(BuiltinFunction::ALL[0].0)
            .expect("builtin function");
        assert_eq!(symbols.fixed_core_declaration_for_symbol(function), None);
    }
}

#[cfg(test)]
mod source_name_storage_tests {
    use super::{Arc, SourceMap, SourceSpan, SymbolKind, SymbolNameRef, SymbolTableBuilder};
    use source_text::Span;

    #[test]
    fn builder_and_extension_names_borrow_retained_source_bytes() {
        let mut sources = SourceMap::default();
        let source_id = sources.add("main.omg".into(), "Ready".into()).source_id;
        let source_span = SourceSpan::new(source_id, Span::new(0, 5));
        let sources = Arc::new(sources);
        let expected_pointer = sources.text_at(source_span).as_ptr();
        let seed = SymbolNameRef::OwnedSource {
            value: "Ready",
            source_span,
        };
        let mut builder = SymbolTableBuilder::with_sources(Some(sources.clone()));
        let root = builder.insert_root(SymbolKind::Root, seed);
        let child = SymbolTableBuilder::child_handles(
            builder.insert_children(root, [(SymbolKind::Machine, seed)]),
        )
        .next()
        .expect("authored child");
        let mut extension = builder.finish().begin_extension(Some(sources), Vec::new());
        let additional = extension.insert_top_level([(SymbolKind::Machine, seed)])[0];
        let additional_child = SymbolTableBuilder::child_handles(
            extension.insert_children(additional, [(SymbolKind::State, seed)]),
        )
        .next()
        .expect("extension child");
        let table = extension
            .finish()
            .begin_extension(None, Vec::new())
            .finish();
        for symbol in [root, child, additional, additional_child] {
            assert_eq!(table.name(symbol), "Ready");
            assert_eq!(table.name(symbol).as_ptr(), expected_pointer);
            assert_eq!(table.symbol_source_span(symbol), Some(source_span));
        }
    }
}
