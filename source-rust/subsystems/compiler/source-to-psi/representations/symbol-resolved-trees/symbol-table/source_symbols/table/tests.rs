// Unit tests for `SymbolTable` module rosters, builtin slot identity,
// source-name borrowing, overlay extensions, and projected source activation.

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
    fn nested_extension_keeps_root_indexes_but_activation_replaces_imports() {
        let mut sources = SourceMap::default();
        let from = sources.add("from.omg".into(), "from".into()).source_id;
        let to = sources.add("to.omg".into(), "to".into()).source_id;
        let sources = Arc::new(sources);
        let mut builder = SymbolTableBuilder::with_sources(Some(Arc::clone(&sources)));
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let parent = builder
            .insert_children(root, [(SymbolKind::Machine, SymbolNameRef::Static("work"))])
            .start();
        let original = builder.finish();
        let alias = super::SourceScopedTopLevelBinding::file_import(from, to, "old".to_owned());
        let mut extension = original
            .clone()
            .begin_extension(Some(Arc::clone(&sources)), vec![alias]);
        extension.insert_children(
            parent,
            [(SymbolKind::State, SymbolNameRef::Static("first"))],
        );
        extension.append_children(
            parent,
            [(SymbolKind::State, SymbolNameRef::Static("second"))],
        );
        let nested = extension.finish();
        assert!(Arc::ptr_eq(&original.root_names, &nested.root_names));
        assert!(Arc::ptr_eq(
            &original.module_scope_index,
            &nested.module_scope_index
        ));
        assert_eq!(nested.child_handles(parent).unwrap().count(), 2);
        assert_eq!(
            nested.source_file_aliases(from).collect::<Vec<_>>(),
            ["old"]
        );
        let activated = nested
            .begin_source_activation(Arc::clone(&sources), vec![])
            .unwrap()
            .finish();
        assert!(Arc::ptr_eq(
            &original.module_path_index,
            &activated.module_path_index
        ));
        assert_eq!(activated.source_file_aliases(from).count(), 0);
        let mut extension = activated.begin_extension(Some(sources), vec![]);
        let new =
            extension.insert_top_level([(SymbolKind::Domain, SymbolNameRef::Static("extra"))])[0];
        let extended = extension.finish();
        assert!(!Arc::ptr_eq(&original.root_names, &extended.root_names));
        assert_eq!(extended.root_domain_children().collect::<Vec<_>>(), [new]);
        assert_eq!(original.root_domain_children().count(), 0);
    }

    #[test]
    fn reselecting_a_module_source_rebuilds_its_namespace() {
        let mut sources = SourceMap::default();
        let file = sources.add("unit.omg".into(), "unit".into()).source_id;
        let sources = Arc::new(sources);
        let mut builder = SymbolTableBuilder::with_sources(Some(Arc::clone(&sources)));
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let child = builder
            .insert_children(
                root,
                [(
                    SymbolKind::Data,
                    SymbolNameRef::OwnedSource {
                        value: "unit",
                        source_span: reference(0),
                    },
                )],
            )
            .start();
        let mut table = builder.finish();
        table
            .register_source_module(file, [("space", reference(0))])
            .unwrap();
        assert!(table.display_path_eq(child, "space::unit"));
        let mut hidden = (*sources).clone();
        hidden.retain_selected_sources(|_| false);
        let removed = table
            .begin_source_activation(Arc::new(hidden), vec![])
            .unwrap()
            .finish();
        let restored = removed
            .begin_source_activation(sources, vec![])
            .unwrap()
            .finish();
        assert!(!restored.source_module(file).is_valid());
        assert!(restored.display_path_eq(child, "unit"));
        assert!(!restored.symbol_source_is_selected(child));
    }

    #[test]
    fn unfinished_module_batch_and_source_replacement_force_a_refresh() {
        let mut sources = SourceMap::default();
        let file = sources.add("item.omg".into(), "Item".into()).source_id;
        let sources = Arc::new(sources);
        let mut builder = SymbolTableBuilder::with_sources(Some(Arc::clone(&sources)));
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let child = builder
            .insert_children(
                root,
                [(
                    SymbolKind::Data,
                    SymbolNameRef::OwnedSource {
                        value: "Item",
                        source_span: reference(0),
                    },
                )],
            )
            .start();
        let mut table = builder.finish();
        assert!(
            table
                .register_source_modules([
                    (file, [("first", reference(0))]),
                    (file, [("duplicate", reference(0))]),
                ])
                .is_err()
        );
        let mut table = table
            .begin_extension(Some(Arc::clone(&sources)), vec![])
            .finish();
        assert!(table.display_path_eq(child, "first::Item"));
        let paths = Arc::clone(&table.module_path_index);
        table.replace_sources(Arc::clone(&sources));
        let mut extension = table.begin_extension(Some(Arc::clone(&sources)), vec![]);
        extension.append_children(child, [(SymbolKind::State, SymbolNameRef::Static("state"))]);
        let table = extension.finish();
        assert!(!Arc::ptr_eq(&paths, &table.module_path_index));
        let mut extension = table.begin_extension(Some(sources), vec![]);
        let inserted = extension
            .append_children(root, [(SymbolKind::Domain, SymbolNameRef::Static("D"))])
            .start();
        assert_eq!(
            extension
                .finish()
                .root_domain_children()
                .collect::<Vec<_>>(),
            [inserted]
        );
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

    #[test]
    fn root_extension_overlay_retains_base_arcs_and_matches_full_rebuild() {
        use super::SymbolTable;
        let mut sources = SourceMap::default();
        let core_id = sources.add("core.omg".into(), "CoreDom".into()).source_id;
        let ext_id = sources.add("ext.omg".into(), "ExtDom".into()).source_id;
        let sources = Arc::new(sources);

        let mut builder = SymbolTableBuilder::with_sources(Some(Arc::clone(&sources)));
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let base_children = SymbolTableBuilder::child_handles(builder.insert_children(
            root,
            [
                (
                    SymbolKind::Domain,
                    SymbolNameRef::OwnedSource {
                        value: "core::Even",
                        source_span: SourceSpan::new(core_id, Span::new(0, 4)),
                    },
                ),
                (SymbolKind::Machine, SymbolNameRef::Static("shared")),
            ],
        ))
        .collect::<Vec<_>>();
        let original = builder.finish();
        assert!(original.is_generated_extension_of(&original));

        let mut ext1 = original
            .clone()
            .begin_extension(Some(Arc::clone(&sources)), vec![]);
        let ext1_sym = ext1.insert_top_level([(
            SymbolKind::Domain,
            SymbolNameRef::OwnedSource {
                value: "ext::Even",
                source_span: SourceSpan::new(ext_id, Span::new(0, 3)),
            },
        )])[0];
        let after_ext1 = ext1.finish();
        assert!(!Arc::ptr_eq(&original.root_names, &after_ext1.root_names));
        assert!(Arc::ptr_eq(
            &original.root_names,
            after_ext1.root_names.base.as_ref().expect("base layer")
        ));
        assert!(Arc::ptr_eq(
            &original.module_path_index,
            after_ext1
                .module_path_index
                .base
                .as_ref()
                .expect("base path layer")
        ));
        assert!(Arc::ptr_eq(
            &original.module_scope_index,
            after_ext1
                .module_scope_index
                .base
                .as_ref()
                .expect("base scope layer")
        ));
        assert!(Arc::ptr_eq(
            &original.binding_source_index,
            &after_ext1.binding_source_index
        ));

        let mut ext2 = after_ext1
            .clone()
            .begin_extension(Some(Arc::clone(&sources)), vec![]);
        let ext2_sym =
            ext2.insert_top_level([(SymbolKind::Machine, SymbolNameRef::Static("shared"))])[0];
        let after_ext2 = ext2.finish();
        // Overlay depth never exceeds 1: repeated extensions stay anchored to `original`.
        assert!(Arc::ptr_eq(
            &original.root_names,
            after_ext2.root_names.base.as_ref().expect("base layer")
        ));
        assert_eq!(
            after_ext2.root_domain_children().collect::<Vec<_>>(),
            [base_children[0], ext1_sym]
        );
        assert_eq!(
            after_ext2.root_domain_children_with_leaf("Even"),
            &[base_children[0], ext1_sym]
        );
        assert_eq!(
            after_ext2.root_children_named("shared").collect::<Vec<_>>(),
            [base_children[1], ext2_sym]
        );
        assert!(after_ext2.display_path_eq(base_children[0], "core::Even"));
        assert!(after_ext2.display_path_eq(ext1_sym, "ext::Even"));
        assert!(after_ext2.display_path_eq(ext2_sym, "shared"));

        let mut rebuilt: SymbolTable = after_ext2.clone();
        rebuilt.rebuild_all_indexes();
        assert_eq!(
            after_ext2.root_children_named("shared").collect::<Vec<_>>(),
            rebuilt.root_children_named("shared").collect::<Vec<_>>()
        );
        assert_eq!(
            after_ext2.root_domain_children().collect::<Vec<_>>(),
            rebuilt.root_domain_children().collect::<Vec<_>>()
        );
        assert_eq!(
            after_ext2.root_domain_children_with_leaf("Even"),
            rebuilt.root_domain_children_with_leaf("Even")
        );
    }

    #[test]
    fn projected_source_activation_keeps_namespace_indexes_and_matches_two_step() {
        let mut full = SourceMap::default();
        let base_id = full.add("base.omg".into(), "BaseFn".into()).source_id;
        let _extra_id = full.add("extra.omg".into(), "Extra".into()).source_id;
        let mut retained = full.clone();
        retained.retain_selected_sources(|file| file.source_id == base_id);
        let retained = Arc::new(retained);
        let full = Arc::new(full);

        let mut builder = SymbolTableBuilder::with_sources(Some(Arc::clone(&retained)));
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let base_fn = SymbolTableBuilder::child_handles(builder.insert_children(
            root,
            [(
                SymbolKind::Machine,
                SymbolNameRef::OwnedSource {
                    value: "BaseFn",
                    source_span: SourceSpan::new(base_id, Span::new(0, 6)),
                },
            )],
        ))
        .next()
        .unwrap();
        let base_table = builder.finish();

        let projected = base_table
            .clone()
            .begin_projected_source_activation(Arc::clone(&retained), Arc::clone(&full), vec![])
            .expect("projected activation")
            .finish();
        assert!(Arc::ptr_eq(&base_table.root_names, &projected.root_names));
        assert!(Arc::ptr_eq(
            &base_table.module_path_index,
            &projected.module_path_index
        ));
        assert!(Arc::ptr_eq(
            &base_table.module_scope_index,
            &projected.module_scope_index
        ));

        let reference = base_table
            .clone()
            .begin_source_activation(Arc::clone(&retained), vec![])
            .unwrap()
            .finish()
            .begin_source_activation(Arc::clone(&full), vec![])
            .unwrap()
            .finish();
        assert_eq!(projected, reference);
        assert!(projected.symbol_source_is_selected(base_fn));

        // Mismatched retained selection must be refused.
        let refused = base_table.begin_projected_source_activation(
            Arc::clone(&full),
            Arc::clone(&full),
            vec![],
        );
        assert!(refused.is_err());
    }
}
