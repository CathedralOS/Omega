// Unit tests for file-alias imports, module namespaces, attached-path
// precedence, carrier-qualified domain reachability, and overload rosters.

use std::path::PathBuf;
use std::sync::Arc;

use crate::source_inputs::SourceMap;
use source_admission::SourceOrigin;
use source_provenance::PackageKeyIdentity;
use source_text::{SourceId, SourceSpan, Span};

use crate::source_symbols::{
    SourceScopedTopLevelBinding, SymbolHandle, SymbolKind, SymbolNameRef, SymbolTable,
    SymbolTableBuilder,
};

fn namespace_table(
    package_markers: [u8; 3],
    bindings: Vec<SourceScopedTopLevelBinding>,
) -> (SymbolTable, [SymbolHandle; 3], Arc<SourceMap>) {
    let mut sources = SourceMap::default();
    for (source_ordinal, marker) in package_markers.into_iter().enumerate() {
        let root = PathBuf::from(format!("package-{marker}"));
        sources.add_with_metadata(
            root.join(format!("source-{source_ordinal}.omg")),
            String::from("Item"),
            root,
            Some(PackageKeyIdentity::from_digest([marker; 32]).expect("nonzero owner")),
            SourceOrigin::User,
        );
    }
    let sources = Arc::new(sources);
    let mut builder =
        SymbolTableBuilder::with_sources_and_top_level_bindings(Some(sources.clone()), bindings);
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let declarations = SymbolTableBuilder::child_handles(builder.insert_children(
        root,
        (0..3).map(|source_ordinal| {
            (
                SymbolKind::Data,
                SymbolNameRef::OwnedSource {
                    value: if source_ordinal == 0 { "Local" } else { "Item" },
                    source_span: reference(source_ordinal),
                },
            )
        }),
    ))
    .collect::<Vec<_>>();
    (
        builder.finish(),
        declarations.try_into().expect("three declarations"),
        sources,
    )
}

fn reference(source_ordinal: usize) -> SourceSpan {
    SourceSpan::new(SourceId(source_ordinal), Span::new(0, 4))
}

#[test]
fn bare_names_select_only_declarations_in_the_authored_file() {
    let (mut symbols, declarations, _) = namespace_table([1, 1, 1], Vec::new());
    for source in 0..3 {
        register_module(&mut symbols, source, &["combat", "ai"]);
    }
    for source in [1, 2] {
        assert_eq!(
            symbols.top_level_candidates_from_source(
                "Item",
                &[SymbolKind::Data],
                reference(source)
            ),
            [declarations[source]]
        );
    }
    let siblings =
        symbols.top_level_candidates_from_source("Item", &[SymbolKind::Data], reference(0));
    assert!(siblings.is_empty());
}

fn register_module(symbols: &mut SymbolTable, source_ordinal: usize, path: &[&str]) {
    symbols
        .register_source_module(
            SourceId(source_ordinal),
            path.iter().map(|name| (*name, reference(source_ordinal))),
        )
        .expect("one authored namespace per source");
}

fn data_reference(
    symbols: &SymbolTable,
    source_ordinal: usize,
    name: &str,
) -> Option<SymbolHandle> {
    symbols.find_top_level_by_name_and_kinds_from_source(
        name,
        &[SymbolKind::Data],
        reference(source_ordinal),
    )
}

#[test]
fn a_file_alias_selects_its_own_declarations_in_any_directory() {
    for directory in [None, Some("nested")] {
        let (mut symbols, declarations, _) = namespace_table(
            [1, 2, 2],
            vec![SourceScopedTopLevelBinding::file_import(
                SourceId(0),
                SourceId(1),
                "api",
            )],
        );
        if let Some(name) = directory {
            register_module(&mut symbols, 1, &[name]);
            register_module(&mut symbols, 2, &[name]);
        }
        assert_eq!(
            data_reference(&symbols, 0, "|api|::Item"),
            Some(declarations[1])
        );
        assert_eq!(
            symbols.source_file_aliases(SourceId(0)).collect::<Vec<_>>(),
            ["api"]
        );
        assert_eq!(symbols.source_file_aliases(SourceId(2)).next(), None);
        for spelling in ["Item", "api::Item", "|api|::Missing", "|missing|::Item"] {
            assert_eq!(data_reference(&symbols, 0, spelling), None);
        }
        assert_eq!(data_reference(&symbols, 2, "|api|::Item"), None);
    }
}

#[test]
fn a_retained_file_import_is_rebound_in_the_new_view() {
    let (mut symbols, declarations, sources) = namespace_table([1, 1, 1], Vec::new());
    symbols.register_source_file_import(SourceId(0), None, "source-1.omg", "selected");
    let retained = symbols
        .begin_source_activation(sources.clone(), vec![])
        .unwrap()
        .finish();
    assert_eq!(
        data_reference(&retained, 0, "|selected|::Item"),
        Some(declarations[1])
    );

    let replacement =
        SourceScopedTopLevelBinding::file_import(SourceId(0), SourceId(2), "selected");
    let replaced = retained
        .begin_source_activation(sources, vec![replacement])
        .unwrap()
        .finish();
    assert_eq!(
        data_reference(&replaced, 0, "|selected|::Item"),
        Some(declarations[2])
    );
}

#[test]
fn file_qualified_overloads_are_limited_to_the_declaring_file() {
    let (_, _, sources) = namespace_table([1, 2, 2], Vec::new());
    let mut builder = SymbolTableBuilder::with_sources_and_top_level_bindings(
        Some(sources),
        vec![SourceScopedTopLevelBinding::file_import(
            SourceId(0),
            SourceId(1),
            "math",
        )],
    );
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let declarations = SymbolTableBuilder::child_handles(builder.insert_children(
        root,
        [1, 1, 2].map(|source| {
            (
                SymbolKind::Machine,
                SymbolNameRef::OwnedSource {
                    value: "f",
                    source_span: reference(source),
                },
            )
        }),
    ))
    .collect::<Vec<_>>();
    let symbols = builder.finish();
    assert_eq!(
        symbols.top_level_candidates_from_source("|math|::f", &[SymbolKind::Machine], reference(0)),
        declarations[..2]
    );
    assert!(
        symbols
            .top_level_candidates_from_source("f", &[SymbolKind::Machine], reference(0))
            .is_empty()
    );
}

#[test]
fn file_import_does_not_borrow_another_checked_scope_or_inactive_source() {
    use source_provenance::DependencyScope::Build;
    use source_provenance::DependencyScope::Product;
    for inactive in [false, true] {
        let (_, _, original) = namespace_table([1, 2, 2], Vec::new());
        let mut files = original.files().cloned().collect::<Vec<_>>();
        files[0].dependency_scope = Build;
        files[1].dependency_scope = Build;
        files[2].dependency_scope = Product;
        let mut sources = SourceMap::from_files(files);
        if inactive {
            sources.retain_selected_sources(|file| file.source_id != SourceId(1));
        }
        let mut builder = SymbolTableBuilder::with_sources_and_top_level_bindings(
            Some(Arc::new(sources)),
            vec![SourceScopedTopLevelBinding::file_import(
                SourceId(0),
                SourceId(1),
                "dependency",
            )],
        );
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let item = SymbolTableBuilder::child_handles(builder.insert_children(
            root,
            [(
                SymbolKind::Data,
                SymbolNameRef::OwnedSource {
                    value: "Item",
                    source_span: reference(2),
                },
            )],
        ))
        .next()
        .unwrap();
        let symbols = builder.finish();
        assert_eq!(data_reference(&symbols, 0, "|dependency|::Item"), None);
        assert!(!symbols.source_reference_may_select_symbol(reference(0), item));
    }
}

#[test]
fn parsed_file_import_stays_in_its_checked_package() {
    let (mut symbols, declarations, _) = namespace_table([1, 1, 2], Vec::new());
    register_module(&mut symbols, 0, &["generated"]);
    register_module(&mut symbols, 1, &["main"]);
    register_module(&mut symbols, 2, &["main"]);
    symbols.register_source_file_import(SourceId(0), None, "source-1.omg", "main");
    assert_eq!(
        data_reference(&symbols, 0, "|main|::Item"),
        Some(declarations[1]),
        "loaded foreign namespaces cannot compete with a package-local import",
    );

    let (mut symbols, declarations, _) = namespace_table(
        [1, 1, 2],
        vec![SourceScopedTopLevelBinding::file_import(
            SourceId(0),
            SourceId(2),
            "main",
        )],
    );
    register_module(&mut symbols, 0, &["generated"]);
    register_module(&mut symbols, 1, &["main"]);
    register_module(&mut symbols, 2, &["main"]);
    assert_eq!(
        data_reference(&symbols, 0, "|main|::Item"),
        Some(declarations[2]),
        "loader-certified imports retain their exact foreign package",
    );
}

#[test]
fn unmoduled_exact_imports_select_their_checked_instance_independent_of_order() {
    use source_provenance::DependencyScope::Build;
    use source_provenance::DependencyScope::Product;
    for reversed_sources in [false, true] {
        for reversed_declarations in [false, true] {
            let helper_source = if reversed_sources { 1 } else { 2 };
            let mut sources = SourceMap::default();
            for source_ordinal in 0..3 {
                let package_marker = if source_ordinal == 0 { 1 } else { 2 };
                let root = PathBuf::from(format!("package-{package_marker}"));
                sources.add_with_metadata(
                    root.join(if source_ordinal == 0 {
                        "build.omg"
                    } else {
                        "generated.omg"
                    }),
                    String::from("Item"),
                    root,
                    Some(PackageKeyIdentity::from_digest([package_marker; 32]).unwrap()),
                    SourceOrigin::User,
                );
            }
            let mut files = sources.files().cloned().collect::<Vec<_>>();
            for (source_ordinal, file) in files.iter_mut().enumerate() {
                file.dependency_scope = if source_ordinal == 0 || source_ordinal == helper_source {
                    Build
                } else {
                    Product
                };
            }
            let mut builder = SymbolTableBuilder::with_sources_and_top_level_bindings(
                Some(Arc::new(SourceMap::from_files(files))),
                vec![SourceScopedTopLevelBinding::file_import(
                    SourceId(0),
                    SourceId(helper_source),
                    "generated",
                )],
            );
            let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
            let order = if reversed_declarations {
                [2, 1]
            } else {
                [1, 2]
            };
            let declarations = SymbolTableBuilder::child_handles(builder.insert_children(
                root,
                order.iter().map(|&source_ordinal| {
                    (
                        SymbolKind::Data,
                        SymbolNameRef::OwnedSource {
                            value: "Item",
                            source_span: reference(source_ordinal),
                        },
                    )
                }),
            ))
            .collect::<Vec<_>>();
            let symbols = builder.finish();
            let expected = declarations[order
                .iter()
                .position(|&source| source == helper_source)
                .unwrap()];
            assert_eq!(
                data_reference(&symbols, 0, "|generated|::Item"),
                Some(expected)
            );
            assert_eq!(
                symbols.lookup_signature_free_top_level_from_source_matching(
                    "|generated|::Item",
                    &[SymbolKind::Data],
                    reference(0),
                    |_| true,
                ),
                crate::source_symbols::SymbolLookup::Unique(expected)
            );
        }
    }
}

#[test]
fn importing_a_file_does_not_reexport_its_generated_siblings() {
    use source_admission::SourceResolutionStratum::Base;
    use source_admission::SourceResolutionStratum::DependencyActivationExtension;
    use source_provenance::DependencyScope::Build;
    use source_provenance::DependencyScope::Product;
    let consumer = PackageKeyIdentity::from_digest([1; 32]).unwrap();
    let kit = PackageKeyIdentity::from_digest([2; 32]).unwrap();
    let mut sources = SourceMap::default();
    let rows = [
        ("consumer", "main.omg", consumer, Product, Base),
        ("kit", "main.omg", kit, Product, Base),
        (
            "kit",
            ".omega/generated/generated.omg",
            kit,
            Product,
            DependencyActivationExtension,
        ),
        (
            "kit",
            ".omega/generated/generated.omg",
            kit,
            Build,
            DependencyActivationExtension,
        ),
    ];
    for (root, file, identity, scope, stratum) in rows {
        let root = PathBuf::from(root);
        sources.add_checked_instance(
            root.join(file),
            String::from("Item"),
            root,
            Some(identity),
            SourceOrigin::User,
            stratum,
            scope,
        );
    }
    let mut builder = SymbolTableBuilder::with_sources_and_top_level_bindings(
        Some(Arc::new(sources)),
        vec![
            SourceScopedTopLevelBinding::file_import(SourceId(0), SourceId(1), "main"),
            SourceScopedTopLevelBinding::file_import(SourceId(0), SourceId(2), "generated"),
        ],
    );
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let declarations = SymbolTableBuilder::child_handles(builder.insert_children(
        root,
        [2, 3].into_iter().map(|source_ordinal| {
            (
                SymbolKind::Data,
                SymbolNameRef::OwnedSource {
                    value: "Item",
                    source_span: reference(source_ordinal),
                },
            )
        }),
    ))
    .collect::<Vec<_>>();
    let symbols = builder.finish();
    assert_eq!(data_reference(&symbols, 0, "|main|::Item"), None);
    assert_eq!(
        data_reference(&symbols, 0, "|generated|::Item"),
        Some(declarations[0])
    );
}

#[test]
fn unmoduled_local_owner_precedes_same_package_imported_spelling() {
    let bindings = [0, 1]
        .into_iter()
        .map(|source_ordinal| {
            SourceScopedTopLevelBinding::prelude_module(
                SourceId(source_ordinal),
                SourceId(2),
                "sibling",
            )
        })
        .collect();
    let (symbols, declarations, _) = namespace_table([1, 1, 1], bindings);
    assert_eq!(data_reference(&symbols, 1, "Item"), Some(declarations[1]));
    assert_eq!(data_reference(&symbols, 0, "Item"), Some(declarations[2]));
    assert_eq!(
        symbols.lookup_signature_free_top_level_from_source_matching(
            "Item",
            &[SymbolKind::Data],
            reference(1),
            |_| true,
        ),
        crate::source_symbols::SymbolLookup::Unique(declarations[1])
    );
}

#[test]
fn a_build_alias_resolves_only_to_the_build_instance_of_a_file() {
    let (unimported, _, _) = namespace_table(
        [1, 1, 1],
        vec![SourceScopedTopLevelBinding::prelude_module(
            SourceId(0),
            SourceId(0),
            "other",
        )],
    );
    assert!(matches!(
        unimported.lookup_top_level_by_name_and_kinds_from_source_matching(
            "Item",
            &[SymbolKind::Data],
            reference(0),
            |_| true,
        ),
        crate::source_symbols::SymbolLookup::NotFound
    ));
    let (_, _, sources) = namespace_table([1, 1, 1], Vec::new());
    let mut files = sources.files().cloned().collect::<Vec<_>>();
    for (ordinal, file) in files.iter_mut().enumerate() {
        file.dependency_scope = if ordinal == 2 {
            source_provenance::DependencyScope::Product
        } else {
            source_provenance::DependencyScope::Build
        };
    }
    let mut builder = SymbolTableBuilder::with_sources_and_top_level_bindings(
        Some(Arc::new(SourceMap::from_files(files))),
        vec![
            SourceScopedTopLevelBinding::file_import(SourceId(0), SourceId(1), "api"),
            SourceScopedTopLevelBinding::file_import(SourceId(0), SourceId(2), "product"),
        ],
    );
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let declarations = SymbolTableBuilder::child_handles(builder.insert_children(
        root,
        [1, 2].into_iter().map(|ordinal| {
            (
                SymbolKind::Data,
                SymbolNameRef::OwnedSource {
                    value: "Item",
                    source_span: reference(ordinal),
                },
            )
        }),
    ))
    .collect::<Vec<_>>();
    let symbols = builder.finish();
    assert_eq!(
        data_reference(&symbols, 0, "|api|::Item"),
        Some(declarations[0])
    );
    assert_eq!(data_reference(&symbols, 0, "|product|::Item"), None);
    assert_eq!(data_reference(&symbols, 0, "Item"), None);
}

#[test]
fn a_prelude_namespace_selects_its_static_members() {
    let bindings = vec![SourceScopedTopLevelBinding::prelude_module(
        SourceId(0),
        SourceId(1),
        "alpha::types",
    )];
    let (mut symbols, declarations, _) = namespace_table([1, 1, 1], bindings);
    register_module(&mut symbols, 1, &["alpha", "types"]);
    register_module(&mut symbols, 2, &["beta"]);
    assert_eq!(data_reference(&symbols, 0, "Item"), None);
    assert_eq!(
        data_reference(&symbols, 0, "types::Item"),
        Some(declarations[1])
    );
}

fn attached_table(
    names: [&str; 3],
    bindings: Vec<SourceScopedTopLevelBinding>,
) -> (SymbolTable, [SymbolHandle; 3]) {
    let mut builder = SymbolTableBuilder::with_sources_and_top_level_bindings(None, bindings);
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let declarations = SymbolTableBuilder::child_handles(builder.insert_children(
        root,
        names.into_iter().enumerate().map(|(ordinal, name)| {
            (
                SymbolKind::Const,
                SymbolNameRef::OwnedSource {
                    value: name,
                    source_span: reference(ordinal),
                },
            )
        }),
    ))
    .collect::<Vec<_>>();
    let mut symbols = builder.finish();
    register_module(&mut symbols, 1, &["settings"]);
    register_module(&mut symbols, 2, &["settings"]);
    (
        symbols,
        declarations
            .try_into()
            .expect("three attached declarations"),
    )
}

#[test]
fn attached_path_precedence_preserves_local_ambiguity_and_eligibility() {
    let (symbols, declarations) =
        attached_table(["Sizes::SIZE", "Sizes::SIZE", "Other::SIZE"], Vec::new());
    let lookup = |symbols: &SymbolTable, source| {
        symbols.find_top_level_by_name_and_kinds_from_source(
            "Sizes::SIZE",
            &[SymbolKind::Const],
            reference(source),
        )
    };
    assert_eq!(lookup(&symbols, 0), Some(declarations[0]));
    assert_eq!(lookup(&symbols, 1), Some(declarations[1]));
    assert_eq!(
        symbols.find_top_level_by_name_and_kinds_from_source(
            "Sizes::SIZE",
            &[SymbolKind::Const],
            SourceSpan::new(SourceId(1), Span::new(0, 0)),
        ),
        None,
        "source-free spelling cannot acquire the new authored local precedence",
    );
    assert_eq!(
        symbols.find_top_level_by_name_and_kinds_from_source_matching(
            "Sizes::SIZE",
            &[SymbolKind::Const],
            reference(1),
            |candidate| candidate != declarations[1]
        ),
        None
    );
    let (symbols, same_names) = attached_table(["Sizes::SIZE"; 3], Vec::new());
    assert_eq!(lookup(&symbols, 1), Some(same_names[1]));
}

fn domain_reference(
    symbols: &SymbolTable,
    source_ordinal: usize,
    name: &str,
) -> Option<SymbolHandle> {
    symbols.find_top_level_by_name_and_kinds_from_source(
        name,
        &[SymbolKind::Domain],
        reference(source_ordinal),
    )
}

#[test]
fn contested_carrier_qualified_spellings_keep_the_not_found_result() {
    let (_, _, sources) = namespace_table([1, 1, 1], Vec::new());
    let mut builder = SymbolTableBuilder::with_sources(Some(sources));
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let mut handles = SymbolTableBuilder::child_handles(builder.insert_children(
        root,
        [
            (SymbolKind::BuiltinType, SymbolNameRef::Static("u64")),
            (
                SymbolKind::Domain,
                SymbolNameRef::OwnedSource {
                    value: "u64::Distance",
                    source_span: reference(1),
                },
            ),
            (
                SymbolKind::Domain,
                SymbolNameRef::OwnedSource {
                    value: "u64::Distance",
                    source_span: reference(2),
                },
            ),
        ],
    ));
    handles.next().expect("u64 carrier");
    let first = handles.next().expect("units u64::Distance domain");
    handles.next().expect("foreign u64::Distance domain");
    let mut symbols = builder.finish();
    register_module(&mut symbols, 1, &["units"]);
    register_module(&mut symbols, 2, &["foreign"]);
    symbols.register_source_file_import(SourceId(0), None, "source-1.omg", "units");
    symbols.register_source_file_import(SourceId(0), None, "source-2.omg", "foreign");
    assert_eq!(
        domain_reference(&symbols, 0, "u64::Distance"),
        None,
        "two exposed same-spelled domains stay contested rather than selecting one",
    );
    assert_eq!(
        domain_reference(&symbols, 0, "|units|::u64::Distance"),
        Some(first),
        "the exact qualified path still selects its declaration",
    );
}

#[test]
fn a_carrier_relative_refinement_keeps_its_parent_and_file_visibility() {
    let mut sources = SourceMap::default();
    for file in ["main.omg", "other.omg"] {
        sources.add(PathBuf::from(file), "Small".into());
    }
    let mut builder =
        SymbolTableBuilder::with_sources_and_top_level_bindings(Some(sources.into()), Vec::new());
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let domains = SymbolTableBuilder::child_handles(
        builder.insert_children(
            root,
            [
                "i32::Positive::Small",
                "i32::Negative::Small",
                "u8::Positive::Small",
            ]
            .into_iter()
            .zip([0, 0, 1])
            .map(|(value, file)| {
                (
                    SymbolKind::Domain,
                    SymbolNameRef::OwnedSource {
                        value,
                        source_span: reference(file),
                    },
                )
            }),
        ),
    )
    .collect::<Vec<_>>();
    let symbols = builder.finish();
    assert!(symbols.domain_name_reaches(domains[0], "Positive::Small", reference(0)));
    assert!(!symbols.domain_name_reaches(domains[1], "Positive::Small", reference(0)));
    assert!(!symbols.domain_name_reaches(domains[2], "Positive::Small", reference(0)));
    assert_eq!(
        domain_reference(&symbols, 0, "Positive::Small"),
        Some(domains[0])
    );
}

fn generic_domain_table() -> (SymbolTable, SymbolHandle, SymbolHandle) {
    let mut sources = SourceMap::default();
    for name in ["main.omg", "local.omg", "bounds.omg"] {
        sources.add(PathBuf::from(name), "Below".to_owned());
    }
    let mut builder = SymbolTableBuilder::with_sources_and_top_level_bindings(
        Some(Arc::new(sources)),
        vec![SourceScopedTopLevelBinding::file_import(
            SourceId(1),
            SourceId(2),
            "bounds",
        )],
    );
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let mut declarations = SymbolTableBuilder::child_handles(builder.insert_children(
        root,
        [
            (SymbolKind::BuiltinType, SymbolNameRef::Static("u64")),
            (
                SymbolKind::Domain,
                SymbolNameRef::OwnedSource {
                    value: "Below",
                    source_span: reference(1),
                },
            ),
            (
                SymbolKind::Domain,
                SymbolNameRef::OwnedSource {
                    value: "Below",
                    source_span: reference(2),
                },
            ),
        ],
    ));
    declarations.next().expect("builtin carrier");
    let local = declarations.next().expect("local generic family");
    let foreign = declarations.next().expect("foreign generic family");
    let mut symbols = builder.finish();
    register_module(&mut symbols, 2, &["bounds"]);
    (symbols, local, foreign)
}

#[test]
fn qualified_generic_domain_does_not_select_a_root_or_module_local_leaf() {
    for module_local in [false, true] {
        let (mut symbols, local, foreign) = generic_domain_table();
        if module_local {
            register_module(&mut symbols, 1, &["local"]);
        }
        assert!(!symbols.domain_name_reaches(foreign, "bounds::Below", reference(1)));
        assert!(symbols.domain_name_reaches(foreign, "|bounds|::Below", reference(1)));
        assert!(
            !symbols.domain_name_reaches(local, "|bounds|::Below", reference(1)),
            "the foreign module qualifier must not reach a same-leaf generic family"
        );
        assert!(
            symbols.domain_name_reaches(local, "u64::Below", reference(1)),
            "a builtin carrier qualifier still reaches the local generic family"
        );
        assert!(symbols.domain_name_reaches(local, "Below", reference(1)));
        for invalid in [
            "|bounds2|::Below",
            "|bounds|::Other::Below",
            "Else::u64::Below",
            "|bounds|::::Below",
        ] {
            assert!(
                !symbols.domain_name_reaches(foreign, invalid, reference(1)),
                "{invalid}"
            );
            assert!(
                !symbols.domain_name_reaches(local, invalid, reference(1)),
                "{invalid}"
            );
        }
        assert_eq!(
            domain_reference(&symbols, 1, "|bounds|::Below"),
            Some(foreign)
        );
    }
}

#[test]
fn declared_carrier_does_not_reach_another_sources_generic_family() {
    let mut sources = SourceMap::default();
    sources.add(PathBuf::from("program.omg"), "Lease".to_owned());
    sources.add(PathBuf::from("run.omg"), "Run".to_owned());
    let mut builder = SymbolTableBuilder::with_sources(Some(Arc::new(sources)));
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let mut declarations = SymbolTableBuilder::child_handles(builder.insert_children(
        root,
        [
            (
                SymbolKind::Data,
                SymbolNameRef::OwnedSource {
                    value: "Lease",
                    source_span: reference(0),
                },
            ),
            (
                SymbolKind::Data,
                SymbolNameRef::OwnedSource {
                    value: "Run",
                    source_span: reference(1),
                },
            ),
            (
                SymbolKind::Domain,
                SymbolNameRef::OwnedSource {
                    value: "Live",
                    source_span: reference(1),
                },
            ),
        ],
    ));
    declarations.next().expect("lease data");
    declarations.next().expect("run data");
    let live = declarations.next().expect("run live family");
    let symbols = builder.finish();
    assert!(!symbols.domain_name_reaches(live, "Run::Live", reference(0)));
    assert!(
        !symbols.domain_name_reaches(live, "Lease::Live", reference(0)),
        "a sum case must not compete with another source's generic family"
    );
    assert!(
        symbols.domain_name_reaches(live, "Run::Live", reference(1)),
        "the carrier declared beside the family still abbreviates it"
    );
}

#[test]
fn warmed_lookup_environment_tracks_module_registration_and_rename() {
    let (mut symbols, declarations, _) = namespace_table(
        [1, 2, 2],
        vec![SourceScopedTopLevelBinding::file_import(
            SourceId(0),
            SourceId(1),
            "api",
        )],
    );
    let selected = |symbols: &SymbolTable| data_reference(symbols, 0, "|api|::Item");
    assert_eq!(selected(&symbols), Some(declarations[1]));
    register_module(&mut symbols, 1, &["api"]);
    assert_eq!(selected(&symbols), Some(declarations[1]));
    let module = symbols.source_module(SourceId(1));
    let original = symbols.clone();
    symbols.rename(module, "renamed");
    assert_eq!(selected(&symbols), Some(declarations[1]));
    assert_eq!(selected(&original), Some(declarations[1]));
    assert_eq!(symbols.display_path(module, "::"), "renamed");
    assert_eq!(original.display_path(module, "::"), "api");
}

#[test]
fn callable_roster_retains_overloads_in_the_selected_file() {
    let (_, _, sources) = namespace_table([1, 1, 2], Vec::new());
    let mut builder = SymbolTableBuilder::with_sources_and_top_level_bindings(
        Some(sources),
        vec![SourceScopedTopLevelBinding::file_import(
            SourceId(1),
            SourceId(0),
            "math",
        )],
    );
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let declarations = SymbolTableBuilder::child_handles(builder.insert_children(
        root,
        (0..3).map(|_| {
            (
                SymbolKind::Machine,
                SymbolNameRef::OwnedSource {
                    value: "Item",
                    source_span: reference(0),
                },
            )
        }),
    ))
    .collect::<Vec<_>>();
    let symbols = builder.finish();
    for (caller, name) in [(0, "Item"), (1, "|math|::Item")] {
        assert_eq!(
            symbols.top_level_candidates_from_source(
                name,
                &[SymbolKind::Machine],
                reference(caller)
            ),
            declarations
        );
        assert!(matches!(
            symbols.lookup_signature_free_top_level_from_source_matching(
                name,
                &[SymbolKind::Machine],
                reference(caller),
                |_| true
            ),
            crate::source_symbols::SymbolLookup::Ambiguous { .. }
        ));
    }
    assert!(
        symbols
            .top_level_candidates_from_source("|math|::Item", &[SymbolKind::Machine], reference(2))
            .is_empty()
    );
}
