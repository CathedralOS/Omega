// Unit tests for lexical inheritance paths, supplemental child batches, root
// domain rosters, authored extensions, and declaration ownership.

use crate::source_inputs::SourceMap;
use crate::source_symbols::{
    SourceScopedTopLevelBinding, SymbolKind, SymbolNameRef, SymbolTable, SymbolTableBuilder,
};
use source_admission::SourceOrigin;
use source_admission::SourceResolutionStratum;
use source_provenance::PackageKeyIdentity;
use source_text::{SourceSpan, Span};
use std::path::PathBuf;
use std::sync::Arc;

#[test]
fn lexical_inheritance_path_requires_live_owners_on_the_same_chain() {
    use symbols::SymbolHandle;
    let mut symbols = SymbolTableBuilder::default();
    let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let declarations = symbols.insert_children(
        root,
        [
            (SymbolKind::Machine, SymbolNameRef::Static("prepare")),
            (SymbolKind::Machine, SymbolNameRef::Static("publish")),
        ],
    );
    let owner = declarations.start();
    let sibling = declarations.handle_at(1);
    let mut nested = owner;
    for name in ["read", "check", "convert", "write"] {
        nested = symbols
            .insert_children(nested, [(SymbolKind::Machine, SymbolNameRef::Static(name))])
            .start();
    }
    let symbols = symbols.finish();
    let stale = SymbolHandle::from_parts(owner.arena_index(), owner.generation() + 1);
    assert!(symbols.has_lexical_inheritance_path(owner, owner));
    assert!(symbols.has_lexical_inheritance_path(owner, root));
    assert!(symbols.has_lexical_inheritance_path(nested, owner));
    assert!(symbols.has_lexical_inheritance_path(nested, root));
    assert!(!symbols.has_lexical_inheritance_path(nested, sibling));
    assert!(!symbols.has_lexical_inheritance_path(owner, nested));
    assert!(!symbols.has_lexical_inheritance_path(nested, stale));
    assert!(!symbols.has_lexical_inheritance_path(stale, stale));
    assert!(
        !symbols.has_lexical_inheritance_path(SymbolHandle::default(), SymbolHandle::default())
    );
}

#[test]
fn appended_lexical_children_preserve_declarations_and_iteration_order() {
    let mut builder = SymbolTableBuilder::new();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let machine = builder
        .insert_children(root, [(SymbolKind::Machine, SymbolNameRef::Static("main"))])
        .start();
    let states = builder.insert_children(
        machine,
        [
            (SymbolKind::State, SymbolNameRef::Static("entry")),
            (SymbolKind::State, SymbolNameRef::Static("later")),
        ],
    );
    let mut states = SymbolTableBuilder::child_handles(states);
    let entry = states.next().unwrap();
    let later = states.next().unwrap();
    let parameters = builder.insert_children(
        entry,
        [
            (SymbolKind::Parameter, SymbolNameRef::Static("first")),
            (SymbolKind::Parameter, SymbolNameRef::Static("second")),
        ],
    );
    let mut symbols = builder.finish();
    let original = symbols.clone();
    let first_locals = symbols.append_children(
        entry,
        [
            (SymbolKind::Local, SymbolNameRef::Static("alpha")),
            (SymbolKind::Local, SymbolNameRef::Static("beta")),
        ],
    );
    let sibling_local = symbols
        .append_children(
            later,
            [(SymbolKind::Local, SymbolNameRef::Static("sibling"))],
        )
        .start();
    let last_local = symbols
        .append_children(entry, [(SymbolKind::Local, SymbolNameRef::Static("gamma"))])
        .start();
    let continuation = symbols
        .append_children(
            machine,
            [(SymbolKind::State, SymbolNameRef::Static("continuation"))],
        )
        .start();
    let expected = SymbolTableBuilder::child_handles(parameters)
        .chain(SymbolTableBuilder::child_handles(first_locals))
        .chain([last_local])
        .collect::<Vec<_>>();
    assert_eq!(
        symbols.child_handles(entry).unwrap().collect::<Vec<_>>(),
        expected
    );
    for (ordinal, child) in expected.iter().copied().enumerate() {
        assert_eq!(
            symbols.child_handles(entry).unwrap().nth(ordinal),
            Some(child)
        );
        assert_eq!(symbols.get(child).parent, entry);
    }
    let mut exhausted = symbols.child_handles(entry).unwrap();
    assert_eq!(exhausted.nth(usize::MAX), None);
    assert_eq!(exhausted.next(), None);
    let mut mixed = symbols.child_handles(entry).unwrap();
    assert_eq!(mixed.next(), Some(expected[0]));
    assert_eq!(mixed.nth(2), Some(expected[3]));
    assert_eq!(mixed.next(), Some(expected[4]));
    assert_eq!(mixed.next(), None);
    assert_eq!(symbols.find_child_by_name(entry, "gamma"), Some(last_local));
    assert_eq!(symbols.find_child_by_name(entry, "sibling"), None);
    assert_eq!(
        symbols.find_child_by_name(later, "sibling"),
        Some(sibling_local)
    );
    assert_eq!(
        symbols.find_child_by_name(machine, "continuation"),
        Some(continuation)
    );
    for (handle, _) in original.names().iter() {
        assert_eq!(symbols.names().get(handle), original.names().get(handle));
    }
    assert_eq!(
        symbols
            .symbols()
            .nodes()
            .iter()
            .take(original.symbols().nodes().len())
            .collect::<Vec<_>>(),
        original.symbols().nodes().iter().collect::<Vec<_>>()
    );
    assert_ne!(symbols, original);
    let before_empty = symbols.clone();
    assert!(symbols.append_children(entry, []).is_empty());
    assert_eq!(symbols, before_empty);
}

#[test]
fn supplemental_children_join_generated_extensions_and_invalidate_root_lookup() {
    let mut builder = SymbolTableBuilder::new();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let machine = builder
        .insert_children(root, [(SymbolKind::Machine, SymbolNameRef::Static("main"))])
        .start();
    let mut symbols = builder.finish();
    assert_eq!(symbols.root_children_named("generated").count(), 0);
    let local = symbols
        .append_children(
            machine,
            [(SymbolKind::Local, SymbolNameRef::Static("local"))],
        )
        .start();
    let before = symbols.clone();
    let mut extension = symbols.begin_extension(None, Vec::new());
    let generated =
        extension.insert_top_level([(SymbolKind::Machine, SymbolNameRef::Static("generated"))])[0];
    let synthetic = extension
        .append_children(
            machine,
            [(SymbolKind::State, SymbolNameRef::Static("synthetic"))],
        )
        .start();
    let symbols = extension.finish();
    assert_eq!(
        symbols.root_children_named("generated").collect::<Vec<_>>(),
        [generated]
    );
    assert_eq!(
        symbols.child_handles(machine).unwrap().collect::<Vec<_>>(),
        [local, synthetic]
    );
    assert_eq!(symbols.get(machine), before.get(machine));
    assert_eq!(symbols.get(local), before.get(local));
    assert_eq!(symbols.child_handles(root).unwrap().nth(1), Some(generated));
}

#[test]
fn root_domain_roster_matches_the_root_children_and_follows_extensions() {
    let mut builder = SymbolTableBuilder::new();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = SymbolTableBuilder::child_handles(builder.insert_children(
        root,
        [
            (SymbolKind::Machine, SymbolNameRef::Static("main")),
            (SymbolKind::Domain, SymbolNameRef::Static("Even")),
            (SymbolKind::Data, SymbolNameRef::Static("Pair")),
            (SymbolKind::Domain, SymbolNameRef::Static("Pair::Small")),
        ],
    ))
    .collect::<Vec<_>>();
    let symbols = builder.finish();
    let roster_domains = |symbols: &SymbolTable| {
        symbols
            .child_handles(symbols.root())
            .unwrap()
            .filter(|symbol| symbols.get(*symbol).kind == SymbolKind::Domain)
            .collect::<Vec<_>>()
    };
    assert_eq!(
        symbols.root_domain_children().collect::<Vec<_>>(),
        [children[1], children[3]]
    );
    assert_eq!(
        symbols.root_domain_children().collect::<Vec<_>>(),
        roster_domains(&symbols)
    );
    assert_eq!(
        symbols.root_domain_children_with_leaf("Even"),
        &[children[1]]
    );
    assert_eq!(
        symbols.root_domain_children_with_leaf("Small"),
        &[children[3]]
    );
    assert_eq!(symbols.root_domain_children_with_leaf("Pair"), &[]);
    assert!(symbols.display_path_eq(children[3], "Pair::Small"));
    assert!(!symbols.display_path_eq(children[3], "Pair::Large"));

    // The roster above warmed the root index; a new declaration must not
    // be hidden by it.
    let mut extension = symbols.begin_extension(None, Vec::new());
    let generated = extension.insert_top_level([
        (SymbolKind::Machine, SymbolNameRef::Static("helper")),
        (SymbolKind::Domain, SymbolNameRef::Static("Odd")),
        (SymbolKind::Domain, SymbolNameRef::Static("Other::Small")),
    ]);
    let extended = extension.finish();
    assert_eq!(
        extended.root_domain_children().collect::<Vec<_>>(),
        [children[1], children[3], generated[1], generated[2]]
    );
    assert_eq!(
        extended.root_domain_children().collect::<Vec<_>>(),
        roster_domains(&extended)
    );
    assert_eq!(
        extended.root_domain_children_with_leaf("Small"),
        &[children[3], generated[2]]
    );
    assert_eq!(
        extended.root_domain_children_with_leaf("Odd"),
        &[generated[1]]
    );
    assert!(extended.same_display_path(generated[2], generated[2]));
    assert!(!extended.same_display_path(children[3], generated[2]));
}

#[test]
fn authored_extension_appends_without_mutating_base_symbol_identity() {
    let mut sources = SourceMap::default();
    let base_source = sources
        .add(PathBuf::from("base.omg"), String::from("Base"))
        .source_id;
    let shadow_source = sources
        .add(PathBuf::from("shadow.omg"), String::from("Base"))
        .source_id;
    let reference_source = sources
        .add(PathBuf::from("reference.omg"), String::from("Base"))
        .source_id;
    let extension_source = sources
        .add_checked_instance(
            PathBuf::from("generated.omg"),
            String::from("Extension"),
            PathBuf::from("."),
            None,
            SourceOrigin::User,
            SourceResolutionStratum::CurrentActivationExtension,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let mut builder = SymbolTableBuilder::with_sources_and_top_level_bindings(
        Some(Arc::new(sources.clone())),
        vec![SourceScopedTopLevelBinding::new(
            reference_source,
            shadow_source,
            "Base",
        )],
    );
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let base_declarations = SymbolTableBuilder::child_handles(builder.insert_children(
        root,
        [
            (
                SymbolKind::Data,
                SymbolNameRef::Source(SourceSpan::new(base_source, Span::new(0, 4))),
            ),
            (
                SymbolKind::Data,
                SymbolNameRef::Source(SourceSpan::new(shadow_source, Span::new(0, 4))),
            ),
        ],
    ))
    .collect::<Vec<_>>();
    let [base, shadow] = base_declarations.as_slice() else {
        panic!("two base declarations")
    };
    let base_member = SymbolTableBuilder::child_handles(builder.insert_children(
        *base,
        [(SymbolKind::Field, SymbolNameRef::Static("member"))],
    ))
    .next()
    .expect("base member");
    let base_snapshot = (*base, *shadow, base_member);

    let mut extension = builder
        .finish()
        .begin_extension(Some(Arc::new(sources)), Vec::new());
    let generated = extension.insert_top_level([(
        SymbolKind::Data,
        SymbolNameRef::Source(SourceSpan::new(extension_source, Span::new(0, 9))),
    )]);
    let [generated] = generated.as_slice() else {
        panic!("one extension symbol")
    };
    let symbols = extension.finish();

    assert_eq!((*base, *shadow, base_member), base_snapshot);
    assert_eq!(symbols.find_child_by_name(root, "Base"), Some(*base));
    assert_eq!(
        symbols.find_child_by_name(root, "Extension"),
        Some(*generated)
    );
    assert_eq!(
        symbols.find_child_by_name(*base, "member"),
        Some(base_member)
    );
    assert_eq!(symbols.get(base_member).parent, *base);
    assert_eq!(symbols.get(*generated).parent, root);
    assert_eq!(
        symbols.find_top_level_by_name_and_kinds_from_source(
            "Base",
            &[SymbolKind::Data],
            SourceSpan::new(reference_source, Span::new(0, 4)),
        ),
        Some(*shadow),
        "extension must preserve base source-scoped bindings",
    );
}

#[test]
fn handwritten_and_generated_files_need_imports_to_name_other_files() {
    let package_identity =
        PackageKeyIdentity::from_digest([9; 32]).expect("nonzero package identity");
    let mut sources = SourceMap::default();
    let base_source = sources
        .add_with_metadata(
            PathBuf::from("package/main.omg"),
            String::from("Value"),
            PathBuf::from("package"),
            Some(package_identity),
            SourceOrigin::User,
        )
        .source_id;
    let first_extension = sources
        .add_checked_instance(
            PathBuf::from("package/.omega/generated/first.omg"),
            String::from("Value ExtensionOnly"),
            PathBuf::from("package"),
            Some(package_identity),
            SourceOrigin::User,
            SourceResolutionStratum::CurrentActivationExtension,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let second_extension = sources
        .add_checked_instance(
            PathBuf::from("package/.omega/generated/second.omg"),
            String::from("use"),
            PathBuf::from("package"),
            Some(package_identity),
            SourceOrigin::User,
            SourceResolutionStratum::CurrentActivationExtension,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let mut builder = SymbolTableBuilder::with_sources_and_top_level_bindings(
        Some(Arc::new(sources)),
        vec![
            crate::source_symbols::SourceScopedTopLevelBinding::file_import(
                second_extension,
                first_extension,
                "first",
            ),
        ],
    );
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let declarations = SymbolTableBuilder::child_handles(builder.insert_children(
        root,
        [
            (
                SymbolKind::Data,
                SymbolNameRef::Source(SourceSpan::new(base_source, Span::new(0, 5))),
            ),
            (
                SymbolKind::Data,
                SymbolNameRef::Source(SourceSpan::new(first_extension, Span::new(0, 5))),
            ),
            (
                SymbolKind::Data,
                SymbolNameRef::Source(SourceSpan::new(first_extension, Span::new(6, 19))),
            ),
        ],
    ))
    .collect::<Vec<_>>();
    let mut symbols = builder.finish();
    let reference = |source_id| SourceSpan::new(source_id, Span::new(0, 1));

    assert_eq!(
        symbols.find_top_level_by_name_and_kinds_from_source(
            "Value",
            &[SymbolKind::Data],
            reference(base_source),
        ),
        Some(declarations[0]),
    );
    assert!(symbols.source_reference_can_see_symbol(reference(base_source), declarations[1]));
    assert_eq!(
        symbols.find_top_level_by_name_and_kinds_from_source(
            "ExtensionOnly",
            &[SymbolKind::Data],
            reference(base_source)
        ),
        None
    );
    assert!(symbols.source_reference_can_see_symbol(reference(second_extension), declarations[0],));
    assert!(symbols.source_reference_can_see_symbol(reference(second_extension), declarations[1],));
    assert_eq!(
        symbols.find_top_level_by_name_and_kinds_from_source(
            "Value",
            &[SymbolKind::Data],
            reference(second_extension),
        ),
        None,
    );
    assert_eq!(
        symbols.find_top_level_by_name_and_kinds_from_source(
            "ExtensionOnly",
            &[SymbolKind::Data],
            reference(second_extension),
        ),
        None,
    );
    assert_eq!(
        symbols.find_top_level_by_name_and_kinds_from_source(
            "ExtensionOnly",
            &[SymbolKind::Data],
            SourceSpan::default(),
        ),
        Some(declarations[2]),
        "source-free focused consumers retain their permissive lookup behavior",
    );
    assert!(symbols.source_reference_can_see_symbol(SourceSpan::default(), declarations[1],));
    assert!(symbols.source_scopes_separate(declarations[0], declarations[1]));
    assert_eq!(
        symbols.symbol_package_identity(declarations[1]),
        Some(package_identity),
        "resolution stratum must not alter package provenance",
    );
    symbols
        .register_source_module(base_source, [("base", reference(base_source))])
        .expect("one base namespace");
    for (name, expected) in [
        ("Value", declarations[1]),
        ("ExtensionOnly", declarations[2]),
    ] {
        assert_eq!(
            symbols.find_top_level_by_name_and_kinds_from_source(
                &format!("|first|::{name}"),
                &[SymbolKind::Data],
                reference(second_extension),
            ),
            Some(expected),
        );
    }
}
#[test]
fn declaration_ownership_preserves_physical_names_and_fork_isolation() {
    use crate::source_symbols::{SymbolKind, SymbolNameRef, SymbolTableBuilder};

    let mut builder = SymbolTableBuilder::new();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = builder.insert_children(
        root,
        [
            (SymbolKind::Machine, SymbolNameRef::Static("member")),
            (SymbolKind::Conformance, SymbolNameRef::Static("first")),
            (SymbolKind::Conformance, SymbolNameRef::Static("second")),
        ],
    );
    let mut children = SymbolTableBuilder::child_handles(children);
    let member = children.next().unwrap();
    let first = children.next().unwrap();
    let second = children.next().unwrap();
    let mut symbols = builder.finish();
    symbols.record_declaration_owner(member, first).unwrap();
    symbols.record_declaration_owner(member, first).unwrap();
    assert!(symbols.record_declaration_owner(member, second).is_err());
    assert_eq!(symbols.get(member).parent, root);
    assert_eq!(symbols.display_path(member, "::"), "member");
    let retained = symbols.clone();
    symbols.clear_declaration_owner(member);
    assert!(!symbols.get(member).declaration_owner.is_valid());
    assert_eq!(retained.get(member).declaration_owner, first);
    assert_eq!(retained.get(member).parent, root);
}
