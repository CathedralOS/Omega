// Unit tests for symbol derivation provenance, product vs. build package
// identity, module scope separation, and build-subject toolchain lookup in `source_symbols`.

use super::sourced_symbol_table;
use crate::source_inputs::SourceMap;
use crate::source_symbols::{SymbolKind, SymbolNameRef, SymbolTableBuilder};
use source_admission::SourceOrigin;
use source_provenance::PackageKeyIdentity;
use source_text::{SourceSpan, Span};
use std::path::PathBuf;
use std::sync::Arc;

#[test]
fn generated_children_retain_individual_origins_and_contiguous_parentage() {
    let package = PackageKeyIdentity::from_digest([8; 32]).unwrap();
    let (mut symbols, authored) = sourced_symbol_table([
        (SourceOrigin::User, Some(package)),
        (SourceOrigin::Toolchain, None),
    ]);
    let parent = symbols.insert_generated_root_from(authored[0], SymbolKind::Machine, "clone");
    let children = symbols.insert_generated_children_from(
        parent,
        [
            (authored[0], SymbolKind::Parameter, "first"),
            (authored[1], SymbolKind::Local, "second"),
        ],
    );
    let handles = SymbolTableBuilder::child_handles(children).collect::<Vec<_>>();
    assert_eq!(symbols.get(parent).children, children);
    assert_eq!(handles[1].arena_index(), handles[0].arena_index() + 1);
    for (child, origin) in handles.iter().copied().zip(authored.iter().copied()) {
        assert_eq!(symbols.get(child).parent, parent);
        assert_eq!(symbols.get(child).generated_from, origin);
        assert_eq!(symbols.authored_origin(child), origin);
        assert_eq!(
            symbols.symbol_package_identity(child),
            symbols.symbol_package_identity(origin)
        );
        assert_eq!(
            symbols.symbol_source_origin(child),
            symbols.symbol_source_origin(origin)
        );
    }
    let next = symbols.insert_generated_root_from(parent, SymbolKind::Machine, "next");
    let descendant = SymbolTableBuilder::child_handles(
        symbols.insert_generated_children_from(next, [(handles[1], SymbolKind::Local, "second")]),
    )
    .next()
    .unwrap();
    assert_eq!(symbols.get(descendant).generated_from, handles[1]);
    assert_eq!(symbols.authored_origin(descendant), authored[1]);
}

#[test]
#[should_panic(expected = "existing derivation origins")]
fn generated_children_reject_absent_derivation_origin() {
    let (mut symbols, authored) = sourced_symbol_table([(SourceOrigin::User, None)]);
    let parent = symbols.insert_generated_root_from(authored[0], SymbolKind::Machine, "clone");
    symbols.insert_generated_children_from(
        parent,
        [(
            crate::source_symbols::SymbolHandle::invalid(),
            SymbolKind::Parameter,
            "value",
        )],
    );
}

#[test]
fn product_package_identity_excludes_the_build_checked_instance() {
    let package_identity =
        PackageKeyIdentity::from_digest([6; 32]).expect("nonzero package identity");
    let mut sources = SourceMap::default();
    let spans = [
        source_provenance::DependencyScope::Product,
        source_provenance::DependencyScope::Build,
    ]
    .map(|scope| {
        let source_id = sources
            .add_checked_instance(
                PathBuf::from("package/shared.omg"),
                String::from("launch"),
                PathBuf::from("package"),
                Some(package_identity),
                SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                scope,
            )
            .source_id;
        SourceSpan::new(source_id, Span::new(0, 6))
    });
    let mut builder = SymbolTableBuilder::with_sources(Some(Arc::new(sources)));
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let declarations = SymbolTableBuilder::child_handles(builder.insert_children(
        root,
        spans.map(|span| (SymbolKind::Machine, SymbolNameRef::Source(span))),
    ))
    .collect::<Vec<_>>();
    let implicit_states = declarations
        .iter()
        .map(|declaration| {
            SymbolTableBuilder::child_handles(builder.insert_children(
                *declaration,
                [(SymbolKind::State, SymbolNameRef::Static("entry"))],
            ))
            .next()
            .expect("implicit state")
        })
        .collect::<Vec<_>>();
    let mut symbols = builder.finish();
    for ((declaration, implicit_state), expected) in declarations
        .into_iter()
        .zip(implicit_states)
        .zip([Some(package_identity), None])
    {
        assert_eq!(
            symbols.symbol_package_identity(declaration),
            Some(package_identity)
        );
        assert_eq!(
            symbols.symbol_product_package_identity(declaration),
            expected
        );
        let generated =
            symbols.insert_generated_root_from(declaration, SymbolKind::Machine, "specialized");
        assert_eq!(symbols.symbol_product_package_identity(generated), expected);
        assert_eq!(
            symbols.symbol_product_package_identity(implicit_state),
            expected
        );
        let generated_child = SymbolTableBuilder::child_handles(
            symbols.insert_generated_children(generated, [(SymbolKind::State, "entry")]),
        )
        .next()
        .expect("generated state");
        assert_eq!(
            symbols.symbol_product_package_identity(generated_child),
            expected
        );
    }
    assert_eq!(
        symbols.symbol_product_package_identity(symbols.root()),
        None
    );
    assert_eq!(
        symbols.symbol_product_package_identity(crate::source_symbols::SymbolHandle::invalid()),
        None
    );
}

#[test]
fn product_package_identity_requires_retained_source_metadata() {
    for retained_sources in [None, Some(Arc::new(SourceMap::default()))] {
        let mut builder = SymbolTableBuilder::with_sources(retained_sources);
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let declaration = SymbolTableBuilder::child_handles(builder.insert_children(
            root,
            [(
                SymbolKind::Machine,
                SymbolNameRef::Source(SourceSpan::new(source_text::SourceId(5), Span::new(0, 6))),
            )],
        ))
        .next()
        .expect("declaration with unavailable source");
        assert_eq!(
            builder
                .finish()
                .symbol_product_package_identity(declaration),
            None
        );
    }
}

#[test]
fn unmanaged_and_toolchain_symbols_have_no_package_identity() {
    let package_identity =
        PackageKeyIdentity::from_digest([2; 32]).expect("nonzero package identity");
    let (symbols, authored) = sourced_symbol_table([
        (SourceOrigin::User, None),
        (SourceOrigin::Toolchain, Some(package_identity)),
    ]);

    assert_eq!(symbols.symbol_package_identity(authored[0]), None);
    assert_eq!(symbols.symbol_package_identity(authored[1]), None);
    assert_eq!(symbols.symbol_product_package_identity(authored[0]), None);
    assert_eq!(symbols.symbol_product_package_identity(authored[1]), None);
}

#[test]
fn generated_symbols_inherit_authored_package_identity() {
    let package_identity =
        PackageKeyIdentity::from_digest([3; 32]).expect("nonzero package identity");
    let (mut symbols, authored) =
        sourced_symbol_table([(SourceOrigin::User, Some(package_identity))]);
    let generated =
        symbols.insert_generated_root_from(authored[0], SymbolKind::Machine, "generated");
    let generated_child = SymbolTableBuilder::child_handles(
        symbols.insert_generated_children(generated, [(SymbolKind::State, "entry")]),
    )
    .next()
    .expect("generated state");

    assert_eq!(symbols.symbol_package_identity(symbols.root()), None);
    assert_eq!(
        symbols.symbol_package_identity(generated),
        Some(package_identity)
    );
    assert_eq!(
        symbols.symbol_package_identity(generated_child),
        Some(package_identity)
    );
    assert_eq!(
        symbols.symbol_source_origin(generated_child),
        Some(SourceOrigin::User)
    );
    assert!(symbols.same_symbol_source_package(authored[0], generated_child));
}

#[test]
fn generated_symbols_keep_module_scope_without_hiding_same_owner_duplicates() {
    let (mut symbols, authored) =
        sourced_symbol_table([(SourceOrigin::User, None), (SourceOrigin::User, None)]);
    for (declaration, module) in authored.iter().zip(["first", "second"]) {
        let span = symbols
            .symbol_source_span(*declaration)
            .expect("authored span");
        symbols
            .register_source_module(span.source_id, [(module, span)])
            .expect("module");
    }
    assert!(symbols.source_scopes_separate(authored[0], authored[1]));
    let generated = authored
        .iter()
        .map(|declaration| {
            symbols.insert_generated_root_from(
                *declaration,
                SymbolKind::Machine,
                "read$specialized",
            )
        })
        .collect::<Vec<_>>();
    assert!(symbols.source_scopes_separate(generated[0], generated[1]));
    assert!(symbols.source_scopes_separate(authored[0], generated[1]));
    let duplicate =
        symbols.insert_generated_root_from(authored[0], SymbolKind::Machine, "read$specialized");
    assert!(!symbols.source_scopes_separate(generated[0], duplicate));
}

#[test]
fn sibling_files_keep_their_own_same_spelled_declarations_in_any_directory() {
    // Each module-less file selects its own declaration before a sibling's,
    // so two such files declaring one name are not duplicates.
    let (symbols, authored) =
        sourced_symbol_table([(SourceOrigin::User, None), (SourceOrigin::User, None)]);
    assert!(symbols.source_scopes_separate(authored[0], authored[1]));

    let (mut symbols, authored) =
        sourced_symbol_table([(SourceOrigin::User, None), (SourceOrigin::User, None)]);
    for declaration in &authored {
        let span = symbols
            .symbol_source_span(*declaration)
            .expect("authored span");
        symbols
            .register_source_module(span.source_id, [("shared", span)])
            .expect("module");
    }
    assert!(symbols.source_scopes_separate(authored[0], authored[1]));
}

#[test]
fn generated_toolchain_symbols_retain_toolchain_origin_without_package_identity() {
    let (mut symbols, authored) = sourced_symbol_table([(SourceOrigin::Toolchain, None)]);
    let generated = symbols.insert_generated_root_from(
        authored[0],
        SymbolKind::Machine,
        "generated_toolchain_machine",
    );

    assert_eq!(
        symbols.symbol_source_origin(generated),
        Some(SourceOrigin::Toolchain)
    );
    assert_eq!(symbols.symbol_package_identity(generated), None);
}

// A BUILD operand may name a public toolchain declaration; ordinary product
// declaration selection may not. The toolchain injects its core into every
// product with no package identity and no manifest, so neither a same-package
// test nor an alias can reach it; widening ordinary lookup instead would change
// which declaration an ordinary call selects.
#[test]
fn only_a_build_subject_reaches_a_public_toolchain_declaration() {
    let (symbols, declarations) = sourced_symbol_table([
        (
            SourceOrigin::User,
            Some(PackageKeyIdentity::from_digest([7; 32]).unwrap()),
        ),
        (SourceOrigin::Toolchain, None),
    ]);
    let occurrence = symbols
        .symbol_source_span(declarations[0])
        .expect("the authored declaration retains its source");
    let toolchain = declarations[1];
    let name = symbols.name(toolchain).to_owned();

    assert_eq!(
        symbols.find_build_subject_declaration_from_source(
            &name,
            occurrence,
            [(toolchain, true)],
            &[]
        ),
        Some(toolchain),
        "a build operand names the injected core declaration it selects a provider for"
    );
    assert_eq!(
        symbols.find_product_declaration_from_source(&name, occurrence, [(toolchain, true)]),
        None,
        "ordinary product selection keeps the same-package rule"
    );
    assert_eq!(
        symbols.find_build_subject_declaration_from_source(
            &name,
            occurrence,
            [(toolchain, false)],
            &[]
        ),
        None,
        "a private toolchain declaration is not a build operand's to name"
    );
}

#[test]
fn build_family_selection_requires_explicit_token_membership() {
    let mut builder = SymbolTableBuilder::default();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let members = SymbolTableBuilder::child_handles(builder.insert_children(
        root,
        [
            (SymbolKind::Machine, SymbolNameRef::Static("Math::add")),
            (SymbolKind::Machine, SymbolNameRef::Static("Math::add")),
        ],
    ))
    .collect::<Vec<_>>();
    let symbols = builder.finish();
    let candidates = [(members[0], false), (members[1], false)];
    let find = |token_bound_machines: &[crate::source_symbols::SymbolHandle]| {
        symbols.find_build_subject_declaration_from_source(
            "Math::add",
            SourceSpan::default(),
            candidates,
            token_bound_machines,
        )
    };
    assert_eq!(
        find(&[]),
        None,
        "ordinary machine overloads are not a family operand"
    );
    assert_eq!(
        find(&members[..1]),
        None,
        "an unrelated same-path candidate remains ambiguous"
    );
    assert_eq!(find(&members), Some(members[0]));
}
