// Unit tests for build-prelude custody boundaries and source-scoped top-level
// declaration bindings in `source_symbols`.

use crate::source_inputs::SourceMap;
use crate::source_symbols::{
    SourceScopedTopLevelBinding, SymbolKind, SymbolNameRef, SymbolTableBuilder,
};
use source_text::{SourceSpan, Span};
use std::path::PathBuf;
use std::sync::Arc;

#[test]
fn build_prelude_custody_covers_its_modules_but_not_user_sources() {
    let cases = [
        (
            "<build-prelude>",
            source_admission::SourceOrigin::Toolchain,
            true,
        ),
        (
            "<build-prelude>/Build/mod.omg",
            source_admission::SourceOrigin::Toolchain,
            true,
        ),
        (
            "<build-prelude>/Build/mod.omg",
            source_admission::SourceOrigin::User,
            false,
        ),
        (
            "<build-prelude>/Build/mod.omg",
            source_admission::SourceOrigin::ToolchainContract,
            false,
        ),
        (
            "<build-prelude-other>/Build/mod.omg",
            source_admission::SourceOrigin::Toolchain,
            false,
        ),
        (
            "<build-prelude>/Build/nested/mod.omg",
            source_admission::SourceOrigin::Toolchain,
            false,
        ),
    ];
    let mut sources = SourceMap::default();
    let spans = cases.map(|(path, origin, _)| {
        let source = sources
            .add_with_metadata(
                PathBuf::from(path),
                String::from("helper"),
                PathBuf::from("package"),
                None,
                origin,
            )
            .source_id;
        SourceSpan::new(source, Span::new(0, 6))
    });
    let mut builder = SymbolTableBuilder::with_sources(Some(Arc::new(sources)));
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let declarations = builder.insert_children(
        root,
        spans.map(|span| (SymbolKind::Machine, SymbolNameRef::Source(span))),
    );
    let declarations: Vec<_> = SymbolTableBuilder::child_handles(declarations).collect();
    let entries: Vec<_> = declarations
        .iter()
        .map(|&declaration| {
            builder
                .insert_children(
                    declaration,
                    [(SymbolKind::State, SymbolNameRef::Static("entry"))],
                )
                .start()
        })
        .collect();
    let symbols = builder.finish();
    for ((symbol, entry), (path, _, expected)) in declarations.into_iter().zip(entries).zip(cases) {
        assert_eq!(symbols.is_build_prelude_symbol(symbol), expected, "{path}");
        assert_eq!(
            symbols.is_build_prelude_symbol(entry),
            expected,
            "{path}: synthetic entry"
        );
    }
}

#[test]
fn source_scoped_top_level_binding_selects_exact_declaration_source() {
    let mut sources = SourceMap::default();
    let main_source = sources
        .add(PathBuf::from("main.omg"), String::from("Build"))
        .source_id;
    let build_source = sources
        .add(PathBuf::from("build.omg"), String::from("Build"))
        .source_id;
    let prelude_source = sources
        .add(PathBuf::from("<build-prelude>"), String::from("Build"))
        .source_id;
    let mut builder = SymbolTableBuilder::with_sources_and_top_level_bindings(
        Some(Arc::new(sources)),
        vec![SourceScopedTopLevelBinding::new(
            build_source,
            prelude_source,
            "Build",
        )],
    );
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let declarations = SymbolTableBuilder::child_handles(builder.insert_children(
        root,
        [
            (
                SymbolKind::Data,
                SymbolNameRef::Source(SourceSpan::new(main_source, Span::new(0, 5))),
            ),
            (
                SymbolKind::Data,
                SymbolNameRef::Source(SourceSpan::new(prelude_source, Span::new(0, 5))),
            ),
        ],
    ))
    .collect::<Vec<_>>();
    let symbols = builder.finish();
    let resolve = |source_id| {
        symbols
            .find_top_level_by_name_and_kinds_from_source(
                "Build",
                &[SymbolKind::Data],
                SourceSpan::new(source_id, Span::new(0, 5)),
            )
            .expect("Build declaration")
    };

    assert_eq!(resolve(main_source), declarations[0]);
    assert_eq!(resolve(build_source), declarations[1]);
    assert_eq!(resolve(prelude_source), declarations[1]);
    assert_eq!(
        symbols.find_top_level_by_name_and_kinds_from_source(
            "Build",
            &[SymbolKind::Data],
            SourceSpan::default(),
        ),
        Some(declarations[0]),
        "source-free generated names must not inherit an authored source binding",
    );
    assert!(symbols.source_scopes_separate(declarations[0], declarations[1]));
}
