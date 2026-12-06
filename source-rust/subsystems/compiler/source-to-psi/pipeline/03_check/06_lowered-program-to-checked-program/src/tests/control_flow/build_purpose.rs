//! A package's Build sources and Product sources are two programs. The
//! request says which one a compilation judges; these read both from one
//! typed frontier, as a Build activation and its Product do.

use crate::tests::*;
use source_provenance::DependencyScope;
use std::sync::Arc;

const PRODUCT: &str = r#"
machine product_entry() { }
machine product_helper(value: u32) -> u32 requires value <= 3 { value + 1 }
"#;

const BUILD: &str = r#"
machine build_entry() { }
machine build_helper(value: u32) -> u32 requires value <= 3 { value + 1 }
"#;

pub(in crate::tests) fn package() -> semantic_vocabulary::PackageKeyIdentity {
    semantic_vocabulary::PackageKeyIdentity::from_digest([7; 32]).unwrap()
}

/// One package read under both dependency scopes, through the ordinary
/// lexer, parser, resolver and typer.
fn frontier() -> crate::source_state::TypedTrees {
    frontier_of(PRODUCT, BUILD)
}

/// The same, for any pair of Product and Build texts.
pub(in crate::tests) fn frontier_of(product: &str, build: &str) -> crate::source_state::TypedTrees {
    frontier_with_core(product, build, DependencyScope::Product, &[])
}

/// Load the exact bundled declarations a focused source program imports.
/// Their real toolchain origin and package-relative paths retain recognition;
/// inserting a local declaration with the same spelling would not. Each
/// declaration is loaded under the program purpose of its actual importer.
pub(in crate::tests) fn frontier_with_core(
    product: &str,
    build: &str,
    core_scope: DependencyScope,
    core: &[(&str, &str, &str)],
) -> crate::source_state::TypedTrees {
    frontier_with_product_files(&[("main.omg", product)], build, core_scope, core)
}

pub(in crate::tests) fn frontier_with_product_files(
    product: &[(&str, &str)],
    build: &str,
    core_scope: DependencyScope,
    core: &[(&str, &str, &str)],
) -> crate::source_state::TypedTrees {
    let mut sources = crate::source_inputs::SourceMap::default();
    let mut syntax = None;
    let files = product
        .iter()
        .map(|&(name, text)| (name, text, DependencyScope::Product))
        .chain([("build.omg", build, DependencyScope::Build)]);
    for (path, text, scope) in files {
        let id = sources
            .add_checked_instance(
                std::path::Path::new("package").join(path),
                text,
                "package".into(),
                Some(package()),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                scope,
            )
            .source_id;
        let tokens = crate::frontend_fixture::Lexer::new(text)
            .tokenize()
            .unwrap();
        match &mut syntax {
            None => {
                syntax =
                    Some(crate::frontend_fixture::parse_syntax_trees_with_id(id, &tokens).unwrap());
            }
            Some(syntax) => {
                crate::frontend_fixture::parse(syntax, id, &tokens).unwrap();
            }
        }
    }
    let mut syntax = syntax.unwrap();
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../../../../source/library/core");
    let mut loaded = Vec::new();
    for &(file, _, text) in core {
        // A caller may exercise several declarations from one file.
        if loaded.contains(&file) {
            continue;
        }
        loaded.push(file);
        let id = sources
            .add_checked_instance(
                root.join(file),
                text,
                root.clone(),
                None,
                source_admission::SourceOrigin::Toolchain,
                source_admission::SourceResolutionStratum::Base,
                core_scope,
            )
            .source_id;
        let tokens = crate::frontend_fixture::Lexer::new(text)
            .tokenize()
            .unwrap();
        crate::frontend_fixture::parse(&mut syntax, id, &tokens).unwrap();
    }
    if !loaded.contains(&"indexing/indexing.omg") {
        let indexing_text = include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../../../../../source/library/core/indexing/indexing.omg"
        ));
        let indexing_tokens = crate::frontend_fixture::Lexer::new(indexing_text)
            .tokenize()
            .unwrap();
        for scope in [DependencyScope::Product, DependencyScope::Build] {
            let id = sources
                .add_checked_instance(
                    root.join("indexing/indexing.omg"),
                    indexing_text,
                    root.clone(),
                    None,
                    source_admission::SourceOrigin::Toolchain,
                    source_admission::SourceResolutionStratum::Base,
                    scope,
                )
                .source_id;
            crate::frontend_fixture::parse(&mut syntax, id, &indexing_tokens).unwrap();
        }
    }
    if (product
        .iter()
        .any(|(_, text)| text.contains("numeric_policy"))
        || build.contains("numeric_policy")
        || core
            .iter()
            .any(|(_, _, text)| text.contains("numeric_policy")))
        && !loaded.contains(&"numeric_policy/numeric_policy.omg")
    {
        for (rel, text) in [
            (
                "integer/integer.omg",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../../source/library/core/integer/integer.omg"
                )),
            ),
            (
                "numeric_policy/numeric_policy.omg",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../../source/library/core/numeric_policy/numeric_policy.omg"
                )),
            ),
        ] {
            if loaded.contains(&rel) {
                continue;
            }
            let tokens = crate::frontend_fixture::Lexer::new(text)
                .tokenize()
                .unwrap();
            for scope in [DependencyScope::Product, DependencyScope::Build] {
                let id = sources
                    .add_checked_instance(
                        root.join(rel),
                        text,
                        root.clone(),
                        None,
                        source_admission::SourceOrigin::Toolchain,
                        source_admission::SourceResolutionStratum::Base,
                        scope,
                    )
                    .source_id;
                crate::frontend_fixture::parse(&mut syntax, id, &tokens).unwrap();
            }
        }
    }
    if !loaded.contains(&"foundation.omg") {
        sources.add_checked_instance(
            root.join("foundation.omg"),
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../../../../../../source/library/core/foundation.omg"
            )),
            root.clone(),
            None,
            source_admission::SourceOrigin::Toolchain,
            source_admission::SourceResolutionStratum::Base,
            core_scope,
        );
    }
    let bindings =
        crate::resolution::test_support::fixture_local_and_core_imports(&syntax, &sources, &root);
    let mut request = crate::resolution::ResolutionRequest::new(syntax);
    request.sources = Some(Arc::new(sources));
    request.top_level_bindings = bindings;
    let resolved = crate::resolution::test_support::resolve_complete(request).unwrap();
    crate::typing::lower_symbol_resolved_trees(&resolved).unwrap()
}

#[test]
fn bundled_core_imports_keep_the_callers_checked_purpose() {
    let core = &[(
        "byte_observation/byte_observation.omg",
        "byte_observation",
        include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../../../../../source/library/core/byte_observation/byte_observation.omg"
        )),
    )];
    let imports =
        "use {omega}/language/core/byte_observation/byte_observation.omg; machine importer() {}";
    let empty = "machine other() {}";
    for scope in [DependencyScope::Product, DependencyScope::Build] {
        let (product, build) = match scope {
            DependencyScope::Product => (imports, empty),
            DependencyScope::Build => (empty, imports),
        };
        let typed = frontier_with_core(product, build, scope, core);
        let sources = typed.symbols.source_map().unwrap();
        let declaration = sources
            .files()
            .find(|file| file.origin.is_toolchain())
            .unwrap();
        assert_eq!(declaration.dependency_scope, scope);
        let declaration_span = declaration.source_span(source_text::Span::new(0, 1));
        for caller in sources.files().filter(|file| !file.origin.is_toolchain()) {
            assert_eq!(
                sources.reference_can_see_declaration(
                    caller.source_span(source_text::Span::new(0, 1)),
                    declaration_span
                ),
                caller.dependency_scope == scope,
                "Core source cannot cross a checked program purpose",
            );
        }
    }
}

pub(in crate::tests) fn symbol(
    typed: &crate::source_state::TypedTrees,
    name: &str,
) -> symbols::SymbolHandle {
    typed
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == name)
        .unwrap()
        .symbol
}

pub(in crate::tests) fn roster<'a>(
    entries: &'a [symbols::SymbolHandle],
    subjects: &'a [Option<semantic_vocabulary::PackageKeyIdentity>],
    purpose: DependencyScope,
) -> crate::lowering::Compilation<'a> {
    crate::lowering::Compilation {
        declaration_metadata: &[],
        entries,
        subjects,
        purpose,
        selected: &[],
        calling: None,
        providers: None,
        bindings: &[],
        supplies: &[],
    }
}

/// The names of the machines one roster claims, in elaboration order.
fn claimed(
    typed: &crate::source_state::TypedTrees,
    entry: &str,
    purpose: DependencyScope,
) -> Vec<String> {
    let elaboration = crate::lowering::elaborate_for(
        typed,
        roster(&[symbol(typed, entry)], &[Some(package())], purpose),
        terminal_codec::TerminalPublication::Invocation,
    )
    .unwrap();
    elaboration
        .machines
        .iter()
        .map(|(_, symbol)| {
            typed
                .machine_by_symbol(*symbol)
                .unwrap()
                .name
                .as_str()
                .to_owned()
        })
        .collect()
}

#[test]
fn a_compilation_claims_the_subject_declarations_of_its_own_purpose_only() {
    let typed = frontier();
    // The unused helper of each program is claimed by that program's
    // compilation and by no other: neither is called by its entry.
    assert_eq!(
        claimed(&typed, "build_entry", DependencyScope::Build),
        ["build_entry", "build_helper"]
    );
    assert_eq!(
        claimed(&typed, "product_entry", DependencyScope::Product),
        ["product_entry", "product_helper"]
    );
}

/// The checker's verdict on the Build program `build`, rooted at its
/// `build_entry`, beside an empty Product. Acceptance covers every subject
/// declaration; only then is its closure returned for table inspection.
pub(in crate::tests) fn judge_build(
    build: &str,
) -> Result<RouteVerdict, crate::CompilationRefusal> {
    judge_build_with_core(build, &[])
}

pub(in crate::tests) fn execute_unit(source: &str) {
    let verdict = judge_build(source).unwrap();
    let RouteVerdict::Accepted(accepted) = verdict else {
        panic!("{verdict:?}");
    };
    let publication = accepted.publish_invocation().unwrap();
    let program =
        terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
    let mut instance = program.instantiate(Default::default()).unwrap();
    let status = instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(10_000))
        .unwrap();
    assert_eq!(
        status,
        terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Unit
        )
    );
}

pub(in crate::tests) fn judge_build_with_core(
    build: &str,
    core: &[(&str, &str, &str)],
) -> Result<RouteVerdict, crate::CompilationRefusal> {
    judge_build_published(build, core, terminal_codec::TerminalPublication::Invocation)
}

pub(in crate::tests) fn judge_build_published(
    build: &str,
    core: &[(&str, &str, &str)],
    publication: terminal_codec::TerminalPublication,
) -> Result<RouteVerdict, crate::CompilationRefusal> {
    let typed = crate::prepare_fixture(frontier_with_core(
        "machine product_entry() { }",
        build,
        DependencyScope::Build,
        core,
    ));
    let entry = symbol(typed.trees(), "build_entry");
    let verdicts = crate::judge_compilation(
        crate::lowering::prepare_compilation(
            &typed,
            roster(&[entry], &[Some(package())], DependencyScope::Build),
            publication,
        )
        .expect("fixture must lower to checker input")
        .program,
    );
    crate::tests::entryless::whole_subject_result(verdicts)
}

#[test]
fn a_build_subject_cannot_hide_a_generic_guarantee_rejection() {
    let source = "machine build_entry() {}\n\
                  machine unchanged<T>(value: u32) -> u32 \
                  ensures result == value { value }\n";
    let accepted = judge_build(source);
    assert!(
        matches!(accepted, Ok(RouteVerdict::Accepted(_))),
        "{accepted:?}"
    );

    let negative = source.replace("result == value", "result != value");
    let parts = judge_build_all(&negative);
    assert!(
        matches!(parts.first(), Some(Ok(RouteVerdict::Accepted(_)))),
        "{parts:?}"
    );
    let rejected = judge_build(&negative);
    assert!(
        matches!(rejected, Ok(RouteVerdict::Rejected { ref unproved, .. })
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { clause: 0, .. })
                && row.cause == UnprovedCause::NoDerivation)),
        "the uncalled generic declaration still owes its guarantee: {rejected:?}"
    );
}

/// Every verdict of the Build program `build`: its closure, then each
/// generic check form and refinement witness it declares.
pub(in crate::tests) fn judge_build_all(
    build: &str,
) -> Vec<Result<RouteVerdict, crate::CompilationRefusal>> {
    let typed = crate::prepare_fixture(frontier_with_core(
        "machine product_entry() { }",
        build,
        DependencyScope::Build,
        &[],
    ));
    let entry = symbol(typed.trees(), "build_entry");
    crate::judge_compilation(
        crate::lowering::prepare_compilation(
            &typed,
            roster(&[entry], &[Some(package())], DependencyScope::Build),
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("fixture must lower to checker input")
        .program,
    )
}

#[test]
fn the_checker_judges_a_build_program_as_an_invocation() {
    let typed = crate::prepare_fixture(frontier());
    let entry = symbol(typed.trees(), "build_entry");
    let mut verdicts = crate::judge_compilation(
        crate::lowering::prepare_compilation(
            &typed,
            roster(&[entry], &[Some(package())], DependencyScope::Build),
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("fixture must lower to checker input")
        .program,
    );
    assert_eq!(verdicts.len(), 1);
    let verdict = verdicts.remove(0).unwrap();
    let RouteVerdict::Accepted(accepted) = verdict else {
        panic!("{verdict:?}")
    };
    assert_eq!(accepted.elaboration.machines.len(), 2);
    accepted.publish_invocation().unwrap();
}

#[test]
fn a_build_calls_two_overloads_from_the_same_source() {
    use terminal_interpreter::{
        TerminalExecutionResult, TerminalExecutionStatus, TerminalProgram, TerminalScalarValue,
    };
    let source = r"
machine choose(value: u8) -> u8 { value }
machine choose(value: bool) -> u8 { 19u8 }
machine build_entry() -> bool {
    let byte: u8 = choose(7u8);
    let flag: u8 = choose(true);
    byte == 7u8 && flag == 19u8
}";
    let RouteVerdict::Accepted(checked) = judge_build(source).unwrap() else {
        panic!("both overloads must compile in the same Build");
    };
    let publication = checked.publish_invocation().unwrap();
    let program = TerminalProgram::borrow(publication.artifact.view()).unwrap();
    let mut instance = program.instantiate(Default::default()).unwrap();
    assert!(matches!(
        instance
            .invoke(&mut terminal_work::WorkMeter::with_budget(1_000))
            .unwrap(),
        TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
            TerminalScalarValue::Boolean(true)
        ))
    ));
}

#[test]
fn a_product_declaration_is_refused_as_a_build_entry() {
    let typed = frontier();
    let refusal = crate::lowering::elaborate_for(
        &typed,
        roster(
            &[symbol(&typed, "product_entry")],
            &[Some(package())],
            DependencyScope::Build,
        ),
        terminal_codec::TerminalPublication::Invocation,
    )
    .unwrap_err();
    assert_eq!(refusal.reason, RefusalReason::Unsupported);
    assert_eq!(
        refusal.detail,
        "declaration Build entry outside the Build source context"
    );
    // The same declaration roots its own program.
    crate::lowering::elaborate_for(
        &typed,
        roster(
            &[symbol(&typed, "product_entry")],
            &[Some(package())],
            DependencyScope::Product,
        ),
        terminal_codec::TerminalPublication::Invocation,
    )
    .unwrap();
}
