// Unit tests for source assembly cohort isolation, Build prelude binding, successor entry validation, and nested-package exclusion.

#[path = "../../../../../../../tests/support/fixture_repository.rs"]
mod fixture_repository;

use super::ImmutableSourceParseCheckpoint;
use artifacts::compile_timings::CompileTimings;
use source_admission::{SourceOrigin, SourceResolutionStratum};
use std::path::Path;
use std::sync::Arc;

#[test]
fn project_members_share_only_the_invocation_core_capture() {
    let root = fixture_repository::root()
        .join("tests/fixtures/calls/run/scalar_contract_route_exit/build.omg")
        .canonicalize()
        .unwrap();
    let prepare = |project: &mut super::ProjectCore| {
        let mut checkpoint = ImmutableSourceParseCheckpoint::prepare_in_project(
            super::CapturedBuildEntry::Initial(&root),
            None,
            None,
            project,
            &mut CompileTimings::default(),
            &mut source_compiler::CompilationSources::default(),
        )
        .unwrap();
        let capture = Arc::make_mut(&mut checkpoint.source_storage)
            .retain_anonymous_owner(&[])
            .unwrap()
            .unwrap();
        let tree = checkpoint.source_storage.core_capture().unwrap().tree();
        let identity = crate::source::anonymous_owner::core_snapshot_identity(tree).unwrap();
        assert_eq!(capture.semantic_dependencies.first(), Some(&identity));
        assert_eq!(project.snapshot_identity.get(), Some(&Ok(identity)));
        Arc::clone(tree)
    };
    let mut project = super::ProjectCore::default();
    let first = prepare(&mut project);
    let second = prepare(&mut project);
    assert!(Arc::ptr_eq(&first, &second));
    let independent = prepare(&mut super::ProjectCore::default());
    assert!(!Arc::ptr_eq(&first, &independent));
    assert_eq!(first, independent);
}

#[test]
fn collection_catalog_keeps_its_build_product_and_query_source_cohorts() {
    let root = fixture_repository::root()
        .join("tests/fixtures/calls/run/scalar_contract_route_exit/main.omg")
        .canonicalize()
        .expect("the existing scalar fixture's exact source path");
    let core = crate::source::source_imports::bundled_core_root().unwrap();
    let indexing = core.join("collections/indexing.omg");
    let collection_source = |parsed: &source_compiler::ParsedStageSources, scope| {
        let files = parsed
            .files
            .selected_files()
            .filter(|file| {
                file.path.as_ref() == indexing.as_path() && file.dependency_scope == scope
            })
            .collect::<Vec<_>>();
        let [file] = files.as_slice() else {
            panic!("one captured collection catalog in {scope:?}, found {files:?}")
        };
        assert_eq!(file.package_root.as_ref(), core.as_path());
        assert_eq!(file.origin, SourceOrigin::Toolchain);
        assert_eq!(file.resolution_stratum, SourceResolutionStratum::Base);
        assert_eq!(
            file.source.as_ref(),
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../../../../source/library/core/collections/indexing.omg"
            ))
        );
        file.source_id
    };
    let mut catalogue = source_compiler::CompilationSources::default();
    let mut timings = CompileTimings::default();
    // This case opens an authored Build with no retained entry bindings.
    // Selecting main.omg here would request the implicit executable instead.
    let checkpoint = ImmutableSourceParseCheckpoint::prepare_from_sources(
        &root.with_file_name("build.omg"),
        None,
        None,
        &mut timings,
        &mut catalogue,
    )
    .expect("the existing program's source capture");
    let (_, mut build) = checkpoint
        .assemble(None, &Default::default(), &mut timings, &mut catalogue)
        .expect("the initial Build source assembly");
    let build_source = collection_source(&build.parsed, source_provenance::DependencyScope::Build);
    assert!(!build.parsed.files.selected_files().any(|file| {
        file.path.as_ref() == indexing.as_path()
            && file.dependency_scope == source_provenance::DependencyScope::Product
    }));
    let continuation = build
        .product_sources
        .take()
        .expect("Product stays deferred");
    let query = continuation
        .assemble_query(
            &crate::source::source_imports::ProductQueryInputs::new(None, vec![]).unwrap(),
            &mut timings,
            &mut catalogue,
        )
        .expect("a paused Build's query uses its captured Product sources");
    let query_source =
        collection_source(query.parsed(), source_provenance::DependencyScope::Product);
    assert_ne!(build_source, query_source);
    let (_, product) = continuation
        .assemble(
            None,
            Default::default(),
            &[],
            &[],
            &Default::default(),
            &mut timings,
            &mut catalogue,
        )
        .expect("the final Product source assembly");
    for sources in [query.parsed(), &product.parsed] {
        assert!(
            sources
                .files
                .selected_files()
                .all(|file| file.origin != SourceOrigin::ToolchainContract),
            "a declaration query or final Product without entry bindings should not acquire a physical entry package"
        );
    }
    let product_source =
        collection_source(&product.parsed, source_provenance::DependencyScope::Product);
    let product_build_source =
        collection_source(&product.parsed, source_provenance::DependencyScope::Build);
    assert_ne!(build_source, product_source);
    assert_ne!(product_build_source, product_source);
    // An exact immutable dependency may retain its Product coordinate;
    // it is the authored consumer occurrence that each assembly renews.
    assert_eq!(query_source, product_source);
    let consumer = |parsed: &source_compiler::ParsedStageSources| {
        let sources = parsed
            .files
            .selected_files()
            .filter(|file| {
                file.path.as_ref() == root.as_path()
                    && file.origin == SourceOrigin::User
                    && file.dependency_scope == source_provenance::DependencyScope::Product
            })
            .map(|file| file.source_id)
            .collect::<Vec<_>>();
        assert_eq!(sources.len(), 1, "one actual authored Product root");
        assert!(parsed.roots.contains(&sources[0]));
        sources[0]
    };
    assert_ne!(consumer(query.parsed()), consumer(&product.parsed));
}

#[test]
fn side_table_build_stage_retains_assembled_sources_and_entry_without_typed_trees() {
    let root = fixture_repository::root()
        .join("tests/fixtures/generics/run/implementation_parameter_contract/build.omg");
    let mut catalogue = source_compiler::CompilationSources::default();
    let mut timings = CompileTimings::default();
    let checkpoint = ImmutableSourceParseCheckpoint::prepare_from_sources(
        &root,
        None,
        None,
        &mut timings,
        &mut catalogue,
    )
    .expect("the original program's source capture");
    let (_, assembled) = checkpoint
        .assemble(None, &Default::default(), &mut timings, &mut catalogue)
        .expect("the ordinary Build source and real toolchain prelude");
    let stage = assembled
        .build_stage_source()
        .expect("assembled Build stage source");
    let primary = stage.entry.source_id;
    let request = stage
        .parsed
        .into_side_table_request(primary)
        .expect("assembled Build stage converts to side-table request without TypedTrees");
    let sources = request
        .resolution
        .sources
        .as_ref()
        .expect("side-table request retains assembled SourceMap");
    let primary_file = sources
        .get(primary)
        .expect("side-table request retains the primary Build source");
    assert_eq!(primary_file.origin, SourceOrigin::User);
    assert!(
        primary_file
            .path
            .ends_with("tests/fixtures/generics/run/implementation_parameter_contract/build.omg"),
        "unexpected primary Build path: {:?}",
        primary_file.path
    );
    assert!(
        sources.files().any(|file| {
            file.origin == SourceOrigin::Toolchain
                && source_admission::source_identity::is_build_prelude_path(&file.path)
        }),
        "assembled Build source map retains the toolchain build prelude"
    );
    assert!(
        request.resolution.syntax.root_item_count() > 0,
        "assembled Build syntax trees retain parsed items"
    );
}

#[test]
fn the_build_assembly_reports_only_the_imports_needed_to_execute_it() {
    let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
        "build-import-purposes",
        false,
    )
    .unwrap();
    let root = temporary.path().join("build.omg");
    std::fs::write(
        &root,
        r#"use {scores}/score.omg as score;
use {product}/main.omg as entry;
machine build(builder: @mutable Build) {
    let n: i32 = |score|::read();
    Build::bind(builder, linux_x86_64::ProgramEntry, |entry|::main);
}
"#,
    )
    .unwrap();
    let mut catalogue = source_compiler::CompilationSources::default();
    let mut timings = CompileTimings::default();
    let capture = crate::capture_anonymous_compilation_source(&root).unwrap();
    let checkpoint = ImmutableSourceParseCheckpoint::prepare_from_sources(
        &root,
        None,
        Some(&capture),
        &mut timings,
        &mut catalogue,
    )
    .unwrap();
    let (_, assembled) = checkpoint
        .assemble(None, &Default::default(), &mut timings, &mut catalogue)
        .unwrap();
    let source = assembled.build_stage_source().unwrap();
    let [required] = source.pending_imports.as_slice() else {
        panic!(
            "unexpected unbound Build imports: {:?}",
            source.pending_imports
        )
    };
    assert_eq!(required.source, source.entry.source_id);
    assert_eq!(required.target.to_string(), "{scores}/score.omg as score");
}

#[test]
fn build_imports_are_fixed_before_a_conditional_dependency_wait() {
    let conditional = r#"use {scores}/value.omg as scores;
use {omega}/build/dependency.omg;
use {omega}/build/filesystem.omg as fs;
use main.omg as entry;
machine build(builder: @mutable BuildPlan) suspends? blocks? {
    builder.product = BuildProduct::Application { name: "fixed_wait" };
    _ = blocks? |fs|::write_all("ran.txt", "ran");
    builder.tests.disabled = false;
    transition builder.tests.disabled {
        true -> suspends? later(builder),
        _ -> done(builder)
    }
    machine later(builder: @mutable BuildPlan) suspends? {
        let request: DependencyRegistration = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "lib" }));
        suspends? Build::prepare_dependency(builder, request);
        let value: i32 = |scores|::value();
    }
    machine done(builder: @mutable BuildPlan) {
        Build::bind(builder, linux_x86_64::ProgramEntry, |entry|::main);
    }
}
"#;
    let product_only = r#"use {scores}/value.omg as scores;
use {omega}/build/dependency.omg as dependencies;
machine build(builder: @mutable BuildPlan) {
    let kit: DependencyDescription = |dependencies|::from_source(Source::Path { location: "lib" });
    _ = Build::dependency(builder, kit);
    Build::bind(builder, linux_x86_64::ProgramEntry, |scores|::main);
}
"#;
    let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
        "conditional-build-imports",
        false,
    )
    .unwrap();
    let root = temporary.path().join("build.omg");
    std::fs::write(
        temporary.path().join("main.omg"),
        "public machine main() {}\n",
    )
    .unwrap();
    std::fs::write(
        temporary.path().join("value.omg"),
        "public machine value() -> i32 { 7 }\n",
    )
    .unwrap();
    let local = conditional.replace("{scores}/value.omg", "value.omg");
    for (build, required) in [
        (conditional, true),
        (local.as_str(), false),
        (product_only, false),
    ] {
        std::fs::write(&root, build).unwrap();
        let mut catalogue = source_compiler::CompilationSources::default();
        let mut timings = CompileTimings::default();
        let capture = crate::capture_anonymous_compilation_source(&root).unwrap();
        let checkpoint = ImmutableSourceParseCheckpoint::prepare_from_sources(
            &root,
            None,
            Some(&capture),
            &mut timings,
            &mut catalogue,
        )
        .unwrap();
        let (_, assembled) = checkpoint
            .assemble(None, &Default::default(), &mut timings, &mut catalogue)
            .unwrap();
        let source = assembled.build_stage_source().unwrap();
        if required {
            let [import] = source.pending_imports.as_slice() else {
                panic!(
                    "expected exactly one unbound Build import: {:?}",
                    source.pending_imports
                );
            };
            assert_eq!(import.source, source.entry.source_id);
            assert_eq!(import.target.to_string(), "{scores}/value.omg as scores");
            assert_eq!(import.span.start, 4);
            let authored = source_text::SourceSpan::new(import.source, import.span);
            let Err(errors) = source.prepare_side_table(&Default::default(), &mut timings) else {
                panic!("a conditional wait admitted an unbound Build import");
            };
            assert_eq!(errors.len(), 1);
            assert_eq!(errors[0].source_span, Some(authored));
            assert_eq!(
                errors[0].message,
                "Build import `{scores}/value.omg as scores` has no supplied source"
            );
        } else {
            assert!(
                source.pending_imports.is_empty(),
                "{:?}",
                source.pending_imports
            );
            source
                .prepare_side_table(&Default::default(), &mut timings)
                .expect("local Build code and deferred Product operands both prepare");
        }
    }
}

#[test]
fn successor_selects_only_the_requested_build_from_its_frozen_package() {
    let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "build-successor-source",
        false,
    )
    .unwrap();
    let root = directory.path().canonicalize().unwrap().join("source");
    let stages = root.join("stages");
    std::fs::create_dir_all(&stages).unwrap();
    let initial = root.join("prepare.omg");
    let ordinary = stages.join("build.omg");
    std::fs::write(&ordinary, "machine ordinary() {}").unwrap();
    let next = stages.join("build.lock.omg");
    let main = root.join("main.omg");
    std::fs::write(&initial, "machine build() {}").unwrap();
    std::fs::write(root.join("helper.omg"), "public machine helper() {}").unwrap();
    std::fs::write(
        &next,
        "use helper.omg; machine build() { |helper|::helper(); }",
    )
    .unwrap();
    std::fs::write(&main, "machine main() {}").unwrap();
    std::fs::write(stages.join("main.omg"), "machine nested() {}").unwrap();
    #[cfg(unix)]
    std::os::unix::fs::symlink("build.lock.omg", stages.join("alias.omg")).unwrap();
    let capture = crate::capture_anonymous_compilation_source(&initial).unwrap();
    std::fs::remove_file(&next).unwrap();
    std::fs::write(stages.join("later.omg"), "machine build() {}").unwrap();
    #[cfg(unix)]
    {
        let moved = directory.path().join("moved");
        std::fs::rename(&root, &moved).unwrap();
        std::os::unix::fs::symlink(moved, &root).unwrap();
    }
    let predecessors = [std::sync::Arc::from(initial.as_path())];
    let prepare = |path: &Path, capture: Option<&crate::CapturedLocalSource>| {
        ImmutableSourceParseCheckpoint::prepare(
            super::CapturedBuildEntry::Successor {
                source_owner: None,
                path,
                previous_build_files: &predecessors,
            },
            None,
            capture,
            &mut CompileTimings::default(),
            &mut Default::default(),
        )
    };
    let mut checkpoint = prepare(&next, Some(&capture)).unwrap();
    assert_eq!(
        checkpoint.product_roots.as_deref().unwrap(),
        std::slice::from_ref(&main)
    );
    let storage = std::sync::Arc::make_mut(&mut checkpoint.source_storage);
    assert!(
        storage
            .sources
            .selected_files()
            .any(|file| file.path.as_ref() == root.join("helper.omg").as_path())
    );
    let subject = storage
        .product_subject_sources(&mut Default::default())
        .unwrap();
    assert!(!subject.contains(&initial));
    assert!(!subject.contains(&next));
    assert!(subject.contains(&main));
    assert!(subject.contains(&ordinary));
    assert!(prepare(&next, None).is_err());
    // Joining a verbatim Windows path normalizes dot components before the
    // compiler sees them. Pass the actual spelling the refusal must diagnose.
    let spelled = |parent: &Path, suffix: &str| {
        let mut path = parent.as_os_str().to_owned();
        path.push(std::path::MAIN_SEPARATOR_STR);
        path.push(suffix.replace('/', std::path::MAIN_SEPARATOR_STR));
        std::path::PathBuf::from(path)
    };
    for invalid in [
        main,
        stages.clone(),
        stages.join("later.omg"),
        spelled(&stages, "../build.omg"),
        spelled(&root, "./prepare.omg"),
        spelled(&root, "prepare.omg/"),
        stages.join("alias.omg"),
    ] {
        assert!(
            prepare(&invalid, Some(&capture)).is_err(),
            "{}",
            invalid.display()
        );
    }
}

#[test]
fn a_prepared_build_library_can_import_a_later_frozen_file() {
    use crate::source::source_imports::{
        GeneratedFiles, ImportQueue, ProductQueryDependency, ProductQueryInputs, SourceStorage,
    };
    use crate::{
        BuildDeclarationKind, PackageBuildHandoff, PackageCompilationInputs, PackageSourceBinding,
    };
    use build_consent::build_output::PackageGeneratedSource;
    use semantic_vocabulary::PackageKeyIdentity;

    let owner = PackageKeyIdentity::from_digest([9; 32]).unwrap();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("prepared-library");
    let graph = PackageCompilationInputs::new(
        owner,
        BuildDeclarationKind::Package,
        vec![
            PackageSourceBinding::new(owner, "library", root.clone())
                .with_captured_source(Arc::new(
                    build_consent::source_acquisition::capture::CapturedSourceTree::new([(
                        std::path::PathBuf::from("authored.omg"),
                        build_consent::source_acquisition::capture::CapturedSourceNode::File {
                            bytes: build_consent::source_acquisition::capture::SlabBytes::from(
                                b"public data Authored {}".as_slice(),
                            ),
                            executable: false,
                        },
                    )])
                    .unwrap(),
                ))
                .unwrap(),
        ],
        vec![],
    )
    .unwrap();
    let generated = |path: &str, text: &str| {
        PackageGeneratedSource::from_retained_parts(path.as_bytes().into(), text.as_bytes())
    };
    let user = generated(
        "entry.omg",
        "use value.omg; public machine read() -> u8 { |value|::get() }",
    );
    let value = generated("value.omg", "public machine get() -> u8 { 7 }");
    let assemble = |sources| {
        let handoff = PackageBuildHandoff::from_checked(
            owner,
            crate::build_declarations::DependencyPurpose::Build,
            target::TargetProfile::LinuxX64,
            Some(target::TargetProfile::LinuxX64),
            graph.dependency_closure(),
            crate::PackageSourceConsumptionCommitment::from_retained_digest([3; 32]),
            sources,
        );
        let inputs = ProductQueryInputs::for_build_stage(
            None,
            vec![ProductQueryDependency {
                alias: "library".into(),
                max_reach: Default::default(),
                inputs: graph.clone(),
                child_build_source: None,
                generated: Some(handoff),
            }],
        )
        .unwrap();
        let mut storage = SourceStorage::default();
        inputs.mount(&mut storage)?;
        super::generated::admit_generated_files(
            &mut storage,
            &mut ImportQueue::default(),
            GeneratedFiles::for_build_libraries(&inputs)?,
            super::SourceRouting::Query(&inputs),
            &mut Default::default(),
            &mut Default::default(),
        )?;
        let pending = crate::source::source_imports::pending_build_imports(&storage);
        let paths = storage
            .resolved_imports
            .into_iter()
            .map(|import| import.path.to_path_buf())
            .collect::<Vec<_>>();
        Ok::<_, Vec<diagnostics::Diagnostic>>((paths, pending))
    };
    let expected = (
        vec![
            root.join(source_admission::GENERATED_SOURCE_DIRECTORY)
                .join("value.omg"),
        ],
        Vec::new(),
    );
    assert_eq!(
        assemble(vec![value.clone(), user.clone()]).unwrap(),
        expected
    );
    assert_eq!(assemble(vec![user.clone(), value]).unwrap(), expected);
    let (paths, pending) = assemble(vec![user]).unwrap();
    assert!(paths.is_empty());
    let [missing] = pending.as_slice() else {
        panic!("missing imported file: {pending:?}")
    };
    assert_eq!(missing.target.root, None);
    assert_eq!(missing.target.path.as_ref(), "value.omg");
    assert_eq!(missing.target.alias.as_ref(), "value");
    assert_eq!(missing.declarations.len(), 1);
    let collision = assemble(vec![generated("authored.omg", "public data Other {}")]).unwrap_err();
    assert!(
        collision[0]
            .message
            .contains("collides with an existing source"),
        "{collision:?}"
    );
}

#[test]
fn product_subject_sources_excludes_unregistered_nested_packages() {
    let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "nested-standalone-package",
        false,
    )
    .unwrap();
    let root = directory.path().canonicalize().unwrap().join("app");
    let module_dir = root.join("helpers");
    let ordinary_dir = root.join("ordinary");
    let nested_pkg = root.join("subpkg");
    let nested_sub = nested_pkg.join("inner");
    std::fs::create_dir_all(&module_dir).unwrap();
    std::fs::create_dir_all(&ordinary_dir).unwrap();
    std::fs::create_dir_all(&nested_sub).unwrap();

    let build = root.join("build.omg");
    let main = root.join("main.omg");
    let helper = module_dir.join("helper.omg");
    let ordinary_build = ordinary_dir.join("build.omg");
    let nested_build = nested_pkg.join("build.omg");
    let nested_main = nested_pkg.join("main.omg");
    let nested_inner = nested_sub.join("part.omg");

    std::fs::write(&build, "use main.omg;\nmachine build() {}").unwrap();
    std::fs::write(&main, "machine main() {}").unwrap();
    std::fs::write(&helper, "public machine help() {}").unwrap();
    std::fs::write(&ordinary_build, "public machine ordinary() {}").unwrap();
    std::fs::write(&nested_build, "machine build() {}").unwrap();
    std::fs::write(&nested_main, "machine main() {}").unwrap();
    std::fs::write(&nested_inner, "machine part() {}").unwrap();

    let capture = crate::capture_anonymous_compilation_source(&build).unwrap();
    let mut checkpoint = ImmutableSourceParseCheckpoint::prepare(
        super::CapturedBuildEntry::Initial(&build),
        None,
        Some(&capture),
        &mut CompileTimings::default(),
        &mut Default::default(),
    )
    .unwrap();
    let subject = std::sync::Arc::make_mut(&mut checkpoint.source_storage)
        .product_subject_sources(&mut Default::default())
        .unwrap();
    assert!(!subject.contains(&build));
    assert!(subject.contains(&main));
    assert!(subject.contains(&helper));
    assert!(subject.contains(&ordinary_build));
    assert!(!subject.contains(&nested_build));
    assert!(!subject.contains(&nested_main));
    assert!(!subject.contains(&nested_inner));
}

#[test]
fn alternate_build_entry_excludes_sibling_root_build_entry_from_product_scope() {
    use crate::{BuildDeclarationKind, PackageCompilationInputs, PackageSourceBinding};
    use semantic_vocabulary::PackageKeyIdentity;
    use source_provenance::DependencyScope;

    let assemble_case = |label: &str, sibling_build_source: &str, main_source: &str| {
        let directory =
            platform_custody::temporary_directory::TemporaryDirectory::create(label, false)
                .unwrap();
        let root = directory.path().canonicalize().unwrap().join("app");
        std::fs::create_dir_all(&root).unwrap();

        let harness = root.join("harness.omg");
        let sibling_build = root.join("build.omg");
        let main = root.join("main.omg");
        let helper = root.join("helper.omg");

        std::fs::write(
            &harness,
            "use {omega}/build/dependency.omg;\nmachine build() {}",
        )
        .unwrap();
        std::fs::write(&sibling_build, sibling_build_source).unwrap();
        std::fs::write(&main, main_source).unwrap();
        std::fs::write(&helper, "public machine help() {}").unwrap();

        let capture = crate::capture_anonymous_compilation_source(&harness).unwrap();
        let owner = PackageKeyIdentity::from_digest([41; 32]).unwrap();
        let package_inputs = PackageCompilationInputs::new(
            owner,
            BuildDeclarationKind::Application,
            vec![
                PackageSourceBinding::new(owner, "app", root.clone())
                    .with_captured_source(Arc::clone(capture.tree()))
                    .unwrap(),
            ],
            Vec::new(),
        )
        .unwrap();

        let mut timings = CompileTimings::default();
        let mut catalogue = source_compiler::CompilationSources::default();
        let mut checkpoint = ImmutableSourceParseCheckpoint::prepare(
            super::CapturedBuildEntry::Initial(&harness),
            None,
            Some(&capture),
            &mut timings,
            &mut catalogue,
        )
        .unwrap();
        let subject = std::sync::Arc::make_mut(&mut checkpoint.source_storage)
            .product_subject_sources(&mut catalogue)
            .unwrap();
        let (_, mut build) = checkpoint
            .assemble(None, &Default::default(), &mut timings, &mut catalogue)
            .unwrap();
        let continuation = build
            .product_sources
            .take()
            .expect("Product stays deferred");
        let product = continuation.assemble(
            Some(&package_inputs),
            Default::default(),
            &[],
            &[],
            &Default::default(),
            &mut timings,
            &mut catalogue,
        );
        (harness, sibling_build, main, helper, subject, product)
    };

    let build_import_use = "use {omega}/build/dependency.omg;\nmachine build() {\n    let description: DependencyDescription = |dependency|::from_source(Source::Path { location: \"dep\" });\n}";

    // Positive: an alternate Build entry alongside a sibling `build.omg` Build entry
    // excludes `build.omg` from Product subject discovery and assembles cleanly.
    let (harness, sibling_build, main, helper, subject, product) = assemble_case(
        "sibling-build-entry-excluded",
        build_import_use,
        "machine main() {}",
    );
    assert!(!subject.contains(&harness));
    assert!(!subject.contains(&sibling_build));
    assert!(subject.contains(&main));
    assert!(subject.contains(&helper));
    let (_, assembled_product) = product
        .expect("alternate Build entry should not sweep sibling build.omg into Product scope");
    assert!(
        !assembled_product
            .parsed
            .files
            .selected_files()
            .any(|file| file.path.as_ref() == sibling_build.as_path()
                && file.dependency_scope == DependencyScope::Product),
        "sibling build.omg must not enter Product scope implicitly"
    );

    // Negative 1: a genuine Product import of an installed Build file is still refused.
    let (_, _, _, _, _, direct_import_err) = assemble_case(
        "sibling-build-direct-product-import",
        build_import_use,
        "use {omega}/build/dependency.omg;\nmachine main() {\n    let description: DependencyDescription = |dependency|::from_source(Source::Path { location: \"dep\" });\n}",
    );
    let Err(diagnostics) = direct_import_err else {
        panic!("genuine Product import of installed Build file must be refused");
    };
    assert!(
        diagnostics.iter().any(|diagnostic| {
            diagnostic
                .message
                .contains("installed Build files are available only in Build scope")
        }),
        "{diagnostics:?}"
    );

    // Negative 2: explicitly importing sibling `build.omg` from Product still enforces
    // Build-only scope custody on its installed Build imports.
    let (_, _, _, _, _, explicit_sibling_err) = assemble_case(
        "sibling-build-explicit-product-import",
        build_import_use,
        "use build.omg;\nmachine main() {\n    |build|::build();\n}",
    );
    let Err(diagnostics) = explicit_sibling_err else {
        panic!("explicit Product import of sibling build.omg must still be refused");
    };
    assert!(
        diagnostics.iter().any(|diagnostic| {
            diagnostic
                .message
                .contains("installed Build files are available only in Build scope")
        }),
        "{diagnostics:?}"
    );

    // Negative 3: a sibling `build.omg` that does NOT declare a free `build` machine
    // remains a Product module and is still checked in Product scope.
    let (_, ordinary_sibling, _, _, ordinary_subject, ordinary_err) = assemble_case(
        "sibling-ordinary-build-file",
        "use {omega}/build/dependency.omg;\npublic machine ordinary() {\n    let description: DependencyDescription = |dependency|::from_source(Source::Path { location: \"dep\" });\n}",
        "machine main() {}",
    );
    assert!(ordinary_subject.contains(&ordinary_sibling));
    let Err(diagnostics) = ordinary_err else {
        panic!("ordinary root build.omg without a build entry must remain in Product scope");
    };
    assert!(
        diagnostics.iter().any(|diagnostic| {
            diagnostic
                .message
                .contains("installed Build files are available only in Build scope")
        }),
        "{diagnostics:?}"
    );
}

#[test]
fn implicit_catalog_reuse_preserves_build_judgment_and_requires_identical_sources() {
    let root = fixture_repository::root()
        .join("tests/fixtures/calls/run/scalar_contract_route_exit/build.omg")
        .canonicalize()
        .unwrap();
    let mut catalogue = source_compiler::CompilationSources::default();
    let mut timings = CompileTimings::default();
    let checkpoint = ImmutableSourceParseCheckpoint::prepare_from_sources(
        &root,
        None,
        None,
        &mut timings,
        &mut catalogue,
    )
    .unwrap();
    let (_, build) = checkpoint
        .assemble(None, &Default::default(), &mut timings, &mut catalogue)
        .unwrap();
    let stage = build.build_stage_source().unwrap();
    let mut checked = stage.implicit_build_catalog().unwrap();
    let judge = |stage: source_compiler::BuildStageSource| {
        let mut timings = CompileTimings::default();
        stage
            .prepare_side_table(&Default::default(), &mut timings)
            .unwrap()
            .judge_and_publish(
                source_compiler::BuildEntry::Selected,
                terminal_codec::TerminalPublication::Invocation,
                &mut timings,
            )
            .unwrap()
    };
    let full = judge(stage.clone());
    let mut repeated = stage.clone();
    repeated.reuse_build_catalog(&checked);
    assert!(Arc::ptr_eq(&repeated.parsed.files, &stage.parsed.files));
    let projected = judge(repeated);
    assert!(projected.stats.syntax.total_node_count < full.stats.syntax.total_node_count);
    assert_eq!(projected.stats.lowered_psi, full.stats.lowered_psi);
    assert_eq!(projected.invocation.entry_name, full.invocation.entry_name);

    checked[0].source = source_admission::SlabStr::empty();
    let mut changed = stage.clone();
    changed.reuse_build_catalog(&checked);
    assert_eq!(changed.parsed.syntax, stage.parsed.syntax);
}

#[test]
fn build_prelude_keeps_entry_identity_and_refuses_bad_suffixes() {
    let directory =
        platform_custody::temporary_directory::TemporaryDirectory::create("build-prelude", false)
            .unwrap();
    let mut catalogue = source_compiler::CompilationSources::default();
    let mut project = super::ProjectCore::default();
    let frontend = project.build_frontend.clone();
    let mut stages = Vec::new();
    for (package, value) in [
        ("first", "\"first\""),
        ("second", "\"second\""),
        ("short", "\"short\""),
        ("equal", "\"equal\""),
        ("bad", "false"),
    ] {
        let path = directory.path().join(package);
        std::fs::create_dir(&path).unwrap();
        let entry = path.join("build.omg");
        let (import, call) = if package == "second" {
            (
                "use {omega}/build/dependency.omg;",
                r#"_ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "first" }));"#,
            )
        } else {
            ("", "")
        };
        std::fs::write(&entry, format!("{import}\nmachine build(builder: @mutable BuildPlan) {{ builder.product = BuildProduct::Package {{ name: {value} }}; {call} }}")).unwrap();
        let mut timings = CompileTimings::default();
        let checkpoint = ImmutableSourceParseCheckpoint::prepare_in_project(
            super::CapturedBuildEntry::Initial(&entry),
            None,
            None,
            &mut project,
            &mut timings,
            &mut catalogue,
        )
        .unwrap();
        let (_, assembled) = checkpoint
            .assemble(None, &Default::default(), &mut timings, &mut catalogue)
            .unwrap();
        stages.push(assembled.build_stage_source().unwrap());
    }
    let mut timings = CompileTimings::default();
    let providers = Default::default();
    let publish = |interval: source_compiler::SideTableBuildInterval| {
        interval
            .judge_and_publish(
                source_compiler::BuildEntry::Selected,
                terminal_codec::TerminalPublication::Invocation,
                &mut CompileTimings::default(),
            )
            .unwrap()
    };
    let catalog = stages[0].implicit_build_catalog().unwrap();
    publish(
        stages[0]
            .clone()
            .prepare_side_table(&providers, &mut timings)
            .unwrap(),
    );
    for stage in &mut stages {
        stage.reuse_build_catalog(&catalog);
    }
    assert_ne!(stages[0].entry.source_id, stages[1].entry.source_id);
    // Grow, shrink, then reuse the same column lengths with different
    // source identities. Keep an interval live across a second checkout.
    let held = stages[0]
        .clone()
        .prepare_in_project(&frontend, &providers, &mut timings)
        .unwrap();
    for stage in &stages[..4] {
        let reference = publish(
            stage
                .clone()
                .prepare_side_table(&providers, &mut timings)
                .unwrap(),
        );
        let mut measured = CompileTimings::enabled();
        let interval = stage
            .clone()
            .prepare_in_project(&frontend, &providers, &mut measured)
            .unwrap();
        assert!(Arc::ptr_eq(interval.source_map(), &stage.parsed.files));
        let actual = publish(interval);
        assert_eq!(actual.invocation.entry_span, stage.entry);
        assert_eq!(actual.stats.lowered_psi, reference.stats.lowered_psi);
        assert_eq!(actual.stats.typed, reference.stats.typed);
        {
            let resolution = measured
                .phases()
                .iter()
                .find(|phase| phase.input_kind == Some("syntax_nodes"))
                .unwrap();
            assert!(
                resolution.input_units.unwrap() < reference.stats.syntax.total_node_count,
                "{measured:?}"
            );
        }
    }
    assert_eq!(publish(held).invocation.entry_span, stages[0].entry);
    let bad = stages.pop().unwrap();
    let reference = bad
        .clone()
        .prepare_side_table(&providers, &mut timings)
        .err()
        .unwrap();
    let actual = bad
        .prepare_in_project(&frontend, &providers, &mut timings)
        .err()
        .unwrap();
    assert_eq!(actual, reference);
}

#[test]
fn explicit_float_types_literals_and_imports_keep_the_full_catalog() {
    let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "build-float-demand",
        false,
    )
    .unwrap();
    let root = directory.path().join("build.omg");
    for (import, statement) in [
        ("", "let value: f64 = 1u8 as f64;"),
        ("", "let value: bool8 = 0.5 < 1.0;"),
        (
            "use {omega}/language/core/float/float_operations.omg as fp;",
            "let value: |fp|::FloatClass = |fp|::FloatClass::NaN;",
        ),
    ] {
        std::fs::write(
            &root,
            format!("{import}\nmachine build(builder: @mutable BuildPlan) {{ {statement} }}"),
        )
        .unwrap();
        let mut catalogue = source_compiler::CompilationSources::default();
        let mut timings = CompileTimings::default();
        let checkpoint = ImmutableSourceParseCheckpoint::prepare_from_sources(
            &root,
            None,
            None,
            &mut timings,
            &mut catalogue,
        )
        .unwrap();
        let (_, build) = checkpoint
            .assemble(None, &Default::default(), &mut timings, &mut catalogue)
            .unwrap();
        let mut stage = build.build_stage_source().unwrap();
        if import.is_empty() {
            let catalog = stage.implicit_build_catalog().unwrap();
            stage.reuse_build_catalog(&catalog);
            assert_eq!(stage.parsed.syntax, build.parsed.syntax);
        } else {
            assert!(stage.implicit_build_catalog().is_none());
        }
    }
}
