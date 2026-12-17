// Unit tests for local project preparation lifecycle, transaction exclusion, and lock recovery gating.

use super::*;
use platform_custody::temporary_directory::TemporaryDirectory;

fn project(fixture: &str) -> TemporaryDirectory {
    let temporary = TemporaryDirectory::create("project-preparation", false).unwrap();
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .join(fixture);
    for name in ["build.omg", "main.omg"] {
        std::fs::copy(fixture.join(name), temporary.path().join(name)).unwrap();
    }
    temporary
}

fn begin(root: &Path) -> LocalProjectPreparation {
    begin_local_project_preparation(
        &root.join("main.omg"),
        &[TargetProfile::host_if_supported().unwrap()],
        true,
    )
    .unwrap()
}

fn source_graph(preparation: &LocalProjectPreparation) -> ResolvedPackageSourceClosure {
    use crate::declarations::dependencies::read::DependencyProjections;
    use crate::declarations::{BuildDeclarationKind, PackageKey, PackageName};
    use crate::resolution::graph::reconcile::{SourceClosureStep, begin_source_closure};
    use crate::resolution::source::{
        PackageSourceCustody, PackageSourceMaterialization, PackageSourceNavigation,
        PackageSourceSelectionEvidence,
    };
    let snapshot = build_consent::source_acquisition::local::operations::resolve_local_source_snapshot_in_lane(
        &preparation.canonical_root,
        preparation.storage.get().unwrap().external_local_sources(),
        LocalSourceLimits::default(),
    )
    .unwrap();
    let lineage = build_consent::source_acquisition::SourceLineage::ExternalLocal(
        build_consent::source_acquisition::ExternalLocalLineage::from_canonical_path(
            snapshot.canonical_live_root().to_str().unwrap().to_owned(),
            ExternalSourceContext::derive(LOCAL_PROJECT_CONTEXT),
        )
        .unwrap(),
    );
    let custody = PackageSourceCustody::from_resolved_parts(
        PackageKey::new(
            PackageName::parse("machine_self_call_recursion_compile").unwrap(),
            lineage,
        ),
        BuildDeclarationKind::Application,
        build_consent::source_acquisition::ImmutableSourceResolution::external_local(
            build_consent::source_acquisition::SourceContentDigest::derive(
                snapshot.normalized().content_identity.as_bytes(),
            ),
        ),
        PackageSourceMaterialization::from_local(snapshot.normalized()),
        snapshot.snapshot_root().to_path_buf(),
        PackageSourceNavigation::Root,
        PackageSourceSelectionEvidence::Root,
        LocalSourceLimits::default(),
        DependencyProjections::new(Vec::new().into(), Vec::new().into()),
    );
    let step = begin_source_closure::<String>(
        PackageRootSourceRequest::ExternalLocal {
            requested_root: preparation.canonical_root.clone(),
            source_context: ExternalSourceContext::derive(LOCAL_PROJECT_CONTEXT),
        },
        custody,
        Default::default(),
    )
    .unwrap();
    match step {
        SourceClosureStep::Complete(closure) => closure,
        SourceClosureStep::Request(_) => panic!("empty ledger requested source"),
    }
}

#[test]
fn beginning_preparation_does_not_project_dynamic_declarations() {
    let temporary = project("tests/fixtures/build/pass/executed_dependency_source_join_exit");
    let pending = begin(temporary.path());
    let acquired = pending.acquire_root().unwrap();
    assert_eq!(
        acquired.source_capture().canonical_live_root(),
        temporary.path().canonicalize().unwrap()
    );
    assert!(pending.accepted.is_none());
    assert!(pending.transaction.is_none());
}

#[test]
fn a_standalone_input_can_reuse_its_build_workspace() {
    let temporary = TemporaryDirectory::create("repeated-standalone", false).unwrap();
    let root = temporary.path();
    std::fs::write(root.join("main.omg"), "machine main() {}").unwrap();
    std::fs::create_dir_all(root.join("build/package-manager")).unwrap();

    for _ in 0..2 {
        begin(root).require_unlocked_anonymous().unwrap();
    }
    let pending = begin(root);
    std::fs::write(root.join("build.omg"), "machine build() {}").unwrap();
    assert!(matches!(
        pending.require_unlocked_anonymous(),
        Err(PrepareLocalProjectError::Publication(
            PackagePublicationError::ConcurrentEdit { file: "build.omg" }
        ))
    ));
}

#[test]
fn an_accepted_lock_still_requires_its_project_declaration() {
    let temporary = TemporaryDirectory::create("standalone-with-lock", false).unwrap();
    let root = temporary.path();
    std::fs::write(root.join("main.omg"), "machine main() {}").unwrap();
    std::fs::write(root.join("omega.lock"), b"unread without its Build").unwrap();
    let result = begin_local_project_preparation_in_storage(
        &root.join("main.omg"),
        &[TargetProfile::host_if_supported().unwrap()],
        true,
        |_| panic!("an orphaned lock must be refused before source acquisition"),
    );
    assert!(matches!(
        result,
        Err(PrepareLocalProjectError::Publication(_))
    ));
}

#[test]
fn completion_keeps_the_declared_source_identity() {
    let temporary = project("tests/fixtures/calls/pass/machine_self_call_recursion_compile");
    let pending = begin(temporary.path());
    let graph = source_graph(&pending);
    let snapshot_entry = graph
        .source_root(graph.graph().root())
        .unwrap()
        .join("main.omg");
    let prepared = pending.complete(graph).unwrap();
    assert_eq!(prepared.entry_path(), snapshot_entry);
    assert_eq!(
        prepared.source_closure.graph().root().name().as_str(),
        "machine_self_call_recursion_compile"
    );
    let profile = TargetProfile::host_if_supported().unwrap();
    assert!(prepared.accepted_deployment(profile).unwrap().is_none());
    let other = *TargetProfile::ALL
        .iter()
        .find(|candidate| **candidate != profile)
        .unwrap();
    assert!(prepared.accepted_deployment(other).is_err());
}

#[test]
fn invalid_deployment_policy_leaves_the_other_requested_target_available() {
    let temporary = project("tests/fixtures/calls/pass/machine_self_call_recursion_compile");
    let mut pending = begin(temporary.path());
    let valid = pending.targets[0].profile;
    let refused = *TargetProfile::ALL
        .iter()
        .find(|&&profile| profile != valid)
        .unwrap();
    pending.targets.insert(
        0,
        PreparedProjectTarget {
            profile: refused,
            accepted: Err(PrepareLocalProjectError::Locked(
                "no accepted section".into(),
            )),
        },
    );
    assert_eq!(
        pending
            .requested_target_errors()
            .map(|row| row.0)
            .collect::<Vec<_>>(),
        [refused]
    );
    let graph = source_graph(&pending);
    let prepared = pending.complete(graph).unwrap();
    assert!(prepared.accepted_deployment(refused).is_err());
    assert!(prepared.accepted_deployment(valid).unwrap().is_none());
}

#[cfg(feature = "legacy-typed-trees")]
#[test]
fn fresh_library_review_includes_an_unreferenced_export_from_its_own_build() {
    use crate::review::{CandidateReview, review_resolved_packages};

    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../source/library");
    package_compilation::toolchain_library::configure(&library).unwrap();
    let project_root = project(
        "source-rust/subsystems/compiler/tests/fixtures/build/pass/acquired_generator_completed_output_set/generator",
    );
    let preparation = begin(project_root.path());
    let root = preparation.acquire_root().unwrap();
    let workspace = TemporaryDirectory::create("fresh-package-review", false).unwrap();
    let mut session = crate::PackageBuildSession::create(workspace.path()).unwrap();
    let project = crate::project::resolve_build_sources(
        &mut session,
        root,
        &mut preparation.source_acquisitions().unwrap(),
        Default::default(),
    )
    .unwrap();
    let closure = project.sources.into_source_closure();
    let profile = TargetProfile::host_if_supported().unwrap();
    let target = closure.for_exact_target(profile);
    let reviews = review_resolved_packages(
        CandidateReview {
            target_closure: &target,
            root_build_snapshot: None,
        },
        &mut session,
        &mut crate::PackageSourceBindings::default(),
        &project.builds,
    )
    .unwrap();
    let product = reviews
        .reviews()
        .iter()
        .find(|row| row.build_handoff().purpose().is_product())
        .unwrap();
    assert_eq!(product.key(), closure.graph().root());
    assert_eq!(product.build_handoff().target(), profile);
    assert_eq!(
        product.build_handoff().source_consumption_commitment(),
        product.source_consumption_commitment()
    );
    assert!(
        product
            .policy()
            .callables()
            .callables()
            .iter()
            .any(|callable| {
                callable.identity().path().split("::").last() == Some("generated_value")
            })
    );
    session.close().unwrap();
}

#[test]
fn a_build_for_an_earlier_capture_cannot_review_new_code_at_the_same_package_path() {
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../source/library");
    package_compilation::toolchain_library::configure(&library).unwrap();
    let root = project(
        "source-rust/subsystems/compiler/tests/fixtures/build/pass/acquired_generator_completed_output_set/generator",
    );
    let workspace = TemporaryDirectory::create("review-source-custody", false).unwrap();
    let capture = |session: &mut crate::PackageBuildSession| {
        let preparation = begin(root.path());
        let source = preparation.acquire_root().unwrap();
        crate::project::resolve_build_sources(
            session,
            source,
            &mut preparation.source_acquisitions().unwrap(),
            Default::default(),
        )
        .unwrap()
    };
    let mut first_session =
        crate::PackageBuildSession::create(&workspace.path().join("first")).unwrap();
    let first = capture(&mut first_session);
    let identity = first
        .sources
        .into_source_closure()
        .graph()
        .root()
        .identity();
    std::fs::write(
        root.path().join("main.omg"),
        "public machine generated_value() -> i32 { 9 }\n",
    )
    .unwrap();
    let mut second_session =
        crate::PackageBuildSession::create(&workspace.path().join("second")).unwrap();
    let second = capture(&mut second_session);
    let inputs = second.sources.compilation_inputs(identity).unwrap();
    let error = first
        .builds
        .product(&inputs, &mut first_session)
        .err()
        .expect("the captured Build must match its Product sources");
    assert!(
        error
            .into_diagnostics()
            .iter()
            .any(|row| row.message.contains("exact acquired sources"))
    );
    first_session.close().unwrap();
    second_session.close().unwrap();
}

#[test]
fn completion_refuses_another_projects_resolved_graph() {
    let first = project("tests/fixtures/calls/pass/machine_self_call_recursion_compile");
    let second = project("tests/fixtures/calls/pass/machine_self_call_recursion_compile");
    let first = begin(first.path());
    let second = begin(second.path());
    let closure = source_graph(&second);
    let error = first
        .complete(closure)
        .err()
        .expect("foreign graph must refuse");
    assert!(matches!(error, PrepareLocalProjectError::SourceJoin(_)));
}

#[test]
fn preparation_retains_transaction_exclusion_and_pair_baseline() {
    for changed_file in ["build.omg", "omega.lock"] {
        let temporary = project("tests/fixtures/calls/pass/machine_self_call_recursion_compile");
        drop(
            PackageFileTransaction::open(temporary.path(), PackagePublicationLimits::default())
                .unwrap(),
        );
        let pending = begin(temporary.path());
        assert!(matches!(
            PackageFileTransaction::open(temporary.path(), PackagePublicationLimits::default()),
            Err(PackagePublicationError::Busy)
        ));
        let closure = source_graph(&pending);
        std::fs::write(
            temporary.path().join(changed_file),
            b"concurrent owner edit",
        )
        .unwrap();
        let error = pending
            .complete(closure)
            .err()
            .expect("changed accepted pair must refuse");
        assert!(matches!(error, PrepareLocalProjectError::Publication(
            PackagePublicationError::ConcurrentEdit { file }
        ) if file == changed_file));
        assert!(
            PackageFileTransaction::open(temporary.path(), PackagePublicationLimits::default())
                .is_ok()
        );
    }
}

#[test]
fn invalid_lock_refuses_before_storage_or_source_acquisition() {
    let temporary = project("tests/fixtures/calls/pass/machine_self_call_recursion_compile");
    std::fs::write(temporary.path().join("omega.lock"), b"not an accepted lock").unwrap();
    let result = begin_local_project_preparation_in_storage(
        &temporary.path().join("main.omg"),
        &[TargetProfile::host_if_supported().unwrap()],
        true,
        |_| panic!("storage must not open before lock recovery succeeds"),
    );
    assert!(matches!(result, Err(PrepareLocalProjectError::Locked(_))));
}

#[test]
fn build_reuse_refuses_both_widening_and_narrowing_the_captured_authority() {
    use build_consent::source_acquisition::{
        SourceCaptureObligation as Obligation, SourceCaptureRequest,
    };
    let temporary = project("tests/fixtures/calls/pass/machine_self_call_recursion_compile");
    std::fs::write(temporary.path().join("other.omg"), "const OTHER: u32 = 1;").unwrap();
    let pending = begin(temporary.path());
    let selected = SourceCaptureRequest::new([
        (b"main.omg".to_vec(), Obligation::Required),
        (b"build.omg".to_vec(), Obligation::Required),
    ])
    .unwrap();
    let wide_selected = SourceCaptureRequest::new([
        (b"main.omg".to_vec(), Obligation::Required),
        (b"build.omg".to_vec(), Obligation::Required),
        (b"other.omg".to_vec(), Obligation::Required),
    ])
    .unwrap();
    let narrow = pending.acquire_selected_root(&selected).unwrap();
    let wide = pending.acquire_selected_root(&wide_selected).unwrap();
    assert!(narrow.same_source(&wide));
    assert!(
        !narrow
            .source_capture()
            .tree()
            .exists(Path::new("other.omg"))
    );
    assert!(wide.source_capture().tree().exists(Path::new("other.omg")));
    for (completed, requested) in [(&wide, &narrow), (&narrow, &wide)] {
        assert_eq!(
            completed.verify_reused_capture(requested).unwrap_err(),
            "reused Build source changed its immutable capture"
        );
    }
    narrow
        .verify_reused_capture(&pending.acquire_selected_root(&selected).unwrap())
        .unwrap();
}

#[test]
fn acquire_root_captures_only_entry_and_transitive_imports_without_scanning_unrelated_siblings() {
    let temporary = TemporaryDirectory::create("import-driven-capture", false).unwrap();
    std::fs::create_dir_all(temporary.path().join("src")).unwrap();
    std::fs::write(
        temporary.path().join("build.omg"),
        "use src/helper.omg;\nmachine build(builder: @mutable BuildPlan) {\n    builder.product = BuildProduct::Package { name: \"scoped\" };\n}\n",
    )
    .unwrap();
    std::fs::write(
        temporary.path().join("src/helper.omg"),
        "public const X: u32 = 1;\n",
    )
    .unwrap();
    std::fs::write(
        temporary.path().join("unreferenced.omg"),
        "const IGNORED: u32 = 2;\n",
    )
    .unwrap();
    let unrelated = temporary.path().join("vendor_noise");
    std::fs::create_dir_all(&unrelated).unwrap();
    std::fs::write(unrelated.join("secret.txt"), "must never be scanned").unwrap();

    let pending = begin_local_project_preparation(
        &temporary.path().join("build.omg"),
        &[TargetProfile::host_if_supported().unwrap()],
        true,
    )
    .unwrap();
    let acquired = pending.acquire_root().unwrap();
    let tree = acquired.source_capture().tree();
    assert!(tree.exists(Path::new("build.omg")));
    assert!(tree.exists(Path::new("src/helper.omg")));
    assert!(!tree.exists(Path::new("unreferenced.omg")));
    assert!(!tree.exists(Path::new("vendor_noise/secret.txt")));
}

#[test]
fn staged_build_edit_matches_import_scoped_root_capture_with_nested_dependency() {
    use crate::declarations::dependencies::edit::BuildFileReplacement;
    use crate::dependencies::{LOCAL_PROJECT_CONTEXT, stage_build_dependency_edit};
    use crate::resolution::source::AcquiredBuildSource;
    use build_consent::source_acquisition::{
        ExternalSourceContext, LocalSourceLimits, PrimaryGitChoices, SourceResolver,
    };

    let temporary = TemporaryDirectory::create("staged-scoped-capture", false).unwrap();
    let project_root = temporary.path().join("app");
    let nested_dep = project_root.join("dep");
    std::fs::create_dir_all(&nested_dep).unwrap();
    let build_source = "use main.omg as app;\nmachine build(builder: @mutable BuildPlan) {\n    builder.product = BuildProduct::Application { name: \"consumer\" };\n}\n";
    std::fs::write(project_root.join("build.omg"), build_source).unwrap();
    std::fs::write(project_root.join("main.omg"), "public machine main() {}\n").unwrap();
    std::fs::write(
        nested_dep.join("build.omg"),
        "machine build(builder: @mutable BuildPlan) {\n    builder.product = BuildProduct::Package { name: \"marker\" };\n}\n",
    )
    .unwrap();
    std::fs::write(
        nested_dep.join("main.omg"),
        "public machine value() -> i32 { 65 }\n",
    )
    .unwrap();

    let resolver = SourceResolver::for_current_user(PrimaryGitChoices::default()).unwrap();
    let replacement = BuildFileReplacement::from_sources(
        project_root.join("build.omg"),
        build_source,
        build_source.to_owned(),
    );
    let staged =
        stage_build_dependency_edit(&replacement, &resolver, LocalSourceLimits::default(), None)
            .unwrap();
    let staged_acquired = AcquiredBuildSource::capture_staged(
        &staged,
        ExternalSourceContext::derive(LOCAL_PROJECT_CONTEXT),
    )
    .unwrap();
    let pending = begin_local_project_preparation(
        &project_root.join("build.omg"),
        &[TargetProfile::host_if_supported().unwrap()],
        true,
    )
    .unwrap();
    let acquired = pending.acquire_root().unwrap();

    assert!(
        staged_acquired.same_source(&acquired),
        "packages update staging and ordinary check capture must agree when a nested dependency exists"
    );
    assert_eq!(
        staged_acquired.source_capture().tree(),
        acquired.source_capture().tree(),
    );
    assert!(
        !staged_acquired
            .source_capture()
            .tree()
            .exists(Path::new("dep/main.omg"))
    );
}

#[test]
fn build_reuse_preserves_optional_request_authority_even_with_equal_captured_bytes() {
    use build_consent::source_acquisition::{
        SourceCaptureObligation as Obligation, SourceCaptureRequest,
    };
    let temporary = project("tests/fixtures/calls/pass/machine_self_call_recursion_compile");
    let pending = begin(temporary.path());
    let required = [
        (b"main.omg".to_vec(), Obligation::Required),
        (b"build.omg".to_vec(), Obligation::Required),
    ];
    let selected = SourceCaptureRequest::new(required.clone()).unwrap();
    let with_optional = SourceCaptureRequest::new(
        required
            .into_iter()
            .chain([(b"absent.omg".to_vec(), Obligation::Optional)]),
    )
    .unwrap();
    let narrow = pending.acquire_selected_root(&selected).unwrap();
    let optional = pending.acquire_selected_root(&with_optional).unwrap();
    assert!(narrow.same_source(&optional));
    assert_eq!(
        narrow.source_capture().tree(),
        optional.source_capture().tree()
    );
    for (completed, requested) in [(&narrow, &optional), (&optional, &narrow)] {
        assert!(completed.verify_reused_capture(requested).is_err());
    }
}

#[test]
fn selected_project_preparation_requires_its_actual_compilation_entry() {
    use build_consent::source_acquisition::{
        SourceCaptureObligation as Obligation, SourceCaptureRequest,
    };
    let temporary = project("tests/fixtures/calls/pass/machine_self_call_recursion_compile");
    let pending = begin(temporary.path());
    let only_build =
        SourceCaptureRequest::new([(b"build.omg".to_vec(), Obligation::Required)]).unwrap();
    let error = pending.acquire_selected_root(&only_build).err().unwrap();
    assert!(error.to_string().contains("required compilation source"));
}

#[test]
fn package_candidate_reacquisition_keeps_the_staged_selection_and_live_lineage() {
    use crate::declarations::dependencies::edit::BuildFileReplacement;
    use build_consent::source_acquisition::{
        SourceCaptureObligation as Obligation, SourceCaptureRequest,
    };
    let temporary = project("tests/fixtures/calls/pass/machine_self_call_recursion_compile");
    std::fs::write(
        temporary.path().join("unselected.omg"),
        "const OTHER: u32 = 1;",
    )
    .unwrap();
    let selected = SourceCaptureRequest::new([
        (b"main.omg".to_vec(), Obligation::Required),
        (b"build.omg".to_vec(), Obligation::Required),
        (b"absent.omg".to_vec(), Obligation::Optional),
    ])
    .unwrap();
    let original = begin(temporary.path())
        .acquire_selected_root(&selected)
        .unwrap();
    let before = std::fs::read_to_string(temporary.path().join("build.omg")).unwrap();
    let replacement = BuildFileReplacement::from_sources(
        temporary.path().join("build.omg"),
        &before,
        before.clone(),
    );
    let storage = SourceResolver::for_current_user(PrimaryGitChoices::default()).unwrap();
    let staged = crate::dependencies::stage_build_dependency_edit(
        &replacement,
        &storage,
        LocalSourceLimits::default(),
        Some(&selected),
    )
    .unwrap();
    let candidate = AcquiredBuildSource::capture_staged(
        &staged,
        ExternalSourceContext::derive(LOCAL_PROJECT_CONTEXT),
    )
    .unwrap();
    assert!(candidate.same_source(&original));
    assert_eq!(
        candidate.source_capture().tree(),
        original.source_capture().tree()
    );
    assert_eq!(
        candidate.source_capture().selection_identity(),
        original.source_capture().selection_identity()
    );
    assert!(
        !candidate
            .source_capture()
            .tree()
            .exists(Path::new("unselected.omg"))
    );
    assert_eq!(
        candidate.source_capture().normalized().content_identity,
        staged.normalized().content_identity
    );
}

#[test]
fn named_file_capture_needs_only_the_entry_and_inspection_needs_the_package_build() {
    use crate::review::{PackageInspectionOptions, PackageInspectionTransaction};
    use build_consent::source_acquisition::{
        SourceCaptureObligation as Obligation, SourceCaptureRequest,
    };
    let temporary = project("tests/fixtures/calls/pass/machine_self_call_recursion_compile");
    let only_main =
        SourceCaptureRequest::new([(b"main.omg".to_vec(), Obligation::Required)]).unwrap();
    let pending = begin(temporary.path());
    let selected = pending.acquire_selected_root(&only_main).unwrap();
    assert!(
        !selected
            .source_capture()
            .tree()
            .exists(Path::new("build.omg"))
    );
    drop(pending);
    let inspection = PackageInspectionTransaction::open(PackageInspectionOptions {
        programs: Default::default(),
        network: Default::default(),
        project_root: temporary.path().to_path_buf(),
        targets: vec![TargetProfile::host_if_supported().unwrap()],
        details: false,
        offline: true,
        build_inputs: Some(only_main),
    })
    .unwrap();
    let prepared = inspection.prepare(None).unwrap();
    let error = prepared.acquire_root().err().unwrap().to_string();
    assert!(
        error.contains("required compilation source") && error.contains("build.omg"),
        "{error}"
    );
}

#[cfg(feature = "legacy-typed-trees")]
#[test]
fn supplied_build_library_review_retains_handoff_sources_while_checking_complete_package() {
    use crate::declarations::DependencyPurpose;
    use crate::review::{CandidateReview, review_resolved_packages};
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../source/library");
    package_compilation::toolchain_library::configure(&library).unwrap();
    let scratch = TemporaryDirectory::create("supplied-build-library-review", false).unwrap();
    let lib_dir = scratch.path().join("lib");
    let app_dir = scratch.path().join("app");
    std::fs::create_dir(&lib_dir).unwrap();
    std::fs::create_dir(&app_dir).unwrap();
    std::fs::write(
        lib_dir.join("build.omg"),
        "machine build(builder: @mutable BuildPlan) {\n    builder.product = BuildProduct::Package { name: \"lib\" };\n}\n",
    )
    .unwrap();
    std::fs::write(
        lib_dir.join("used.omg"),
        "public machine answer() -> i32 { 42 }\n",
    )
    .unwrap();
    std::fs::write(
        lib_dir.join("unused.omg"),
        "public machine extra_unused() -> i32 { 7 }\n",
    )
    .unwrap();
    std::fs::write(
        app_dir.join("build.omg"),
        r#"use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    let lib: DependencyDescription = |dependency|::from_source(Source::Path { location: "../lib" });
    _ = |dependency|::add(builder, lib);
    builder.product = BuildProduct::InterpretedBuild { entry: "product.omg" };
}
"#,
    )
    .unwrap();
    std::fs::write(
        app_dir.join("product.omg"),
        r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {lib}/used.omg as lib_used;
machine build(builder: @mutable BuildPlan) {
    let _check: i32 = |lib_used|::answer();
    let lib: DependencyDescription = |dependency|::from_source(Source::Path { location: "../lib" });
    _ = |dependency|::add(builder, lib);
    builder.product = BuildProduct::Application { name: "app" };
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
"#,
    )
    .unwrap();
    std::fs::write(
        app_dir.join("main.omg"),
        "use {lib}/used.omg as lib_used;\npublic machine main() {\n    let _value: i32 = |lib_used|::answer();\n}\n",
    )
    .unwrap();

    let profile = TargetProfile::host_if_supported().unwrap();
    let workspace = TemporaryDirectory::create("supplied-build-library-session", false).unwrap();
    let mut session = crate::PackageBuildSession::create(&workspace.path().join("pass")).unwrap();
    let preparation = begin(&app_dir);
    let root = preparation.acquire_root().unwrap();
    let resolved = crate::project::resolve_build_sources(
        &mut session,
        root,
        &mut preparation.source_acquisitions().unwrap(),
        Default::default(),
    )
    .unwrap();
    let closure = resolved.sources.into_source_closure();
    let target = closure.for_exact_target(profile);
    let reviews = review_resolved_packages(
        CandidateReview {
            target_closure: &target,
            root_build_snapshot: None,
        },
        &mut session,
        &mut crate::PackageSourceBindings::default(),
        &resolved.builds,
    )
    .unwrap();

    let lib_build = reviews
        .reviews()
        .iter()
        .find(|row| {
            row.key().name().as_str() == "lib"
                && row.build_handoff().purpose() == DependencyPurpose::Build
        })
        .expect("lib Build review");
    assert!(
        lib_build
            .policy()
            .callables()
            .callables()
            .iter()
            .any(|callable| callable.identity().path().ends_with("::extra_unused")),
        "full-package review of the supplied Build library must still inspect unimported modules"
    );
    assert_ne!(
        lib_build.source_consumption_commitment(),
        lib_build.handoff_source_consumption_commitment(),
        "full-package commitment covers unimported modules while Build handoff retains only Build-consumed sources"
    );
    assert_eq!(
        lib_build.build_handoff().source_consumption_commitment(),
        lib_build.handoff_source_consumption_commitment()
    );

    let lib_product = reviews
        .reviews()
        .iter()
        .find(|row| {
            row.key().name().as_str() == "lib"
                && row.build_handoff().purpose() == DependencyPurpose::Product
        })
        .expect("lib Product review");
    assert_eq!(
        lib_product.build_handoff().source_consumption_commitment(),
        lib_product.source_consumption_commitment(),
        "Product handoff must retain the complete reviewed source commitment for carried types"
    );

    let app_product = reviews
        .reviews()
        .iter()
        .find(|row| {
            row.key().name().as_str() == "app"
                && row.build_handoff().purpose() == DependencyPurpose::Product
        })
        .expect("app Product review");
    assert!(
        app_product
            .policy()
            .callables()
            .callables()
            .iter()
            .any(|callable| callable.identity().path().ends_with("::main"))
    );

    // Negative control 1: supplying a Build handoff with a mismatched source-consumption
    // commitment (e.g., substituting the full-package commitment) must still be refused.
    let scope = crate::resolution::PackageCompilationScope::new(&closure, closure.graph().root());
    let app_inputs = scope
        .compilation_inputs_reusing(&mut None)
        .unwrap()
        .with_compilation_purpose(DependencyPurpose::Product)
        .unwrap();
    let forged_build_handoff = package_compilation::PackageBuildHandoff::from_checked(
        lib_build.build_handoff().package(),
        DependencyPurpose::Build,
        lib_build.build_handoff().target(),
        lib_build.build_handoff().build_execution_profile(),
        lib_build.build_handoff().dependency_closure().clone(),
        lib_build.source_consumption_commitment(),
        lib_build.build_handoff().sources().to_vec(),
    );
    let tampered_inputs = app_inputs
        .with_complete_dependency_build_handoffs(vec![
            forged_build_handoff,
            lib_product.build_handoff().clone(),
        ])
        .unwrap();
    let error = resolved
        .builds
        .product(&tampered_inputs, &mut session)
        .err()
        .expect("mismatched Build-library handoff commitment must be refused");
    assert!(
        error
            .into_diagnostics()
            .iter()
            .any(|row| row.message.contains("handoff of a supplied Build library")),
        "validate_handoff must still reject a tampered Build-library handoff"
    );
    session.close().unwrap();

    // Negative control 2: an invalid declaration in an unimported module of the supplied
    // Build library must still fail full-package review.
    std::fs::write(
        lib_dir.join("unused.omg"),
        "public machine extra_unused() -> i32 { true }\n",
    )
    .unwrap();
    let mut bad_session =
        crate::PackageBuildSession::create(&workspace.path().join("fail")).unwrap();
    let bad_preparation = begin(&app_dir);
    let bad_root = bad_preparation.acquire_root().unwrap();
    let bad_resolved = crate::project::resolve_build_sources(
        &mut bad_session,
        bad_root,
        &mut bad_preparation.source_acquisitions().unwrap(),
        Default::default(),
    )
    .unwrap();
    let bad_closure = bad_resolved.sources.into_source_closure();
    let bad_target = bad_closure.for_exact_target(profile);
    let bad_review = review_resolved_packages(
        CandidateReview {
            target_closure: &bad_target,
            root_build_snapshot: None,
        },
        &mut bad_session,
        &mut crate::PackageSourceBindings::default(),
        &bad_resolved.builds,
    );
    assert!(
        bad_review.is_err(),
        "full-package review must still refuse an invalid declaration in an unimported module"
    );
    bad_session.close().unwrap();
}
