// Integration tests verifying Build-scope recheck settlement, Product-source
// exclusion, and rejoined constant validation against package-manager inputs.

use package_compilation::{BuildExecutionInputs, PackageCompilationInputs};
use package_manager::operations::begin_local_project_preparation;
use package_manager::resolution::source::ExecutedSourceResolution;
use project_build::build_execution::BuildSubjectValidation;
use project_build::build_recheck_test_support as recheck;
use project_build::{
    DependencyCheck, PlannedProduct, PlanningRequest, PlanningSources, ReturnedPlanningStage,
    interpret, prepare,
};
use target::TargetProfile;

fn configure_library() {
    static CONFIGURED: std::sync::OnceLock<()> = std::sync::OnceLock::new();
    CONFIGURED.get_or_init(|| {
        package_compilation::toolchain_library::configure(
            &std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../../source/library"),
        )
        .unwrap()
    });
}

fn return_build(
    entry: &std::path::Path,
    dependency_activation: bool,
) -> (ReturnedPlanningStage, PackageCompilationInputs) {
    try_return_build(entry, dependency_activation).unwrap()
}

fn try_return_build(
    entry: &std::path::Path,
    dependency_activation: bool,
) -> Result<
    (ReturnedPlanningStage, PackageCompilationInputs),
    project_build::build_execution::CompileFailure,
> {
    configure_library();
    let target = TargetProfile::LinuxX64;
    let project = begin_local_project_preparation(entry, &[target], true).unwrap();
    let acquired = project.acquire_root().unwrap();
    let stage = prepare(
        PlanningRequest {
            root: &acquired.entry_path(),
            sources: PlanningSources::Captured(acquired.source_capture()),
            execution: BuildExecutionInputs {
                dependency_activation,
                ..Default::default()
            },
            artifact_only: false,
        },
        Default::default(),
        Default::default(),
    )?;
    let mut returned = interpret(stage, &mut ()).unwrap();
    let declared = acquired.declare_build(returned.returned()).unwrap();
    let subject = declared.identity();
    let ExecutedSourceResolution::Complete(graph) = declared.resolve().unwrap() else {
        panic!("fixture declares no dependencies");
    };
    let inputs = graph
        .join_source_result(subject, &mut returned.source_result().unwrap())
        .unwrap();
    Ok((returned, inputs))
}

fn open_unchecked_project(entry: &std::path::Path, dependency_activation: bool) -> PlannedProduct {
    let (returned, inputs) = return_build(entry, dependency_activation);
    recheck::complete_unchecked(returned, &inputs)
}

#[test]
fn dependency_test_groups_keep_the_build_observation_without_exporting_declarations() {
    let temp = platform_custody::temporary_directory::TemporaryDirectory::create(
        "dependency-test-handoff",
        false,
    )
    .unwrap();
    let root = temp.path();
    std::fs::write(
        root.join("checks.omg"),
        "public trait Checks { machine run(); }",
    )
    .unwrap();
    let entry = root.join("build.omg");
    std::fs::write(
        &entry,
        r#"use checks.omg as checks;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "dep_pkg" };
    _ = builder.tests.group::<|checks|::Checks::run>();
}
"#,
    )
    .unwrap();
    let (returned, inputs) = return_build(&entry, true);
    let dependency = returned.settle_dependency(inputs.clone()).unwrap();
    let pending = dependency
        .open_pending_for_handoff_isolated(inputs.clone())
        .unwrap();
    let handoff = pending.build_handoff(TargetProfile::LinuxX64).unwrap();
    let product = pending.settle().unwrap();
    let build = &product.evaluated().configuration;
    assert_eq!(build.product_selection_requests.len(), 1);
    assert!(
        !product.source().parsed.files.selected_files().any(|file| {
            file.dependency_scope == source_provenance::DependencyScope::Product
                && file.path.ends_with("checks.omg")
        }),
        "dependency handoff must not seed package-local test files into Product scope"
    );
    assert_eq!(
        handoff.selection_observation(),
        Some(
            build
                .observation_summary
                .as_ref()
                .unwrap()
                .identity()
                .digest()
        )
    );
    assert!(handoff.provider_selections().is_empty());
    assert!(handoff.native_declarations().is_empty());
    assert!(handoff.deferred_services().is_empty());

    // Twin: full package open still includes package-local test files in Product
    // scope while deriving the exact same dependency handoff commitment.
    let (full_returned, full_inputs) = return_build(&entry, true);
    let full_product = full_returned
        .settle_dependency(full_inputs.clone())
        .unwrap()
        .open_pending(full_inputs, DependencyCheck::DemandedClosure)
        .unwrap()
        .settle()
        .unwrap();
    assert!(
        full_product
            .source()
            .parsed
            .files
            .selected_files()
            .any(|file| {
                file.dependency_scope == source_provenance::DependencyScope::Product
                    && file.path.ends_with("checks.omg")
            }),
        "full package open must retain package-local test files in Product scope"
    );
    let full_handoff = full_product.build_handoff(TargetProfile::LinuxX64).unwrap();
    assert_eq!(
        full_handoff.source_consumption_commitment(),
        handoff.source_consumption_commitment(),
        "narrow dependency handoff and full package open must commit to identical handoff sources"
    );
}

#[test]
fn entry_only_build_reading_only_toolchain_constants_owes_no_recheck() {
    let temp = platform_custody::temporary_directory::TemporaryDirectory::create(
        "recheck-entry-only-toolchain-consts",
        false,
    )
    .unwrap();
    let root = temp.path();
    std::fs::write(root.join("main.omg"), "public machine ping() {}").unwrap();
    let entry = root.join("build.omg");
    std::fs::write(
        &entry,
        r#"use {omega}/language/core/float/float_format.omg as formats;
use {omega}/language/core/cryptography/sha3.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "dep_pkg" };
    let _f: |formats|::FloatFormat = |formats|::FloatFormat::BINARY32;
    let _length: u64 = |sha3|::SHA3_256_DIGEST_LEN;
    let _t: BuildTarget = linux_x86_64;
}
"#,
    )
    .unwrap();
    let product = open_unchecked_project(&entry, true);
    assert_eq!(
        recheck::subject_validation(&product),
        BuildSubjectValidation::EntryOnly
    );
    assert_eq!(
        recheck::constants_read_len(&product),
        0,
        "immutable toolchain literals should not force recheck: {}",
        recheck::constants_read_debug(&product)
    );
    assert!(recheck::owed_recheck(&product).is_none());
}

#[test]
fn build_scope_recheck_excludes_product_and_rejects_invalid_subject() {
    let temp = platform_custody::temporary_directory::TemporaryDirectory::create(
        "recheck-build-scope-subject",
        false,
    )
    .unwrap();
    let root = temp.path();
    let main = root.join("main.omg");
    let helper = root.join("helper.omg");
    let entry = root.join("build.omg");
    std::fs::write(&main, "public machine main() {}").unwrap();
    std::fs::write(
        &helper,
        "public machine configure(builder: @mutable BuildPlan) {\n    builder.product = BuildProduct::Application { name: \"scoped_app\" };\n}\n",
    )
    .unwrap();
    std::fs::write(
        &entry,
        r#"use helper.omg as helper;
use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    |helper|::configure(builder);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}
"#,
    )
    .unwrap();

    let product = open_unchecked_project(&entry, false);
    assert_eq!(
        recheck::subject_validation(&product),
        BuildSubjectValidation::NeedsOwnerCheck
    );
    assert!(
        recheck::has_product_scope_files(&product),
        "Product assembly includes Product sources"
    );
    let (owed, token) = recheck::owed_recheck(&product).expect("provisional owner owes recheck");
    assert!(
        !owed.has_product_scope_files(),
        "BuildRecheck must exclude all Product-scope sources"
    );
    assert!(owed.contains_path(&entry));
    let checked = owed.run();
    let settled = recheck::settle_recheck(product, token, checked).unwrap();
    assert_eq!(
        recheck::subject_validation(&settled),
        BuildSubjectValidation::Checked
    );

    // Side-table typing rejects scalar mismatches even in unused bodies.
    let source = std::fs::read_to_string(&entry).unwrap();
    std::fs::write(
        &entry,
        format!("{source}machine unused_invalid() {{ let bad: u8 = true; }}\n"),
    )
    .unwrap();
    let Err(failure) = try_return_build(&entry, true) else {
        panic!("dependency preparation accepted an invalid scalar binding");
    };
    let messages = diagnostics::join_messages(&failure.into_diagnostics());
    assert!(
        messages.contains("unused_invalid")
            && messages.contains("`bool`")
            && messages.contains("`u8`"),
        "{messages}"
    );

    // An unproved arithmetic operation is well typed but still owes a whole-package check.
    let mut with_unproved = source;
    with_unproved.push_str("machine unused_invalid(value: u64) -> u64 { value + 1u64 }\n");
    std::fs::write(&entry, with_unproved).unwrap();
    let (returned, inputs) = return_build(&entry, true);
    let dependency = returned.settle_dependency(inputs.clone()).unwrap();
    let demanded = dependency.open_product(inputs.clone()).unwrap();
    assert_eq!(
        recheck::subject_validation(&demanded),
        BuildSubjectValidation::EntryOnly
    );
    // Opening the same settled dependency for full-package admission must
    // still check the unused declaration once the entry snapshot is gone.
    let Err(failure) = dependency
        .open_pending(inputs, DependencyCheck::FullPackage)
        .unwrap()
        .settle()
    else {
        panic!("full-package recheck must reject the invalid Build subject");
    };
    let messages = diagnostics::join_messages(&failure.into_diagnostics());
    assert!(
        messages.contains("unused_invalid") && messages.contains("may overflow `u64`"),
        "{messages}"
    );
}

#[test]
fn build_scope_recheck_catches_rejoined_constant_mismatch() {
    let temp = platform_custody::temporary_directory::TemporaryDirectory::create(
        "recheck-constant-mismatch",
        false,
    )
    .unwrap();
    let root = temp.path();
    std::fs::write(root.join("main.omg"), "public machine main() {}").unwrap();
    let entry = root.join("build.omg");
    std::fs::write(
        &entry,
        r#"use main.omg as app;
const BUILD_LIMIT: u64 = 4u64;
const OTHER_VALUE: u64 = 9u64;
machine build(builder: @mutable BuildPlan) {
    let matches: bool8 = BUILD_LIMIT == 4u64 && OTHER_VALUE == 9u64;
    transition matches {
        true -> named(builder),
        false -> wrong(builder),
    }
    machine named(builder: @mutable BuildPlan) {
        builder.product = BuildProduct::Application { name: "const_app" };
        Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    }
    machine wrong(builder: @mutable BuildPlan) {
        builder.product = BuildProduct::Application { name: "other_app" };
    }
}
"#,
    )
    .unwrap();

    let product = open_unchecked_project(&entry, true);
    assert_eq!(
        recheck::subject_validation(&product),
        BuildSubjectValidation::EntryOnly
    );
    assert_eq!(recheck::constants_read_len(&product), 2);

    let (owed, _) = recheck::owed_recheck(&product).expect("user Build constants owe recheck");
    assert!(
        !owed.has_product_scope_files(),
        "BuildRecheck must exclude Product-scope sources"
    );
    owed.run()
        .into_result()
        .expect("matching Build constants settle cleanly");

    let mut mismatched = open_unchecked_project(&entry, true);
    recheck::swap_first_constant_value_with_second(&mut mismatched);
    let (owed, _) =
        recheck::owed_recheck(&mismatched).expect("mismatched Build constant owes recheck");
    let failure = owed
        .run()
        .into_result()
        .expect_err("Build-scope-only BuildRecheck must catch rejoined constant mismatch");
    let messages = diagnostics::join_messages(&failure.into_diagnostics());
    assert!(
        messages.contains("retyped Build constant demand or value differs"),
        "{messages}"
    );
}
