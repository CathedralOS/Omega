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
    )
    .unwrap();
    let mut returned = interpret(stage, &mut ()).unwrap();
    let declared = acquired.declare_build(returned.returned()).unwrap();
    let subject = declared.identity();
    let ExecutedSourceResolution::Complete(graph) = declared.resolve().unwrap() else {
        panic!("fixture declares no dependencies");
    };
    let inputs = graph
        .join_source_result(subject, &mut returned.source_result().unwrap())
        .unwrap();
    (returned, inputs)
}

fn open_unchecked_project(entry: &std::path::Path, dependency_activation: bool) -> PlannedProduct {
    let (returned, inputs) = return_build(entry, dependency_activation);
    recheck::complete_unchecked(returned, &inputs)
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
use {omega}/language/core/math/units.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "dep_pkg" };
    let _f: |formats|::FloatFormat = |formats|::FloatFormat::BINARY32;
    let _u: |units|::Unit = |units|::Units::METER;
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

    // A package Build checks every declaration in its entry file, even if
    // dependency activation only typed the entry.
    let mut with_invalid = std::fs::read_to_string(&entry).unwrap();
    with_invalid.push_str("machine unused_invalid() { let bad: u8 = true; }\n");
    std::fs::write(&entry, with_invalid).unwrap();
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
        messages.contains("unused_invalid")
            && messages.contains("`bool`")
            && messages.contains("`u8`"),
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
const BUILD_LIMIT: u64 = limit();
const OTHER_VALUE: u64 = 9u64;
machine limit() -> u64 { 4u64 }
machine build(builder: @mutable BuildPlan) {
    let total: u64 = BUILD_LIMIT + OTHER_VALUE;
    let matches: bool = total == 13u64;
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
