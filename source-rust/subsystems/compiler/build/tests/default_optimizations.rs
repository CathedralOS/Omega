// Integration test verifying default-ON optimization selection and opt-out APIs (`disable`, `disable_all`, idempotent `enable`).
#[path = "../../../../../tests/support/fixture_repository.rs"]
mod fixture_repository;

use package_compilation::optimization_requests::OptimizationSelections;
use platform_custody::temporary_directory::TemporaryDirectory;
use target::TargetProfile;

#[test]
fn build_plan_optimizations_default_on_and_support_disable_disable_all_and_enable() {
    package_compilation::toolchain_library::configure(
        &fixture_repository::root().join("source/library"),
    )
    .unwrap();

    let evaluate_optimizations = |label: &str, build_source: Option<&str>| {
        let project = TemporaryDirectory::create(label, false).unwrap();
        let main = project.path().join("main.omg");
        std::fs::write(&main, "machine main() {}").unwrap();
        let root = if let Some(source) = build_source {
            let build_path = project.path().join("build.omg");
            std::fs::write(&build_path, source).unwrap();
            build_path
        } else {
            main
        };
        let targets = [TargetProfile::LinuxX64];
        let planned = package_manager::project::open_product(
            &root,
            TargetProfile::LinuxX64,
            true,
            &project.path().join("build"),
            None,
        )
        .unwrap();
        let stage = planned.product_stage(&targets).unwrap();
        stage.optimizations().clone()
    };

    let has_rule = |selections: &OptimizationSelections, name: &str| {
        selections
            .as_slice()
            .iter()
            .any(|optimization| optimization.build_case_name() == name)
    };

    let default_suite = OptimizationSelections::default_enabled();

    // 1. Implicit default Build (no build.omg) has the proven default-ON suite enabled and IPRA disabled.
    let implicit_default = evaluate_optimizations("opt-implicit-default", None);
    assert_eq!(implicit_default, default_suite);
    assert!(!has_rule(
        &implicit_default,
        "InterproceduralRegisterAllocation"
    ));

    // 2. Empty build.omg has the exact same default-ON suite enabled and IPRA disabled.
    let authored_default = evaluate_optimizations(
        "opt-authored-default",
        Some(
            "machine build(builder: @mutable BuildPlan) {\n\
             builder.product = BuildProduct::Application { name: \"app\" };\n\
             }\n",
        ),
    );
    assert_eq!(authored_default, default_suite);
    assert!(!has_rule(
        &authored_default,
        "InterproceduralRegisterAllocation"
    ));

    // 3. Optimizations::disable turns off one pass; Optimizations::enable on a default-ON pass is idempotent.
    let disabled_one = evaluate_optimizations(
        "opt-disable-one",
        Some(
            "machine build(builder: @mutable BuildPlan) {\n\
             builder.product = BuildProduct::Application { name: \"app\" };\n\
             Optimizations::disable(@mutable builder.optimizations, Optimization::ControlFlowCleanup);\n\
             Optimizations::enable(@mutable builder.optimizations, Optimization::CopyPropagation);\n\
             }\n",
        ),
    );
    assert!(!has_rule(&disabled_one, "ControlFlowCleanup"));
    assert!(has_rule(&disabled_one, "CopyPropagation"));
    assert_eq!(
        disabled_one.as_slice().len(),
        default_suite.as_slice().len() - 1
    );

    // 4. Optimizations::disable_all clears all passes, and subsequent Optimizations::enable re-enables one.
    let disabled_all = evaluate_optimizations(
        "opt-disable-all",
        Some(
            "machine build(builder: @mutable BuildPlan) {\n\
             builder.product = BuildProduct::Application { name: \"app\" };\n\
             Optimizations::disable_all(@mutable builder.optimizations);\n\
             }\n",
        ),
    );
    assert!(disabled_all.is_empty());

    let disable_all_then_enable = evaluate_optimizations(
        "opt-disable-all-then-enable",
        Some(
            "machine build(builder: @mutable BuildPlan) {\n\
             builder.product = BuildProduct::Application { name: \"app\" };\n\
             Optimizations::disable_all(@mutable builder.optimizations);\n\
             Optimizations::enable(@mutable builder.optimizations, Optimization::CopyPropagation);\n\
             }\n",
        ),
    );
    assert_eq!(disable_all_then_enable.as_slice().len(), 1);
    assert!(has_rule(&disable_all_then_enable, "CopyPropagation"));
}
