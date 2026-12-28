// Verifies validation-subject boundaries under `omega --check` and `Build::validate`, ensuring subject packages check all own declarations while dependencies check only reached or explicitly validated items (`wiki/spec/build/validation_subjects.md`).

use super::project;

use std::path::{Path, PathBuf};

#[test]
fn declaration_inventory_checks_without_installing_a_program_entry() {
    let source = "public data Item { value: u64; }";
    let case = project::stage("declaration-inventory", &[("main.omg", source)]);
    let root = case.path();
    let checked = project::omega(root, &["--check", "main.omg"]);
    assert!(checked.status.success(), "{checked:?}");
    let run = project::omega(root, &["run", "main.omg"]);
    let native = project::omega(root, &["build", "--build-dir", "out", "main.omg"]);
    for output in [run, native] {
        assert!(!output.status.success(), "{output:?}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            stderr.contains("no unique checked entry contract"),
            "{stderr}"
        );
    }
    assert!(!root.join("out/omega-program").exists());
    std::fs::write(root.join("main.omg"), source.replace("u64", "Missing")).unwrap();
    let rejected = project::omega(root, &["--check", "main.omg"]);
    assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");
    assert!(
        String::from_utf8_lossy(&rejected.stderr).contains("Missing"),
        "{rejected:?}"
    );
}

const UNPROVED: &str = "may overflow `u64`";

const APP_BUILD: &str = "use {omega}/build/dependency.omg;
use main.omg as program;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: \"acceptance_app\" };
    mutable vendor_dependency: DependencyDescription = |dependency|::from_source(Source::Path { location: \"../vendor\" });
    |dependency|::with_alias(@mutable vendor_dependency, \"vendor\");
    let vendor_registration: DependencyRegistration = Build::dependency(builder, vendor_dependency);
    Build::bind(builder, linux_x86_64::ProgramEntry, |program|::main);
}
";
const APP_MAIN: &str = "use {vendor}/api.omg as vendor;
public machine main() {
    let value: u64 = |vendor|::count(3u64);
}
";
const VENDOR_BUILD: &str = "machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: \"acceptance_vendor\" }; }\n";
const VENDOR_MAIN: &str = "public machine count(value: u64) -> u64 { value }\n";

struct Project {
    app_main: String,
    vendor_build: String,
    vendor_main: String,
}

impl Project {
    fn valid() -> Self {
        Self {
            app_main: APP_MAIN.to_owned(),
            vendor_build: VENDOR_BUILD.to_owned(),
            vendor_main: VENDOR_MAIN.to_owned(),
        }
    }

    fn write(&self, name: &str) -> PathBuf {
        let root = Path::new(env!("CARGO_TARGET_TMPDIR"))
            .join("validation_subjects")
            .join(name);
        if root.exists() {
            std::fs::remove_dir_all(&root).expect("previous project is removable");
        }
        project::write(
            &root,
            &[
                ("app/build.omg", APP_BUILD),
                ("app/main.omg", &self.app_main),
                ("vendor/build.omg", &self.vendor_build),
                ("vendor/api.omg", &self.vendor_main),
            ],
        );
        root.join("app")
    }
}

struct Outcome {
    success: bool,
    stdout: String,
    stderr: String,
}

fn check(directory: &Path) -> Outcome {
    check_entry(directory, "build.omg")
}

fn check_entry(directory: &Path, entry: &str) -> Outcome {
    check_entry_with_inputs(directory, entry, &[])
}

fn check_entry_with_inputs(directory: &Path, entry: &str, inputs: &[&str]) -> Outcome {
    let mut arguments = vec!["--check", "--offline", "--target", "linux_x86_64"];
    for input in inputs {
        arguments.push("--build-input");
        arguments.push(input);
    }
    arguments.push(entry);
    let output = project::omega(directory, &arguments);
    Outcome {
        success: output.status.success(),
        stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
    }
}

#[track_caller]
fn assert_accepted(directory: &Path) {
    assert_accepted_with_inputs(directory, &[]);
}

#[track_caller]
fn assert_accepted_with_inputs(directory: &Path, inputs: &[&str]) {
    let outcome = check_entry_with_inputs(directory, "build.omg", inputs);
    assert!(
        outcome.success,
        "{} must check: {}",
        directory.display(),
        outcome.stderr
    );
}

#[track_caller]
fn assert_refused_in(directory: &Path, machine: &str) {
    assert_refused_in_with_inputs(directory, &[], machine);
}

#[track_caller]
fn assert_refused_in_with_inputs(directory: &Path, inputs: &[&str], machine: &str) {
    let outcome = check_entry_with_inputs(directory, "build.omg", inputs);
    assert!(
        !outcome.success,
        "{} must be refused for `{machine}`",
        directory.display()
    );
    let named = format!("machine `{machine}`");
    assert!(
        outcome.stderr.contains(UNPROVED) && outcome.stderr.contains(&named),
        "{} must be refused for `{machine}`: {}",
        directory.display(),
        outcome.stderr
    );
}

#[test]
fn the_valid_program_checks() {
    assert_accepted(&Project::valid().write("valid"));
}

#[test]
fn an_unused_invalid_declaration_of_the_subject_fails() {
    let project = Project {
        app_main: format!("{APP_MAIN}machine unused(count: u64) -> u64 {{ count + 1u64 }}\n"),
        ..Project::valid()
    };
    assert_refused_in(&project.write("subject_unused_invalid"), "unused");
}

#[test]
fn an_entryless_subject_checks_its_unimported_module_in_any_filename() {
    let root = Project::valid().write("entryless_subject_module");
    let supplier = root.join("../vendor");
    std::fs::create_dir(supplier.join("units")).unwrap();
    std::fs::write(
        supplier.join("units/conversion.omg"),
        "public machine from_kelvin(count: u64) -> u64 { count + 1u64 }",
    )
    .unwrap();

    let consumer = check_entry(&root, "build.omg");
    assert!(consumer.success, "{}", consumer.stderr);
    // Local default capture is import-scoped (`staged_inputs.md`, #11067);
    // pass the entryless package's files explicitly via `--build-input`.
    let checked_supplier = check_entry_with_inputs(
        &supplier,
        "build.omg",
        &["build.omg", "api.omg", "units/conversion.omg"],
    );
    assert!(!checked_supplier.success);
    assert!(
        checked_supplier.stderr.contains(UNPROVED)
            && checked_supplier.stderr.contains("from_kelvin"),
        "{}",
        checked_supplier.stderr
    );
}

/// A local root's subject is its captured inventory. Without `--build-input`,
/// capture is strictly import-scoped (`staged_inputs.md`, #11067), so neither
/// an unregistered standalone nested package nor an unimported sibling file
/// enters the subject unless explicitly named via `--build-input`.
#[test]
fn an_explicit_inventory_leaves_a_nested_project_out_of_the_subject() {
    let root = Project::valid().write("inventory_nested_project");
    project::write(
        &root,
        &[
            ("nested_project/build.omg", APP_BUILD),
            (
                "nested_project/main.omg",
                "public machine main() { let value: u64 = bump(3u64); }\n\
                 public machine bump(count: u64) -> u64 { count + 1u64 }\n",
            ),
        ],
    );
    let with_nested_package = check(&root);
    assert!(
        with_nested_package.success,
        "a standalone nested package is excluded from the root's subject: {}",
        with_nested_package.stderr
    );

    project::write(
        &root,
        &[(
            "invalid_place/main.omg",
            "public machine main() { let value: u64 = bump(3u64); }\n\
             public machine bump(count: u64) -> u64 { count + 1u64 }\n",
        )],
    );
    let import_scoped = check(&root);
    assert!(
        import_scoped.success,
        "unimported files stay outside the default import-scoped subject: {}",
        import_scoped.stderr
    );

    let inventory = check_entry_with_inputs(&root, "build.omg", &["build.omg", "main.omg"]);
    assert!(
        inventory.success,
        "the root's own inventory checks: {}",
        inventory.stderr
    );

    let with_invalid = check_entry_with_inputs(
        &root,
        "build.omg",
        &["build.omg", "main.omg", "invalid_place/main.omg"],
    );
    assert!(
        !with_invalid.success,
        "explicit inventory includes the invalid sibling"
    );
    assert!(
        with_invalid.stderr.contains("invalid_place/")
            || with_invalid.stderr.contains("invalid_place\\"),
        "{}",
        with_invalid.stderr
    );
}

#[test]
fn an_unreached_invalid_dependency_body_fails_only_when_the_dependency_is_the_subject() {
    let project = Project {
        vendor_main: format!(
            "{VENDOR_MAIN}public machine bump(count: u64) -> u64 {{ count + 1u64 }}\n"
        ),
        ..Project::valid()
    };
    let root = project.write("dependency_unused_invalid");
    assert_accepted(&root);
    assert_refused_in_with_inputs(&root.join("../vendor"), &["build.omg", "api.omg"], "bump");
}

#[test]
fn an_unused_subject_helper_that_reaches_the_invalid_dependency_body_fails() {
    let project = Project {
        app_main: format!(
            "{APP_MAIN}machine unused(value: u64) -> u64 {{ |vendor|::bump(value) }}\n"
        ),
        vendor_main: format!(
            "{VENDOR_MAIN}public machine bump(count: u64) -> u64 {{ count + 1u64 }}\n"
        ),
        ..Project::valid()
    };
    assert_refused_in(&project.write("subject_helper_reaches_invalid"), "bump");
}

/// Every checked call — public or private, inside one package or across
/// packages — relies strictly on the callee's written contract
/// (`state_contracts.md`, "Explicit call contracts"): when `read` declares
/// `ensures result <= 4294967295u64`, both the package root and its consumer
/// accept `read(value) + 4u64`; without that `ensures`, both private and public
/// `read` are refused at `codes` under both the package root and the consumer.
#[test]
fn a_dependency_private_helper_summary_is_the_same_for_its_root_and_a_consumer() {
    let make_helper_source = |visibility: &str, ensures: &str| {
        format!(
            "{VENDOR_MAIN}{visibility}machine read(value: u32) -> u64 reaches none{ensures} {{ ((value as u64) & 4294967295u64) }}\n\
             public machine codes(value: u32) -> u64 reaches none {{ let count: u64 = read(value) + 4u64; count }}\n"
        )
    };
    let application_main =
        format!("{APP_MAIN}public machine coded() -> u64 {{ |vendor|::codes(7u32) }}\n");
    let vendor_inputs = ["build.omg", "api.omg"];
    let private_explicit = Project {
        app_main: application_main.clone(),
        vendor_main: make_helper_source("", " ensures result <= 4294967295u64"),
        ..Project::valid()
    };
    let root = private_explicit.write("dependency_private_helper_contract");
    assert_accepted_with_inputs(&root.join("../vendor"), &vendor_inputs);
    assert_accepted(&root);

    let private_unwritten = Project {
        app_main: application_main.clone(),
        vendor_main: make_helper_source("", ""),
        ..Project::valid()
    };
    let root = private_unwritten.write("dependency_private_helper_summary");
    assert_refused_in_with_inputs(&root.join("../vendor"), &vendor_inputs, "codes");
    assert_refused_in(&root, "codes");

    let public_unwritten = Project {
        app_main: application_main,
        vendor_main: make_helper_source("public ", ""),
        ..Project::valid()
    };
    let root = public_unwritten.write("dependency_public_helper_contract");
    assert_refused_in_with_inputs(&root.join("../vendor"), &vendor_inputs, "codes");
    assert_refused_in(&root, "codes");
}

#[test]
fn a_dependency_build_checks_what_it_executes_and_not_its_unrelated_declarations() {
    let unrelated = Project {
        vendor_build: format!(
            "{VENDOR_BUILD}machine unrelated(count: u64) -> u64 {{ count + 1u64 }}\n"
        ),
        ..Project::valid()
    };
    let root = unrelated.write("dependency_build_unrelated");
    assert_accepted(&root);
    assert_refused_in(&root.join("../vendor"), "unrelated");

    let reached = Project {
        vendor_build: "machine build(builder: @mutable BuildPlan) {
    let size: u64 = grow(3u64);
    builder.product = BuildProduct::Package { name: \"acceptance_vendor\" };
}
machine grow(count: u64) -> u64 { count + 1u64 }
"
        .to_owned(),
        ..Project::valid()
    };
    assert_refused_in(&reached.write("dependency_build_reached"), "grow");
}

#[test]
fn a_direct_package_checks_its_unused_build_declarations_under_its_owner() {
    let build = r#"use service.omg;
machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "root_tests" }; }
machine unused() reaches |service|::Pulse { |service|::Pulse::tick(); }
"#;
    let mut project = Project::valid();
    project.vendor_build = build.to_owned();
    project.vendor_main.clear();
    let package = project.write("build_boundary_owner").join("../vendor");
    std::fs::write(
        package.join("service.omg"),
        "public boundary trait Pulse { machine tick() reaches none; }",
    )
    .unwrap();
    assert_accepted(&package);

    std::fs::write(
        package.join("build.omg"),
        format!("{build}machine invalid() -> u32 ensures result == 3u32 {{ 2u32 }}"),
    )
    .unwrap();
    let refused = check(&package);
    assert!(
        !refused.success,
        "an unused Build helper broke its guarantee"
    );
    assert!(
        refused
            .stderr
            .contains("cannot prove ensures contract for exit from invalid"),
        "{}",
        refused.stderr
    );
}

#[test]
fn validate_follows_a_copied_registration_and_checks_its_entire_package_once() {
    let root = Project::valid().write("selected_registration");
    let validating = APP_BUILD.replace("    Build::bind(", "    let copy: DependencyRegistration = vendor_registration;\n    Build::validate(builder, @copy);\n    Build::validate(builder, @vendor_registration);\n    Build::bind(");
    std::fs::write(root.join("build.omg"), &validating).unwrap();
    let accepted = check(&root);
    assert!(accepted.success, "{}", accepted.stderr);
    assert_eq!(
        accepted
            .stdout
            .matches("validated package acceptance_vendor (product, linux_x86_64)")
            .count(),
        1,
        "{}",
        accepted.stdout
    );

    std::fs::write(
        root.join("../vendor/unused.omg"),
        "public machine invalid() -> u32 { true }",
    )
    .unwrap();
    let rejected = check(&root);
    assert!(
        !rejected.success && rejected.stderr.contains("unused.omg"),
        "{}",
        rejected.stderr
    );
    std::fs::write(root.join("build.omg"), APP_BUILD).unwrap();
    assert_accepted(&root);

    std::fs::remove_file(root.join("../vendor/unused.omg")).unwrap();
    std::fs::write(
        root.join("../vendor/build.omg"),
        format!("{VENDOR_BUILD}machine bad_build_helper(count: u64) -> u64 {{ count + 1u64 }}"),
    )
    .unwrap();
    assert_accepted(&root);
    std::fs::write(root.join("build.omg"), &validating).unwrap();
    assert_refused_in(&root, "bad_build_helper");

    std::fs::write(
        root.join("build.omg"),
        validating.replace("= vendor_registration;", "= DependencyRegistration {};"),
    )
    .unwrap();
    let forged = check(&root);
    assert!(
        !forged.success
            && forged
                .stderr
                .contains("Build::validate requires a registration this activation issued"),
        "{}",
        forged.stderr
    );
}

#[test]
fn validate_distinguishes_identical_aliases_in_build_and_product_scope() {
    let root = Project::valid().write("registration_purpose");
    let tools = root.join("../build_tools");
    std::fs::create_dir(&tools).unwrap();
    std::fs::write(
        tools.join("build.omg"),
        "machine build(b: @mutable BuildPlan) { b.product = BuildProduct::Package { name: \"build_tools\" }; }",
    )
    .unwrap();
    std::fs::write(
        tools.join("unused.omg"),
        "public machine unrelated_build_library_body(count: u64) -> u64 { count + 1u64 }",
    )
    .unwrap();
    let prepare = r#"use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    mutable tool: DependencyDescription = |dependency|::from_source(Source::Path { location: "../build_tools" });
    |dependency|::with_alias(@mutable tool, "vendor");
    let registered: DependencyRegistration = |dependency|::add(builder, tool);
    builder.product = BuildProduct::InterpretedBuild { entry: "configure.omg" };
}"#;
    let configure = r#"use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "consumer" };
    mutable vendor: DependencyDescription = |dependency|::from_source(Source::Path { location: "../vendor" });
    |dependency|::with_alias(@mutable vendor, "vendor");
    let registered: DependencyRegistration = |dependency|::add(builder, vendor);
    Build::validate(builder, @registered);
}"#;
    std::fs::write(root.join("configure.omg"), configure).unwrap();
    std::fs::write(root.join("build.omg"), prepare).unwrap();
    assert_accepted(&root);
    let selected = prepare.replace(
        "    builder.product = BuildProduct::InterpretedBuild",
        "    Build::validate(builder, @registered);\n    builder.product = BuildProduct::InterpretedBuild",
    );
    std::fs::write(root.join("build.omg"), selected).unwrap();
    assert_refused_in(&root, "unrelated_build_library_body");

    // The successor can check its incoming library under the same alias as its
    // independent Product registration. The preparing Build requests no validation.
    std::fs::write(root.join("build.omg"), prepare).unwrap();
    let incoming = configure.replace(
        "    Build::validate(builder, @registered);",
        r#"    let incoming: PackageBinding = |dependency|::input(builder, "vendor");
    Build::validate(builder, @incoming);
    Build::validate(builder, @incoming);
    Build::validate(builder, @registered);"#,
    );
    std::fs::write(root.join("configure.omg"), &incoming).unwrap();
    assert_refused_in(&root, "unrelated_build_library_body");
    std::fs::write(
        tools.join("unused.omg"),
        "public machine valid() -> u64 { 1u64 }",
    )
    .unwrap();
    let report = check(&root);
    assert!(report.success, "{}", report.stderr);
    assert!(
        report
            .stdout
            .matches("validated package build_tools (build, ")
            .count()
            == 1,
        "{}",
        report.stdout
    );
    assert!(
        report
            .stdout
            .contains("validated package acceptance_vendor (product, linux_x86_64)"),
        "{}",
        report.stdout
    );
    let forged = incoming.replace(
        r#"|dependency|::input(builder, "vendor")"#,
        "PackageBinding {}",
    );
    std::fs::write(root.join("configure.omg"), forged).unwrap();
    let denied = check(&root);
    assert!(
        !denied.success
            && denied
                .stderr
                .contains("requires a PackageBinding this activation issued"),
        "{}",
        denied.stderr
    );
}

#[test]
fn checking_an_incoming_library_does_not_import_it_into_the_product() {
    let root = Project::valid().write("incoming_without_product_registration");
    let preparing = r#"use {omega}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {
    mutable vendor: DependencyDescription = |dependency|::from_source(Source::Path { location: "../vendor" });
    |dependency|::with_alias(@mutable vendor, "vendor");
    _ = |dependency|::add(plan, vendor);
    plan.product = BuildProduct::InterpretedBuild { entry: "configure.omg" };
}"#;
    let successor = r#"use {omega}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {
    let vendor: PackageBinding = |dependency|::input(plan, "vendor");
    Build::validate(plan, @vendor);
    plan.product = BuildProduct::Package { name: "consumer" };
}"#;
    std::fs::write(root.join("build.omg"), preparing).unwrap();
    std::fs::write(root.join("configure.omg"), successor).unwrap();
    std::fs::write(root.join("main.omg"), "public machine main() {}").unwrap();
    let checked = check(&root);
    assert!(checked.success, "{}", checked.stderr);
    assert!(
        checked
            .stdout
            .contains("validated package acceptance_vendor (build, "),
        "{}",
        checked.stdout
    );

    std::fs::write(root.join("main.omg"), APP_MAIN).unwrap();
    let absent = check(&root);
    assert!(
        !absent.success
            && absent
                .stderr
                .contains("dependency `vendor` is unavailable in the product scope"),
        "{}",
        absent.stderr
    );
}

#[test]
fn generated_unused_declarations_are_checked_only_for_selected_subjects() {
    let generator_build = r#"use {omega}/build/filesystem.omg as fs;
machine build(plan: @mutable BuildPlan) blocks? {
    _ = blocks? |fs|::create_dir("out");
    _ = blocks? |fs|::write_all("out/api.omg", "public machine count(value: u64) -> u64 { value }\n");
    _ = blocks? |fs|::write_all("out/generated.omg", "public machine unused_generated(count: u64) -> u64 { count + 1u64 }\n");
    _ = blocks? |fs|::write_all("out/next.omg", "machine build(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: \"acceptance_vendor\" }; }\n");

    let directory: BuildPath = Build::output_path(plan, "out");
    plan.package_root = BuildPackageRoot::Directory { path: directory };
    plan.product = BuildProduct::InterpretedBuild { entry: "next.omg" };
}
"#;
    let project = Project {
        vendor_build: generator_build.to_owned(),
        ..Project::valid()
    };
    let root = project.write("generated_unused_subject");

    // As a dependency, the unimported generated file stays outside the consumer's subjects.
    assert_accepted(&root);
    // Checking the generating package itself fails on its unused invalid generated machine.
    assert_refused_in(&root.join("../vendor"), "unused_generated");

    // Selecting the dependency with Build::validate also checks its generated inventory.
    let validating = APP_BUILD.replace(
        "    Build::bind(",
        "    Build::validate(builder, @vendor_registration);\n    Build::bind(",
    );
    std::fs::write(root.join("build.omg"), validating).unwrap();
    assert_refused_in(&root, "unused_generated");
}

#[test]
fn a_root_helper_may_validate_while_a_dependency_build_cannot_enlarge_consumer_subjects() {
    let root = Project::valid().write("helper_and_transitive_isolation");
    let leaf = root.join("../leaf");
    std::fs::create_dir(&leaf).unwrap();
    std::fs::write(
        leaf.join("build.omg"),
        "machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: \"acceptance_leaf\" }; }\n",
    )
    .unwrap();
    std::fs::write(
        leaf.join("api.omg"),
        "public machine leaf_count(value: u64) -> u64 { value }\n\
         public machine unused_leaf(count: u64) -> u64 { count + 1u64 }\n",
    )
    .unwrap();

    // `vendor` validates its direct dependency `leaf`. That widens `vendor`'s
    // own check, never `app`'s subject set.
    std::fs::write(
        root.join("../vendor/build.omg"),
        r#"use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "acceptance_vendor" };
    mutable leaf_dep: DependencyDescription = |dependency|::from_source(Source::Path { location: "../leaf" });
    |dependency|::with_alias(@mutable leaf_dep, "leaf");
    let leaf_reg: DependencyRegistration = Build::dependency(builder, leaf_dep);
    Build::validate(builder, @leaf_reg);
}
"#,
    )
    .unwrap();
    std::fs::write(
        root.join("../vendor/api.omg"),
        "use {leaf}/api.omg as leaf;\n\
         public machine count(value: u64) -> u64 { |leaf|::leaf_count(value) }\n",
    )
    .unwrap();

    assert_refused_in(&root.join("../vendor"), "unused_leaf");
    assert_accepted(&root);

    // A root helper using the root's BuildPlan and registration can validate `vendor`
    // without promoting transitive `leaf` into a full-package subject.
    let helper_build = format!(
        "{}\nmachine select_validation(plan: @mutable BuildPlan, dep: @DependencyRegistration) {{\n    Build::validate(plan, dep);\n}}\n",
        APP_BUILD.replace(
            "    Build::bind(",
            "    select_validation(builder, @vendor_registration);\n    Build::bind(",
        )
    );
    std::fs::write(root.join("build.omg"), helper_build).unwrap();
    let checked = check(&root);
    assert!(checked.success, "{}", checked.stderr);
    assert!(
        checked
            .stdout
            .contains("validated package acceptance_vendor (product, linux_x86_64)"),
        "{}",
        checked.stdout
    );
    assert!(
        !checked.stdout.contains("validated package acceptance_leaf"),
        "{}",
        checked.stdout
    );

    // Adding an unused invalid machine to `vendor` itself fails through the root helper.
    std::fs::write(
        root.join("../vendor/unused.omg"),
        "public machine unused_vendor(count: u64) -> u64 { count + 1u64 }\n",
    )
    .unwrap();
    assert_refused_in(&root, "unused_vendor");
}

#[test]
fn incoming_binding_checks_its_build_declarations_and_admission_checks_unused_dependency() {
    let root = Project::valid().write("incoming_build_and_admission");
    let tools = root.join("../build_tools");
    std::fs::create_dir(&tools).unwrap();
    let broken_tools_build = r#"machine build(b: @mutable BuildPlan) { b.product = BuildProduct::Package { name: "build_tools" }; }
machine unused_tool_build(count: u64) -> u64 { count + 1u64 }
"#;
    std::fs::write(tools.join("build.omg"), broken_tools_build).unwrap();
    std::fs::write(
        tools.join("api.omg"),
        "public machine ok() -> u64 { 1u64 }\n",
    )
    .unwrap();

    let prepare = r#"use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    mutable tool: DependencyDescription = |dependency|::from_source(Source::Path { location: "../build_tools" });
    |dependency|::with_alias(@mutable tool, "tools");
    _ = |dependency|::add(builder, tool);
    builder.product = BuildProduct::InterpretedBuild { entry: "configure.omg" };
}
"#;
    let configure_without_validate = r#"use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    _ = |dependency|::input(builder, "tools");
    builder.product = BuildProduct::Package { name: "consumer" };
}
"#;
    let configure_with_validate = r#"use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    let tools: PackageBinding = |dependency|::input(builder, "tools");
    Build::validate(builder, @tools);
    builder.product = BuildProduct::Package { name: "consumer" };
}
"#;
    std::fs::write(root.join("build.omg"), prepare).unwrap();
    std::fs::write(root.join("configure.omg"), configure_without_validate).unwrap();
    std::fs::write(root.join("main.omg"), "public machine main() {}\n").unwrap();
    assert_accepted(&root);

    std::fs::write(root.join("configure.omg"), configure_with_validate).unwrap();
    assert_refused_in(&root, "unused_tool_build");

    // Package admission (`omega packages update`) validates the entire admitted
    // dependency revision, including unused invalid declarations.
    let admitted = Project {
        vendor_main: format!(
            "{VENDOR_MAIN}public machine unused_admitted(count: u64) -> u64 {{ count + 1u64 }}\n"
        ),
        ..Project::valid()
    }
    .write("admission_unused_invalid");
    let refused = project::omega(
        &admitted,
        &[
            "packages",
            "update",
            "--offline",
            "--target",
            "linux_x86_64",
            "--dangerously-accept-all",
        ],
    );
    let (command_succeeded, stderr) = project::status(&refused);
    assert!(
        !command_succeeded,
        "package update must reject an unused invalid dependency declaration"
    );
    assert!(
        stderr.contains(UNPROVED) && stderr.contains("unused_admitted"),
        "{stderr}"
    );
    assert!(
        stderr
            .lines()
            .any(|line| line.contains("in package `acceptance_vendor`")
                && line.ends_with("api.omg:2:59")),
        "{stderr}"
    );
}

#[test]
fn a_package_caller_needs_the_published_count_guarantee_for_subtraction() {
    let samples = super::support::repository_root().join("samples/spec");
    let application_path = Path::new("language/checked_dependency_reuse");
    let dependency = Path::new("support/checked_dependency_reuse");
    let scratch = project::stage("checked-count-contract", &[]);
    for directory in [application_path, dependency] {
        let staged = scratch.path().join(directory);
        std::fs::create_dir_all(&staged).unwrap();
        for file in ["build.omg", "main.omg"] {
            std::fs::copy(samples.join(directory).join(file), staged.join(file)).unwrap();
        }
    }
    let root = scratch.path().join(application_path);
    assert_accepted(&root);

    let provider = scratch.path().join(dependency).join("main.omg");
    let source = std::fs::read_to_string(&provider).unwrap();
    let (before, after) = source.split_once("ensures result == value").unwrap();
    std::fs::write(provider, format!("{before}{after}")).unwrap();
    let outcome = check(&root);
    assert!(!outcome.success, "the caller used an unpublished result");
    assert!(
        outcome.stderr.contains("local `difference`") && outcome.stderr.contains(UNPROVED),
        "{}",
        outcome.stderr
    );
}
