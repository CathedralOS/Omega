// Verifies validation-subject boundaries under `omega --check` and `Build::validate`, ensuring
// subject packages check all own declarations while dependencies check only reached or explicitly
// validated items (`wiki/spec/build/validation_subjects.md`).

use super::{build_manifest, project, support};
use std::path::{Path, PathBuf};

const UNPROVED_OVERFLOW: &str = "may overflow `u64`";
const VALIDATED_VENDOR_LINE: &str = "validated package acceptance_vendor (product, linux_x86_64)";
const APP_BUILD: &str = r#"use {omega}/build/dependency.omg;
use main.omg as program;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "acceptance_app" };
    mutable vendor_dependency: DependencyDescription = |dependency|::from_source(Source::Path { location: "../vendor" });
    |dependency|::with_alias(@mutable vendor_dependency, "vendor");
    let vendor_registration: DependencyRegistration = Build::dependency(builder, vendor_dependency);
    Build::bind(builder, linux_x86_64::ProgramEntry, |program|::main);
}
"#;
const APP_MAIN: &str = r#"use {vendor}/api.omg as vendor;
public machine main() {
    let value: u64 = |vendor|::count(3u64);
}
"#;
const VENDOR_BUILD: &str = "machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: \"acceptance_vendor\" }; }\n";
const VENDOR_MAIN: &str = "public machine count(value: u64) -> u64 { value }\n";

struct SubjectWorkspace {
    app_main: String,
    vendor_build: String,
    vendor_main: String,
}

impl SubjectWorkspace {
    fn valid() -> Self {
        Self {
            app_main: APP_MAIN.to_owned(),
            vendor_build: VENDOR_BUILD.to_owned(),
            vendor_main: VENDOR_MAIN.to_owned(),
        }
    }

    fn write(&self, case_name: &str) -> PathBuf {
        let workspace_root = Path::new(env!("CARGO_TARGET_TMPDIR"))
            .join("validation_subjects")
            .join(case_name);
        if workspace_root.exists() {
            std::fs::remove_dir_all(&workspace_root).expect("previous project is removable");
        }
        project::write(
            &workspace_root,
            &[
                ("app/build.omg", APP_BUILD),
                ("app/main.omg", &self.app_main),
                ("vendor/build.omg", &self.vendor_build),
                ("vendor/api.omg", &self.vendor_main),
            ],
        );
        workspace_root.join("app")
    }
}

fn check_with_inputs(directory: &Path, build_inputs: &[&str]) -> (bool, String, String) {
    let mut arguments = vec!["--check", "--offline", "--target", "linux_x86_64"];
    for build_input in build_inputs {
        arguments.push("--build-input");
        arguments.push(build_input);
    }
    arguments.push("build.omg");
    let output = project::omega(directory, &arguments);
    (
        output.status.success(),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

#[track_caller]
fn assert_accepted_with_inputs(directory: &Path, build_inputs: &[&str]) -> String {
    let (succeeded, stdout, stderr) = check_with_inputs(directory, build_inputs);
    assert!(succeeded, "{} must check: {stderr}", directory.display());
    stdout
}

#[track_caller]
fn assert_accepted(directory: &Path) -> String {
    assert_accepted_with_inputs(directory, &[])
}

#[track_caller]
fn assert_refused_in_with_inputs(directory: &Path, build_inputs: &[&str], machine_name: &str) {
    let (succeeded, _, stderr) = check_with_inputs(directory, build_inputs);
    let named_machine = format!("machine `{machine_name}`");
    assert!(
        !succeeded && stderr.contains(UNPROVED_OVERFLOW) && stderr.contains(&named_machine),
        "{} must be refused for `{machine_name}`: {stderr}",
        directory.display()
    );
}

#[track_caller]
fn assert_refused_in(directory: &Path, machine_name: &str) {
    assert_refused_in_with_inputs(directory, &[], machine_name);
}

#[track_caller]
fn assert_refused_containing(directory: &Path, build_inputs: &[&str], fragments: &[&str]) {
    let (succeeded, _, stderr) = check_with_inputs(directory, build_inputs);
    assert!(
        !succeeded,
        "{} must be refused:\n{stderr}",
        directory.display()
    );
    for fragment in fragments {
        assert!(
            stderr.contains(fragment),
            "{} missing expected diagnostic `{fragment}`:\n{stderr}",
            directory.display()
        );
    }
}

fn preparing_dependency_build(location: &str, alias: &str, validate_registration: bool) -> String {
    let validation = if validate_registration {
        "    Build::validate(builder, @registered);\n"
    } else {
        ""
    };
    format!(
        "use {{omega}}/build/dependency.omg;\n\
machine build(builder: @mutable BuildPlan) {{\n\
    mutable tool: DependencyDescription = |dependency|::from_source(Source::Path {{ location: \"{location}\" }});\n\
    |dependency|::with_alias(@mutable tool, \"{alias}\");\n\
    let registered: DependencyRegistration = |dependency|::add(builder, tool);\n\
{validation}    builder.product = BuildProduct::InterpretedBuild {{ entry: \"configure.omg\" }};\n\
}}\n"
    )
}

#[test]
fn declaration_inventory_checks_without_installing_a_program_entry() {
    let source = "public data Item { value: u64; }";
    let (scratch_directory, _) = project::stage_and_assert_omega_succeeds(
        "declaration-inventory",
        &[("main.omg", source)],
        &["--check", "main.omg"],
    );
    let root = scratch_directory.path();
    for arguments in [
        &["run", "main.omg"][..],
        &["build", "--build-dir", "out", "main.omg"][..],
    ] {
        project::assert_omega_refused(root, arguments, &["no unique checked entry contract"]);
    }
    assert!(!root.join("out/omega-program").exists());
    project::write(root, &[("main.omg", &source.replace("u64", "Missing"))]);
    let rejected = project::omega(root, &["--check", "main.omg"]);
    assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");
    assert!(
        String::from_utf8_lossy(&rejected.stderr).contains("Missing"),
        "{rejected:?}"
    );
}

#[test]
fn the_valid_program_checks() {
    assert_accepted(&SubjectWorkspace::valid().write("valid"));
}

#[test]
fn an_unused_invalid_declaration_of_the_subject_fails() {
    let workspace = SubjectWorkspace {
        app_main: format!("{APP_MAIN}machine unused(count: u64) -> u64 {{ count + 1u64 }}\n"),
        ..SubjectWorkspace::valid()
    };
    assert_refused_in(&workspace.write("subject_unused_invalid"), "unused");
}

#[test]
fn an_entryless_subject_checks_its_unimported_module_in_any_filename() {
    let root = SubjectWorkspace::valid().write("entryless_subject_module");
    let supplier = root.join("../vendor");
    project::write(
        &supplier,
        &[(
            "units/conversion.omg",
            "public machine from_kelvin(count: u64) -> u64 { count + 1u64 }",
        )],
    );
    assert_accepted(&root);
    // Local default capture is import-scoped (`staged_inputs.md`, #11067);
    // pass the entryless package's files explicitly via `--build-input`.
    assert_refused_containing(
        &supplier,
        &["build.omg", "api.omg", "units/conversion.omg"],
        &[UNPROVED_OVERFLOW, "from_kelvin"],
    );
}

/// A local root's subject is its captured inventory. Without `--build-input`,
/// capture is strictly import-scoped (`staged_inputs.md`, #11067), so neither
/// an unregistered standalone nested package nor an unimported sibling file
/// enters the subject unless explicitly named via `--build-input`.
#[test]
fn an_explicit_inventory_leaves_a_nested_project_out_of_the_subject() {
    let root = SubjectWorkspace::valid().write("inventory_nested_project");
    let invalid_module = "public machine main() { let value: u64 = bump(3u64); }\n\
public machine bump(count: u64) -> u64 { count + 1u64 }\n";
    project::write(
        &root,
        &[
            ("nested_project/build.omg", APP_BUILD),
            ("nested_project/main.omg", invalid_module),
        ],
    );
    assert_accepted(&root);
    project::write(&root, &[("invalid_place/main.omg", invalid_module)]);
    assert_accepted(&root);
    assert_accepted_with_inputs(&root, &["build.omg", "main.omg"]);

    let (succeeded, _, stderr) =
        check_with_inputs(&root, &["build.omg", "main.omg", "invalid_place/main.omg"]);
    assert!(
        !succeeded && (stderr.contains("invalid_place/") || stderr.contains("invalid_place\\")),
        "{stderr}"
    );
}

#[test]
fn an_unreached_invalid_dependency_body_fails_only_when_the_dependency_is_the_subject() {
    let workspace = SubjectWorkspace {
        vendor_main: format!(
            "{VENDOR_MAIN}public machine bump(count: u64) -> u64 {{ count + 1u64 }}\n"
        ),
        ..SubjectWorkspace::valid()
    };
    let root = workspace.write("dependency_unused_invalid");
    assert_accepted(&root);
    assert_refused_in_with_inputs(&root.join("../vendor"), &["build.omg", "api.omg"], "bump");
}

#[test]
fn an_unused_subject_helper_that_reaches_the_invalid_dependency_body_fails() {
    let workspace = SubjectWorkspace {
        app_main: format!(
            "{APP_MAIN}machine unused(value: u64) -> u64 {{ |vendor|::bump(value) }}\n"
        ),
        vendor_main: format!(
            "{VENDOR_MAIN}public machine bump(count: u64) -> u64 {{ count + 1u64 }}\n"
        ),
        ..SubjectWorkspace::valid()
    };
    assert_refused_in(&workspace.write("subject_helper_reaches_invalid"), "bump");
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
    for (case_name, visibility, ensures, should_accept) in [
        (
            "dependency_private_helper_contract",
            "",
            " ensures result <= 4294967295u64",
            true,
        ),
        ("dependency_private_helper_summary", "", "", false),
        ("dependency_public_helper_contract", "public ", "", false),
    ] {
        let workspace = SubjectWorkspace {
            app_main: application_main.clone(),
            vendor_main: make_helper_source(visibility, ensures),
            ..SubjectWorkspace::valid()
        };
        let root = workspace.write(case_name);
        let vendor = root.join("../vendor");
        if should_accept {
            assert_accepted_with_inputs(&vendor, &vendor_inputs);
            assert_accepted(&root);
        } else {
            assert_refused_in_with_inputs(&vendor, &vendor_inputs, "codes");
            assert_refused_in(&root, "codes");
        }
    }
}

#[test]
fn a_dependency_build_checks_what_it_executes_and_not_its_unrelated_declarations() {
    let unrelated = SubjectWorkspace {
        vendor_build: format!(
            "{VENDOR_BUILD}machine unrelated(count: u64) -> u64 {{ count + 1u64 }}\n"
        ),
        ..SubjectWorkspace::valid()
    };
    let root = unrelated.write("dependency_build_unrelated");
    assert_accepted(&root);
    assert_refused_in(&root.join("../vendor"), "unrelated");

    let reached = SubjectWorkspace {
        vendor_build: "machine build(builder: @mutable BuildPlan) {\n\
    let size: u64 = grow(3u64);\n\
    builder.product = BuildProduct::Package { name: \"acceptance_vendor\" };\n\
}\n\
machine grow(count: u64) -> u64 { count + 1u64 }\n"
            .to_owned(),
        ..SubjectWorkspace::valid()
    };
    assert_refused_in(&reached.write("dependency_build_reached"), "grow");
}

#[test]
fn a_direct_package_checks_its_unused_build_declarations_under_its_owner() {
    let build_source = "use service.omg;\n\
machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: \"root_tests\" }; }\n\
machine unused() reaches |service|::Pulse { |service|::Pulse::tick(); }\n";
    let mut workspace = SubjectWorkspace::valid();
    workspace.vendor_build = build_source.to_owned();
    workspace.vendor_main.clear();
    let package = workspace.write("build_boundary_owner").join("../vendor");
    project::write(
        &package,
        &[(
            "service.omg",
            "public boundary trait Pulse { machine tick() reaches none; }",
        )],
    );
    assert_accepted(&package);

    project::write(
        &package,
        &[(
            "build.omg",
            &format!("{build_source}machine invalid() -> u32 ensures result == 3u32 {{ 2u32 }}"),
        )],
    );
    assert_refused_containing(
        &package,
        &[],
        &["cannot prove ensures contract for exit from invalid"],
    );
}

#[test]
fn validate_follows_a_copied_registration_and_checks_its_entire_package_once() {
    let root = SubjectWorkspace::valid().write("selected_registration");
    let validating = build_manifest::insert_before_first_bind(
        APP_BUILD,
        "    let copy: DependencyRegistration = vendor_registration;\n\
    Build::validate(builder, @copy);\n\
    Build::validate(builder, @vendor_registration);",
    );
    project::write(&root, &[("build.omg", &validating)]);
    let stdout = assert_accepted(&root);
    assert_eq!(stdout.matches(VALIDATED_VENDOR_LINE).count(), 1, "{stdout}");

    project::write(
        &root,
        &[(
            "../vendor/unused.omg",
            "public machine invalid() -> u32 { true }",
        )],
    );
    assert_refused_containing(&root, &[], &["unused.omg"]);
    project::write(&root, &[("build.omg", APP_BUILD)]);
    assert_accepted(&root);

    std::fs::remove_file(root.join("../vendor/unused.omg")).unwrap();
    project::write(
        &root,
        &[(
            "../vendor/build.omg",
            &format!(
                "{VENDOR_BUILD}machine bad_build_helper(count: u64) -> u64 {{ count + 1u64 }}"
            ),
        )],
    );
    assert_accepted(&root);
    project::write(&root, &[("build.omg", &validating)]);
    assert_refused_in(&root, "bad_build_helper");

    project::write(
        &root,
        &[(
            "build.omg",
            &validating.replace("= vendor_registration;", "= DependencyRegistration {};"),
        )],
    );
    assert_refused_containing(
        &root,
        &[],
        &["Build::validate requires a registration this activation issued"],
    );
}

#[test]
fn validate_distinguishes_identical_aliases_in_build_and_product_scope() {
    let root = SubjectWorkspace::valid().write("registration_purpose");
    let tools = root.join("../build_tools");
    project::write(
        &tools,
        &[
            (
                "build.omg",
                &build_manifest::package_manifest("build_tools", "", ""),
            ),
            (
                "unused.omg",
                "public machine unrelated_build_library_body(count: u64) -> u64 { count + 1u64 }",
            ),
        ],
    );
    let prepare = preparing_dependency_build("../build_tools", "vendor", false);
    let configure = build_manifest::package_manifest(
        "consumer",
        "use {omega}/build/dependency.omg;",
        r#"    mutable vendor: DependencyDescription = |dependency|::from_source(Source::Path { location: "../vendor" });
    |dependency|::with_alias(@mutable vendor, "vendor");
    let registered: DependencyRegistration = |dependency|::add(builder, vendor);
    Build::validate(builder, @registered);"#,
    );
    project::write(
        &root,
        &[("configure.omg", &configure), ("build.omg", &prepare)],
    );
    assert_accepted(&root);

    let selected = preparing_dependency_build("../build_tools", "vendor", true);
    project::write(&root, &[("build.omg", &selected)]);
    assert_refused_in(&root, "unrelated_build_library_body");

    // The successor can check its incoming library under the same alias as its
    // independent Product registration. The preparing Build requests no validation.
    let incoming = configure.replace(
        "    Build::validate(builder, @registered);",
        r#"    let incoming: PackageBinding = |dependency|::input(builder, "vendor");
    Build::validate(builder, @incoming);
    Build::validate(builder, @incoming);
    Build::validate(builder, @registered);"#,
    );
    assert_ne!(incoming, configure);
    project::write(
        &root,
        &[("build.omg", &prepare), ("configure.omg", &incoming)],
    );
    assert_refused_in(&root, "unrelated_build_library_body");

    project::write(
        &tools,
        &[("unused.omg", "public machine valid() -> u64 { 1u64 }")],
    );
    let stdout = assert_accepted(&root);
    assert_eq!(
        stdout
            .matches("validated package build_tools (build, ")
            .count(),
        1,
        "{stdout}"
    );
    assert!(stdout.contains(VALIDATED_VENDOR_LINE), "{stdout}");

    project::write(
        &root,
        &[(
            "configure.omg",
            &incoming.replace(
                r#"|dependency|::input(builder, "vendor")"#,
                "PackageBinding {}",
            ),
        )],
    );
    assert_refused_containing(
        &root,
        &[],
        &["requires a PackageBinding this activation issued"],
    );
}

#[test]
fn checking_an_incoming_library_does_not_import_it_into_the_product() {
    let root = SubjectWorkspace::valid().write("incoming_without_product_registration");
    let preparing = preparing_dependency_build("../vendor", "vendor", false);
    let successor = build_manifest::package_manifest(
        "consumer",
        "use {omega}/build/dependency.omg;",
        "    let vendor: PackageBinding = |dependency|::input(builder, \"vendor\");\n\
    Build::validate(builder, @vendor);",
    );
    project::write(
        &root,
        &[
            ("build.omg", &preparing),
            ("configure.omg", &successor),
            ("main.omg", "public machine main() {}"),
        ],
    );
    let stdout = assert_accepted(&root);
    assert!(
        stdout.contains("validated package acceptance_vendor (build, "),
        "{stdout}"
    );

    project::write(&root, &[("main.omg", APP_MAIN)]);
    assert_refused_containing(
        &root,
        &[],
        &["dependency `vendor` is unavailable in the product scope"],
    );
}

#[test]
fn generated_unused_declarations_are_checked_only_for_selected_subjects() {
    let generator_build = "use {omega}/build/filesystem.omg as fs;\n\
machine build(plan: @mutable BuildPlan) blocks? {\n\
    _ = blocks? |fs|::create_dir(\"out\");\n\
    _ = blocks? |fs|::write_all(\"out/api.omg\", \"public machine count(value: u64) -> u64 { value }\\n\");\n\
    _ = blocks? |fs|::write_all(\"out/generated.omg\", \"public machine unused_generated(count: u64) -> u64 { count + 1u64 }\\n\");\n\
    _ = blocks? |fs|::write_all(\"out/next.omg\", \"machine build(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: \\\"acceptance_vendor\\\" }; }\\n\");\n\
    let directory: BuildPath = Build::output_path(plan, \"out\");\n\
    plan.package_root = BuildPackageRoot::Directory { path: directory };\n\
    plan.product = BuildProduct::InterpretedBuild { entry: \"next.omg\" };\n\
}\n";
    let workspace = SubjectWorkspace {
        vendor_build: generator_build.to_owned(),
        ..SubjectWorkspace::valid()
    };
    let root = workspace.write("generated_unused_subject");

    // As a dependency, the unimported generated file stays outside the consumer's subjects.
    assert_accepted(&root);
    // Checking the generating package itself fails on its unused invalid generated machine.
    assert_refused_in(&root.join("../vendor"), "unused_generated");

    // Selecting the dependency with Build::validate also checks its generated inventory.
    let validating = build_manifest::insert_before_first_bind(
        APP_BUILD,
        "    Build::validate(builder, @vendor_registration);",
    );
    project::write(&root, &[("build.omg", &validating)]);
    assert_refused_in(&root, "unused_generated");
}

#[test]
fn a_root_helper_may_validate_while_a_dependency_build_cannot_enlarge_consumer_subjects() {
    let root = SubjectWorkspace::valid().write("helper_and_transitive_isolation");
    project::write(
        &root,
        &[
            (
                "../leaf/build.omg",
                &build_manifest::package_manifest("acceptance_leaf", "", ""),
            ),
            (
                "../leaf/api.omg",
                "public machine leaf_count(value: u64) -> u64 { value }\n\
                 public machine unused_leaf(count: u64) -> u64 { count + 1u64 }\n",
            ),
            // `vendor` validates its direct dependency `leaf`. That widens `vendor`'s
            // own check, never `app`'s subject set.
            (
                "../vendor/build.omg",
                &build_manifest::package_manifest(
                    "acceptance_vendor",
                    "use {omega}/build/dependency.omg;",
                    "    mutable leaf_dep: DependencyDescription = |dependency|::from_source(Source::Path { location: \"../leaf\" });\n\
    |dependency|::with_alias(@mutable leaf_dep, \"leaf\");\n\
    let leaf_reg: DependencyRegistration = Build::dependency(builder, leaf_dep);\n\
    Build::validate(builder, @leaf_reg);",
                ),
            ),
            (
                "../vendor/api.omg",
                "use {leaf}/api.omg as leaf;\n\
                 public machine count(value: u64) -> u64 { |leaf|::leaf_count(value) }\n",
            ),
        ],
    );

    assert_refused_in(&root.join("../vendor"), "unused_leaf");
    assert_accepted(&root);

    // A root helper using the root's BuildPlan and registration can validate `vendor`
    // without promoting transitive `leaf` into a full-package subject.
    let helper_build = format!(
        "{}\nmachine select_validation(plan: @mutable BuildPlan, dep: @DependencyRegistration) {{\n    Build::validate(plan, dep);\n}}\n",
        build_manifest::insert_before_first_bind(
            APP_BUILD,
            "    select_validation(builder, @vendor_registration);",
        )
    );
    project::write(&root, &[("build.omg", &helper_build)]);
    let stdout = assert_accepted(&root);
    assert!(stdout.contains(VALIDATED_VENDOR_LINE), "{stdout}");
    assert!(
        !stdout.contains("validated package acceptance_leaf"),
        "{stdout}"
    );

    // Adding an unused invalid machine to `vendor` itself fails through the root helper.
    project::write(
        &root,
        &[(
            "../vendor/unused.omg",
            "public machine unused_vendor(count: u64) -> u64 { count + 1u64 }\n",
        )],
    );
    assert_refused_in(&root, "unused_vendor");
}

#[test]
fn incoming_binding_checks_its_build_declarations_and_admission_checks_unused_dependency() {
    let root = SubjectWorkspace::valid().write("incoming_build_and_admission");
    project::write(
        &root,
        &[
            (
                "../build_tools/build.omg",
                &format!(
                    "{}machine unused_tool_build(count: u64) -> u64 {{ count + 1u64 }}\n",
                    build_manifest::package_manifest("build_tools", "", "")
                ),
            ),
            (
                "../build_tools/api.omg",
                "public machine ok() -> u64 { 1u64 }\n",
            ),
            (
                "build.omg",
                &preparing_dependency_build("../build_tools", "tools", false),
            ),
            (
                "configure.omg",
                &build_manifest::package_manifest(
                    "consumer",
                    "use {omega}/build/dependency.omg;",
                    "    _ = |dependency|::input(builder, \"tools\");",
                ),
            ),
            ("main.omg", "public machine main() {}\n"),
        ],
    );
    assert_accepted(&root);

    project::write(
        &root,
        &[(
            "configure.omg",
            &build_manifest::package_manifest(
                "consumer",
                "use {omega}/build/dependency.omg;",
                "    let tools: PackageBinding = |dependency|::input(builder, \"tools\");\n\
    Build::validate(builder, @tools);",
            ),
        )],
    );
    assert_refused_in(&root, "unused_tool_build");

    // Package admission (`omega packages update`) validates the entire admitted
    // dependency revision, including unused invalid declarations.
    let admitted = SubjectWorkspace {
        vendor_main: format!(
            "{VENDOR_MAIN}public machine unused_admitted(count: u64) -> u64 {{ count + 1u64 }}\n"
        ),
        ..SubjectWorkspace::valid()
    }
    .write("admission_unused_invalid");
    let stderr = project::assert_omega_refused(
        &admitted,
        &[
            "packages",
            "update",
            "--offline",
            "--target",
            "linux_x86_64",
            "--dangerously-accept-all",
        ],
        &[UNPROVED_OVERFLOW, "unused_admitted"],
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
    let samples = support::repository_root().join("samples/spec");
    let application_dir = Path::new("language/checked_dependency_reuse");
    let dependency_dir = Path::new("support/checked_dependency_reuse");
    let scratch_directory = project::stage("checked-count-contract", &[]);
    for relative_directory in [application_dir, dependency_dir] {
        let staged = scratch_directory.path().join(relative_directory);
        std::fs::create_dir_all(&staged).unwrap();
        for file_name in ["build.omg", "main.omg"] {
            std::fs::copy(
                samples.join(relative_directory).join(file_name),
                staged.join(file_name),
            )
            .unwrap();
        }
    }
    let root = scratch_directory.path().join(application_dir);
    assert_accepted(&root);

    let provider_path = scratch_directory
        .path()
        .join(dependency_dir)
        .join("main.omg");
    let source = std::fs::read_to_string(&provider_path).unwrap();
    let (before, after) = source.split_once("ensures result == value").unwrap();
    std::fs::write(provider_path, format!("{before}{after}")).unwrap();
    assert_refused_containing(&root, &[], &["local `difference`", UNPROVED_OVERFLOW]);
}
