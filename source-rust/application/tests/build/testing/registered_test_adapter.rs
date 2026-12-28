// Verifies registered test adapters that supply mutable fixtures, enforce calling the selected
// test on every normal return, and observe outputs on both engines.

use super::{assert_test_agreed_both_engines, project, test_report_row};

const BUILD: &str = include_str!("../../fixtures/build/run/registered_test_adapter/build.omg");
const PRODUCT: &str = include_str!("../../fixtures/build/run/registered_test_adapter/main.omg");
const CALL: &str = "    Test(@mutable fixture);";

fn compare(build_source: &str, product_source: &str, target_name: &str) -> (bool, String) {
    let manifest = build_source.replace("linux_x86_64", target_name);
    let (_, output, report) = project::stage_and_run(
        "omega-registered-test-adapter",
        &[("main.omg", product_source), ("build.omg", &manifest)],
        &[
            "build",
            "--compare-tests",
            "--target",
            target_name,
            "build.omg",
        ],
    );
    (output.status.success(), report)
}

#[test]
fn a_trapping_callback_preserves_the_adapters_own_trap_dependency() {
    // The adapter checks the mutated fixture. Both callbacks also check
    // the initial value. Plan each specialization separately on a Psi target.
    let manifest = BUILD.replace("linux_x86_64", "wasm32_wasi");
    let (_, report) = project::stage_and_assert_omega_succeeds(
        "omega-adapter-shared-trap",
        &[("main.omg", PRODUCT), ("build.omg", &manifest)],
        &["run", "--tests", "--target", "wasm32_wasi", "build.omg"],
    );
    for test_name in ["edit", "second"] {
        assert!(
            test_report_row(&report, test_name, "Checks::modify")
                .contains("passed on Psi interpreter"),
            "{report}"
        );
    }
}

#[test]
fn each_test_receives_fresh_registers_and_hands_them_back_on_both_engines() {
    let Some(host_profile) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let (passed, report) = compare(BUILD, PRODUCT, host_profile.target_name());
    assert!(passed, "{report}");
    for test_name in ["edit", "second"] {
        assert_test_agreed_both_engines(&report, test_name, "Checks::modify");
    }

    let wrong_write = PRODUCT.replace("view.transmit = 9u8;", "view.transmit = 11u8;");
    let (passed, report) = compare(BUILD, &wrong_write, host_profile.target_name());
    assert!(!passed, "{report}");
    let edit_row = test_report_row(&report, "edit", "Checks::modify");
    assert!(
        edit_row.contains("crashed with Trap") && edit_row.contains("native/Psi comparison agrees"),
        "{report}"
    );
    assert_test_agreed_both_engines(&report, "second", "Checks::modify");
}

#[test]
fn an_adapter_receives_only_the_satisfiers_of_its_concrete_requirement() {
    let Some(host_profile) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let group_name = "Checks<Primary>::modify";
    let manifest = BUILD.replace("Checks::modify", group_name);
    let product = PRODUCT
        .replace(
            "trait Checks {",
            "data Primary {}\ndata Alternate {}\ntrait Checks<Which> {",
        )
        .replacen(
            "satisfies Checks::modify",
            "satisfies Checks<Primary>::modify",
            1,
        )
        .replace(
            "satisfies Checks::modify",
            "satisfies Checks<Alternate>::modify",
        );
    let (passed, report) = compare(&manifest, &product, host_profile.target_name());
    assert!(passed, "{report}");
    assert_test_agreed_both_engines(&report, "edit", group_name);
    assert!(!report.contains("test `second` in group"), "{report}");
}

#[test]
fn an_adapter_must_call_the_selected_test_on_each_normal_return() {
    // The unconditional bypass passes the adapter's handback check. A run
    // that merely executed this body would falsely report a passing test.
    let skipped = PRODUCT.replace(CALL, "    fixture.transmit = 9u8;");
    let (before, rest) = PRODUCT.split_once(CALL).unwrap();
    let (_, after) = rest.split_once("    machine done() {}").unwrap();
    let conditional = format!(
        "{before}    transition fixture.transmit == 3u8 {{\n\
        true -> done(),\n\
        _ -> Test(@mutable fixture)\n\
    }}\n\
    machine done() {{}}{after}"
    );
    // For edit, second is a valid handback but a different machine.
    let sibling = PRODUCT.replace(CALL, "    second(@mutable fixture);");
    for product in [skipped, conditional, sibling] {
        let (passed, report) = compare(BUILD, &product, "linux_x86_64");
        assert!(!passed, "{report}");
        assert!(
            report.lines().any(|line| {
                line.contains("test adapter `registers_fixture`")
                    && line.contains("selected test `edit`")
            }),
            "{report}"
        );
        assert!(
            !report.lines().any(|line| {
                line.contains("test `edit` in group")
                    && line.contains("native/Psi comparison agrees")
            }),
            "{report}"
        );
    }
}

#[test]
fn an_adapter_observes_returned_values_and_mutated_fields_across_both_engines() {
    let Some(host_profile) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let target_name = host_profile.target_name();
    let linux_deps = "    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: \"system\" });\n\
    let allowed: [BoundaryServiceReference; 0] = [];\n\
    _ = |dependency|::add(builder, system, @allowed[..]);\n";
    let linux_calling = "use {system}/calling/calling.omg as abi;\nuse {system}/calling/platforms/posix/byte_view_calling.omg as byte_views;\n";
    let (
        build_imports,
        build_deps,
        calling_imports,
        calling_clause,
        binding,
        write_signature,
        write_call,
    ) = match host_profile {
        target::TargetProfile::WindowsX64 | target::TargetProfile::WindowsArm64 => (
            "",
            "",
            "",
            "",
            format!(
                "Build::bind_native::<|app|::Out::write>(builder, {target_name},\n\
        |native|::ForeignBinding::DllImport {{ import: |native|::DllImport::PeByName {{ library: \"msvcrt.dll\", export: \"_write\" }} }});"
            ),
            "machine write(fd: i32, byte: @u8, count: u32) -> i32",
            "let _: i32 = Out::write(1, @value, 1u32);",
        ),
        target::TargetProfile::LinuxX64 => (
            "use {omega}/build/dependency.omg;\n",
            linux_deps,
            linux_calling,
            ": |abi|::Calling<|byte_views|::LinuxX86ByteViewCalling>",
            format!(
                "Build::bind_native::<|app|::Out::write>(builder, {target_name}, |native|::ForeignBinding::Syscall {{ number: 1 }});"
            ),
            "machine write(fd: i32, byte: @u8, count: u64) -> i64",
            "let _: i64 = Out::write(1, @value, 1u64);",
        ),
        target::TargetProfile::LinuxArm64 => (
            "use {omega}/build/dependency.omg;\n",
            linux_deps,
            linux_calling,
            ": |abi|::Calling<|byte_views|::LinuxArm64ByteViewCalling>",
            format!(
                "Build::bind_native::<|app|::Out::write>(builder, {target_name}, |native|::ForeignBinding::Syscall {{ number: 64 }});"
            ),
            "machine write(fd: i32, byte: @u8, count: u64) -> i64",
            "let _: i64 = Out::write(1, @value, 1u64);",
        ),
        _ => return,
    };
    let build_source = format!(
        "use main.omg as app;\n\
{build_imports}use {{omega}}/language/core/process/external_binding.omg as native;\n\
machine build(builder: @mutable BuildPlan) {{\n\
    builder.product = BuildProduct::Application {{ name: \"observed_value_and_field\" }};\n\
{build_deps}    Build::bind(builder, {target_name}::ProgramEntry, |app|::main);\n\
    {binding}\n\
    let group: TestGroup = builder.tests.group::<|app|::Checks::compute, observe_value_and_field>();\n\
    TestGroup::expect(group, TestOutput::Stdout, \"AB\");\n\
}}"
    );
    let product_source = format!(
        "use {{omega}}/language/core/authority/process_authority.omg;\n\
{calling_imports}\n\
boundary trait Out{calling_clause} {{\n\
    {write_signature} reaches |process_authority|::StandardOutput;\n\
}}\n\
data Registers {{ status: u32; transmit: u8; }}\n\
trait Checks {{ machine compute(view: @mutable Registers) -> u8 reaches none crashes? Trap; }}\n\
machine first_check(view: @mutable Registers) -> u8 satisfies Checks::compute reaches none {{ view.transmit = 66u8; 65u8 }}\n\
machine second_check(view: @mutable Registers) -> u8 satisfies Checks::compute reaches none {{ view.transmit = 66u8; 65u8 }}\n\
machine emit(value: u8) reaches |process_authority|::StandardOutput {{ {write_call} }}\n\
data ObserveRegisterTest = machine(view: @mutable Registers) -> u8 reaches none crashes? Trap;\n\
machine observe_value_and_field<const Test: ObserveRegisterTest>() reaches |process_authority|::StandardOutput crashes? Trap {{\n\
    mutable fixture: Registers = Registers {{ status: 41u32, transmit: 3u8 }};\n\
    let returned: u8 = Test(@mutable fixture);\n\
    emit(returned);\n\
    emit(fixture.transmit);\n\
}}\n\
machine main() {{}}"
    );

    let (passed, report) = compare(&build_source, &product_source, target_name);
    assert!(passed, "{report}");
    for test_name in ["first_check", "second_check"] {
        assert_test_agreed_both_engines(&report, test_name, "Checks::compute");
    }

    let wrong_expected = build_source.replace(r#""AB""#, r#""AC""#);
    let (passed, report) = compare(&wrong_expected, &product_source, target_name);
    assert!(!passed, "{report}");
    for test_name in ["first_check", "second_check"] {
        let row = test_report_row(&report, test_name, "Checks::compute");
        assert!(
            row.contains(
                "failed on the Psi interpreter engine: stdout byte 1: expected 0x43, observed 0x42"
            ) && row.contains(
                "failed on the native engine: stdout byte 1: expected 0x43, observed 0x42"
            ) && row.contains("native/Psi comparison agrees"),
            "{row}"
        );
    }
}
