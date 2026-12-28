// Verifies registered test adapters that supply mutable fixtures, enforce calling the selected test on every normal return, and observe outputs on both engines.

use super::project;

use std::process::Output;

const BUILD: &str = include_str!("../../fixtures/build/run/registered_test_adapter/build.omg");
const PRODUCT: &str = include_str!("../../fixtures/build/run/registered_test_adapter/main.omg");
const CALL: &str = "    Test(@mutable fixture);";

fn compare(build: &str, product: &str, target: &str) -> (bool, String) {
    let build = build.replace("linux_x86_64", target);
    let package = project::stage(
        "omega-registered-test-adapter",
        &[("main.omg", product), ("build.omg", &build)],
    );
    let Output {
        status,
        stdout,
        stderr,
    } = project::omega(
        package.path(),
        &["build", "--compare-tests", "--target", target, "build.omg"],
    );
    (
        status.success(),
        format!(
            "{}{}",
            String::from_utf8_lossy(&stdout),
            String::from_utf8_lossy(&stderr)
        ),
    )
}

fn result_for<'a>(output: &'a str, test: &str) -> &'a str {
    let label = format!("test `{test}` in group `Checks::modify`");
    output
        .lines()
        .find(|line| line.contains(&label))
        .unwrap_or_else(|| panic!("missing result for {test}\n{output}"))
}

#[test]
fn a_trapping_callback_preserves_the_adapters_own_trap_dependency() {
    // The adapter checks the mutated fixture. Both callbacks also check
    // the initial value. Plan each specialization separately on a Psi target.
    let build = BUILD.replace("linux_x86_64", "wasm32_wasi");
    let package = project::stage(
        "omega-adapter-shared-trap",
        &[("main.omg", PRODUCT), ("build.omg", &build)],
    );
    let (passed, output) = project::status(&project::omega(
        package.path(),
        &["run", "--tests", "--target", "wasm32_wasi", "build.omg"],
    ));
    assert!(passed, "{output}");
    for name in ["edit", "second"] {
        assert!(
            result_for(&output, name).contains("passed on Psi interpreter"),
            "{output}"
        );
    }
}

#[test]
fn each_test_receives_fresh_registers_and_hands_them_back_on_both_engines() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let (passed, output) = compare(BUILD, PRODUCT, host.target_name());
    assert!(passed, "{output}");
    for name in ["edit", "second"] {
        let result = result_for(&output, name);
        assert!(
            result.contains("passed on Psi interpreter, native"),
            "{output}"
        );
        assert!(result.contains("native/Psi comparison agrees"), "{output}");
    }

    let wrong_write = PRODUCT.replace("view.transmit = 9u8;", "view.transmit = 11u8;");
    let (passed, output) = compare(BUILD, &wrong_write, host.target_name());
    assert!(!passed, "{output}");
    let edit = result_for(&output, "edit");
    assert!(
        edit.contains("crashed with Trap") && edit.contains("native/Psi comparison agrees"),
        "{output}"
    );
    let second = result_for(&output, "second");
    assert!(
        second.contains("passed on Psi interpreter, native")
            && second.contains("native/Psi comparison agrees"),
        "{output}"
    );
}

#[test]
fn an_adapter_receives_only_the_satisfiers_of_its_concrete_requirement() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let group = "Checks<Primary>::modify";
    let build = BUILD.replace("Checks::modify", group);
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
    let (passed, output) = compare(&build, &product, host.target_name());
    assert!(passed, "{output}");
    assert!(
        output.lines().any(
            |line| line.contains("test `edit` in group `Checks<Primary>::modify`")
                && line.contains("passed on Psi interpreter, native")
                && line.contains("native/Psi comparison agrees")
        ),
        "{output}"
    );
    assert!(!output.contains("test `second` in group"), "{output}");
}

#[test]
fn an_adapter_must_call_the_selected_test_on_each_normal_return() {
    // The unconditional bypass passes the adapter's handback check. A run
    // that merely executed this body would falsely report a passing test.
    let skipped = PRODUCT.replace(CALL, "    fixture.transmit = 9u8;");
    let (before, rest) = PRODUCT.split_once(CALL).unwrap();
    let (_, after) = rest.split_once("    machine done() {}").unwrap();
    let conditional = format!(
        "{before}    transition fixture.transmit == 3u8 {{
        true -> done(),
        _ -> Test(@mutable fixture)
    }}
    machine done() {{}}{after}"
    );
    // For edit, second is a valid handback but a different machine.
    let sibling = PRODUCT.replace(CALL, "    second(@mutable fixture);");
    for product in [skipped, conditional, sibling] {
        let (passed, output) = compare(BUILD, &product, "linux_x86_64");
        assert!(!passed, "{output}");
        let refused = output.lines().any(|line| {
            line.contains("test adapter `registers_fixture`")
                && line.contains("selected test `edit`")
        });
        assert!(refused, "{output}");
        assert!(
            !output
                .lines()
                .any(|line| line.contains("test `edit` in group")
                    && line.contains("native/Psi comparison agrees")),
            "{output}"
        );
    }
}

#[test]
fn an_adapter_observes_returned_values_and_mutated_fields_across_both_engines() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let target = host.target_name();
    let (
        build_imports,
        build_deps,
        calling_imports,
        calling_clause,
        binding,
        write_signature,
        write_call,
    ) = match host {
        target::TargetProfile::WindowsX64 | target::TargetProfile::WindowsArm64 => (
            "",
            "",
            "",
            "",
            format!(
                r#"Build::bind_native::<|app|::Out::write>(builder, {target},
        |native|::ForeignBinding::DllImport {{ import: |native|::DllImport::PeByName {{ library: "msvcrt.dll", export: "_write" }} }});"#
            ),
            "machine write(fd: i32, byte: @u8, count: u32) -> i32",
            "let _: i32 = Out::write(1, @value, 1u32);",
        ),
        target::TargetProfile::LinuxX64 => (
            "use {omega}/build/dependency.omg;\n",
            r#"    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 0] = [];
    _ = |dependency|::add(builder, system, @allowed[..]);
"#,
            "use {system}/calling/calling.omg as abi;\nuse {system}/calling/platforms/posix/byte_view_calling.omg as byte_views;\n",
            ": |abi|::Calling<|byte_views|::LinuxX86ByteViewCalling>",
            format!(
                r#"Build::bind_native::<|app|::Out::write>(builder, {target}, |native|::ForeignBinding::Syscall {{ number: 1 }});"#
            ),
            "machine write(fd: i32, byte: @u8, count: u64) -> i64",
            "let _: i64 = Out::write(1, @value, 1u64);",
        ),
        target::TargetProfile::LinuxArm64 => (
            "use {omega}/build/dependency.omg;\n",
            r#"    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 0] = [];
    _ = |dependency|::add(builder, system, @allowed[..]);
"#,
            "use {system}/calling/calling.omg as abi;\nuse {system}/calling/platforms/posix/byte_view_calling.omg as byte_views;\n",
            ": |abi|::Calling<|byte_views|::LinuxArm64ByteViewCalling>",
            format!(
                r#"Build::bind_native::<|app|::Out::write>(builder, {target}, |native|::ForeignBinding::Syscall {{ number: 64 }});"#
            ),
            "machine write(fd: i32, byte: @u8, count: u64) -> i64",
            "let _: i64 = Out::write(1, @value, 1u64);",
        ),
        _ => return,
    };
    let build = format!(
        r#"use main.omg as app;
{build_imports}use {{omega}}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "observed_value_and_field" }};
{build_deps}    Build::bind(builder, {target}::ProgramEntry, |app|::main);
    {binding}
    let group: TestGroup = builder.tests.group::<|app|::Checks::compute, observe_value_and_field>();
    TestGroup::expect(group, TestOutput::Stdout, "AB");
}}"#
    );
    let product = format!(
        r#"use {{omega}}/language/core/authority/process_authority.omg;
{calling_imports}
boundary trait Out{calling_clause} {{
    {write_signature} reaches |process_authority|::StandardOutput;
}}

data Registers {{ status: u32; transmit: u8; }}

trait Checks {{
    machine compute(view: @mutable Registers) -> u8 reaches none crashes? Trap;
}}

machine first_check(view: @mutable Registers) -> u8 satisfies Checks::compute reaches none {{
    view.transmit = 66u8;
    65u8
}}

machine second_check(view: @mutable Registers) -> u8 satisfies Checks::compute reaches none {{
    view.transmit = 66u8;
    65u8
}}

machine emit(value: u8) reaches |process_authority|::StandardOutput {{
    {write_call}
}}

data ObserveRegisterTest = machine(view: @mutable Registers) -> u8 reaches none crashes? Trap;
machine observe_value_and_field<const Test: ObserveRegisterTest>()
reaches |process_authority|::StandardOutput
crashes? Trap
{{
    mutable fixture: Registers = Registers {{ status: 41u32, transmit: 3u8 }};
    let returned: u8 = Test(@mutable fixture);
    emit(returned);
    emit(fixture.transmit);
}}

machine main() {{}}"#
    );

    let (passed, output) = compare(&build, &product, target);
    assert!(passed, "{output}");
    for name in ["first_check", "second_check"] {
        let label = format!("test `{name}` in group `Checks::compute`");
        let row = output
            .lines()
            .find(|line| line.contains(&label))
            .unwrap_or_else(|| panic!("missing result for {name}\n{output}"));
        assert!(
            row.contains("passed on Psi interpreter, native")
                && row.contains("native/Psi comparison agrees"),
            "{row}"
        );
    }

    let wrong_expected = build.replace(r#""AB""#, r#""AC""#);
    let (passed, output) = compare(&wrong_expected, &product, target);
    assert!(!passed, "{output}");
    for name in ["first_check", "second_check"] {
        let label = format!("test `{name}` in group `Checks::compute`");
        let row = output
            .lines()
            .find(|line| line.contains(&label))
            .unwrap_or_else(|| panic!("missing result for {name}\n{output}"));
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
