// End-to-end checks for token-bearing boundary operators, provider-aware constant evaluation,
// and inherited boundary-receiver ownership across Psi and native builds.

use super::{build_manifest, project};
use std::process::ExitStatus;

#[derive(Clone, Copy)]
enum Invocation {
    Interpret,   // Lower and execute through `omega run` (Psi interpreter).
    BuildAndRun, // Compile a native executable and run it on the host.
}

fn run_fixture(
    invocation: Invocation,
    case_name: &str,
    program_source: &str,
    build_source: &str,
) -> (ExitStatus, String) {
    let scratch_directory = project::stage(
        case_name,
        &[("main.omg", program_source), ("build.omg", build_source)],
    );
    let build_inputs = [
        "build.omg",
        "--build-input",
        "build.omg",
        "--build-input",
        "main.omg",
    ];
    let output = match invocation {
        Invocation::Interpret => project::omega(
            scratch_directory.path(),
            &[&["run"][..], &build_inputs].concat(),
        ),
        Invocation::BuildAndRun => project::build_and_run(scratch_directory.path(), &build_inputs),
    };
    (output.status, project::combined_output(&output))
}

fn assert_both_engines_return(case_name: &str, program_source: &str, build_source: &str) {
    for invocation in [Invocation::Interpret, Invocation::BuildAndRun] {
        let (status, report) = run_fixture(invocation, case_name, program_source, build_source);
        assert!(status.success(), "{report}");
        if matches!(invocation, Invocation::BuildAndRun) {
            assert!(report.is_empty(), "{report}");
        }
    }
}

fn assert_both_engines_trap(case_name: &str, program_source: &str, build_source: &str) {
    for invocation in [Invocation::Interpret, Invocation::BuildAndRun] {
        let (status, report) = run_fixture(invocation, case_name, program_source, build_source);
        assert!(!status.success(), "{report}");
        match invocation {
            Invocation::Interpret => assert!(report.contains("Psi crash: Trap"), "{report}"),
            Invocation::BuildAndRun => assert!(report.is_empty(), "{report}"),
        }
    }
}

fn provider_manifest(product_name: &str, targets: &[&str], provider_statements: &str) -> String {
    build_manifest::hosted_application_manifest(
        product_name,
        "|app|::entry",
        targets,
        &[],
        &[],
        &[],
        provider_statements,
    )
}

#[test]
fn token_bearing_boundary_trait_provider_agrees_between_native_and_psi() {
    let Some(host_profile) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let host_target = host_profile.target_name();
    let program = |body: &str| {
        format!(
            "public data Buffer {{}}\n\
public boundary trait BufferIndex {{ machine [] index(items: @Buffer, index: u32) -> u8 reaches none; }}\n\
public NativeIndex satisfies BufferIndex {{ machine index(items: @Buffer, index: u32) -> u8 reaches none {{ {body} }} }}\n\
machine entry() crashes? Trap {{\n\
    let b: Buffer = Buffer {{}};\n\
    let a: u8 = BufferIndex::index(@b, 0u32);\n\
    transition a == 42u8 {{ true -> done(), _ -> bad() }}\n\
    machine done() {{}}\n\
    machine bad() crashes Trap {{ crash Trap; }}\n\
}}"
        )
    };
    let manifest = provider_manifest(
        "token_boundary_provider",
        &[host_target],
        &format!(
            "    Build::select_provider::<|app|::BufferIndex, |app|::NativeIndex>(builder, {host_target});"
        ),
    );
    assert_both_engines_return("token-boundary-ok", &program("42u8"), &manifest);
    assert_both_engines_trap("token-boundary-trap", &program("7u8"), &manifest);
}

#[test]
fn provider_aware_constant_evaluates_under_selected_provider_in_native_and_psi() {
    let Some(host_profile) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let host_target = host_profile.target_name();
    // Covers both a direct provider call and a transitive provider dependency in a const initializer.
    let source = "boundary trait Inner {\n\
    machine step(value: u32) -> u32 requires value <= 10 ensures result <= 11 reaches none;\n\
}\n\
boundary trait Outer {\n\
    machine go(value: u32) -> u32 requires value <= 10 ensures result <= 12 reaches none;\n\
}\n\
NativeInner satisfies Inner {\n\
    machine step(value: u32) -> u32 requires value <= 10 ensures result <= 11 reaches none { value + 1 }\n\
}\n\
NativeOuter satisfies Outer {\n\
    machine go(value: u32) -> u32 requires value <= 10 ensures result <= 12 reaches none { Inner::step(value) + 1 }\n\
}\n\
const DIRECT: u32 = Inner::step(3);\n\
const TRANSITIVE: u32 = Outer::go(3);\n\
machine entry() crashes? Trap {\n\
    transition DIRECT == 4 && TRANSITIVE == 5 { true -> done(), _ -> bad() }\n\
    machine done() {}\n\
    machine bad() crashes Trap { crash Trap; }\n\
}";
    let manifest = provider_manifest(
        "provider_constant",
        &[host_target],
        &format!(
            "    Build::select_provider::<|app|::Inner, |app|::NativeInner>(builder, {host_target});\n\
             \x20   Build::select_provider::<|app|::Outer, |app|::NativeOuter>(builder, {host_target});"
        ),
    );
    assert_both_engines_return("provider-constant-ok", source, &manifest);
}

#[test]
fn provider_aware_constant_rejects_conflicting_providers_across_targets() {
    let source = "boundary trait Service {\n\
    machine go(value: u32) -> u32 requires value <= 10 ensures result <= 11 reaches none;\n\
}\n\
First satisfies Service {\n\
    machine go(value: u32) -> u32 requires value <= 10 ensures result <= 11 reaches none { value + 1 }\n\
}\n\
Second satisfies Service {\n\
    machine go(value: u32) -> u32 requires value <= 10 ensures result <= 11 reaches none { value }\n\
}\n\
const COMPUTED: u32 = Service::go(3);\n\
machine entry() crashes? Trap {\n\
    transition COMPUTED == 4 { true -> done(), _ -> bad() }\n\
    machine done() {}\n\
    machine bad() crashes Trap { crash Trap; }\n\
}";
    let manifest = provider_manifest(
        "provider_constant_conflict",
        &["windows_x86_64", "linux_x86_64"],
        "    Build::select_provider::<|app|::Service, |app|::First>(builder, windows_x86_64);\n\
    Build::select_provider::<|app|::Service, |app|::Second>(builder, linux_x86_64);",
    );
    project::stage_and_assert_omega_refused(
        "provider-constant-conflict",
        &[("main.omg", source), ("build.omg", &manifest)],
        &[
            "--check",
            "--target",
            "windows_x86_64",
            "--target",
            "linux_x86_64",
            "build.omg",
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
        ],
        &["requires one checked provider", "Service::go"],
    );
}

#[test]
fn provider_aware_constant_rejects_independent_and_unselected_providers() {
    let Some(host_profile) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let host_target = host_profile.target_name();
    let source = "boundary trait Service {\n\
    machine go(value: u32) -> u32 requires value <= 10 ensures result <= 11 reaches none;\n\
}\n\
Native satisfies Service {\n\
    machine go(value: u32) -> u32 requires value <= 10 ensures result <= 11 reaches none { value + 1 }\n\
}\n\
const COMPUTED: u32 = Service::go(3);\n\
machine entry() crashes? Trap {\n\
    transition COMPUTED == 4 { true -> done(), _ -> bad() }\n\
    machine done() {}\n\
    machine bad() crashes Trap { crash Trap; }\n\
}";
    let independent_manifest = provider_manifest(
        "provider_constant_independent",
        &[host_target],
        &format!(
            "    Build::select_provider::<|app|::Service, |app|::Native>(builder, {host_target}, CompositionMode::Independent);"
        ),
    );
    let (status, report) = run_fixture(
        Invocation::Interpret,
        "provider-constant-independent",
        source,
        &independent_manifest,
    );
    assert!(
        !status.success() && report.contains("requires separate component approval"),
        "{report}"
    );

    let unselected_manifest = provider_manifest("provider_constant_unselected", &[host_target], "");
    let (status, report) = run_fixture(
        Invocation::Interpret,
        "provider-constant-unselected",
        source,
        &unselected_manifest,
    );
    assert!(
        !status.success() && report.contains("has no unique checked implementation"),
        "{report}"
    );
}

#[test]
fn shared_inherited_boundary_receiver_accepts_single_owner_and_rejects_competing_owners() {
    let Some(host_profile) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let host_target = host_profile.target_name();
    let program = |ping_value: &str| {
        format!(
            "public boundary trait Base {{ machine ping() -> u32 reaches none; }}\n\
public boundary trait Left : Base {{ machine left_op() -> u32 reaches none; }}\n\
public boundary trait Right : Base {{ machine right_op() -> u32 reaches none; }}\n\
public LeftImpl satisfies Left {{\n\
    machine ping() -> u32 reaches none {{ {ping_value} }}\n\
    machine left_op() -> u32 reaches none {{ 10u32 }}\n\
}}\n\
public RightImpl satisfies Right {{\n\
    machine ping() -> u32 reaches none {{ 2u32 }}\n\
    machine right_op() -> u32 reaches none {{ 20u32 }}\n\
}}\n\
machine entry() crashes? Trap {{\n\
    let p: u32 = Left::ping();\n\
    let l: u32 = Left::left_op();\n\
    transition p == 1u32 && l == 10u32 {{ true -> done(), _ -> bad() }}\n\
    machine done() {{}}\n\
    machine bad() crashes Trap {{ crash Trap; }}\n\
}}"
        )
    };
    let single_owner_manifest = provider_manifest(
        "shared_receiver_single",
        &[host_target],
        &format!(
            "    Build::select_provider::<|app|::Left, |app|::LeftImpl>(builder, {host_target});"
        ),
    );
    let competing_owners_manifest = provider_manifest(
        "shared_receiver_conflict",
        &[host_target],
        &format!(
            "    Build::select_provider::<|app|::Left, |app|::LeftImpl>(builder, {host_target});\n\
             \x20   Build::select_provider::<|app|::Right, |app|::RightImpl>(builder, {host_target});"
        ),
    );
    assert_both_engines_return(
        "shared-receiver-single-ok",
        &program("1u32"),
        &single_owner_manifest,
    );
    assert_both_engines_trap(
        "shared-receiver-single-trap",
        &program("9u32"),
        &single_owner_manifest,
    );

    let (status, report) = run_fixture(
        Invocation::Interpret,
        "shared-receiver-conflict",
        &program("1u32"),
        &competing_owners_manifest,
    );
    assert!(
        !status.success() && report.contains("share an inherited boundary receiver"),
        "{report}"
    );
}
