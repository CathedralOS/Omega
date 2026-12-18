// End-to-end checks for token-bearing boundary operators, provider-aware constant evaluation, and inherited boundary-receiver ownership across Psi and native builds.

use super::project;
use std::process::ExitStatus;

#[derive(Clone, Copy)]
enum Invocation {
    Interpret,   // Lower and execute through `omega run` (Psi interpreter).
    BuildAndRun, // Compile a native executable and run it on the host.
}

fn run_fixture(
    invocation: Invocation,
    name: &str,
    source: &str,
    build: &str,
) -> (ExitStatus, String) {
    let scratch = project::stage(name, &[("main.omg", source), ("build.omg", build)]);
    let inputs = [
        "build.omg",
        "--build-input",
        "build.omg",
        "--build-input",
        "main.omg",
    ];
    let output = match invocation {
        Invocation::Interpret => project::omega(scratch.path(), &[&["run"][..], &inputs].concat()),
        Invocation::BuildAndRun => project::build_and_run(scratch.path(), &inputs),
    };
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    (output.status, report)
}

fn assert_normal_return(invocation: Invocation, (status, report): (ExitStatus, String)) {
    assert!(status.success(), "{report}");
    match invocation {
        Invocation::Interpret => {}
        Invocation::BuildAndRun => assert!(report.is_empty(), "{report}"),
    }
}

#[test]
fn token_bearing_boundary_trait_provider_agrees_between_native_and_psi() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let target = host.target_name();
    let program = |body: &str| {
        format!(
            r#"public data Buffer {{}}
public boundary trait BufferIndex {{
    machine [] index(items: @Buffer, index: u32) -> u8 reaches none;
}}
public NativeIndex satisfies BufferIndex {{
    machine index(items: @Buffer, index: u32) -> u8 reaches none {{ {body} }}
}}
machine entry() crashes? Trap {{
    let b: Buffer = Buffer {{}};
    let a: u8 = BufferIndex::index(@b, 0u32);
    transition a == 42u8 {{ true -> done(), _ -> bad() }}
    machine done() {{}}
    machine bad() crashes Trap {{ crash Trap; }}
}}"#
        )
    };
    let build = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "token_boundary_provider" }};
    Build::select_provider::<|app|::BufferIndex, |app|::NativeIndex>(builder, {target});
    Build::bind(builder, {target}::ProgramEntry, |app|::entry);
}}"#
    );
    for invocation in [Invocation::Interpret, Invocation::BuildAndRun] {
        assert_normal_return(
            invocation,
            run_fixture(invocation, "token-boundary-ok", &program("42u8"), &build),
        );
        let (status, report) =
            run_fixture(invocation, "token-boundary-trap", &program("7u8"), &build);
        assert!(!status.success(), "{report}");
        match invocation {
            Invocation::Interpret => assert!(report.contains("Psi crash: Trap"), "{report}"),
            Invocation::BuildAndRun => assert!(report.is_empty(), "{report}"),
        }
    }
}

#[test]
fn provider_aware_constant_evaluates_under_selected_provider_in_native_and_psi() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let target = host.target_name();
    // Covers both a direct provider call and a transitive provider dependency in a const initializer.
    let source = r#"boundary trait Inner {
    machine step(value: u32) -> u32 requires value <= 10 ensures result <= 11 reaches none;
}
boundary trait Outer {
    machine go(value: u32) -> u32 requires value <= 10 ensures result <= 12 reaches none;
}
NativeInner satisfies Inner {
    machine step(value: u32) -> u32 requires value <= 10 ensures result <= 11 reaches none {
        value + 1
    }
}
NativeOuter satisfies Outer {
    machine go(value: u32) -> u32 requires value <= 10 ensures result <= 12 reaches none {
        Inner::step(value) + 1
    }
}
const DIRECT: u32 = Inner::step(3);
const TRANSITIVE: u32 = Outer::go(3);
machine entry() crashes? Trap {
    transition DIRECT == 4 && TRANSITIVE == 5 { true -> done(), _ -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}"#;
    let build = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "provider_constant" }};
    Build::select_provider::<|app|::Inner, |app|::NativeInner>(builder, {target});
    Build::select_provider::<|app|::Outer, |app|::NativeOuter>(builder, {target});
    Build::bind(builder, {target}::ProgramEntry, |app|::entry);
}}"#
    );
    for invocation in [Invocation::Interpret, Invocation::BuildAndRun] {
        assert_normal_return(
            invocation,
            run_fixture(invocation, "provider-constant-ok", source, &build),
        );
    }
}

#[test]
fn provider_aware_constant_rejects_conflicting_providers_across_targets() {
    let source = r#"boundary trait Service {
    machine go(value: u32) -> u32 requires value <= 10 ensures result <= 11 reaches none;
}
First satisfies Service {
    machine go(value: u32) -> u32 requires value <= 10 ensures result <= 11 reaches none { value + 1 }
}
Second satisfies Service {
    machine go(value: u32) -> u32 requires value <= 10 ensures result <= 11 reaches none { value }
}
const COMPUTED: u32 = Service::go(3);
machine entry() crashes? Trap {
    transition COMPUTED == 4 { true -> done(), _ -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}"#;
    let build = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "provider_constant_conflict" };
    Build::select_provider::<|app|::Service, |app|::First>(builder, windows_x86_64);
    Build::select_provider::<|app|::Service, |app|::Second>(builder, linux_x86_64);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::entry);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry);
}"#;
    let scratch = project::stage(
        "provider-constant-conflict",
        &[("main.omg", source), ("build.omg", build)],
    );
    let output = project::omega(
        scratch.path(),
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
    );
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("requires one checked provider") && report.contains("Service::go"),
        "{report}"
    );
}

#[test]
fn provider_aware_constant_rejects_independent_and_unselected_providers() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let target = host.target_name();
    let source = r#"boundary trait Service {
    machine go(value: u32) -> u32 requires value <= 10 ensures result <= 11 reaches none;
}
Native satisfies Service {
    machine go(value: u32) -> u32 requires value <= 10 ensures result <= 11 reaches none { value + 1 }
}
const COMPUTED: u32 = Service::go(3);
machine entry() crashes? Trap {
    transition COMPUTED == 4 { true -> done(), _ -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}"#;
    let independent_build = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "provider_constant_independent" }};
    Build::select_provider::<|app|::Service, |app|::Native>(builder, {target}, CompositionMode::Independent);
    Build::bind(builder, {target}::ProgramEntry, |app|::entry);
}}"#
    );
    let (status, report) = run_fixture(
        Invocation::Interpret,
        "provider-constant-independent",
        source,
        &independent_build,
    );
    assert!(!status.success(), "{report}");
    assert!(
        report.contains("requires separate component approval"),
        "{report}"
    );

    let unselected_build = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "provider_constant_unselected" }};
    Build::bind(builder, {target}::ProgramEntry, |app|::entry);
}}"#
    );
    let (status, report) = run_fixture(
        Invocation::Interpret,
        "provider-constant-unselected",
        source,
        &unselected_build,
    );
    assert!(!status.success(), "{report}");
    assert!(
        report.contains("has no unique checked implementation"),
        "{report}"
    );
}

#[test]
fn shared_inherited_boundary_receiver_accepts_single_owner_and_rejects_competing_owners() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let target = host.target_name();
    let program = |ping_value: &str| {
        format!(
            r#"public boundary trait Base {{
    machine ping() -> u32 reaches none;
}}
public boundary trait Left : Base {{
    machine left_op() -> u32 reaches none;
}}
public boundary trait Right : Base {{
    machine right_op() -> u32 reaches none;
}}
public LeftImpl satisfies Left {{
    machine ping() -> u32 reaches none {{ {ping_value} }}
    machine left_op() -> u32 reaches none {{ 10u32 }}
}}
public RightImpl satisfies Right {{
    machine ping() -> u32 reaches none {{ 2u32 }}
    machine right_op() -> u32 reaches none {{ 20u32 }}
}}
machine entry() crashes? Trap {{
    let p: u32 = Left::ping();
    let l: u32 = Left::left_op();
    transition p == 1u32 && l == 10u32 {{ true -> done(), _ -> bad() }}
    machine done() {{}}
    machine bad() crashes Trap {{ crash Trap; }}
}}"#
        )
    };
    let single_owner_build = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "shared_receiver_single" }};
    Build::select_provider::<|app|::Left, |app|::LeftImpl>(builder, {target});
    Build::bind(builder, {target}::ProgramEntry, |app|::entry);
}}"#
    );
    let competing_owners_build = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "shared_receiver_conflict" }};
    Build::select_provider::<|app|::Left, |app|::LeftImpl>(builder, {target});
    Build::select_provider::<|app|::Right, |app|::RightImpl>(builder, {target});
    Build::bind(builder, {target}::ProgramEntry, |app|::entry);
}}"#
    );
    for invocation in [Invocation::Interpret, Invocation::BuildAndRun] {
        assert_normal_return(
            invocation,
            run_fixture(
                invocation,
                "shared-receiver-single-ok",
                &program("1u32"),
                &single_owner_build,
            ),
        );
        let (status, report) = run_fixture(
            invocation,
            "shared-receiver-single-trap",
            &program("9u32"),
            &single_owner_build,
        );
        assert!(!status.success(), "{report}");
        match invocation {
            Invocation::Interpret => assert!(report.contains("Psi crash: Trap"), "{report}"),
            Invocation::BuildAndRun => assert!(report.is_empty(), "{report}"),
        }
    }
    let (status, report) = run_fixture(
        Invocation::Interpret,
        "shared-receiver-conflict",
        &program("1u32"),
        &competing_owners_build,
    );
    assert!(!status.success(), "{report}");
    assert!(
        report.contains("share an inherited boundary receiver"),
        "{report}"
    );
}
