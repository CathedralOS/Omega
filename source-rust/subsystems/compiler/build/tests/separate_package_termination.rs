//! Termination promises must survive separately compiled package boundaries.
//!
//! Covers both independent component composition (`CompositionMode::Independent`)
//! and ordinary package dependencies:
//! - A terminating caller may invoke a terminating boundary requirement (including
//!   from inside a ranked loop) backed by a ranked provider in a separate package.
//! - A terminating caller is refused when invoking a `terminates?` boundary
//!   requirement, even when the selected provider body itself terminates.
//! - A `terminates?` provider cannot satisfy a terminating boundary requirement.
//! - A `terminates?` caller may invoke a `terminates?` boundary requirement.
//! - Direct dependency calls preserve ranked termination and refuse `terminates?`.

use std::path::{Path, PathBuf};
use target::TargetProfile;

fn repository_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(4)
        .expect("project-build crate sits four levels below repository root")
        .to_path_buf()
}

fn host_or_linux_target() -> (TargetProfile, &'static str) {
    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        (TargetProfile::MacosArm64, "macos_arm64")
    } else if cfg!(all(target_os = "macos", target_arch = "x86_64")) {
        (TargetProfile::MacosX64, "macos_x86_64")
    } else if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
        (TargetProfile::LinuxArm64, "linux_arm64")
    } else if cfg!(all(target_os = "windows", target_arch = "x86_64")) {
        (TargetProfile::WindowsX64, "windows_x86_64")
    } else if cfg!(all(target_os = "windows", target_arch = "aarch64")) {
        (TargetProfile::WindowsArm64, "windows_arm64")
    } else {
        (TargetProfile::LinuxX64, "linux_x86_64")
    }
}

fn check_app(
    name: &str,
    target: TargetProfile,
    build_source: &str,
    main_source: &str,
) -> Result<project_build::CheckedProduct, Vec<diagnostics::Diagnostic>> {
    let dir =
        platform_custody::temporary_directory::TemporaryDirectory::create(name, false).unwrap();
    let build_path = dir.path().join("build.omg");
    std::fs::write(&build_path, build_source).unwrap();
    std::fs::write(dir.path().join("main.omg"), main_source).unwrap();
    let build_out = dir.path().join(".omega-build");
    let product =
        package_manager::project::open_product(&build_path, target, true, &build_out, None)
            .unwrap_or_else(|err| panic!("opening `{name}` failed: {err:?}"));
    let stage = product.product_stage(&[target])?;
    let mut timings = source_compiler::CompileTimings::default();
    let checked = stage.check_targets(&[target], None, &mut timings)?;
    checked.for_target(target)?;
    Ok(checked)
}

fn stage_worker_package() -> platform_custody::temporary_directory::TemporaryDirectory {
    let dir = platform_custody::temporary_directory::TemporaryDirectory::create(
        "sep-pkg-term-worker",
        false,
    )
    .unwrap();
    std::fs::write(
        dir.path().join("build.omg"),
        r#"machine build(build: @mutable BuildPlan) {
    build.product = BuildProduct::Package { name: "worker" };
}
"#,
    )
    .unwrap();
    std::fs::write(
        dir.path().join("main.omg"),
        r#"public boundary trait TerminatingWork {
    machine count_down(n: u64) -> u64 reaches none;
}

public RankedWork satisfies TerminatingWork {
    machine count_down(n: u64) -> u64 {
        direct_count_down(n)
    }
}

public boundary trait DivergingWork {
    machine spin(n: u64) -> u64 reaches none terminates?;
}

public SpinForever satisfies DivergingWork {
    machine spin(n: u64) -> u64 terminates? {
        direct_spin(n)
    }
}

public FastWork satisfies DivergingWork {
    machine spin(n: u64) -> u64 { 0 }
}

public machine direct_count_down(n: u64) -> u64
terminates by n {
    transition n > 0 {
        true -> direct_count_down(n - 1),
        false -> 0
    }
}

public machine direct_spin(n: u64) -> u64 terminates? {
    direct_spin(n)
}
"#,
    )
    .unwrap();
    dir
}

#[test]
fn independent_component_preserves_termination_promise_and_refuses_diverging_boundary() {
    let _ = package_compilation::toolchain_library::configure(
        &repository_root().join("source/library"),
    );
    let (target, target_name) = host_or_linux_target();
    let supplier = stage_worker_package();
    let supplier_loc = supplier.path().display().to_string().replace('\\', "/");

    // Positive twin 1: terminating acyclic + ranked-loop caller invokes a
    // separately compiled terminating boundary backed by a ranked loop.
    let positive = check_app(
        "sep-pkg-term-ind-pos",
        target,
        &format!(
            r#"use {{omega}}/build/dependency.omg;
use main.omg as app;
use {{worker}}/main.omg as worker;

machine build(build: @mutable BuildPlan) {{
    build.product = BuildProduct::Application {{ name: "term_ind_pos" }};
    let dep: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "{supplier_loc}" }});
    _ = |dependency|::add(build, dep);
    Build::select_provider::<|worker|::TerminatingWork, |worker|::RankedWork>(build, CompositionMode::Independent);
    Build::bind(build, {target_name}::ProgramEntry, |app|::main);
}}
"#
        ),
        r#"use {worker}/main.omg as worker;

machine outer(k: u64) -> u64 reaches |worker|::TerminatingWork
terminates by k {
    transition k > 0 {
        true -> {
            _ = |worker|::TerminatingWork::count_down(k);
            outer(k - 1)
        },
        false -> 0
    }
}

machine main() reaches |worker|::TerminatingWork {
    _ = outer(3);
}
"#,
    )
    .expect("terminating caller must accept separately compiled terminating component");
    let emitted = positive
        .into_native_program(target)
        .unwrap()
        .emit(&[], &Default::default())
        .expect("separately compiled terminating component must emit native output");
    let (artifact, _) = emitted.image.parts();
    assert!(matches!(
        artifact,
        native_artifact::RequestedNativeArtifact::Direct(_)
            | native_artifact::RequestedNativeArtifact::DynamicElf(_)
    ));

    // Negative twin 1: terminating caller invokes a `terminates?` boundary
    // requirement — refused both for `SpinForever` and for `FastWork`
    // (provider selection must never silently strengthen an abstract requirement).
    for provider in ["SpinForever", "FastWork"] {
        let errors = check_app(
            &format!("sep-pkg-term-ind-neg-{provider}"),
            target,
            &format!(
                r#"use {{omega}}/build/dependency.omg;
use main.omg as app;
use {{worker}}/main.omg as worker;

machine build(build: @mutable BuildPlan) {{
    build.product = BuildProduct::Application {{ name: "term_ind_neg" }};
    let dep: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "{supplier_loc}" }});
    _ = |dependency|::add(build, dep);
    Build::select_provider::<|worker|::DivergingWork, |worker|::{provider}>(build, CompositionMode::Independent);
    Build::bind(build, {target_name}::ProgramEntry, |app|::main);
}}
"#
            ),
            r#"use {worker}/main.omg as worker;

machine main() reaches |worker|::DivergingWork {
    _ = |worker|::DivergingWork::spin(3);
}
"#,
        )
        .err()
        .unwrap_or_else(|| {
            panic!("terminating caller must refuse `terminates?` boundary for `{provider}`")
        });
        assert!(
            errors.iter().any(|diag| {
                diag.message.contains(
                    "termination promise invokes a callable without a termination guarantee",
                )
            }),
            "unexpected refusal for `{provider}`: {errors:#?}"
        );
    }

    // Positive twin 2: a `terminates?` caller may invoke a `terminates?`
    // boundary requirement backed by a terminating provider (`FastWork`).
    let opt_out_ok = check_app(
        "sep-pkg-term-ind-opt-out",
        target,
        &format!(
            r#"use {{omega}}/build/dependency.omg;
use main.omg as app;
use {{worker}}/main.omg as worker;

machine build(build: @mutable BuildPlan) {{
    build.product = BuildProduct::Application {{ name: "term_ind_opt_out" }};
    let dep: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "{supplier_loc}" }});
    _ = |dependency|::add(build, dep);
    Build::select_provider::<|worker|::DivergingWork, |worker|::FastWork>(build, CompositionMode::Independent);
    Build::bind(build, {target_name}::ProgramEntry, |app|::main);
}}
"#
        ),
        r#"use {worker}/main.omg as worker;

machine main() reaches |worker|::DivergingWork terminates? {
    _ = |worker|::DivergingWork::spin(3);
}
"#,
    )
    .expect("`terminates?` caller must accept `terminates?` component");
    opt_out_ok
        .into_native_program(target)
        .unwrap()
        .emit(&[], &Default::default())
        .expect("`terminates?` caller with `FastWork` must emit native output");

    // Negative twin 2: a `terminates?` provider cannot satisfy a terminating
    // boundary requirement.
    let bad_provider_errors = check_app(
        "sep-pkg-term-bad-provider",
        target,
        r#"machine build(build: @mutable BuildPlan) {
    build.product = BuildProduct::Package { name: "bad_worker" };
}
"#,
        r#"public boundary trait TerminatingWork {
    machine count_down(n: u64) -> u64 reaches none;
}

public BadWork satisfies TerminatingWork {
    machine count_down(n: u64) -> u64 terminates? { 0 }
}
"#,
    )
    .err()
    .expect("`terminates?` provider must be refused for a terminating boundary");
    assert!(
        bad_provider_errors.iter().any(|diag| {
            diag.message
                .contains("termination promise invokes a callable without a termination guarantee")
        }),
        "unexpected refusal for `BadWork`: {bad_provider_errors:#?}"
    );
}

#[test]
fn direct_dependency_preserves_termination_promise_and_refuses_diverging_callee() {
    let _ = package_compilation::toolchain_library::configure(
        &repository_root().join("source/library"),
    );
    let (target, target_name) = host_or_linux_target();
    let supplier = stage_worker_package();
    let supplier_loc = supplier.path().display().to_string().replace('\\', "/");
    let build_source = format!(
        r#"use {{omega}}/build/dependency.omg;
use main.omg as app;

machine build(build: @mutable BuildPlan) {{
    build.product = BuildProduct::Application {{ name: "term_dep" }};
    let dep: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "{supplier_loc}" }});
    _ = |dependency|::add(build, dep);
    Build::bind(build, {target_name}::ProgramEntry, |app|::main);
}}
"#
    );

    // Positive twin: terminating caller calls ranked dependency machine.
    let ok = check_app(
        "sep-pkg-term-dep-pos",
        target,
        &build_source,
        r#"use {worker}/main.omg as worker;

machine main() {
    _ = |worker|::direct_count_down(3);
}
"#,
    )
    .expect("terminating caller must accept ranked dependency machine");
    ok.into_native_program(target)
        .unwrap()
        .emit(&[], &Default::default())
        .expect("ranked dependency call must emit native output");

    // Negative twin: terminating caller calls `terminates?` dependency machine.
    let errors = check_app(
        "sep-pkg-term-dep-neg",
        target,
        &build_source,
        r#"use {worker}/main.omg as worker;

machine main() {
    _ = |worker|::direct_spin(3);
}
"#,
    )
    .err()
    .expect("terminating caller must refuse `terminates?` dependency machine");
    assert!(
        errors.iter().any(|diag| {
            diag.message
                .contains("recursive machine-call cycle has no ordinary termination proof")
                || diag.message.contains(
                    "termination promise invokes a callable without a termination guarantee",
                )
        }),
        "unexpected refusal for `direct_spin`: {errors:#?}"
    );
}
