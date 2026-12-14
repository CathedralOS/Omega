//! End-to-end tests for Build-owned target selection transport
//! (`wiki/spec/build/provider_selection.md#build-owned-target-selection`):
//!
//! Verifies all five transport dimensions under target-keyed
//! `Build::select_provider` in both Psi (`omega run`) and native execution,
//! each paired with negative twins:
//! 1. Requirement and implementation identities across distinct targets.
//! 2. Lifetimes on selected boundary methods (and lifetime mismatch rejection).
//! 3. Const and evidence telescopes on selected boundary requirements/methods.
//! 4. Callbacks passed into target-selected providers with `invokes`.
//! 5. `invokes` ceilings and cross-provider synchronous cycle rejection.

#[path = "../../support/program.rs"]
mod program;

use std::path::Path;
use std::process::{Command, Stdio};
use target::TargetProfile;

fn omega_cmd(dir: &Path) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_omega"));
    cmd.current_dir(dir)
        .env(
            "OMEGA_LIBRARY_ROOT",
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../..")
                .join("source/library"),
        )
        .stdin(Stdio::null());
    cmd
}

fn run_psi_and_native(dir: &Path) {
    let psi = omega_cmd(dir).args(["run", "build.omg"]).output().unwrap();
    assert!(
        psi.status.success(),
        "Psi run failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&psi.stdout),
        String::from_utf8_lossy(&psi.stderr),
    );
    assert!(
        psi.stdout.is_empty() && psi.stderr.is_empty(),
        "expected silent Psi exit 0, got:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&psi.stdout),
        String::from_utf8_lossy(&psi.stderr),
    );

    let out_dir = dir.join("native-out");
    let build = omega_cmd(dir)
        .args(["build", "--build-dir"])
        .arg(&out_dir)
        .arg("build.omg")
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "native build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr),
    );
    let exe = if cfg!(windows) {
        out_dir.join("omega-program.exe")
    } else {
        out_dir.join("omega-program")
    };
    let native = Command::new(&exe).stdin(Stdio::null()).output().unwrap();
    assert!(
        native.status.success(),
        "native execution failed (code {:?}):\nstdout:\n{}\nstderr:\n{}",
        native.status.code(),
        String::from_utf8_lossy(&native.stdout),
        String::from_utf8_lossy(&native.stderr),
    );
    assert_eq!(psi.stdout, native.stdout);
    assert!(native.stderr.is_empty());
}

fn other_hosted_target(host: TargetProfile) -> &'static str {
    match host {
        TargetProfile::LinuxX64 => "macos_arm64",
        _ => "linux_x86_64",
    }
}

#[test]
fn target_selection_transports_requirement_and_implementation_identities() {
    let host = TargetProfile::host();
    let host_target = host.target_name();
    let alt_target = other_hosted_target(host);

    let main = r#"boundary trait Compute {
    machine answer() -> u64 reaches none;
}

ImplAlpha satisfies Compute {
    machine answer() -> u64 reaches none { 101u64 }
}

ImplBeta satisfies Compute {
    machine answer() -> u64 reaches none { 202u64 }
}

machine entry() reaches Compute invokes Compute crashes? Trap {
    transition Compute::answer() == EXPECTED {
        true -> ok(),
        false -> bad()
    }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;

    let build_alpha = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "id_transport" }};
    Build::select_provider::<|app|::Compute, |app|::ImplAlpha>(builder, {host_target});
    Build::select_provider::<|app|::Compute, |app|::ImplBeta>(builder, {alt_target});
    Build::bind(builder, {host_target}::ProgramEntry, |app|::entry);
    Build::bind(builder, {alt_target}::ProgramEntry, |app|::entry);
}}
"#
    );

    // Positive 1: host target runs ImplAlpha (101), while the same project
    // interpreted for `alt_target` runs ImplBeta (202 != 101) and traps.
    let dir_alpha = program::project::stage(
        "transport-id-alpha",
        &[
            ("build.omg", &build_alpha),
            ("main.omg", &main.replace("EXPECTED", "101u64")),
        ],
    );
    run_psi_and_native(dir_alpha.path());
    let alt_psi = omega_cmd(dir_alpha.path())
        .args(["run", "--target", alt_target, "build.omg"])
        .output()
        .unwrap();
    assert!(
        !alt_psi.status.success()
            && String::from_utf8_lossy(&alt_psi.stderr).contains("Psi crash: Trap"),
        "alt_target should select ImplBeta (202 != 101) and trap:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&alt_psi.stdout),
        String::from_utf8_lossy(&alt_psi.stderr),
    );

    // Positive 2: swapping target-keyed rows runs ImplBeta (202) on the same host target.
    let build_beta = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "id_transport" }};
    Build::select_provider::<|app|::Compute, |app|::ImplBeta>(builder, {host_target});
    Build::select_provider::<|app|::Compute, |app|::ImplAlpha>(builder, {alt_target});
    Build::bind(builder, {host_target}::ProgramEntry, |app|::entry);
    Build::bind(builder, {alt_target}::ProgramEntry, |app|::entry);
}}
"#
    );
    let dir_beta = program::project::stage(
        "transport-id-beta",
        &[
            ("build.omg", &build_beta),
            ("main.omg", &main.replace("EXPECTED", "202u64")),
        ],
    );
    run_psi_and_native(dir_beta.path());

    // Negative twin A: missing provider for host target must be refused.
    let build_missing = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "id_missing" }};
    Build::select_provider::<|app|::Compute, |app|::ImplBeta>(builder, {alt_target});
    Build::bind(builder, {host_target}::ProgramEntry, |app|::entry);
}}
"#
    );
    let dir_missing = program::project::stage(
        "transport-id-missing",
        &[
            ("build.omg", &build_missing),
            ("main.omg", &main.replace("EXPECTED", "101u64")),
        ],
    );
    let missing = omega_cmd(dir_missing.path())
        .args(["build", "build.omg"])
        .output()
        .unwrap();
    assert!(!missing.status.success(), "missing provider must reject");

    // Negative twin B: duplicate conflicting selection on the same target must be refused.
    let build_dup = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "id_duplicate" }};
    Build::select_provider::<|app|::Compute, |app|::ImplAlpha>(builder, {host_target});
    Build::select_provider::<|app|::Compute, |app|::ImplBeta>(builder, {host_target});
    Build::bind(builder, {host_target}::ProgramEntry, |app|::entry);
}}
"#
    );
    let dir_dup = program::project::stage(
        "transport-id-duplicate",
        &[
            ("build.omg", &build_dup),
            ("main.omg", &main.replace("EXPECTED", "101u64")),
        ],
    );
    let dup = omega_cmd(dir_dup.path())
        .args(["build", "build.omg"])
        .output()
        .unwrap();
    assert!(
        !dup.status.success(),
        "duplicate conflicting selection must reject"
    );

    // Negative twin C: an invalid implementation selected only on `alt_target`
    // must still be checked and refused when building for `host_target`.
    let main_bad_unselected = main
        .replace("EXPECTED", "101u64")
        .replace(
            "machine answer() -> u64 reaches none;",
            "machine answer() -> u64 reaches none ensures result >= 100u64;",
        )
        .replace(
            "machine answer() -> u64 reaches none { 101u64 }",
            "machine answer() -> u64 reaches none ensures result >= 100u64 { 101u64 }",
        )
        .replace(
            "machine answer() -> u64 reaches none { 202u64 }",
            "machine answer() -> u64 reaches none ensures result >= 100u64 { 5u64 }",
        );
    let dir_bad_alt = program::project::stage(
        "transport-id-bad-unselected",
        &[
            ("build.omg", &build_alpha),
            ("main.omg", &main_bad_unselected),
        ],
    );
    let bad_alt = omega_cmd(dir_bad_alt.path())
        .args(["build", "build.omg"])
        .output()
        .unwrap();
    assert!(
        !bad_alt.status.success(),
        "invalid unselected target implementation must still be rejected"
    );
}

#[test]
fn target_selection_transports_method_lifetimes_and_rejects_mismatch() {
    let host = TargetProfile::host();
    let host_target = host.target_name();

    let build = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "lifetime_transport" }};
    Build::select_provider::<|app|::Selector, |app|::PickLeft>(builder, {host_target});
    Build::bind(builder, {host_target}::ProgramEntry, |app|::entry);
}}
"#
    );

    let main_ok = r#"use {omega}/language/core/numeric/numeric_policy.omg;
boundary trait Selector {
    machine choose<'a, 'b>(left: @'a u32, right: @'b u32) -> @'a u32 reaches none;
    machine bump<'a>(slot: @'a mutable u32) reaches none;
}

PickLeft satisfies Selector {
    machine choose<'a, 'b>(left: @'a u32, right: @'b u32) -> @'a u32 reaches none {
        left
    }
    machine bump<'a>(slot: @'a mutable u32) reaches none {
        $slot = (($slot as u32 + |numeric_policy|::Saturating) + 1u32) as - |numeric_policy|::Saturating;
    }
}

machine entry() reaches Selector invokes Selector crashes? Trap {
    let first: u32 = 41u32;
    let second: u32 = 99u32;
    let chosen: @u32 = Selector::choose(@first, @second);
    mutable counter: u32 = 10u32;
    Selector::bump(@mutable counter);
    transition $chosen == 41u32 && counter == 11u32 {
        true -> ok(),
        false -> bad()
    }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;

    let dir_ok = program::project::stage(
        "transport-lifetime-ok",
        &[("build.omg", &build), ("main.omg", main_ok)],
    );
    run_psi_and_native(dir_ok.path());

    // Negative twin: returning `@'b u32` when `@'a u32` is promised must reject.
    let main_bad = main_ok.replace("        left\n", "        right\n");
    let dir_bad = program::project::stage(
        "transport-lifetime-bad",
        &[("build.omg", &build), ("main.omg", &main_bad)],
    );
    let bad = omega_cmd(dir_bad.path())
        .args(["build", "build.omg"])
        .output()
        .unwrap();
    assert!(
        !bad.status.success(),
        "returning wrong lifetime parameter from selected provider must reject"
    );
}

#[test]
fn target_selection_transports_const_and_evidence_telescopes() {
    let host = TargetProfile::host();
    let host_target = host.target_name();

    let build = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "telescope_transport" }};
    Build::select_provider::<|app|::Scale<3u64>, |app|::MulScale<3u64>>(builder, {host_target});
    Build::select_provider::<|app|::Scale<7u64>, |app|::MulScale<7u64>>(builder, {host_target});
    Build::select_provider::<|app|::Runner, |app|::TwiceRunner>(builder, {host_target});
    Build::bind(builder, {host_target}::ProgramEntry, |app|::entry);
}}
"#
    );

    let main_ok = r#"use {omega}/language/core/numeric/numeric_policy.omg;
trait Step {
    machine next(x: u64) -> u64 reaches none;
}

AddOne satisfies Step {
    machine next(x: u64) -> u64 reaches none {
        ((x as u64 + |numeric_policy|::Saturating) + 1u64) as - |numeric_policy|::Saturating
    }
}

AddTen satisfies Step {
    machine next(x: u64) -> u64 reaches none {
        ((x as u64 + |numeric_policy|::Saturating) + 10u64) as - |numeric_policy|::Saturating
    }
}

boundary trait Scale<const Factor: u64> {
    machine apply(x: u64) -> u64 reaches none;
}

MulScale<const Factor: u64> satisfies Scale<Factor> {
    machine apply(x: u64) -> u64 reaches none {
        ((x as u64 + |numeric_policy|::Saturating) * Factor) as - |numeric_policy|::Saturating
    }
}

boundary trait Runner {
    machine twice<const S: Step>(x: u64) -> u64 reaches none;
}

TwiceRunner satisfies Runner {
    machine twice<const S: Step>(x: u64) -> u64 reaches none {
        S::next(S::next(x))
    }
}

machine entry()
    reaches Scale<3u64> + Scale<7u64> + Runner
    invokes Scale<3u64>
    invokes Scale<7u64>
    invokes Runner
    crashes? Trap
{
    let a: u64 = Scale::<3u64>::apply(10u64);
    let b: u64 = Scale::<7u64>::apply(10u64);
    let c: u64 = Runner::twice::<AddOne>(5u64);
    let d: u64 = Runner::twice::<AddTen>(5u64);
    transition a == 30u64 && b == 70u64 && c == 7u64 && d == 25u64 {
        true -> ok(),
        false -> bad()
    }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;

    let dir_ok = program::project::stage(
        "transport-telescope-ok",
        &[("build.omg", &build), ("main.omg", main_ok)],
    );
    run_psi_and_native(dir_ok.path());

    // Negative twin A: mismatched const argument in Build::select_provider rejects.
    let bad_const_build = build.replace(
        "Build::select_provider::<|app|::Scale<7u64>, |app|::MulScale<7u64>>",
        "Build::select_provider::<|app|::Scale<7u64>, |app|::MulScale<3u64>>",
    );
    let dir_bad_const = program::project::stage(
        "transport-telescope-bad-const",
        &[("build.omg", &bad_const_build), ("main.omg", main_ok)],
    );
    let bad_const = omega_cmd(dir_bad_const.path())
        .args(["build", "build.omg"])
        .output()
        .unwrap();
    assert!(
        !bad_const.status.success(),
        "const mismatch in select_provider must reject"
    );

    // Negative twin B: passing an implementation that does not satisfy `Step` rejects.
    let bad_ev_main = main_ok.replace(
        "AddTen satisfies Step",
        "trait Other { machine next(x: u64) -> u64 reaches none; }\nAddTen satisfies Other",
    );
    let dir_bad_ev = program::project::stage(
        "transport-telescope-bad-evidence",
        &[("build.omg", &build), ("main.omg", &bad_ev_main)],
    );
    let bad_ev = omega_cmd(dir_bad_ev.path())
        .args(["build", "build.omg"])
        .output()
        .unwrap();
    assert!(
        !bad_ev.status.success(),
        "unsatisfied evidence argument on selected provider must reject"
    );

    // Negative twin C: selected provider declaring a different evidence bound
    // on its generic method (`S satisfies Other` vs `S satisfies Step`) rejects.
    let bad_bound_main = main_ok.replace(
        "TwiceRunner satisfies Runner {\n    machine twice<const S: Step>",
        "trait Other { machine next(x: u64) -> u64 reaches none; }\nTwiceRunner satisfies Runner {\n    machine twice<const S: Other>",
    );
    let dir_bad_bound = program::project::stage(
        "transport-telescope-bad-bound",
        &[("build.omg", &build), ("main.omg", &bad_bound_main)],
    );
    let bad_bound = omega_cmd(dir_bad_bound.path())
        .args(["build", "build.omg"])
        .output()
        .unwrap();
    assert!(
        !bad_bound.status.success(),
        "provider method with different evidence bound than requirement must reject"
    );
}

#[test]
fn target_selection_transports_callbacks_and_invokes_ceilings() {
    let host = TargetProfile::host();
    let host_target = host.target_name();

    let build = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "callback_invokes_transport" }};
    Build::select_provider::<|app|::Helper, |app|::HostHelper>(builder, {host_target});
    Build::select_provider::<|app|::ScopedApply, |app|::HostApply>(builder, {host_target});
    Build::bind(builder, {host_target}::ProgramEntry, |app|::entry);
}}
"#
    );

    let main_ok = r#"use {omega}/language/core/numeric/numeric_policy.omg;
boundary trait Helper {
    machine bump(x: u64) -> u64 reaches none;
}

HostHelper satisfies Helper {
    machine bump(x: u64) -> u64 reaches none {
        ((x as u64 + |numeric_policy|::Saturating) + 5u64) as - |numeric_policy|::Saturating
    }
}

data StepCallback = machine(x: u64) -> u64
    reaches Helper
    invokes Helper
   ;

boundary trait ScopedApply {
    machine apply(value: u64, cb: StepCallback) -> u64
        reaches Helper
        invokes Helper
        invokes cb
       ;
}

HostApply satisfies ScopedApply {
    machine apply(value: u64, cb: StepCallback) -> u64
        reaches Helper
        invokes Helper
        invokes cb

    {
        cb(value)
    }
}

machine call_helper(x: u64) -> u64
    reaches Helper
    invokes Helper

{
    Helper::bump(x)
}

machine entry()
    reaches Helper + ScopedApply
    invokes Helper
    invokes ScopedApply
    crashes? Trap
{
    let result: u64 = ScopedApply::apply(10u64, call_helper);
    transition result == 15u64 {
        true -> ok(),
        false -> bad()
    }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;

    let dir_ok = program::project::stage(
        "transport-callback-invokes-ok",
        &[("build.omg", &build), ("main.omg", main_ok)],
    );
    run_psi_and_native(dir_ok.path());

    // Negative twin A: provider exceeding requirement's `invokes` ceiling must reject.
    let main_missing_invokes = r#"use {omega}/language/core/numeric/numeric_policy.omg;
boundary trait Helper {
    machine bump(x: u64) -> u64 reaches none;
}

HostHelper satisfies Helper {
    machine bump(x: u64) -> u64 reaches none {
        ((x as u64 + |numeric_policy|::Saturating) + 5u64) as - |numeric_policy|::Saturating
    }
}

boundary trait Outer {
    machine run(x: u64) -> u64 reaches Helper;
}

BadOuter satisfies Outer {
    machine run(x: u64) -> u64 reaches Helper invokes Helper {
        Helper::bump(x)
    }
}

machine entry() reaches Helper + Outer invokes Outer {
    let _r: u64 = Outer::run(1u64);
}
"#;
    let build_missing_invokes = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "invokes_ceiling_neg" }};
    Build::select_provider::<|app|::Helper, |app|::HostHelper>(builder, {host_target});
    Build::select_provider::<|app|::Outer, |app|::BadOuter>(builder, {host_target});
    Build::bind(builder, {host_target}::ProgramEntry, |app|::entry);
}}
"#
    );
    let dir_missing_invokes = program::project::stage(
        "transport-invokes-ceiling-neg",
        &[
            ("build.omg", &build_missing_invokes),
            ("main.omg", main_missing_invokes),
        ],
    );
    let bad_invokes = omega_cmd(dir_missing_invokes.path())
        .args(["build", "build.omg"])
        .output()
        .unwrap();
    assert!(
        !bad_invokes.status.success(),
        "provider exceeding invokes ceiling must reject"
    );

    // Negative twin B: cross-provider synchronous cycle selected on the target must reject.
    let main_cycle = r#"boundary trait CycleA {
    machine step(x: u64) -> u64 reaches CycleB invokes CycleB;
}

boundary trait CycleB {
    machine step(x: u64) -> u64 reaches CycleA invokes CycleA;
}

ImplA satisfies CycleA {
    machine step(x: u64) -> u64 reaches CycleB invokes CycleB {
        CycleB::step(x)
    }
}

ImplB satisfies CycleB {
    machine step(x: u64) -> u64 reaches CycleA invokes CycleA {
        CycleA::step(x)
    }
}

machine entry() reaches CycleA + CycleB invokes CycleA invokes CycleB {
    let _r: u64 = CycleA::step(1u64);
}
"#;
    let build_cycle = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "invokes_cycle_neg" }};
    Build::select_provider::<|app|::CycleA, |app|::ImplA>(builder, {host_target});
    Build::select_provider::<|app|::CycleB, |app|::ImplB>(builder, {host_target});
    Build::bind(builder, {host_target}::ProgramEntry, |app|::entry);
}}
"#
    );
    let dir_cycle = program::project::stage(
        "transport-invokes-cycle-neg",
        &[("build.omg", &build_cycle), ("main.omg", main_cycle)],
    );
    let bad_cycle = omega_cmd(dir_cycle.path())
        .args(["build", "build.omg"])
        .output()
        .unwrap();
    assert!(
        !bad_cycle.status.success(),
        "cross-provider synchronous cycle must reject"
    );
}
