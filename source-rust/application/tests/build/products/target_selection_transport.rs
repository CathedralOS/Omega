// Verifies all five Build-owned target-selection transport dimensions (identities, lifetimes,
// const/evidence telescopes, callbacks, and invokes ceilings/cycles) with positive and negative
// twins on both Psi and native execution (`wiki/spec/build/provider_selection.md#build-owned-target-selection`).

#[path = "../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../support/project.rs"]
mod project;

use std::path::Path;
use target::TargetProfile;

fn run_omega(directory: &Path, arguments: &[&str]) -> std::process::Output {
    let library_root = project::library_root_directory();
    project::omega_with_env(
        directory,
        arguments,
        &[("OMEGA_LIBRARY_ROOT", library_root.to_str().unwrap())],
    )
}

fn assert_psi_and_native_silent_success(directory: &Path) {
    let psi_output = run_omega(directory, &["run", "build.omg"]);
    assert!(
        psi_output.status.success() && psi_output.stdout.is_empty() && psi_output.stderr.is_empty(),
        "expected silent Psi exit 0, got:\n{}",
        project::combined_output(&psi_output)
    );

    let report_path = directory.join("native.report");
    let build_output = run_omega(
        directory,
        &[
            "build",
            "--report-file",
            report_path.to_str().unwrap(),
            "--build-dir",
            directory.join("native-out").to_str().unwrap(),
            "build.omg",
        ],
    );
    project::assert_output_succeeds(&build_output, "native build");
    let publication = std::fs::read_to_string(report_path).unwrap();
    let executable_path = Path::new(
        publication
            .lines()
            .find_map(|line| line.strip_prefix("published native output to "))
            .expect("published executable"),
    );
    project::assert_executable_silent_success(executable_path, "native execution");
}

fn assert_build_rejected(case_name: &str, build_source: &str, main_source: &str, context: &str) {
    let scratch_directory = project::stage(
        case_name,
        &[("build.omg", build_source), ("main.omg", main_source)],
    );
    let output = run_omega(scratch_directory.path(), &["build", "build.omg"]);
    assert!(
        !output.status.success(),
        "{context}:\n{}",
        project::combined_output(&output)
    );
}

fn selection_manifest(
    product_name: &str,
    targets: &[&str],
    provider_selections: &[(&str, &str, &str)],
) -> String {
    let statements = provider_selections
        .iter()
        .map(|(service, provider, target_name)| {
            format!("    Build::select_provider::<|app|::{service}, |app|::{provider}>(builder, {target_name});\n")
        })
        .collect::<String>();
    build_manifest::hosted_application_manifest(
        product_name,
        "|app|::entry",
        targets,
        &[],
        &[],
        &[],
        &statements,
    )
}

fn alternate_hosted_target(host_profile: TargetProfile) -> &'static str {
    match host_profile {
        TargetProfile::LinuxX64 => "macos_arm64",
        _ => "linux_x86_64",
    }
}

#[test]
fn target_selection_transports_requirement_and_implementation_identities() {
    let host_profile = TargetProfile::host();
    let host_target = host_profile.target_name();
    let alternate_target = alternate_hosted_target(host_profile);

    let main_template = "boundary trait Compute { machine answer() -> u64 reaches none; }\n\
ImplAlpha satisfies Compute { machine answer() -> u64 reaches none { 101u64 } }\n\
ImplBeta satisfies Compute { machine answer() -> u64 reaches none { 202u64 } }\n\
machine entry() reaches Compute invokes Compute crashes? Trap {\n\
    match Compute::answer() == EXPECTED { true -> ok(), false -> bad() };\n\
    machine ok() {}\n\
    machine bad() crashes Trap { crash Trap; }\n\
}\n";

    let build_alpha = selection_manifest(
        "id_transport",
        &[host_target, alternate_target],
        &[
            ("Compute", "ImplAlpha", host_target),
            ("Compute", "ImplBeta", alternate_target),
        ],
    );
    // Positive 1: host target runs ImplAlpha (101), while the same project interpreted for
    // `alternate_target` runs ImplBeta (202 != 101) and traps.
    let alpha_directory = project::stage(
        "transport-id-alpha",
        &[
            ("build.omg", &build_alpha),
            ("main.omg", &main_template.replace("EXPECTED", "101u64")),
        ],
    );
    assert_psi_and_native_silent_success(alpha_directory.path());
    let alternate_psi = run_omega(
        alpha_directory.path(),
        &["run", "--target", alternate_target, "build.omg"],
    );
    project::assert_output_refused(
        &alternate_psi,
        &["Psi crash: Trap"],
        "alternate_target traps",
    );

    // Positive 2: swapping target-keyed rows runs ImplBeta (202) on the same host target.
    let build_beta = selection_manifest(
        "id_transport",
        &[host_target, alternate_target],
        &[
            ("Compute", "ImplBeta", host_target),
            ("Compute", "ImplAlpha", alternate_target),
        ],
    );
    let beta_directory = project::stage(
        "transport-id-beta",
        &[
            ("build.omg", &build_beta),
            ("main.omg", &main_template.replace("EXPECTED", "202u64")),
        ],
    );
    assert_psi_and_native_silent_success(beta_directory.path());

    // Negative twin A: missing provider for host target must be refused.
    let build_missing = selection_manifest(
        "id_missing",
        &[host_target],
        &[("Compute", "ImplBeta", alternate_target)],
    );
    assert_build_rejected(
        "transport-id-missing",
        &build_missing,
        &main_template.replace("EXPECTED", "101u64"),
        "missing provider must reject",
    );

    // Negative twin B: duplicate conflicting selection on the same target must be refused.
    let build_duplicate = selection_manifest(
        "id_duplicate",
        &[host_target],
        &[
            ("Compute", "ImplAlpha", host_target),
            ("Compute", "ImplBeta", host_target),
        ],
    );
    assert_build_rejected(
        "transport-id-duplicate",
        &build_duplicate,
        &main_template.replace("EXPECTED", "101u64"),
        "duplicate conflicting selection must reject",
    );

    // Negative twin C: an invalid implementation selected only on `alternate_target` must still be
    // checked and refused when building for `host_target`.
    let main_bad_unselected = main_template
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
    assert_build_rejected(
        "transport-id-bad-unselected",
        &build_alpha,
        &main_bad_unselected,
        "invalid unselected target implementation must still be rejected",
    );
}

#[test]
fn target_selection_transports_method_lifetimes_and_rejects_mismatch() {
    let host_target = TargetProfile::host().target_name();
    let build_source = selection_manifest(
        "lifetime_transport",
        &[host_target],
        &[("Selector", "PickLeft", host_target)],
    );
    let main_ok = "use {omega}/language/core/numeric/numeric_policy.omg;\n\
boundary trait Selector {\n\
    machine choose<'a, 'b>(left: @'a u32, right: @'b u32) -> @'a u32 reaches none;\n\
    machine bump<'a>(slot: @'a mutable u32) reaches none;\n\
}\n\
PickLeft satisfies Selector {\n\
    machine choose<'a, 'b>(left: @'a u32, right: @'b u32) -> @'a u32 reaches none { left }\n\
    machine bump<'a>(slot: @'a mutable u32) reaches none {\n\
        $slot = (($slot as u32 + |numeric_policy|::Saturating) + 1u32) as - |numeric_policy|::Saturating;\n\
    }\n\
}\n\
machine entry() reaches Selector invokes Selector crashes? Trap {\n\
    let first: u32 = 41u32;\n\
    let second: u32 = 99u32;\n\
    let chosen: @u32 = Selector::choose(@first, @second);\n\
    mutable counter: u32 = 10u32;\n\
    Selector::bump(@mutable counter);\n\
    transition $chosen == 41u32 && counter == 11u32 { true -> ok(), false -> bad() }\n\
    machine ok() {}\n\
    machine bad() crashes Trap { crash Trap; }\n\
}\n";

    let valid_directory = project::stage(
        "transport-lifetime-ok",
        &[("build.omg", &build_source), ("main.omg", main_ok)],
    );
    assert_psi_and_native_silent_success(valid_directory.path());

    // Negative twin: returning `@'b u32` when `@'a u32` is promised must reject.
    assert_build_rejected(
        "transport-lifetime-bad",
        &build_source,
        &main_ok.replace("{ left }", "{ right }"),
        "returning wrong lifetime parameter from selected provider must reject",
    );
}

#[test]
fn target_selection_transports_const_and_evidence_telescopes() {
    let host_target = TargetProfile::host().target_name();
    let build_source = selection_manifest(
        "telescope_transport",
        &[host_target],
        &[
            ("Scale<3u64>", "MulScale<3u64>", host_target),
            ("Scale<7u64>", "MulScale<7u64>", host_target),
            ("Runner", "TwiceRunner", host_target),
        ],
    );
    let main_ok = "use {omega}/language/core/numeric/numeric_policy.omg;\n\
trait Step { machine next(x: u64) -> u64 reaches none; }\n\
AddOne satisfies Step {\n\
    machine next(x: u64) -> u64 reaches none { ((x as u64 + |numeric_policy|::Saturating) + 1u64) as - |numeric_policy|::Saturating }\n\
}\n\
AddTen satisfies Step {\n\
    machine next(x: u64) -> u64 reaches none { ((x as u64 + |numeric_policy|::Saturating) + 10u64) as - |numeric_policy|::Saturating }\n\
}\n\
boundary trait Scale<const Factor: u64> { machine apply(x: u64) -> u64 reaches none; }\n\
MulScale<const Factor: u64> satisfies Scale<Factor> {\n\
    machine apply(x: u64) -> u64 reaches none { ((x as u64 + |numeric_policy|::Saturating) * Factor) as - |numeric_policy|::Saturating }\n\
}\n\
boundary trait Runner { machine twice<const S: Step>(x: u64) -> u64 reaches none; }\n\
TwiceRunner satisfies Runner { machine twice<const S: Step>(x: u64) -> u64 reaches none { S::next(S::next(x)) } }\n\
machine entry() reaches Scale<3u64> + Scale<7u64> + Runner invokes Scale<3u64> invokes Scale<7u64> invokes Runner crashes? Trap {\n\
    let a: u64 = Scale::<3u64>::apply(10u64);\n\
    let b: u64 = Scale::<7u64>::apply(10u64);\n\
    let c: u64 = Runner::twice::<AddOne>(5u64);\n\
    let d: u64 = Runner::twice::<AddTen>(5u64);\n\
    transition a == 30u64 && b == 70u64 && c == 7u64 && d == 25u64 { true -> ok(), false -> bad() }\n\
    machine ok() {}\n\
    machine bad() crashes Trap { crash Trap; }\n\
}\n";

    let valid_directory = project::stage(
        "transport-telescope-ok",
        &[("build.omg", &build_source), ("main.omg", main_ok)],
    );
    assert_psi_and_native_silent_success(valid_directory.path());

    // Negative twin A: mismatched const argument in Build::select_provider rejects.
    assert_build_rejected(
        "transport-telescope-bad-const",
        &build_source.replace(
            "Build::select_provider::<|app|::Scale<7u64>, |app|::MulScale<7u64>>",
            "Build::select_provider::<|app|::Scale<7u64>, |app|::MulScale<3u64>>",
        ),
        main_ok,
        "const mismatch in select_provider must reject",
    );
    // Negative twin B: passing an implementation that does not satisfy `Step` rejects.
    assert_build_rejected(
        "transport-telescope-bad-evidence",
        &build_source,
        &main_ok.replace(
            "AddTen satisfies Step",
            "trait Other { machine next(x: u64) -> u64 reaches none; }\nAddTen satisfies Other",
        ),
        "unsatisfied evidence argument on selected provider must reject",
    );
    // Negative twin C: selected provider declaring a different evidence bound rejects.
    assert_build_rejected(
        "transport-telescope-bad-bound",
        &build_source,
        &main_ok.replace(
            "TwiceRunner satisfies Runner { machine twice<const S: Step>",
            "trait Other { machine next(x: u64) -> u64 reaches none; }\nTwiceRunner satisfies Runner { machine twice<const S: Other>",
        ),
        "provider method with different evidence bound than requirement must reject",
    );
}

#[test]
fn target_selection_transports_callbacks_and_invokes_ceilings() {
    let host_target = TargetProfile::host().target_name();
    let build_source = selection_manifest(
        "callback_invokes_transport",
        &[host_target],
        &[
            ("Helper", "HostHelper", host_target),
            ("ScopedApply", "HostApply", host_target),
        ],
    );
    let main_ok = "use {omega}/language/core/numeric/numeric_policy.omg;\n\
boundary trait Helper { machine bump(x: u64) -> u64 reaches none; }\n\
HostHelper satisfies Helper {\n\
    machine bump(x: u64) -> u64 reaches none { ((x as u64 + |numeric_policy|::Saturating) + 5u64) as - |numeric_policy|::Saturating }\n\
}\n\
data StepCallback = machine(x: u64) -> u64 reaches Helper invokes Helper;\n\
boundary trait ScopedApply {\n\
    machine apply(value: u64, cb: StepCallback) -> u64 reaches Helper invokes Helper invokes cb;\n\
}\n\
HostApply satisfies ScopedApply {\n\
    machine apply(value: u64, cb: StepCallback) -> u64 reaches Helper invokes Helper invokes cb { invoke cb(value) }\n\
}\n\
machine call_helper(x: u64) -> u64 reaches Helper invokes Helper { Helper::bump(x) }\n\
machine entry() reaches Helper + ScopedApply invokes Helper invokes ScopedApply crashes? Trap {\n\
    let result: u64 = ScopedApply::apply(10u64, call_helper);\n\
    transition result == 15u64 { true -> ok(), false -> bad() }\n\
    machine ok() {}\n\
    machine bad() crashes Trap { crash Trap; }\n\
}\n";

    let valid_directory = project::stage(
        "transport-callback-invokes-ok",
        &[("build.omg", &build_source), ("main.omg", main_ok)],
    );
    assert_psi_and_native_silent_success(valid_directory.path());

    // Negative twin A: provider exceeding requirement's `invokes` ceiling must reject.
    let main_missing_invokes = "use {omega}/language/core/numeric/numeric_policy.omg;\n\
boundary trait Helper { machine bump(x: u64) -> u64 reaches none; }\n\
HostHelper satisfies Helper {\n\
    machine bump(x: u64) -> u64 reaches none { ((x as u64 + |numeric_policy|::Saturating) + 5u64) as - |numeric_policy|::Saturating }\n\
}\n\
boundary trait Outer { machine run(x: u64) -> u64 reaches Helper; }\n\
BadOuter satisfies Outer { machine run(x: u64) -> u64 reaches Helper invokes Helper { Helper::bump(x) } }\n\
machine entry() reaches Helper + Outer invokes Outer { let _r: u64 = Outer::run(1u64); }\n";
    let build_missing_invokes = selection_manifest(
        "invokes_ceiling_neg",
        &[host_target],
        &[
            ("Helper", "HostHelper", host_target),
            ("Outer", "BadOuter", host_target),
        ],
    );
    assert_build_rejected(
        "transport-invokes-ceiling-neg",
        &build_missing_invokes,
        main_missing_invokes,
        "provider exceeding invokes ceiling must reject",
    );

    // Negative twin B: cross-provider synchronous cycle selected on the target must reject.
    let main_cycle = "boundary trait CycleA { machine step(x: u64) -> u64 reaches CycleB invokes CycleB; }\n\
boundary trait CycleB { machine step(x: u64) -> u64 reaches CycleA invokes CycleA; }\n\
ImplA satisfies CycleA { machine step(x: u64) -> u64 reaches CycleB invokes CycleB { CycleB::step(x) } }\n\
ImplB satisfies CycleB { machine step(x: u64) -> u64 reaches CycleA invokes CycleA { CycleA::step(x) } }\n\
machine entry() reaches CycleA + CycleB invokes CycleA invokes CycleB { let _r: u64 = CycleA::step(1u64); }\n";
    let build_cycle = selection_manifest(
        "invokes_cycle_neg",
        &[host_target],
        &[
            ("CycleA", "ImplA", host_target),
            ("CycleB", "ImplB", host_target),
        ],
    );
    assert_build_rejected(
        "transport-invokes-cycle-neg",
        &build_cycle,
        main_cycle,
        "cross-provider synchronous cycle must reject",
    );
}
