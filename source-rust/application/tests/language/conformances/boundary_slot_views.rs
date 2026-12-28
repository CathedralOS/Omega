// We test boundary slots used as static implementation views across Psi and native
// execution, checking generic application identity, reach publication, provider law
// blame, and rejection of runtime materialization.

#[path = "../../support/project.rs"]
mod project;

use std::process::ExitStatus;
use terminal_codec::CanonicalTerminalArtifact;
use terminal_psi::{CheckedMachineDeclaration, TerminalMachine, TerminalModule};

#[derive(Clone, Copy)]
enum Invocation {
    Interpret,
    BuildAndRun,
}

fn host_target() -> Option<&'static str> {
    target::TargetProfile::host_if_supported().map(|profile| profile.target_name())
}

fn run_project(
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

fn emit_psi(name: &str, source: &str, build: &str) -> TerminalModule {
    let scratch = project::stage(name, &[("main.omg", source), ("build.omg", build)]);
    let artifact = scratch.path().join("out.psi");
    let output = project::omega(
        scratch.path(),
        &[
            "--emit-psi",
            artifact.to_str().unwrap(),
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
    assert!(output.status.success(), "{report}");
    let bytes = std::fs::read(&artifact).expect("saved psi artifact");
    CanonicalTerminalArtifact::from_bytes(&bytes)
        .expect("canonical psi artifact")
        .semantic_module()
        .clone()
}

fn check_source(name: &str, source: &str) -> (bool, String) {
    project::check(name, &[("main.omg", source)], &["--check", "main.omg"])
}

fn assert_both_engines_pass(name: &str, source: &str, build: &str) {
    for invocation in [Invocation::Interpret, Invocation::BuildAndRun] {
        let (status, report) = run_project(invocation, name, source, build);
        assert!(status.success(), "{report}");
        match invocation {
            Invocation::Interpret => {}
            Invocation::BuildAndRun => {
                assert!(report.is_empty(), "{report}");
            }
        }
    }
}

fn machines_named<'a>(module: &'a TerminalModule, suffix: &str) -> Vec<&'a TerminalMachine> {
    let qualified = format!("::{suffix}");
    let qualified_closed = format!("::{suffix})");
    let qualified_generic = format!("::{suffix}<");
    let bare_generic = format!("{suffix}<");
    let matches_name = |name: &str| {
        name == suffix
            || name.ends_with(&qualified)
            || name.contains(&qualified_closed)
            || name.starts_with(&bare_generic)
            || name.contains(&qualified_generic)
    };
    module
        .machines
        .iter()
        .filter(|machine| {
            machine.declaration.as_ref().is_some_and(|declaration| {
                module
                    .identities
                    .text(declaration.machine.identity())
                    .is_some_and(matches_name)
                    || declaration
                        .specialization
                        .as_ref()
                        .is_some_and(|specialization| {
                            module
                                .identities
                                .text(specialization.template.identity())
                                .is_some_and(matches_name)
                        })
            })
        })
        .collect()
}

fn published_service_names(module: &TerminalModule, machine: &TerminalMachine) -> Vec<String> {
    machine
        .published_service_ceiling
        .iter()
        .filter_map(|service_id| {
            let service = module.service(*service_id)?;
            module.identities.text(service.identity).map(str::to_owned)
        })
        .collect()
}

fn build_with_single_provider(target: &str, slot: &str, provider: &str) -> String {
    format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "boundary_slot_view" }};
    Build::select_provider::<|app|::{slot}, |app|::{provider}>(builder, {target});
    Build::bind(builder, {target}::ProgramEntry, |app|::entry);
}}"#
    )
}

const CLOCK_PRELUDE: &str = r#"
boundary trait TimeObservation {}

data NoState {}
data Entry { at: u64; }

trait ClockOps<S> {
    machine now(state: @mutable S) -> u64
        reaches TimeObservation
;
}

boundary trait WallClock: ClockOps<NoState> {}

machine stamp<S, const C: ClockOps<S>>(clock: @mutable S, entry: @mutable Entry) {
    entry.at = C::now(clock);
}
"#;

/// Case 1: `stamp<NoState, WallClock>` and `stamp<NoState, RealClock>` are the
/// same generic application, pass native and Psi execution, and publish
/// `TimeObservation` reach. Naming/forwarding the view without calling reaches
/// nothing.
#[test]
fn case_1_slot_and_const_alias_share_application_identity_and_publish_slot_reach() {
    let Some(target) = host_target() else { return };
    let source = format!(
        r#"{CLOCK_PRELUDE}
const RealClock: ClockOps<NoState> = WallClock;

HostClock satisfies WallClock {{
    machine now(state: @mutable NoState) -> u64
        reaches TimeObservation
    {{
        42u64
    }}
}}

machine idle<S, const C: ClockOps<S>>(value: u64) -> u64 {{
    value
}}

machine entry() reaches TimeObservation crashes? Trap {{
    mutable none: NoState = NoState {{}};
    mutable first: Entry = Entry {{ at: 0u64 }};
    mutable second: Entry = Entry {{ at: 0u64 }};
    stamp::<NoState, WallClock>(@mutable none, @mutable first);
    stamp::<NoState, RealClock>(@mutable none, @mutable second);
    let direct: u64 = WallClock::now(@mutable none);
    let kept: u64 = idle::<NoState, RealClock>(1u64);
    transition first.at == 42u64 && second.at == 42u64 && direct == 42u64 && kept == 1u64 {{
        true -> ok(),
        false -> fail()
    }}
    machine ok() {{}}
    machine fail() crashes? Trap {{ crash Trap; }}
}}
"#
    );
    let build = build_with_single_provider(target, "WallClock", "HostClock");
    assert_both_engines_pass("bsv-case-1", &source, &build);

    let module = emit_psi("bsv-case-1-psi", &source, &build);
    let stamps = machines_named(&module, "stamp");
    assert_eq!(
        stamps.len(),
        1,
        "WallClock and RealClock must collapse to one generic application of stamp; got {:?}",
        stamps
            .iter()
            .map(|machine| machine.declaration.as_ref())
            .collect::<Vec<_>>()
    );
    let services = published_service_names(&module, stamps[0]);
    assert!(
        services.iter().any(|name| name.contains("TimeObservation")),
        "stamp<NoState, WallClock> must publish TimeObservation reach; got {services:?}"
    );
    let idles = machines_named(&module, "idle");
    assert_eq!(idles.len(), 1);
    assert!(
        idles[0].published_service_ceiling.is_empty(),
        "naming/forwarding the view without calling must reach nothing; got {:?}",
        published_service_names(&module, idles[0])
    );
}

/// Case 2: `stamp<SimClock, Simulated>` publishes empty reach under the same
/// `ClockOps` parent.
#[test]
fn case_2_ordinary_implementation_under_same_parent_publishes_empty_reach() {
    let Some(target) = host_target() else { return };
    let source = format!(
        r#"{CLOCK_PRELUDE}
data SimClock {{ tick: u64; }}

Simulated satisfies ClockOps<SimClock> {{
    machine now(state: @mutable SimClock) -> u64
        reaches none
    {{
        state.tick = state.tick +% 1u64;
        state.tick
    }}
}}

machine entry() reaches none crashes? Trap {{
    mutable sim: SimClock = SimClock {{ tick: 9u64 }};
    mutable out: Entry = Entry {{ at: 0u64 }};
    stamp::<SimClock, Simulated>(@mutable sim, @mutable out);
    transition out.at == 10u64 {{
        true -> ok(),
        false -> fail()
    }}
    machine ok() {{}}
    machine fail() crashes? Trap {{ crash Trap; }}
}}
"#
    );
    let build = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "bsv_case_2" }};
    Build::bind(builder, {target}::ProgramEntry, |app|::entry);
}}"#
    );
    assert_both_engines_pass("bsv-case-2", &source, &build);

    let module = emit_psi("bsv-case-2-psi", &source, &build);
    let stamps = machines_named(&module, "stamp");
    assert_eq!(stamps.len(), 1);
    assert!(
        stamps[0].published_service_ceiling.is_empty(),
        "stamp<SimClock, Simulated> must publish empty reach; got {:?}",
        published_service_names(&module, stamps[0])
    );
}

/// Case 3: A view through a transitive ordinary parent is accepted.
#[test]
fn case_3_transitive_ordinary_parent_view_is_accepted() {
    let Some(target) = host_target() else { return };
    let source = r#"
boundary trait TimeObservation {}

data NoState {}
data Entry { at: u64; }

trait BaseClock<S> {
    machine now(state: @mutable S) -> u64
        reaches TimeObservation
;
}

trait ExtendedClock<S>: BaseClock<S> {}

boundary trait WallClock: ExtendedClock<NoState> {}

const TransitiveView: BaseClock<NoState> = WallClock;

machine stamp<S, const C: BaseClock<S>>(clock: @mutable S, entry: @mutable Entry) {
    entry.at = C::now(clock);
}

HostClock satisfies WallClock {
    machine now(state: @mutable NoState) -> u64
        reaches TimeObservation
    {
        77u64
    }
}

machine entry() reaches TimeObservation crashes? Trap {
    mutable none: NoState = NoState {};
    mutable a: Entry = Entry { at: 0u64 };
    mutable b: Entry = Entry { at: 0u64 };
    stamp::<NoState, WallClock>(@mutable none, @mutable a);
    stamp::<NoState, TransitiveView>(@mutable none, @mutable b);
    transition a.at == 77u64 && b.at == 77u64 {
        true -> ok(),
        false -> fail()
    }
    machine ok() {}
    machine fail() crashes? Trap { crash Trap; }
}
"#;
    let build = build_with_single_provider(target, "WallClock", "HostClock");
    assert_both_engines_pass("bsv-case-3", source, &build);

    let module = emit_psi("bsv-case-3-psi", source, &build);
    let stamps = machines_named(&module, "stamp");
    assert_eq!(stamps.len(), 1);
}

/// Case 4: `WallClock` and `SteadyClock` passed to one generic produce two
/// distinct applications even when Build selects one provider for both.
#[test]
fn case_4_two_slots_produce_distinct_applications_with_one_shared_provider() {
    let Some(target) = host_target() else { return };
    let source = format!(
        r#"{CLOCK_PRELUDE}
boundary trait SteadyClock: ClockOps<NoState> {{}}
boundary trait BothClocks: WallClock + SteadyClock {{}}

SharedClock satisfies BothClocks {{
    machine now(state: @mutable NoState) -> u64
        reaches TimeObservation
    {{
        99u64
    }}
}}

machine entry() reaches TimeObservation crashes? Trap {{
    mutable none: NoState = NoState {{}};
    mutable wall: Entry = Entry {{ at: 0u64 }};
    mutable steady: Entry = Entry {{ at: 0u64 }};
    stamp::<NoState, WallClock>(@mutable none, @mutable wall);
    stamp::<NoState, SteadyClock>(@mutable none, @mutable steady);
    transition wall.at == 99u64 && steady.at == 99u64 {{
        true -> ok(),
        false -> fail()
    }}
    machine ok() {{}}
    machine fail() crashes? Trap {{ crash Trap; }}
}}
"#
    );
    let build = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "bsv_case_4" }};
    Build::select_provider::<|app|::WallClock, |app|::SharedClock>(builder, {target});
    Build::select_provider::<|app|::SteadyClock, |app|::SharedClock>(builder, {target});
    Build::bind(builder, {target}::ProgramEntry, |app|::entry);
}}"#
    );
    assert_both_engines_pass("bsv-case-4", &source, &build);

    let module = emit_psi("bsv-case-4-psi", &source, &build);
    let stamps = machines_named(&module, "stamp");
    assert_eq!(
        stamps.len(),
        2,
        "WallClock and SteadyClock must produce two distinct generic applications of stamp"
    );
    let first = stamps[0].declaration.as_ref().expect("first declaration");
    let second = stamps[1].declaration.as_ref().expect("second declaration");
    assert_ne!(
        first.specialization, second.specialization,
        "distinct boundary slots must not share specialization identity"
    );
    let boundary_owners: Vec<&str> = module
        .interfaces
        .boundary_machines
        .iter()
        .filter_map(|row| {
            let declaration = row.declaration.as_ref()?;
            module
                .identities
                .text(declaration.source.machine.identity())
        })
        .collect();
    let wall_boundaries: Vec<_> = boundary_owners
        .iter()
        .filter(|name| name.contains("WallClock"))
        .collect();
    let steady_boundaries: Vec<_> = boundary_owners
        .iter()
        .filter(|name| name.contains("SteadyClock"))
        .collect();
    assert_eq!(
        wall_boundaries.len(),
        1,
        "WallClock::now must have its own boundary requirement: {boundary_owners:?}"
    );
    assert_eq!(
        steady_boundaries.len(),
        1,
        "SteadyClock::now must have its own boundary requirement: {boundary_owners:?}"
    );
    assert_ne!(wall_boundaries[0], steady_boundaries[0]);
}

/// Case 5: A boundary trait passed for an unrelated trait with matching
/// signatures rejects.
#[test]
fn case_5_unrelated_trait_with_matching_signatures_rejects() {
    let argument_source = format!(
        r#"{CLOCK_PRELUDE}
trait OtherClockOps<S> {{
    machine now(state: @mutable S) -> u64
        reaches TimeObservation
;
}}

machine stamp_other<S, const C: OtherClockOps<S>>(clock: @mutable S, entry: @mutable Entry) {{
    entry.at = C::now(clock);
}}

machine entry() reaches TimeObservation {{
    mutable none: NoState = NoState {{}};
    mutable out: Entry = Entry {{ at: 0u64 }};
    stamp_other::<NoState, WallClock>(@mutable none, @mutable out);
}}
"#
    );
    let (command_succeeded, report) = check_source("bsv-case-5-arg", &argument_source);
    assert!(
        !command_succeeded,
        "unrelated trait with matching signatures must reject as static argument"
    );
    assert!(!report.is_empty());

    let const_source = format!(
        r#"{CLOCK_PRELUDE}
trait OtherClockOps<S> {{
    machine now(state: @mutable S) -> u64
        reaches TimeObservation
;
}}

const BadView: OtherClockOps<NoState> = WallClock;
"#
    );
    let (command_succeeded, report) = check_source("bsv-case-5-const", &const_source);
    assert!(
        !command_succeeded,
        "unrelated trait with matching signatures must reject in const annotation"
    );
    assert!(!report.is_empty());
}

/// Case 6: A parent whose requirement leaves `reaches` open rejects at the
/// boundary trait's declaration, while omitting `crashes` (closed non-crashing
/// by default under `?` operational modality) is accepted.
#[test]
fn case_6_open_reaches_or_crashes_on_inherited_parent_rejects_at_declaration() {
    let open_reaches = r#"
data NoState {}

trait OpenReachClock<S> {
    machine now(state: @mutable S) -> u64
;
}

boundary trait BadWallClock: OpenReachClock<NoState> {}
"#;
    let (command_succeeded, report) = check_source("bsv-case-6-reaches", open_reaches);
    assert!(
        !command_succeeded && report.contains("reaches") && report.contains("BadWallClock"),
        "missing reaches on inherited parent must reject at BadWallClock declaration: {report}"
    );

    let closed_non_crashing = r#"
boundary trait TimeObservation {}
data NoState {}

trait NonCrashingClock<S> {
    machine now(state: @mutable S) -> u64
        reaches TimeObservation;
}

boundary trait GoodWallClock: NonCrashingClock<NoState> {}
"#;
    let (command_succeeded, report) = check_source("bsv-case-6-non-crashing", closed_non_crashing);
    assert!(
        command_succeeded,
        "omitting crashes on inherited parent is closed non-crashing by default: {report}"
    );
}

/// Case 7: A parent with a law the provider's admission does not cover rejects
/// the provider, not the view's consumers.
#[test]
fn case_7_unmet_parent_law_rejects_provider_not_view_consumers() {
    let Some(target) = host_target() else { return };
    let source_for = |body: &str, provider_name: &str| {
        format!(
            r#"
boundary trait TimeObservation {{}}

data NoState {{}}
data Entry {{ at: u64; }}

trait PositiveClockOps<S> {{
    machine now(state: @mutable S) -> u64
        ensures result >= 1u64
        reaches TimeObservation
;
}}

boundary trait WallClock: PositiveClockOps<NoState> {{}}

const RealClock: PositiveClockOps<NoState> = WallClock;

machine stamp<S, const C: PositiveClockOps<S>>(clock: @mutable S, entry: @mutable Entry)
    ensures entry.at >= 1u64
{{
    entry.at = C::now(clock);
}}

{provider_name} satisfies WallClock {{
    machine now(state: @mutable NoState) -> u64
        ensures result >= 1u64
        reaches TimeObservation
    {{
        {body}
    }}
}}

machine entry() reaches TimeObservation crashes? Trap {{
    mutable none: NoState = NoState {{}};
    mutable out: Entry = Entry {{ at: 0u64 }};
    stamp::<NoState, RealClock>(@mutable none, @mutable out);
    transition out.at >= 1u64 {{
        true -> ok(),
        false -> fail()
    }}
    machine ok() {{}}
    machine fail() crashes? Trap {{ crash Trap; }}
}}
"#
        )
    };

    // Positive twin passes both engines.
    let good_source = source_for("42u64", "GoodClock");
    let good_build = build_with_single_provider(target, "WallClock", "GoodClock");
    assert_both_engines_pass("bsv-case-7-good", &good_source, &good_build);

    // Negative twin fails on BadClock's implementation, not on stamp or RealClock.
    let bad_source = source_for("0u64", "BadClock");
    let bad_build = build_with_single_provider(target, "WallClock", "BadClock");
    let (status, report) = run_project(
        Invocation::Interpret,
        "bsv-case-7-bad",
        &bad_source,
        &bad_build,
    );
    assert!(
        !status.success(),
        "provider failing parent law must be rejected"
    );
    assert!(
        report.contains("ensures") && report.contains("result >= 1"),
        "refusal should cite the violated parent law: {report}"
    );
    assert!(
        !report.contains("stamp") && !report.contains("RealClock"),
        "refusal must blame the provider, not the view's consumers: {report}"
    );
}

/// Case 8: Placing the view in a runtime record rejects and names the proxy route.
#[test]
fn case_8_runtime_record_materialization_rejects_and_names_proxy_route() {
    let direct_slot = format!(
        r#"{CLOCK_PRELUDE}
data Holder {{ clock: ClockOps<NoState>; }}

machine make_holder() -> Holder {{
    Holder {{ clock: WallClock }}
}}
"#
    );
    let (command_succeeded, report) = check_source("bsv-case-8-slot", &direct_slot);
    assert!(
        !command_succeeded && report.contains("proxy"),
        "placing boundary slot view in runtime record must reject and name the proxy route: {report}"
    );

    let via_const = format!(
        r#"{CLOCK_PRELUDE}
const RealClock: ClockOps<NoState> = WallClock;
data Holder {{ clock: ClockOps<NoState>; }}

machine make_holder() -> Holder {{
    Holder {{ clock: RealClock }}
}}
"#
    );
    let (command_succeeded, report) = check_source("bsv-case-8-const", &via_const);
    assert!(
        !command_succeeded && report.contains("proxy"),
        "placing const boundary slot view in runtime record must reject and name the proxy route: {report}"
    );
}

/// Case 9: Selecting another provider does not change the generic application's
/// identity and does change its recorded realization dependency.
#[test]
fn case_9_switching_provider_keeps_application_identity_and_changes_realization_dependency() {
    let Some(target) = host_target() else { return };
    let source_for = |expected: u64| {
        format!(
            r#"{CLOCK_PRELUDE}
ProviderA satisfies WallClock {{
    machine now(state: @mutable NoState) -> u64
        reaches TimeObservation
    {{
        101u64
    }}
}}

ProviderB satisfies WallClock {{
    machine now(state: @mutable NoState) -> u64
        reaches TimeObservation
    {{
        202u64
    }}
}}

machine entry() reaches TimeObservation crashes? Trap {{
    mutable none: NoState = NoState {{}};
    mutable out: Entry = Entry {{ at: 0u64 }};
    stamp::<NoState, WallClock>(@mutable none, @mutable out);
    transition out.at == {expected}u64 {{
        true -> ok(),
        false -> fail()
    }}
    machine ok() {{}}
    machine fail() crashes? Trap {{ crash Trap; }}
}}
"#
        )
    };

    let build_a = build_with_single_provider(target, "WallClock", "ProviderA");
    let build_b = build_with_single_provider(target, "WallClock", "ProviderB");

    assert_both_engines_pass("bsv-case-9-a", &source_for(101), &build_a);
    assert_both_engines_pass("bsv-case-9-b", &source_for(202), &build_b);

    // Put the slot, generic `stamp`, and providers in an unchanged dependency
    // package so both builds share the exact same package-owner identity while
    // changing only `Build::select_provider`.
    let kit_build = r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "clock_kit" };
}
"#;
    let kit_source = r#"
public data NoState {}
public data Entry { at: u64; }

public trait ClockOps<S> {
    machine now(state: @mutable S) -> u64
        reaches none
;
}

public boundary trait WallClock: ClockOps<NoState> {}

public machine stamp<S, const C: ClockOps<S>>(clock: @mutable S, entry: @mutable Entry) {
    entry.at = C::now(clock);
}

public ProviderA satisfies WallClock {
    machine now(state: @mutable NoState) -> u64
        reaches none
    {
        101u64
    }
}

public ProviderB satisfies WallClock {
    machine now(state: @mutable NoState) -> u64
        reaches none
    {
        202u64
    }
}
"#;
    let application_source = r#"
use {clock_kit}/main.omg as kit;

machine entry() reaches none {
    mutable none: |kit|::NoState = |kit|::NoState {};
    mutable out: |kit|::Entry = |kit|::Entry { at: 0u64 };
    |kit|::stamp::<|kit|::NoState, |kit|::WallClock>(@mutable none, @mutable out);
}
"#;
    // Stage ONE scratch project so `kit/` keeps the exact same package-owner
    // identity while we switch only `Build::select_provider` in `build.omg`.
    let scratch = project::stage(
        "bsv-case-9-psi",
        &[
            ("main.omg", application_source),
            ("kit/main.omg", kit_source),
            ("kit/build.omg", kit_build),
        ],
    );
    let emit_with_provider = |artifact_name: &str, provider: &str| -> TerminalModule {
        let application_build = format!(
            r#"use main.omg as app;
use {{clock_kit}}/main.omg as kit;
use {{omega}}/build/dependency.omg;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "bsv_case_9" }};
    let _kit: DependencyRegistration = Build::dependency(builder, |dependency|::from_source(Source::Path {{ location: "kit" }}));
    Build::select_provider::<|kit|::WallClock, |kit|::{provider}>(builder, {target});
    Build::bind(builder, {target}::ProgramEntry, |app|::entry);
}}"#
        );
        std::fs::write(scratch.path().join("build.omg"), &application_build).unwrap();
        let artifact = scratch.path().join(artifact_name);
        let output = project::omega(
            scratch.path(),
            &["--emit-psi", artifact.to_str().unwrap(), "build.omg"],
        );
        let report = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(output.status.success(), "{report}");
        let bytes = std::fs::read(&artifact).expect("saved psi artifact");
        CanonicalTerminalArtifact::from_bytes(&bytes)
            .expect("canonical psi artifact")
            .semantic_module()
            .clone()
    };
    let module_a = emit_with_provider("provider_a.psi", "ProviderA");
    let module_b = emit_with_provider("provider_b.psi", "ProviderB");

    let stamps_a = machines_named(&module_a, "stamp");
    let stamps_b = machines_named(&module_b, "stamp");
    assert_eq!(stamps_a.len(), 1);
    assert_eq!(stamps_b.len(), 1);

    let declaration_a: &CheckedMachineDeclaration = stamps_a[0].declaration.as_ref().unwrap();
    let declaration_b: &CheckedMachineDeclaration = stamps_b[0].declaration.as_ref().unwrap();
    assert_eq!(
        declaration_a
            .specialization
            .as_ref()
            .map(|specialization| specialization.commitment),
        declaration_b
            .specialization
            .as_ref()
            .map(|specialization| specialization.commitment),
        "switching selected provider must keep specialization commitment unchanged"
    );
    assert_eq!(
        module_a.identities.text(declaration_a.semantic_declaration),
        module_b.identities.text(declaration_b.semantic_declaration),
        "semantic_declaration changed"
    );
    assert_eq!(
        module_a.identities.text(declaration_a.callable),
        module_b.identities.text(declaration_b.callable),
        "callable changed"
    );
    assert_eq!(
        declaration_a.contract, declaration_b.contract,
        "contract commitment changed"
    );
    assert!(
        declaration_a.same_identity_as(&module_a.identities, declaration_b, &module_b.identities),
        "switching selected provider must keep stamp<NoState, WallClock> identity unchanged:\nA machine={:?} state={:?} spec={:?}\nB machine={:?} state={:?} spec={:?}",
        module_a.identities.text(declaration_a.machine.identity()),
        module_a.identities.text(declaration_a.state.identity()),
        declaration_a.specialization,
        module_b.identities.text(declaration_b.machine.identity()),
        module_b.identities.text(declaration_b.state.identity()),
        declaration_b.specialization,
    );

    let providers_a: Vec<&str> = module_a
        .interfaces
        .provider_selections
        .iter()
        .filter_map(|selection| module_a.identities.text(selection.provider_declaration))
        .collect();
    let providers_b: Vec<&str> = module_b
        .interfaces
        .provider_selections
        .iter()
        .filter_map(|selection| module_b.identities.text(selection.provider_declaration))
        .collect();
    assert_ne!(
        providers_a, providers_b,
        "switching selected provider must change recorded realization dependency"
    );
    assert!(
        providers_a
            .iter()
            .any(|provider| provider.contains("ProviderA")),
        "{providers_a:?}"
    );
    assert!(
        providers_b
            .iter()
            .any(|provider| provider.contains("ProviderB")),
        "{providers_b:?}"
    );
}
