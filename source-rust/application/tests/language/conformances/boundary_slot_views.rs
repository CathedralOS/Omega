// We test boundary slots used as static implementation views across Psi and native
// execution, checking generic application identity, reach publication, provider law
// blame, and rejection of runtime materialization.

#[path = "../../support/project.rs"]
mod project;

use std::path::Path;
use std::process::ExitStatus;
use terminal_codec::CanonicalTerminalArtifact;
use terminal_psi::{CheckedMachineDeclaration, TerminalMachine, TerminalModule};

#[derive(Clone, Copy)]
enum Invocation {
    Interpret,
    BuildAndRun,
}

const BUILD_INPUT_ARGS: &[&str] = &[
    "build.omg",
    "--build-input",
    "build.omg",
    "--build-input",
    "main.omg",
];

fn host_target() -> Option<&'static str> {
    target::TargetProfile::host_if_supported().map(|profile| profile.target_name())
}

fn run_project(
    invocation: Invocation,
    case_name: &str,
    main_source: &str,
    build_source: &str,
) -> (ExitStatus, String) {
    let scratch_directory = project::stage(
        case_name,
        &[("main.omg", main_source), ("build.omg", build_source)],
    );
    let output = match invocation {
        Invocation::Interpret => project::omega(
            scratch_directory.path(),
            &[&["run"][..], BUILD_INPUT_ARGS].concat(),
        ),
        Invocation::BuildAndRun => {
            project::build_and_run(scratch_directory.path(), BUILD_INPUT_ARGS)
        }
    };
    (output.status, project::combined_output(&output))
}

fn emit_psi_in_directory(
    working_directory: &Path,
    artifact_name: &str,
    extra_arguments: &[&str],
) -> TerminalModule {
    let artifact_path = working_directory.join(artifact_name);
    let mut arguments = vec!["--emit-psi", artifact_path.to_str().unwrap()];
    arguments.extend_from_slice(extra_arguments);
    project::assert_omega_succeeds(working_directory, &arguments);
    let bytes = std::fs::read(&artifact_path).expect("saved psi artifact");
    CanonicalTerminalArtifact::from_bytes(&bytes)
        .expect("canonical psi artifact")
        .semantic_module()
        .clone()
}

fn emit_psi(case_name: &str, main_source: &str, build_source: &str) -> TerminalModule {
    let scratch_directory = project::stage(
        case_name,
        &[("main.omg", main_source), ("build.omg", build_source)],
    );
    emit_psi_in_directory(scratch_directory.path(), "out.psi", BUILD_INPUT_ARGS)
}

fn assert_source_checked_refused(case_name: &str, source: &str, expected_fragments: &[&str]) {
    let (succeeded, report) =
        project::check(case_name, &[("main.omg", source)], &["--check", "main.omg"]);
    assert!(!succeeded, "{case_name} must reject:\n{report}");
    assert!(!report.is_empty(), "{case_name}: empty refusal diagnostic");
    for fragment in expected_fragments {
        assert!(
            report.contains(fragment),
            "{case_name}: missing `{fragment}` in refusal:\n{report}"
        );
    }
}

fn assert_both_engines_pass(case_name: &str, main_source: &str, build_source: &str) {
    for invocation in [Invocation::Interpret, Invocation::BuildAndRun] {
        let (exit_status, report) = run_project(invocation, case_name, main_source, build_source);
        assert!(exit_status.success(), "{report}");
        if matches!(invocation, Invocation::BuildAndRun) {
            assert!(report.is_empty(), "{report}");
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

fn build_with_providers(
    product_name: &str,
    target_name: &str,
    provider_selections: &[(&str, &str)],
) -> String {
    let selections = provider_selections
        .iter()
        .map(|(slot_name, provider_name)| {
            format!(
                "    Build::select_provider::<|app|::{slot_name}, |app|::{provider_name}>(builder, {target_name});\n"
            )
        })
        .collect::<String>();
    format!(
        "use main.omg as app;\n\
         machine build(builder: @mutable BuildPlan) {{\n\
         \x20   builder.product = BuildProduct::Application {{ name: \"{product_name}\" }};\n\
         {selections}\
         \x20   Build::bind(builder, {target_name}::ProgramEntry, |app|::entry);\n\
         }}"
    )
}

fn build_with_single_provider(target_name: &str, slot_name: &str, provider_name: &str) -> String {
    build_with_providers(
        "boundary_slot_view",
        target_name,
        &[(slot_name, provider_name)],
    )
}

fn constant_clock_provider(provider_name: &str, trait_name: &str, value_expr: &str) -> String {
    format!(
        "{provider_name} satisfies {trait_name} {{\n\
         \x20   machine now(state: @mutable NoState) -> u64 reaches TimeObservation {{ {value_expr} }}\n\
         }}"
    )
}

fn checked_entry(reach_clause: &str, body: &str, condition: &str) -> String {
    format!(
        "machine entry() reaches {reach_clause} crashes? Trap {{\n\
         {body}\n\
         \x20   transition {condition} {{ true -> ok(), false -> fail() }}\n\
         \x20   machine ok() {{}}\n\
         \x20   machine fail() crashes? Trap {{ crash Trap; }}\n\
         }}\n"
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
    let Some(target_name) = host_target() else {
        return;
    };
    let source = format!(
        "{CLOCK_PRELUDE}\n\
         const RealClock: ClockOps<NoState> = WallClock;\n\
         {}\n\
         machine idle<S, const C: ClockOps<S>>(value: u64) -> u64 {{ value }}\n\
         {}",
        constant_clock_provider("HostClock", "WallClock", "42u64"),
        checked_entry(
            "TimeObservation",
            "    mutable none: NoState = NoState {};\n\
             \x20   mutable first: Entry = Entry { at: 0u64 };\n\
             \x20   mutable second: Entry = Entry { at: 0u64 };\n\
             \x20   stamp::<NoState, WallClock>(@mutable none, @mutable first);\n\
             \x20   stamp::<NoState, RealClock>(@mutable none, @mutable second);\n\
             \x20   let direct: u64 = WallClock::now(@mutable none);\n\
             \x20   let kept: u64 = idle::<NoState, RealClock>(1u64);",
            "first.at == 42u64 && second.at == 42u64 && direct == 42u64 && kept == 1u64",
        ),
    );
    let build_source = build_with_single_provider(target_name, "WallClock", "HostClock");
    assert_both_engines_pass("bsv-case-1", &source, &build_source);

    let terminal_module = emit_psi("bsv-case-1-psi", &source, &build_source);
    let stamps = machines_named(&terminal_module, "stamp");
    assert_eq!(
        stamps.len(),
        1,
        "WallClock and RealClock must collapse to one generic application of stamp; got {:?}",
        stamps
            .iter()
            .map(|machine| machine.declaration.as_ref())
            .collect::<Vec<_>>()
    );
    let services = published_service_names(&terminal_module, stamps[0]);
    assert!(
        services.iter().any(|name| name.contains("TimeObservation")),
        "stamp<NoState, WallClock> must publish TimeObservation reach; got {services:?}"
    );
    let idles = machines_named(&terminal_module, "idle");
    assert_eq!(idles.len(), 1);
    assert!(
        idles[0].published_service_ceiling.is_empty(),
        "naming/forwarding the view without calling must reach nothing; got {:?}",
        published_service_names(&terminal_module, idles[0])
    );
}

/// Case 2: `stamp<SimClock, Simulated>` publishes empty reach under the same
/// `ClockOps` parent.
#[test]
fn case_2_ordinary_implementation_under_same_parent_publishes_empty_reach() {
    let Some(target_name) = host_target() else {
        return;
    };
    let source = format!(
        "{CLOCK_PRELUDE}\n\
         data SimClock {{ tick: u64; }}\n\
         Simulated satisfies ClockOps<SimClock> {{\n\
         \x20   machine now(state: @mutable SimClock) -> u64 reaches none {{ state.tick = state.tick +% 1u64; state.tick }}\n\
         }}\n\
         {}",
        checked_entry(
            "none",
            "    mutable sim: SimClock = SimClock { tick: 9u64 };\n\
             \x20   mutable out: Entry = Entry { at: 0u64 };\n\
             \x20   stamp::<SimClock, Simulated>(@mutable sim, @mutable out);",
            "out.at == 10u64",
        ),
    );
    let build_source = build_with_providers("bsv_case_2", target_name, &[]);
    assert_both_engines_pass("bsv-case-2", &source, &build_source);

    let terminal_module = emit_psi("bsv-case-2-psi", &source, &build_source);
    let stamps = machines_named(&terminal_module, "stamp");
    assert_eq!(stamps.len(), 1);
    assert!(
        stamps[0].published_service_ceiling.is_empty(),
        "stamp<SimClock, Simulated> must publish empty reach; got {:?}",
        published_service_names(&terminal_module, stamps[0])
    );
}

/// Case 3: A view through a transitive ordinary parent is accepted.
#[test]
fn case_3_transitive_ordinary_parent_view_is_accepted() {
    let Some(target_name) = host_target() else {
        return;
    };
    let source = format!(
        "boundary trait TimeObservation {{}}\n\
         data NoState {{}}\n\
         data Entry {{ at: u64; }}\n\
         trait BaseClock<S> {{ machine now(state: @mutable S) -> u64 reaches TimeObservation; }}\n\
         trait ExtendedClock<S>: BaseClock<S> {{}}\n\
         boundary trait WallClock: ExtendedClock<NoState> {{}}\n\
         const TransitiveView: BaseClock<NoState> = WallClock;\n\
         machine stamp<S, const C: BaseClock<S>>(clock: @mutable S, entry: @mutable Entry) {{ entry.at = C::now(clock); }}\n\
         {}\n\
         {}",
        constant_clock_provider("HostClock", "WallClock", "77u64"),
        checked_entry(
            "TimeObservation",
            "    mutable none: NoState = NoState {};\n\
             \x20   mutable a: Entry = Entry { at: 0u64 };\n\
             \x20   mutable b: Entry = Entry { at: 0u64 };\n\
             \x20   stamp::<NoState, WallClock>(@mutable none, @mutable a);\n\
             \x20   stamp::<NoState, TransitiveView>(@mutable none, @mutable b);",
            "a.at == 77u64 && b.at == 77u64",
        ),
    );
    let build_source = build_with_single_provider(target_name, "WallClock", "HostClock");
    assert_both_engines_pass("bsv-case-3", &source, &build_source);

    let terminal_module = emit_psi("bsv-case-3-psi", &source, &build_source);
    assert_eq!(machines_named(&terminal_module, "stamp").len(), 1);
}

/// Case 4: `WallClock` and `SteadyClock` passed to one generic produce two
/// distinct applications even when Build selects one provider for both.
#[test]
fn case_4_two_slots_produce_distinct_applications_with_one_shared_provider() {
    let Some(target_name) = host_target() else {
        return;
    };
    let source = format!(
        "{CLOCK_PRELUDE}\n\
         boundary trait SteadyClock: ClockOps<NoState> {{}}\n\
         boundary trait BothClocks: WallClock + SteadyClock {{}}\n\
         {}\n\
         {}",
        constant_clock_provider("SharedClock", "BothClocks", "99u64"),
        checked_entry(
            "TimeObservation",
            "    mutable none: NoState = NoState {};\n\
             \x20   mutable wall: Entry = Entry { at: 0u64 };\n\
             \x20   mutable steady: Entry = Entry { at: 0u64 };\n\
             \x20   stamp::<NoState, WallClock>(@mutable none, @mutable wall);\n\
             \x20   stamp::<NoState, SteadyClock>(@mutable none, @mutable steady);",
            "wall.at == 99u64 && steady.at == 99u64",
        ),
    );
    let build_source = build_with_providers(
        "bsv_case_4",
        target_name,
        &[("WallClock", "SharedClock"), ("SteadyClock", "SharedClock")],
    );
    assert_both_engines_pass("bsv-case-4", &source, &build_source);

    let terminal_module = emit_psi("bsv-case-4-psi", &source, &build_source);
    let stamps = machines_named(&terminal_module, "stamp");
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
    let boundary_owners: Vec<&str> = terminal_module
        .interfaces
        .boundary_machines
        .iter()
        .filter_map(|row| {
            let declaration = row.declaration.as_ref()?;
            terminal_module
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
    let other_trait = "trait OtherClockOps<S> { machine now(state: @mutable S) -> u64 reaches TimeObservation; }\n";
    assert_source_checked_refused(
        "bsv-case-5-arg",
        &format!(
            "{CLOCK_PRELUDE}\n{other_trait}\
             machine stamp_other<S, const C: OtherClockOps<S>>(clock: @mutable S, entry: @mutable Entry) {{ entry.at = C::now(clock); }}\n\
             machine entry() reaches TimeObservation {{\n\
                 mutable none: NoState = NoState {{}};\n\
                 mutable out: Entry = Entry {{ at: 0u64 }};\n\
                 stamp_other::<NoState, WallClock>(@mutable none, @mutable out);\n\
             }}\n"
        ),
        &[],
    );
    assert_source_checked_refused(
        "bsv-case-5-const",
        &format!(
            "{CLOCK_PRELUDE}\n{other_trait}const BadView: OtherClockOps<NoState> = WallClock;\n"
        ),
        &[],
    );
}

/// Case 6: A parent whose requirement leaves `reaches` open rejects at the
/// boundary trait's declaration, while omitting `crashes` (closed non-crashing
/// by default under `?` operational modality) is accepted.
#[test]
fn case_6_open_reaches_or_crashes_on_inherited_parent_rejects_at_declaration() {
    assert_source_checked_refused(
        "bsv-case-6-reaches",
        "data NoState {}\n\
         trait OpenReachClock<S> { machine now(state: @mutable S) -> u64; }\n\
         boundary trait BadWallClock: OpenReachClock<NoState> {}\n",
        &["reaches", "BadWallClock"],
    );
    let (succeeded, report) = project::check(
        "bsv-case-6-non-crashing",
        &[(
            "main.omg",
            "boundary trait TimeObservation {}\n\
             data NoState {}\n\
             trait NonCrashingClock<S> { machine now(state: @mutable S) -> u64 reaches TimeObservation; }\n\
             boundary trait GoodWallClock: NonCrashingClock<NoState> {}\n",
        )],
        &["--check", "main.omg"],
    );
    assert!(
        succeeded,
        "omitting crashes on inherited parent is closed non-crashing by default: {report}"
    );
}

/// Case 7: A parent with a law the provider's admission does not cover rejects
/// the provider, not the view's consumers.
#[test]
fn case_7_unmet_parent_law_rejects_provider_not_view_consumers() {
    let Some(target_name) = host_target() else {
        return;
    };
    let source_for = |body: &str, provider_name: &str| {
        format!(
            "boundary trait TimeObservation {{}}\n\
             data NoState {{}}\n\
             data Entry {{ at: u64; }}\n\
             trait PositiveClockOps<S> {{ machine now(state: @mutable S) -> u64 ensures result >= 1u64 reaches TimeObservation; }}\n\
             boundary trait WallClock: PositiveClockOps<NoState> {{}}\n\
             const RealClock: PositiveClockOps<NoState> = WallClock;\n\
             machine stamp<S, const C: PositiveClockOps<S>>(clock: @mutable S, entry: @mutable Entry) ensures entry.at >= 1u64 {{ entry.at = C::now(clock); }}\n\
             {provider_name} satisfies WallClock {{ machine now(state: @mutable NoState) -> u64 ensures result >= 1u64 reaches TimeObservation {{ {body} }} }}\n\
             {}",
            checked_entry(
                "TimeObservation",
                "    mutable none: NoState = NoState {};\n\
                 \x20   mutable out: Entry = Entry { at: 0u64 };\n\
                 \x20   stamp::<NoState, RealClock>(@mutable none, @mutable out);",
                "out.at >= 1u64",
            ),
        )
    };

    // Positive twin passes both engines.
    assert_both_engines_pass(
        "bsv-case-7-good",
        &source_for("42u64", "GoodClock"),
        &build_with_single_provider(target_name, "WallClock", "GoodClock"),
    );

    // Negative twin fails on BadClock's implementation, not on stamp or RealClock.
    let (exit_status, report) = run_project(
        Invocation::Interpret,
        "bsv-case-7-bad",
        &source_for("0u64", "BadClock"),
        &build_with_single_provider(target_name, "WallClock", "BadClock"),
    );
    assert!(
        !exit_status.success(),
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
    for (case_name, extra_line, field_value) in [
        ("bsv-case-8-slot", "", "WallClock"),
        (
            "bsv-case-8-const",
            "const RealClock: ClockOps<NoState> = WallClock;\n",
            "RealClock",
        ),
    ] {
        assert_source_checked_refused(
            case_name,
            &format!(
                "{CLOCK_PRELUDE}\n{extra_line}\
                 data Holder {{ clock: ClockOps<NoState>; }}\n\
                 machine make_holder() -> Holder {{ Holder {{ clock: {field_value} }} }}\n"
            ),
            &["proxy"],
        );
    }
}

/// Case 9: Selecting another provider does not change the generic application's
/// identity and does change its recorded realization dependency.
#[test]
fn case_9_switching_provider_keeps_application_identity_and_changes_realization_dependency() {
    let Some(target_name) = host_target() else {
        return;
    };
    let source_for = |expected_value: u64| {
        format!(
            "{CLOCK_PRELUDE}\n{}\n{}\n{}",
            constant_clock_provider("ProviderA", "WallClock", "101u64"),
            constant_clock_provider("ProviderB", "WallClock", "202u64"),
            checked_entry(
                "TimeObservation",
                "    mutable none: NoState = NoState {};\n\
                 \x20   mutable out: Entry = Entry { at: 0u64 };\n\
                 \x20   stamp::<NoState, WallClock>(@mutable none, @mutable out);",
                &format!("out.at == {expected_value}u64"),
            ),
        )
    };

    assert_both_engines_pass(
        "bsv-case-9-a",
        &source_for(101),
        &build_with_single_provider(target_name, "WallClock", "ProviderA"),
    );
    assert_both_engines_pass(
        "bsv-case-9-b",
        &source_for(202),
        &build_with_single_provider(target_name, "WallClock", "ProviderB"),
    );

    // Put the slot, generic `stamp`, and providers in an unchanged dependency
    // package so both builds share the exact same package-owner identity while
    // changing only `Build::select_provider`.
    let kit_build = "machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: \"clock_kit\" }; }\n";
    let kit_source = r#"
public data NoState {}
public data Entry { at: u64; }
public trait ClockOps<S> { machine now(state: @mutable S) -> u64 reaches none; }
public boundary trait WallClock: ClockOps<NoState> {}
public machine stamp<S, const C: ClockOps<S>>(clock: @mutable S, entry: @mutable Entry) { entry.at = C::now(clock); }
public ProviderA satisfies WallClock { machine now(state: @mutable NoState) -> u64 reaches none { 101u64 } }
public ProviderB satisfies WallClock { machine now(state: @mutable NoState) -> u64 reaches none { 202u64 } }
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
    let scratch_directory = project::stage(
        "bsv-case-9-psi",
        &[
            ("main.omg", application_source),
            ("kit/main.omg", kit_source),
            ("kit/build.omg", kit_build),
        ],
    );
    let emit_with_provider = |artifact_name: &str, provider_name: &str| -> TerminalModule {
        let app_build = format!(
            "use main.omg as app;\n\
             use {{clock_kit}}/main.omg as kit;\n\
             use {{omega}}/build/dependency.omg;\n\
             machine build(builder: @mutable BuildPlan) {{\n\
             \x20   builder.product = BuildProduct::Application {{ name: \"bsv_case_9\" }};\n\
             \x20   let _kit: DependencyRegistration = Build::dependency(builder, |dependency|::from_source(Source::Path {{ location: \"kit\" }}));\n\
             \x20   Build::select_provider::<|kit|::WallClock, |kit|::{provider_name}>(builder, {target_name});\n\
             \x20   Build::bind(builder, {target_name}::ProgramEntry, |app|::entry);\n\
             }}"
        );
        std::fs::write(scratch_directory.path().join("build.omg"), &app_build).unwrap();
        emit_psi_in_directory(scratch_directory.path(), artifact_name, &["build.omg"])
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
