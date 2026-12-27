// We verify that generic wrappers, callbacks, and activation-storage plans retain their type,
// const, and selected machine arguments across forwarding, Psi, and native builds.

use super::{program, support};

fn fixture_path(tier: &str, sample: &str) -> std::path::PathBuf {
    support::repository_root()
        .join("source-rust/application/tests/fixtures/calls")
        .join(tier)
        .join(sample)
}

#[test]
fn boolean_static_arguments_do_not_capture_unrelated_cases() {
    let source = include_str!("../../../fixtures/calls/run/const_case_collision/main.omg");
    program::assert_silent_return(source);
    let invalid = source.replace("true ->", "1u64 ->");
    let (output, report) = program::invoke(&invalid, &["--check"]);
    assert!(
        !output.status.success() && report.contains("TypeMismatch"),
        "{report}"
    );
}

#[test]
fn boolean_static_arguments_keep_their_values_through_forwarding() {
    let source = r#"
        machine choose<const Enabled: bool8>() -> u8 {
            let result: u8 = match Enabled { true -> 9u8, false -> 3u8 };
            result
        }
        machine forward<const Flag: bool8>() -> u8 { choose::<Flag>() }
        machine read<Flag: bool8>() -> bool8 { Flag }
        machine main() crashes? Trap {
            match read::<true>() && forward::<true>() == 9u8 && forward::<false>() == 3u8
                && choose::<true>() == choose::<(true)>() {
                true -> done(), false -> bad()
            };
            machine done() {}
            machine bad() crashes Trap { crash Trap; }
        }
    "#;
    program::assert_silent_return(source);
}

#[test]
fn boolean_static_arguments_require_a_matching_value_parameter() {
    for (binder, argument) in [
        ("const Count: u64", "false"),
        ("Element", "true"),
        ("const Flag: bool8", "1u8"),
        ("const Flag: bool8", "bool8"),
        ("Element, const Flag: Element", "u64, true"),
    ] {
        let source =
            format!("machine accept<{binder}>() {{}} machine main() {{ accept::<{argument}>(); }}");
        let (output, report) = program::invoke(&source, &["--check"]);
        assert!(
            !output.status.success() && report.contains("TypeMismatch"),
            "{report}"
        );
    }
}

#[test]
fn mixed_static_arguments_run_when_interpreted_and_built() {
    program::assert_fixture_silent_return(&fixture_path("run", "mixed_static_arguments"));
}

#[test]
fn a_const_argument_still_owes_its_declared_requirement() {
    let (output, report) = program::check_fixture(&fixture_path("fail", "mixed_static_arguments"));
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove requires contract for call keep from forward")
            && !report.contains("not supported yet"),
        "{report}"
    );
}

#[test]
fn a_static_record_is_indexed_by_the_exact_selected_requirement() {
    let source = r#"
        use {omega}/language/core/types/reflect.omg;
        boundary trait Timer {
            machine tick() reaches none;
            machine tock() reaches none;
        }
        trait Slot<const Requirement: |reflect|::CallableInfo> { machine read() -> u8; }
        TimerSlot satisfies Slot<|reflect|::callable(Timer::tick)> { machine read() -> u8 { 5u8 } }
        machine take<const C: Slot<|reflect|::callable(Timer::tick)>>() -> u8 { C::read() }
        machine main() crashes? Trap {
            match take::<TimerSlot>() == 5u8 {
                true -> done(), false -> bad()
            };
            machine done() {}
            machine bad() crashes Trap { crash Trap; }
        }
    "#;
    program::assert_silent_return(source);
    let concrete = source.replace("Timer::tick", "selected");
    let concrete = format!("{concrete}\nmachine selected() {{}}");
    let (output, report) = program::invoke(&concrete, &["--check"]);
    assert!(output.status.success(), "{report}");

    let wrong = source.replace(
        "const C: Slot<|reflect|::callable(Timer::tick)>",
        "const C: Slot<|reflect|::callable(Timer::tock)>",
    );
    let (output, report) = program::invoke(&wrong, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("another declared schema"), "{report}");
}

#[test]
fn nominal_callback_parameters_keep_their_distinct_selections() {
    program::assert_fixture_silent_return(&fixture_path("run", "nominal_static_arguments"));
}

#[test]
fn a_generic_trait_callback_is_judged_at_the_call_type_arguments() {
    program::assert_fixture_silent_return(&fixture_path("run", "generic_nominal_static_arguments"));
}

#[test]
fn a_callback_for_another_trait_argument_is_refused() {
    let (output, report) =
        program::check_fixture(&fixture_path("fail", "generic_nominal_static_arguments"));
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("callback `left_step` must satisfy the exact requirement of `Step`"),
        "{report}"
    );
}

#[test]
fn a_matching_signature_does_not_bind_a_callback_to_the_requirement() {
    let (output, report) =
        program::check_fixture(&fixture_path("fail", "nominal_static_arguments"));
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("callback `same_shape` must satisfy the exact requirement of `Right`"),
        "{report}"
    );
}

#[test]
fn enum_static_arguments_retain_their_value_across_a_forwarding_call() {
    let source = r#"
use {omega}/language/core/concurrency/task.omg;
const split_plan: |task|::ActivationStorage = |task|::ActivationStorage::Split;

machine choose<const Plan: |task|::ActivationStorage>() -> u32 {
    transition Plan {
        |task|::ActivationStorage::Fixed -> 1u32,
        |task|::ActivationStorage::Split -> 2u32
    }
}
machine forward<const Plan: |task|::ActivationStorage>() -> u32 { choose::<Plan>() }

machine main() crashes? Trap {
    let fixed: u32 = forward::<|task|::ActivationStorage::Fixed>();
    let split: u32 = forward::<split_plan>();
    transition fixed == 1u32 && split == 2u32 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    program::assert_silent_return(source);
}

#[test]
fn an_ordinary_caller_runs_the_core_worker_with_distinct_job_and_outcome_types() {
    let source = r#"
use {omega}/language/core/concurrency/task.omg;

machine call<Arguments, T, const Target: |task|::TaskWorker<Arguments, T>>(job: Arguments) -> T
suspends? blocks? crashes? Trap crashes? Abort {
    suspends? blocks? Target(job)
}
machine positive(arguments: u32) -> bool8 { arguments > 0u32 }
machine main() crashes? Trap {
    let zero: bool8 = call::<u32, bool8, positive>(0u32);
    let one: bool8 = call::<u32, bool8, positive>(1u32);
    transition !zero && one { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "closed-worker-effects",
        false,
    )
    .unwrap();
    let path = directory.path().join("worker.psi");
    let (output, report) = program::invoke(source, &["--emit-psi", path.to_str().unwrap()]);
    assert!(output.status.success(), "{report}");
    let saved =
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&std::fs::read(path).unwrap())
            .unwrap();
    let module = saved.semantic_module();
    let owners = module
        .machines
        .iter()
        .filter(|machine| {
            machine
                .closed_reach_application
                .as_ref()
                .is_some_and(|application| {
                    application.suspension_dependency.parameters == [2]
                        && application.blocking_dependency.parameters == [2]
                        && !application.suspension_dependency.concrete
                        && !application.blocking_dependency.concrete
                })
        })
        .collect::<Vec<_>>();
    assert_eq!(
        owners.len(),
        1,
        "the worker owns both operational dependencies"
    );
    assert!(!owners[0].published_may_suspend && !owners[0].published_may_block);
    let mut missing = module.clone();
    let owner = missing
        .machines
        .iter_mut()
        .find(|machine| machine.id == owners[0].id)
        .unwrap();
    let owner_contract = owner.contract.clone();
    let application = owner.closed_reach_application.as_mut().unwrap();
    application.suspension_dependency.parameters.clear();
    application.blocking_dependency.parameters.clear();
    application.template_commitment = terminal_psi::closed_reach_template_commitment(
        application.template_base_commitment,
        application.parameters(),
        &application.suspension_dependency,
        &application.blocking_dependency,
        &application.crash_dependencies,
        &application.termination_dependency,
        &application.write_frame_dependency,
        |_| None,
        |formal, fields| {
            terminal_semantics::borrowed_storage::portable_write_path(
                module,
                &owner_contract,
                formal,
                fields,
            )
        },
    )
    .unwrap();
    assert_eq!(
        terminal_semantics::closed_reach::validate_closed_reach_applications(&missing),
        Err("closed callback dependency omits an operational effect of its body"),
    );
    program::assert_silent_return(source);
}

#[test]
fn a_selected_worker_and_an_independent_call_each_keep_their_own_waits() {
    let source = r#"
use {omega}/language/core/concurrency/task.omg;
machine fixed(arguments: u32) -> u32 suspends? { arguments }
machine work(arguments: u32) -> bool8 blocks? { arguments == 1u32 }
machine call<const Target: |task|::TaskWorker<u32, bool8>>(job: u32) -> bool8 suspends? blocks? crashes? Trap crashes? Abort terminates? {
    let value: u32 = suspends? fixed(job);
    suspends? blocks? Target(value)
}
machine main() suspends? blocks? {
    let answer: bool8 = MARK call::<work>(1u32);
}
"#;
    for (marker, missing) in [("suspends?", "block"), ("blocks?", "suspend")] {
        let (output, report) = program::invoke(&source.replace("MARK", marker), &["--check"]);
        assert!(!output.status.success(), "{report}");
        assert!(report.contains(missing), "{report}");
    }
}

#[test]
fn choosing_activation_storage_alone_does_not_establish_custody() {
    for (entry, outcome) in [
        ("start", "Task<u32> in |task|::Task::Live<u32>"),
        ("try_start", "StartOutcome<u32, u32>"),
    ] {
        let missing_authority = format!(
            r#"
use {{omega}}/language/core/concurrency/task.omg;
machine schedule<const Worker: |task|::TaskWorker<u32, u32>, const Plan: |task|::ActivationStorage>(job: u32) -> |task|::{outcome}
reaches |task|::TaskRuntime invokes |task|::TaskRuntime blocks? crashes? Trap crashes? Abort {{
    blocks? |task|::TaskRuntime::{entry}::<u32, u32, Worker, Plan>(job)
}}
machine main() {{}}
"#
        );
        let (output, report) = program::invoke(&missing_authority, &["--check"]);
        assert!(
            !output.status.success(),
            "{entry} missing authority: {report}"
        );

        let unqualified_authority = format!(
            r#"
use {{omega}}/language/core/concurrency/task.omg;
machine schedule<const Worker: |task|::TaskWorker<u32, u32>, const Plan: |task|::ActivationStorage>(
    authority: |task|::TaskRuntimeAuthority,
    job: u32
) -> |task|::{outcome}
reaches |task|::TaskRuntime invokes |task|::TaskRuntime blocks? crashes? Trap crashes? Abort {{
    blocks? |task|::TaskRuntime::{entry}::<u32, u32, Worker, Plan>(authority, job)
}}
machine main() {{}}
"#
        );
        let (output, report) = program::invoke(&unqualified_authority, &["--check"]);
        assert!(
            !output.status.success(),
            "{entry} unqualified authority: {report}"
        );
        assert!(
            report.contains("TaskRuntimeAuthority::Authorized"),
            "{entry} unqualified authority: {report}"
        );
    }
}

#[test]
fn equally_named_static_cases_from_distinct_carriers_are_rejected() {
    let source = r#"
data Storage [copy] { case Fixed; case Split; }
data Other [copy] { case Fixed; case Split; }
machine choose<const Plan: Storage>() {}
machine main() { choose::<Other::Fixed>(); }
"#;
    let (output, report) = program::invoke(source, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("carrier"), "{report}");
}

#[test]
fn a_structural_static_parameter_retains_the_fields_of_its_named_constant() {
    program::assert_silent_return(
        r#"
data Size [copy] { width: u32; }
const tiny: Size = Size { width: 7 };
machine read<const Plan: Size>() -> u32 { Plan.width }
machine main() crashes? Trap {
    let width: u32 = read::<tiny>();
    transition width == 7 { true -> done(), false -> bad() }
    machine done() {}
    machine bad() crashes? Trap { crash Trap; }
}
"#,
    );
}

#[test]
fn checking_one_structural_instance_does_not_discharge_the_generic_body() {
    let source = r#"
data Storage [copy] { case Fixed; case Split; }
machine choose<const Plan: Storage>() -> u32 ensures result == 1u32 {
    transition Plan { Storage::Fixed -> 1u32, Storage::Split -> 2u32 }
}
machine main() { let fixed: u32 = choose::<Storage::Fixed>(); }
"#;
    let (output, report) = program::invoke(source, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove ensures contract for exit from choose"),
        "{report}"
    );
}

#[test]
fn a_selected_provider_uses_the_callers_worker_and_static_value() {
    program::assert_fixture_silent_return(&fixture_path("run", "selected_callback"));
}

#[test]
fn a_provider_cannot_call_the_worker_outside_its_public_contract() {
    let source = r#"
data Pick [copy] { case First; case Second; }
data Allowed<T> = machine(value: T, flag: u32) -> T requires flag == 7u32 reaches none;
data Unrestricted<T> = machine(value: T, flag: u32) -> T reaches none;
boundary trait Dispatch {
    machine apply<T, const Worker: Allowed<T>, const Plan: Pick>(value: T) -> T reaches none;
}
LocalDispatcher satisfies Dispatch {
    machine apply<T, const Action: Unrestricted<T>, const Plan: Pick>(value: T) -> T
    reaches none { Action(value, 1u32) }
}
machine main() {}
"#;
    let (output, report) = program::invoke(source, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove requires clause 1")
            && (report.contains("bit 1 is 0 where the equality requires 1")
                || report.contains("the bounds do not decide the comparison")),
        "{report}"
    );
}

#[test]
fn selecting_a_provider_preserves_an_explicit_empty_worker_reach() {
    let source = r#"
data Step<T> = machine(value: T) -> T reaches none;
boundary trait Dispatch {
    machine apply<T, const Worker: Step<T>>(input: T) -> T reaches none;
}
LocalDispatcher satisfies Dispatch {
    machine apply<T, const Action: Step<T>>(input: T) -> T reaches none {
        Action(input)
    }
}
boundary trait Output { machine write(value: u32) reaches none; }
machine emits(value: u32) -> u32 reaches Output invokes Output {
    Output::write(value);
    value
}
machine main() reaches Dispatch + Output invokes Dispatch {
    let observed: u32 = Dispatch::apply::<u32, emits>(1u32);
}
"#;
    let (output, report) = program::invoke(source, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("authored service ceiling"), "{report}");
}

const FORWARDED_CALLBACK: &str = r#"
data Step<T> = machine(value: T) -> T reaches none;
machine apply<T, const Action: Step<T>>(value: T) -> T reaches none {
    Action(value)
}
machine forward<T, const Selected: Step<T>>(value: T) -> T reaches none {
    apply::<T, Selected>(value)
}
machine again<T, const Selected: Step<T>>(value: T) -> T reaches none {
    forward::<T, Selected>(value)
}
"#;

#[test]
fn generic_helpers_forward_each_authored_callback_selection() {
    let source = [
        FORWARDED_CALLBACK,
        r#"
machine invert(value: bool8) -> bool8 reaches none { !value }
machine keep<T>(value: T) -> T reaches none { value }
machine main() crashes? Trap {
    let inverted: bool8 = again::<bool8, invert>(false);
    let unchanged: bool8 = again::<bool8, keep<bool8>>(false);
    transition inverted && !unchanged { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#,
    ]
    .concat();
    program::assert_silent_return(&source);
}

#[test]
fn forwarding_a_callback_preserves_its_precondition() {
    let source = [
        FORWARDED_CALLBACK,
        r#"
machine restricted(value: bool8) -> bool8 requires value reaches none { value }
machine main() { let result: bool8 = again::<bool8, restricted>(false); }
"#,
    ]
    .concat();
    let (output, report) = program::invoke(&source, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove requires contract for call restricted from apply")
            && !report.contains("not supported yet"),
        "{report}"
    );
}

#[test]
fn role_separated_builtin_type_names_run_with_same_named_operation_records() {
    let supplied_records = r#"
domain u32::Small requires self < 20u32;
domain bool8::TrueOnly requires self == true;

trait Player {
    machine play(v: u32) -> u32 reaches none;
}
trait Gate {
    machine open(flag: bool8) -> bool8 reaches none;
}

data Transform = machine(v: u32) -> u32 reaches none;
data Holder<const u32: u64> {
    value: u32 in u32::Small;
}

Impl satisfies Player {
    machine play(v: u32) -> u32 reaches none { v +% 1u32 }
}
GateImpl satisfies Gate {
    machine open(flag: bool8) -> bool8 reaches none { flag }
}

machine u32(v: u32) -> u32 reaches none { v +% 3u32 }
machine apply<const F: Transform>(v: u32) -> u32 reaches none { F(v) }
machine preview_record<const u32: Player>(v: u32 in u32::Small) -> u32 reaches none {
    u32::play(v as -u32::Small)
}
machine preview_impl_binder<const u32: Player>(v: u32 in u32::Small) -> u32 reaches none {
    u32::play(v as -u32::Small)
}
machine preview_callable<const u32: Transform>(v: u32 in u32::Small) -> u32 reaches none {
    u32(v as -u32::Small)
}
machine preview_gate<const bool8: Gate>(flag: bool8 in bool8::TrueOnly) -> bool8 reaches none {
    bool8::open(flag as -bool8::TrueOnly)
}

machine main() crashes? Trap {
    let holder: Holder<7u64> = Holder { value: 5u32 as +u32::Small };
    let v: u32 in u32::Small = holder.value;
    let from_record: u32 = preview_record::<Impl>(v);
    let from_impl_binder: u32 = preview_impl_binder::<Impl>(v);
    let from_callable: u32 = preview_callable::<u32>(v);
    let from_apply: u32 = apply::<u32>(v as -u32::Small);
    let flag: bool8 in bool8::TrueOnly = true as +bool8::TrueOnly;
    let opened: bool8 = preview_gate::<GateImpl>(flag);
    transition from_record == 6u32
        && from_impl_binder == 6u32
        && from_callable == 8u32
        && from_apply == 8u32
        && opened
    {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    program::assert_silent_return(supplied_records);

    let named_implementation = r#"
domain u32::Small requires self < 20u32;
trait Player {
    machine play(v: u32) -> u32 reaches none;
}
u32 satisfies Player {
    machine play(v: u32) -> u32 reaches none { v +% 2u32 }
}
machine run_with<const P: Player>(v: u32 in u32::Small) -> u32 reaches none {
    P::play(v as -u32::Small)
}
machine main() crashes? Trap {
    let v: u32 in u32::Small = 5u32 as +u32::Small;
    let direct: u32 = u32::play(v as -u32::Small);
    let passed: u32 = run_with::<u32>(v);
    transition direct == 7u32 && passed == 7u32 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    program::assert_silent_return(named_implementation);

    // Negative twin 1: supplied operation record competing with a named implementation.
    let competing_record = r#"
trait Player { machine play() -> u32 reaches none; }
trait Other { machine play() -> u32 reaches none; }
u32 satisfies Player { machine play() -> u32 reaches none { 7u32 } }
machine preview<const u32: Other>() -> u32 { u32::play() }
machine main() {}
"#;
    let (output, report) = program::invoke(competing_record, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("ambiguous static call owner `u32`"),
        "{report}"
    );

    // Negative twin 2: two named implementations sharing a builtin spelling.
    let competing_impls = r#"
trait Player { machine play() -> u32 reaches none; }
trait Other { machine play() -> u32 reaches none; }
u32 satisfies Player { machine play() -> u32 reaches none { 7u32 } }
u32 satisfies Other { machine play() -> u32 reaches none { 8u32 } }
machine main() { let x: u32 = u32::play(); }
"#;
    let (output, report) = program::invoke(competing_impls, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("ambiguous static call owner `u32`"),
        "{report}"
    );

    // Negative twin 3: package opening type binder using a builtin spelling.
    let builtin_opening = r#"
data Box<some T> { item: @T; }
machine take(b: @Box<some u32>) {}
machine main() {}
"#;
    let (output, report) = program::invoke(builtin_opening, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("package opening type binder `u32` is spelled like the builtin type `u32`"),
        "{report}"
    );
}

#[test]
fn a_library_forwards_activation_storage_to_prepare_and_machines_reject_storage_clauses() {
    let forwarded = r#"
use {omega}/language/core/concurrency/activation.omg;
use {omega}/language/core/types/never.omg;
use {omega}/language/core/concurrency/task.omg;

machine worker(input: u32) -> u32 reaches none { input +% 11u32 }

machine prepare_for<'storage, const Plan: |task|::ActivationStorage>(
    input: u32,
    backing: @'storage mutable [u8]
) -> |activation|::ActivationPreparation<'storage, u32,
    |activation|::ReadyActivation<'storage, u32, u32, worker, Plan>>
reaches none {
    |activation|::prepare::<u32, u32, worker, Plan>(input, backing)
}

machine failed() -> |never|::Never reaches none crashes Trap { crash Trap; }

machine step_ready<'storage>(
    ready: |activation|::ReadyActivation<'storage, u32, u32, worker, |task|::ActivationStorage::Fixed>
) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
    let outcome: u32 = match blocks? |activation|::step_fixed::<u32, u32, worker>(move ready) {
        |activation|::ActivationStep::Returned { value, retained } -> value,
        |activation|::ActivationStep::Parked { owner } -> failed()
    };
    outcome
}

machine run_forwarded<'storage>(backing: @'storage mutable [u8]) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
    let outcome: u32 = match prepare_for::<|task|::ActivationStorage::Fixed>(7u32, backing) {
        |activation|::ActivationPreparation::Ready { owner } -> blocks? step_ready(move owner),
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
    };
    outcome
}

machine main() blocks? crashes? Trap crashes? Abort terminates? {
    mutable stack: [u8; 65536];
    let outcome: u32 = blocks? run_forwarded(@mutable stack[..]);
    transition outcome == 18u32 { true -> done(), false -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    program::assert_silent_return(forwarded);

    // Negative twin: forwarding an unrelated enum carrier into ReadyActivation/prepare rejects.
    let wrong_carrier = r#"
use {omega}/language/core/concurrency/activation.omg;
data OtherStorage [copy] { case Fixed; case Split; }
machine worker(input: u32) -> u32 reaches none { input }
machine prepare_wrong<'storage, const Plan: OtherStorage>(
    input: u32,
    backing: @'storage mutable [u8]
) -> |activation|::ActivationPreparation<'storage, u32,
    |activation|::ReadyActivation<'storage, u32, u32, worker, Plan>>
reaches none {
    |activation|::prepare::<u32, u32, worker, Plan>(input, backing)
}
machine main() {}
"#;
    let (output, report) = program::invoke(wrong_carrier, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("carrier"), "{report}");

    // Negative twins: neither a machine declaration nor a `suspends` clause may name a storage plan.
    for invalid in [
        "use {omega}/language/core/concurrency/task.omg;\nmachine work() suspends Fixed {}\nmachine main() {}\n",
        "use {omega}/language/core/concurrency/task.omg;\nmachine work() suspends Split {}\nmachine main() {}\n",
        "use {omega}/language/core/concurrency/task.omg;\nmachine work() suspends(Split) {}\nmachine main() {}\n",
        "use {omega}/language/core/concurrency/task.omg;\nmachine work() storage Split suspends? {}\nmachine main() {}\n",
    ] {
        let (output, report) = program::invoke(invalid, &["--check"]);
        assert!(!output.status.success(), "{invalid}\n{report}");
    }
}

#[test]
fn selecting_split_activation_storage_rejects_explicitly_without_fallback_to_fixed() {
    // TaskRuntime Split has no realization yet and must reject explicitly without falling back to Fixed.
    let source = r#"
use {omega}/language/core/concurrency/task.omg;

machine worker(input: u32) -> u32 reaches none { input +% 1u32 }

public machine main()
reaches |task|::TaskRuntimeAuthorityIssuer + |task|::TaskRuntime + |task|::TaskLifecycle
blocks? suspends? crashes? Trap crashes? Abort {
    let auth: |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized =
        |task|::TaskRuntimeAuthorityIssuer::authorize(1u64, 1u64);
    let t: |task|::Task<u32> in |task|::Task::Live<u32> =
        blocks? |task|::TaskRuntime::start::<u32, u32, worker, |task|::ActivationStorage::Split>(auth, 1u32);
    let outcome: |task|::TaskOutcome<u32> =
        suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move t);
    transition outcome {
        |task|::TaskOutcome::Returned { value } -> done(),
        |task|::TaskOutcome::Cancelled -> done(),
        |task|::TaskOutcome::Failed { receipt } -> done()
    }
    machine done() {}
}
"#;
    let build = r#"
use main.omg as app;
use {omega}/language/core/concurrency/task.omg;
use {omega}/language/core/concurrency/task_scheduler.omg as task_scheduler;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "split_task_rejected" };
    Build::select_provider::<|task|::TaskRuntimeAuthorityIssuer, |task_scheduler|::CheckedTaskRuntimeAuthorityIssuer>(plan, linux_x86_64);
    Build::select_provider::<|task|::TaskRuntime, |task_scheduler|::FixedTaskRuntime>(plan, linux_x86_64);
    Build::select_provider::<|task|::TaskLifecycle, |task_scheduler|::FixedTaskLifecycle>(plan, linux_x86_64);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
}
"#;
    let (ran, diagnostic) = program::project::check(
        "split-activation-storage-rejected",
        &[("build.omg", build), ("main.omg", source)],
        &[
            "run",
            "--target",
            "linux_x86_64",
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
    );
    assert!(
        !ran,
        "FixedTaskRuntime must reject Split without falling back to Fixed:\n{diagnostic}"
    );
    assert!(
        diagnostic.contains("Trap") || diagnostic.contains("trap"),
        "expected Trap when FixedTaskRuntime receives ActivationStorage::Split:\n{diagnostic}"
    );
}

#[test]
fn split_activation_runs_under_both_plans_separates_retained_from_execution_and_nests_fixed_child()
{
    let source = r#"
use {omega}/language/core/concurrency/activation.omg;
use {omega}/language/core/types/never.omg;
use {omega}/language/core/concurrency/task.omg;

machine failed() -> |never|::Never reaches none crashes Trap { crash Trap; }

// Deep non-parking call chain: under Fixed every frame charges retained backing;
// under Split it charges only borrowed execution backing.
machine non_parking_leaf(seed: u32, scratch: [u8; 256]) -> u32 reaches none {
    seed +% 12u32
}
machine non_parking_mid(seed: u32, scratch: [u8; 256]) -> u32 reaches none {
    non_parking_leaf(seed +% 3u32, scratch)
}
machine deep_non_parking(seed: u32) -> u32 reaches none {
    mutable scratch: [u8; 256];
    scratch[0] = 12u8;
    non_parking_mid(seed +% 3u32, scratch)
}

machine child_fixed_worker(input: u32) -> u32 reaches none {
    input +% 5u32
}

machine step_child_ready<'storage>(
    ready: |activation|::ReadyActivation<'storage, u32, u32, child_fixed_worker, |task|::ActivationStorage::Fixed>
) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
    let outcome: u32 = match blocks? |activation|::step_fixed::<u32, u32, child_fixed_worker>(move ready) {
        |activation|::ActivationStep::Returned { value, retained } -> value,
        |activation|::ActivationStep::Parked { owner } -> failed()
    };
    outcome
}

machine run_fixed_child<'storage>(input: u32, backing: @'storage mutable [u8]) -> u32
blocks? crashes? Trap crashes? Abort terminates? {
    let outcome: u32 = match |activation|::prepare::<u32, u32, child_fixed_worker, |task|::ActivationStorage::Fixed>(input, backing) {
        |activation|::ActivationPreparation::Ready { owner } -> blocks? step_child_ready(move owner),
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
    };
    outcome
}

// One entry machine started under BOTH Fixed and Split in the same program,
// calling deep non-parking work and nesting a Fixed child activation.
machine dual_worker(seed: u32) -> u32
blocks? crashes? Trap crashes? Abort terminates? {
    let computed: u32 = deep_non_parking(seed);
    mutable child_stack: [u8; 64];
    blocks? run_fixed_child(computed, @mutable child_stack[..])
}

machine step_dual_fixed_ready<'storage>(
    ready: |activation|::ReadyActivation<'storage, u32, u32, dual_worker, |task|::ActivationStorage::Fixed>
) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
    let outcome: u32 = match blocks? |activation|::step_fixed::<u32, u32, dual_worker>(move ready) {
        |activation|::ActivationStep::Returned { value, retained } -> value,
        |activation|::ActivationStep::Parked { owner } -> failed()
    };
    outcome
}

machine step_dual_fixed<'storage>(backing: @'storage mutable [u8]) -> u32
blocks? crashes? Trap crashes? Abort terminates? {
    let outcome: u32 = match |activation|::prepare::<u32, u32, dual_worker, |task|::ActivationStorage::Fixed>(2u32, backing) {
        |activation|::ActivationPreparation::Ready { owner } -> blocks? step_dual_fixed_ready(move owner),
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
    };
    outcome
}

machine step_dual_split_full<'storage, 'exec>(
    ready: |activation|::ReadyActivation<'storage, u32, u32, dual_worker, |task|::ActivationStorage::Split>,
    exec: @'exec mutable [u8]
) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
    let outcome: u32 = match blocks? |activation|::step_split::<u32, u32, dual_worker>(move ready, exec) {
        |activation|::SplitActivationStep::Returned { value, retained } -> value,
        |activation|::SplitActivationStep::Parked { owner } -> failed(),
        |activation|::SplitActivationStep::Rejected { owner } -> failed()
    };
    outcome
}

machine step_dual_split_retry<'storage, 'exec>(
    ready: |activation|::ReadyActivation<'storage, u32, u32, dual_worker, |task|::ActivationStorage::Split>,
    too_small_exec: @'exec mutable [u8],
    exec: @'exec mutable [u8]
) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
    // Undersized execution backing must reject without losing the ready owner.
    let outcome: u32 = match blocks? |activation|::step_split::<u32, u32, dual_worker>(move ready, too_small_exec) {
        |activation|::SplitActivationStep::Rejected { owner } -> blocks? step_dual_split_full(move owner, exec),
        |activation|::SplitActivationStep::Returned { value, retained } -> failed(),
        |activation|::SplitActivationStep::Parked { owner } -> failed()
    };
    outcome
}

machine step_dual_split<'storage, 'exec>(
    backing: @'storage mutable [u8],
    too_small_exec: @'exec mutable [u8],
    exec: @'exec mutable [u8]
) -> u32
blocks? crashes? Trap crashes? Abort terminates? {
    let outcome: u32 = match |activation|::prepare::<u32, u32, dual_worker, |task|::ActivationStorage::Split>(2u32, backing) {
        |activation|::ActivationPreparation::Ready { owner } -> blocks? step_dual_split_retry(move owner, too_small_exec, exec),
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
    };
    outcome
}

machine check_fixed_rejects_small_retained<'storage>(small: @'storage mutable [u8]) -> bool8
reaches none crashes? Trap {
    let outcome: bool8 = match |activation|::prepare::<u32, u32, dual_worker, |task|::ActivationStorage::Fixed>(2u32, small) {
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> true,
        |activation|::ActivationPreparation::Ready { owner } -> failed()
    };
    outcome
}

machine main() blocks? crashes? Trap crashes? Abort terminates? {
    mutable large_fixed: [u8; 4096];
    mutable small_retained: [u8; 200];
    mutable tiny_exec: [u8; 64];
    mutable shared_exec: [u8; 4096];

    let fixed_rejected_small: bool8 = check_fixed_rejects_small_retained(@mutable small_retained[..]);
    let fixed_result: u32 = blocks? step_dual_fixed(@mutable large_fixed[..]);
    let split_result_1: u32 = blocks? step_dual_split(@mutable small_retained[..], @mutable tiny_exec[..], @mutable shared_exec[..]);
    // Reusing the exact same shared_exec buffer proves zero per-activation reservation remains.
    let split_result_2: u32 = blocks? step_dual_split(@mutable small_retained[..], @mutable tiny_exec[..], @mutable shared_exec[..]);

    transition fixed_rejected_small && fixed_result == 25u32 && split_result_1 == 25u32 && split_result_2 == 25u32 {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let (output, report) = program::invoke(source, &["run"]);
    assert!(output.status.success(), "{report}");

    // Negative twin: step_fixed cannot consume a Split ReadyActivation.
    let wrong_step = r#"
use {omega}/language/core/concurrency/activation.omg;
use {omega}/language/core/types/never.omg;
use {omega}/language/core/concurrency/task.omg;

machine worker(input: u32) -> u32 reaches none { input }
machine failed() -> |never|::Never reaches none crashes Trap { crash Trap; }

machine mismatch<'storage>(backing: @'storage mutable [u8]) -> u32
blocks? crashes? Trap crashes? Abort terminates? {
    let outcome: u32 = match |activation|::prepare::<u32, u32, worker, |task|::ActivationStorage::Split>(1u32, backing) {
        |activation|::ActivationPreparation::Ready { owner } -> match blocks? |activation|::step_fixed::<u32, u32, worker>(move owner) {
            |activation|::ActivationStep::Returned { value, retained } -> value,
            |activation|::ActivationStep::Parked { owner } -> failed()
        },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
    };
    outcome
}
machine main() {}
"#;
    let (output, report) = program::invoke(wrong_step, &["--check"]);
    assert!(!output.status.success(), "{report}");
}

#[test]
fn split_activation_parks_with_lent_local_and_reuses_execution_backing() {
    let source = r#"
use {omega}/language/core/concurrency/activation.omg;
use {omega}/language/core/concurrency/generator.omg;
use {omega}/language/core/types/never.omg;
use {omega}/language/core/concurrency/reply.omg;
use {omega}/language/core/concurrency/task.omg;

data Packet { a: u32; b: u32; }
data SharedReq<'slot> =
    |reply|::Publication<'slot> in |reply|::Issued<|reply|::LeaseRequestRole<|reply|::SharedLease, Packet>, |generator|::Decision>;
data SharedPermit<'slot> =
    |reply|::Publication<'slot> in |reply|::Issued<|reply|::LeaseAnswerRole<|reply|::SharedLease, Packet>, |generator|::Decision>;
data MutReq<'slot> =
    |reply|::Publication<'slot> in |reply|::Issued<|reply|::LeaseRequestRole<|reply|::MutableLease, Packet>, |generator|::Decision>;
data MutPermit<'slot> =
    |reply|::Publication<'slot> in |reply|::Issued<|reply|::LeaseAnswerRole<|reply|::MutableLease, Packet>, |generator|::Decision>;

data LeaseWork<'slot> {
    shared_req: SharedReq<'slot>;
    mut_req: MutReq<'slot>;
}

machine helper_compute(x: u32, scratch: [u8; 256]) -> u32 reaches none {
    x +% 7u32
}

machine lend_local_split<'slot>(work: LeaseWork<'slot>) -> u32
reaches none suspends? {
    mutable scratch: [u8; 256];
    scratch[0] = 1u8;
    let init: u32 = helper_compute(10u32, scratch);
    mutable local: Packet = Packet { a: init, b: 25u32 };
    let first: |generator|::Decision =
        suspends? |activation|::park_shared::<Packet, |generator|::Decision>(move work.shared_req, @local);
    let second: |generator|::Decision =
        suspends? |activation|::park_mutable::<Packet, |generator|::Decision>(move work.mut_req, @mutable local);
    let outcome: u32 = match first {
        |generator|::Decision::Continue -> match second {
            |generator|::Decision::Stop -> local.a +% local.b,
            |generator|::Decision::Continue -> 1u32
        },
        |generator|::Decision::Stop -> 2u32
    };
    outcome
}

data Ready<'back, 'slot> =
    |activation|::ReadyActivation<'back, LeaseWork<'slot>, u32, lend_local_split, |task|::ActivationStorage::Split>;
data Parked<'back, 'slot> =
    |activation|::SuspendedActivation<'back, LeaseWork<'slot>, u32, lend_local_split, |task|::ActivationStorage::Split>;
data SharedLease<'back, 'slot> =
    |activation|::SuspensionLease<'back, 'slot, LeaseWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local_split, |task|::ActivationStorage::Split>;
data MutLease<'back, 'slot> =
    |activation|::SuspensionLease<'back, 'slot, LeaseWork<'slot>, u32, |reply|::MutableLease, Packet, |generator|::Decision, lend_local_split, |task|::ActivationStorage::Split>;

machine failed() -> |never|::Never reaches none crashes? Trap { crash Trap; }
machine expect(ok: bool8) reaches none crashes? Trap {
    transition ok { true -> done(), false -> failed() }
    machine done() {}
}

machine prepare_split<'back, 'slot>(work: LeaseWork<'slot>, backing: @'back mutable [u8]) -> Ready<'back, 'slot> crashes? Trap {
    let outcome: Ready<'back, 'slot> = match |activation|::prepare::<LeaseWork<'slot>, u32, lend_local_split, |task|::ActivationStorage::Split>(move work, backing) {
        |activation|::ActivationPreparation::Ready { owner } -> move owner,
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
    };
    outcome
}

machine step_until_park<'back, 'exec, 'slot>(ready: Ready<'back, 'slot>, exec: @'exec mutable [u8]) -> Parked<'back, 'slot>
blocks? crashes? Trap crashes? Abort terminates? {
    let outcome: Parked<'back, 'slot> = match blocks? |activation|::step_split::<LeaseWork<'slot>, u32, lend_local_split>(move ready, exec) {
        |activation|::SplitActivationStep::Parked { owner } -> move owner,
        |activation|::SplitActivationStep::Returned { value, retained } -> failed(),
        |activation|::SplitActivationStep::Rejected { owner } -> failed()
    };
    outcome
}

machine step_until_return<'back, 'exec, 'slot>(ready: Ready<'back, 'slot>, exec: @'exec mutable [u8]) -> u32
blocks? crashes? Trap crashes? Abort terminates? {
    let outcome: u32 = match blocks? |activation|::step_split::<LeaseWork<'slot>, u32, lend_local_split>(move ready, exec) {
        |activation|::SplitActivationStep::Returned { value, retained } -> value,
        |activation|::SplitActivationStep::Parked { owner } -> failed(),
        |activation|::SplitActivationStep::Rejected { owner } -> failed()
    };
    outcome
}

machine open_shared<'back, 'slot>(parked: Parked<'back, 'slot>, allowed: SharedPermit<'slot>) -> SharedLease<'back, 'slot> crashes? Trap {
    let outcome: SharedLease<'back, 'slot> = match |activation|::open_lease::<LeaseWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local_split, |task|::ActivationStorage::Split>(
        move parked, move allowed
    ) {
        |activation|::LeaseAttempt::Leased { lease } -> move lease,
        |activation|::LeaseAttempt::Mismatch { owner, permit } -> failed()
    };
    outcome
}

machine open_mut<'back, 'slot>(parked: Parked<'back, 'slot>, allowed: MutPermit<'slot>) -> MutLease<'back, 'slot> crashes? Trap {
    let outcome: MutLease<'back, 'slot> = match |activation|::open_lease::<LeaseWork<'slot>, u32, |reply|::MutableLease, Packet, |generator|::Decision, lend_local_split, |task|::ActivationStorage::Split>(
        move parked, move allowed
    ) {
        |activation|::LeaseAttempt::Leased { lease } -> move lease,
        |activation|::LeaseAttempt::Mismatch { owner, permit } -> failed()
    };
    outcome
}

machine drive<'back, 'exec, 'slot>(
    shared_slot: @'slot mutable |reply|::ReplySlot,
    mut_slot: @'slot mutable |reply|::ReplySlot,
    retained: @'back mutable [u8],
    exec: @'exec mutable [u8]
) -> u32
requires exec.length > 0
blocks? crashes? Trap crashes? Abort terminates? {
    let shared_pair: |reply|::LeasePair<'slot, |reply|::SharedLease, Packet, |generator|::Decision> =
        |reply|::new_lease_pair::<|reply|::SharedLease, Packet, |generator|::Decision>(shared_slot);
    let mut_pair: |reply|::LeasePair<'slot, |reply|::MutableLease, Packet, |generator|::Decision> =
        |reply|::new_lease_pair::<|reply|::MutableLease, Packet, |generator|::Decision>(mut_slot);

    let ready: Ready<'back, 'slot> = prepare_split(
        LeaseWork { shared_req: move shared_pair.request, mut_req: move mut_pair.request },
        retained
    );
    let parked1: Parked<'back, 'slot> = blocks? step_until_park(move ready, exec);
    // Execution backing is released on park: caller may overwrite it while parked.
    exec[0] = 77u8;

    let shared_lease: SharedLease<'back, 'slot> = open_shared(move parked1, move shared_pair.permit);
    let view: @Packet = |activation|::lease_get::<LeaseWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local_split, |task|::ActivationStorage::Split>(@shared_lease);
    expect(view.a == 17u32 && view.b == 25u32);
    let ready2: Ready<'back, 'slot> = |activation|::resume_lease::<LeaseWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local_split, |task|::ActivationStorage::Split>(move shared_lease, |generator|::Decision::Continue);

    let parked2: Parked<'back, 'slot> = blocks? step_until_park(move ready2, exec);
    exec[0] = 88u8;
    mutable mut_lease: MutLease<'back, 'slot> = open_mut(move parked2, move mut_pair.permit);
    let view_mut: @mutable Packet = |activation|::lease_get_mutable::<LeaseWork<'slot>, u32, Packet, |generator|::Decision, lend_local_split, |task|::ActivationStorage::Split>(@mutable mut_lease);
    view_mut.a = 30u32;
    view_mut.b = 43u32;
    let ready3: Ready<'back, 'slot> = |activation|::resume_lease::<LeaseWork<'slot>, u32, |reply|::MutableLease, Packet, |generator|::Decision, lend_local_split, |task|::ActivationStorage::Split>(move mut_lease, |generator|::Decision::Stop);

    blocks? step_until_return(move ready3, exec)
}

machine main() blocks? crashes? Trap crashes? Abort terminates? {
    mutable shared_slot: |reply|::ReplySlot = |reply|::ReplySlot { anchor: 0u8 };
    mutable mut_slot: |reply|::ReplySlot = |reply|::ReplySlot { anchor: 0u8 };
    mutable retained: [u8; 512];
    mutable exec: [u8; 4096];
    let total: u32 = blocks? drive(@mutable shared_slot, @mutable mut_slot, @mutable retained[..], @mutable exec[..]);
    expect(total == 73u32);
}
"#;
    let (output, report) = program::invoke(source, &["run"]);
    assert!(output.status.success(), "{report}");

    // Interpreter budget pauses must not release borrowed Split execution backing
    // or close the paused activation before it settles.
    let scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
        "split-budget-pause",
        false,
    )
    .unwrap();
    let main_path = scratch.path().join("main.omg");
    let psi_path = scratch.path().join("split.psi");
    std::fs::write(&main_path, source).unwrap();
    let emit = program::project::omega(
        scratch.path(),
        &[
            "--emit-psi",
            psi_path.to_str().unwrap(),
            "--target",
            "linux_x86_64",
            main_path.to_str().unwrap(),
        ],
    );
    assert!(
        emit.status.success(),
        "emit-psi failed:\n{}",
        String::from_utf8_lossy(&emit.stderr)
    );
    let bytes = std::fs::read(&psi_path).unwrap();
    let received =
        std::sync::Arc::new(terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap());
    let host = psi_authorization::HostProducerTrust::accept("split budget pause test");
    let authorized = psi_authorization::authorize_terminal_artifact(received, Some(&host)).unwrap();
    let prepared = terminal_interpreter::TerminalProgram::admit(&authorized);
    let linux_machines =
        psi_target_layouts::terminal_target_context(authorized.artifact().view(), "linux_x86_64");
    let linux_layouts = psi_target_layouts::admit_target_layouts(
        authorized.artifact().view(),
        &linux_machines,
        &psi_target_layouts::LayoutTargetFacts {
            profile: "linux_x86_64".into(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian: true,
        },
    )
    .unwrap();
    let installation = prepared
        .admit_runtime_supplies(terminal_interpreter::TerminalRuntimeSupplyRequest {
            native_code_layouts: None,
            x86_flags: None,
            memory_ordering: None,
            entry: None,
            installation: None,
            host_imports: &[],
            external_completions: &[],
            target_machines: Some(&linux_machines),
            target_layouts: Some(&linux_layouts),
        })
        .unwrap();
    let mut instance = prepared
        .instantiate(terminal_interpreter::TerminalInstantiation {
            installation: Some(&installation),
            ..Default::default()
        })
        .unwrap();
    let mut pauses = 0usize;
    loop {
        match instance
            .invoke(&mut terminal_work::WorkMeter::with_budget(1))
            .unwrap()
        {
            terminal_interpreter::TerminalExecutionStatus::SponsorExhausted(_) => {
                pauses += 1;
                assert_eq!(
                    instance.close(),
                    Err(terminal_interpreter::TerminalInstanceCloseError::Busy)
                );
            }
            terminal_interpreter::TerminalExecutionStatus::Complete(_) => break,
            other => panic!("unexpected interpreter status during Split budget pause: {other:?}"),
        }
    }
    assert!(
        pauses >= 10,
        "expected multiple budget pauses while stepping Split activation, saw {pauses}"
    );
    assert_eq!(instance.close(), Ok(()));
}

#[test]
fn typed_static_parameters_and_explicit_binding_run_in_psi_and_native() {
    let source = r#"
trait A { machine clear(item: @mutable u64) reaches none; }
trait B { machine clear(item: @mutable u64) reaches none; }
trait ElementStep<T> { machine apply(item: @mutable T) reaches none; }
trait Ranked<T> { machine pick(left: T, right: T) -> T reaches none; }

data Transform = machine(value: u64) -> u64 reaches none;

machine add_one(value: u64) -> u64 reaches none { value +% 1u64 }
machine apply<const F: Transform>(x: u64) -> u64 reaches none { F(x) }

machine clear(item: @mutable u64) reaches none { $item = 0u64; }
const clear_a = (clear satisfies A::clear);
const clear_b = (clear satisfies B::clear);

machine run_a<const F: A::clear>(item: @mutable u64) reaches none { F(@mutable $item); }
machine run_b<const F: B::clear>(item: @mutable u64) reaches none { F(@mutable $item); }

machine apply_one<T, const F: ElementStep<T>::apply>(item: @mutable T) reaches none { F(@mutable $item); }
machine visit_one<T, const F: machine>(item: @mutable T) reaches none { apply_one::<T, F>(@mutable $item); }

MaxU64 satisfies Ranked<u64> {
    machine pick(left: u64, right: u64) -> u64 reaches none {
        transition left >= right { true -> left, false -> right }
    }
}
machine best<T, const Order: Ranked<T>>(left: T, right: T) -> T reaches none {
    Order::pick(left, right)
}

machine main() crashes? Trap {
    mutable a: u64 = 9u64;
    mutable b: u64 = 11u64;
    mutable c: u64 = 13u64;
    run_a::<clear_a>(@mutable a);
    run_b::<clear_b>(@mutable b);
    visit_one::<u64, (clear satisfies ElementStep<u64>::apply)>(@mutable c);
    let stepped: u64 = apply::<add_one>(41u64);
    let chosen: u64 = best::<u64, MaxU64>(stepped, 10u64);
    transition a == 0u64 && b == 0u64 && c == 0u64 && chosen == 42u64 {
        true -> done(),
        false -> bad(),
    }
    machine done() {}
    machine bad() crashes? Trap { crash Trap; }
}
"#;
    program::assert_silent_return(source);

    // Negative twin: unbound `clear` passed where `A::clear` is expected must reject.
    let unbound = source.replace(
        "run_a::<clear_a>(@mutable a);",
        "run_a::<clear>(@mutable a);",
    );
    let (output, report) = program::invoke(&unbound, &["--check"]);
    assert!(!output.status.success(), "{report}");
}

#[test]
fn split_activation_builds_for_all_five_hosted_targets_and_matches_psi_natively() {
    let source = r#"
use {omega}/language/core/concurrency/activation.omg;
use {omega}/language/core/concurrency/generator.omg;
use {omega}/language/core/types/never.omg;
use {omega}/language/core/concurrency/reply.omg;
use {omega}/language/core/concurrency/task.omg;

data Packet { a: u32; b: u32; }
data SharedReq<'slot> =
    |reply|::Publication<'slot> in |reply|::Issued<|reply|::LeaseRequestRole<|reply|::SharedLease, Packet>, |generator|::Decision>;
data SharedPermit<'slot> =
    |reply|::Publication<'slot> in |reply|::Issued<|reply|::LeaseAnswerRole<|reply|::SharedLease, Packet>, |generator|::Decision>;
data MutReq<'slot> =
    |reply|::Publication<'slot> in |reply|::Issued<|reply|::LeaseRequestRole<|reply|::MutableLease, Packet>, |generator|::Decision>;
data MutPermit<'slot> =
    |reply|::Publication<'slot> in |reply|::Issued<|reply|::LeaseAnswerRole<|reply|::MutableLease, Packet>, |generator|::Decision>;

data LeaseWork<'slot> {
    shared_req: SharedReq<'slot>;
    mut_req: MutReq<'slot>;
}

machine non_parking_leaf(seed: u32, scratch: [u8; 256]) -> u32 reaches none {
    seed +% 7u32
}

machine helper_compute(x: u32) -> u32 reaches none {
    mutable scratch: [u8; 256];
    scratch[0] = 1u8;
    non_parking_leaf(x, scratch)
}

machine child_fixed_worker(input: u32) -> u32 reaches none {
    input +% 5u32
}

machine step_child_ready<'storage>(
    ready: |activation|::ReadyActivation<'storage, u32, u32, child_fixed_worker, |task|::ActivationStorage::Fixed>
) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
    let outcome: u32 = match blocks? |activation|::step_fixed::<u32, u32, child_fixed_worker>(move ready) {
        |activation|::ActivationStep::Returned { value, retained } -> value,
        |activation|::ActivationStep::Parked { owner } -> failed()
    };
    outcome
}

machine run_fixed_child<'storage>(input: u32, backing: @'storage mutable [u8]) -> u32
blocks? crashes? Trap crashes? Abort terminates? {
    let outcome: u32 = match |activation|::prepare::<u32, u32, child_fixed_worker, |task|::ActivationStorage::Fixed>(input, backing) {
        |activation|::ActivationPreparation::Ready { owner } -> blocks? step_child_ready(move owner),
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
    };
    outcome
}

// Suspending worker that calls a non-parking helper (triggering a native Split
// stack switch onto borrowed execution backing), parks with shared/mutable
// leases on a local Packet, and runs a nested Fixed child activation.
machine lend_local_split<'slot>(work: LeaseWork<'slot>) -> u32
reaches none blocks? suspends? crashes? Trap crashes? Abort terminates? {
    let init: u32 = helper_compute(10u32);
    mutable local: Packet = Packet { a: init, b: 25u32 };
    let first: |generator|::Decision =
        suspends? |activation|::park_shared::<Packet, |generator|::Decision>(move work.shared_req, @local);
    let second: |generator|::Decision =
        suspends? |activation|::park_mutable::<Packet, |generator|::Decision>(move work.mut_req, @mutable local);
    mutable child_stack: [u8; 16384];
    let nested: u32 = blocks? run_fixed_child(local.a +% local.b, @mutable child_stack[..]);
    let outcome: u32 = match first {
        |generator|::Decision::Continue -> match second {
            |generator|::Decision::Stop -> nested,
            |generator|::Decision::Continue -> 1u32
        },
        |generator|::Decision::Stop -> 2u32
    };
    outcome
}

data Ready<'back, 'slot> =
    |activation|::ReadyActivation<'back, LeaseWork<'slot>, u32, lend_local_split, |task|::ActivationStorage::Split>;
data Parked<'back, 'slot> =
    |activation|::SuspendedActivation<'back, LeaseWork<'slot>, u32, lend_local_split, |task|::ActivationStorage::Split>;
data SharedLease<'back, 'slot> =
    |activation|::SuspensionLease<'back, 'slot, LeaseWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local_split, |task|::ActivationStorage::Split>;
data MutLease<'back, 'slot> =
    |activation|::SuspensionLease<'back, 'slot, LeaseWork<'slot>, u32, |reply|::MutableLease, Packet, |generator|::Decision, lend_local_split, |task|::ActivationStorage::Split>;

machine failed() -> |never|::Never reaches none crashes? Trap { crash Trap; }
machine expect(ok: bool8) reaches none crashes? Trap {
    transition ok { true -> done(), false -> failed() }
    machine done() {}
}

machine prepare_split<'back, 'slot>(work: LeaseWork<'slot>, backing: @'back mutable [u8]) -> Ready<'back, 'slot> crashes? Trap {
    let outcome: Ready<'back, 'slot> = match |activation|::prepare::<LeaseWork<'slot>, u32, lend_local_split, |task|::ActivationStorage::Split>(move work, backing) {
        |activation|::ActivationPreparation::Ready { owner } -> move owner,
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
    };
    outcome
}

machine step_reject_then_park<'back, 'exec, 'slot>(
    ready: Ready<'back, 'slot>,
    tiny_exec: @'exec mutable [u8],
    exec: @'exec mutable [u8]
) -> Parked<'back, 'slot> blocks? crashes? Trap crashes? Abort terminates? {
    let outcome: Parked<'back, 'slot> = match blocks? |activation|::step_split::<LeaseWork<'slot>, u32, lend_local_split>(move ready, tiny_exec) {
        |activation|::SplitActivationStep::Rejected { owner } -> blocks? step_until_park(move owner, exec),
        |activation|::SplitActivationStep::Parked { owner } -> failed(),
        |activation|::SplitActivationStep::Returned { value, retained } -> failed()
    };
    outcome
}

machine step_until_park<'back, 'exec, 'slot>(ready: Ready<'back, 'slot>, exec: @'exec mutable [u8]) -> Parked<'back, 'slot>
blocks? crashes? Trap crashes? Abort terminates? {
    let outcome: Parked<'back, 'slot> = match blocks? |activation|::step_split::<LeaseWork<'slot>, u32, lend_local_split>(move ready, exec) {
        |activation|::SplitActivationStep::Parked { owner } -> move owner,
        |activation|::SplitActivationStep::Returned { value, retained } -> failed(),
        |activation|::SplitActivationStep::Rejected { owner } -> failed()
    };
    outcome
}

machine step_until_return<'back, 'exec, 'slot>(ready: Ready<'back, 'slot>, exec: @'exec mutable [u8]) -> u32
blocks? crashes? Trap crashes? Abort terminates? {
    let outcome: u32 = match blocks? |activation|::step_split::<LeaseWork<'slot>, u32, lend_local_split>(move ready, exec) {
        |activation|::SplitActivationStep::Returned { value, retained } -> value,
        |activation|::SplitActivationStep::Parked { owner } -> failed(),
        |activation|::SplitActivationStep::Rejected { owner } -> failed()
    };
    outcome
}

machine open_shared<'back, 'slot>(parked: Parked<'back, 'slot>, allowed: SharedPermit<'slot>) -> SharedLease<'back, 'slot> crashes? Trap {
    let outcome: SharedLease<'back, 'slot> = match |activation|::open_lease::<LeaseWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local_split, |task|::ActivationStorage::Split>(
        move parked, move allowed
    ) {
        |activation|::LeaseAttempt::Leased { lease } -> move lease,
        |activation|::LeaseAttempt::Mismatch { owner, permit } -> failed()
    };
    outcome
}

machine open_mut<'back, 'slot>(parked: Parked<'back, 'slot>, allowed: MutPermit<'slot>) -> MutLease<'back, 'slot> crashes? Trap {
    let outcome: MutLease<'back, 'slot> = match |activation|::open_lease::<LeaseWork<'slot>, u32, |reply|::MutableLease, Packet, |generator|::Decision, lend_local_split, |task|::ActivationStorage::Split>(
        move parked, move allowed
    ) {
        |activation|::LeaseAttempt::Leased { lease } -> move lease,
        |activation|::LeaseAttempt::Mismatch { owner, permit } -> failed()
    };
    outcome
}

machine drive<'back, 'exec, 'slot>(
    shared_slot: @'slot mutable |reply|::ReplySlot,
    mut_slot: @'slot mutable |reply|::ReplySlot,
    retained: @'back mutable [u8],
    tiny_exec: @'exec mutable [u8],
    exec: @'exec mutable [u8]
) -> u32
requires exec.length > 0
blocks? crashes? Trap crashes? Abort terminates? {
    let shared_pair: |reply|::LeasePair<'slot, |reply|::SharedLease, Packet, |generator|::Decision> =
        |reply|::new_lease_pair::<|reply|::SharedLease, Packet, |generator|::Decision>(shared_slot);
    let mut_pair: |reply|::LeasePair<'slot, |reply|::MutableLease, Packet, |generator|::Decision> =
        |reply|::new_lease_pair::<|reply|::MutableLease, Packet, |generator|::Decision>(mut_slot);

    let ready: Ready<'back, 'slot> = prepare_split(
        LeaseWork { shared_req: move shared_pair.request, mut_req: move mut_pair.request },
        retained
    );
    let parked1: Parked<'back, 'slot> = blocks? step_reject_then_park(move ready, tiny_exec, exec);
    exec[0] = 77u8;

    let shared_lease: SharedLease<'back, 'slot> = open_shared(move parked1, move shared_pair.permit);
    let view: @Packet = |activation|::lease_get::<LeaseWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local_split, |task|::ActivationStorage::Split>(@shared_lease);
    expect(view.a == 17u32 && view.b == 25u32);
    let ready2: Ready<'back, 'slot> = |activation|::resume_lease::<LeaseWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local_split, |task|::ActivationStorage::Split>(move shared_lease, |generator|::Decision::Continue);

    let parked2: Parked<'back, 'slot> = blocks? step_until_park(move ready2, exec);
    exec[0] = 88u8;
    mutable mut_lease: MutLease<'back, 'slot> = open_mut(move parked2, move mut_pair.permit);
    let view_mut: @mutable Packet = |activation|::lease_get_mutable::<LeaseWork<'slot>, u32, Packet, |generator|::Decision, lend_local_split, |task|::ActivationStorage::Split>(@mutable mut_lease);
    view_mut.a = 30u32;
    view_mut.b = 43u32;
    let ready3: Ready<'back, 'slot> = |activation|::resume_lease::<LeaseWork<'slot>, u32, |reply|::MutableLease, Packet, |generator|::Decision, lend_local_split, |task|::ActivationStorage::Split>(move mut_lease, |generator|::Decision::Stop);

    blocks? step_until_return(move ready3, exec)
}

data ReadyFixed<'back, 'slot> =
    |activation|::ReadyActivation<'back, LeaseWork<'slot>, u32, lend_local_split, |task|::ActivationStorage::Fixed>;
data ParkedFixed<'back, 'slot> =
    |activation|::SuspendedActivation<'back, LeaseWork<'slot>, u32, lend_local_split, |task|::ActivationStorage::Fixed>;
data SharedLeaseFixed<'back, 'slot> =
    |activation|::SuspensionLease<'back, 'slot, LeaseWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local_split, |task|::ActivationStorage::Fixed>;
data MutLeaseFixed<'back, 'slot> =
    |activation|::SuspensionLease<'back, 'slot, LeaseWork<'slot>, u32, |reply|::MutableLease, Packet, |generator|::Decision, lend_local_split, |task|::ActivationStorage::Fixed>;

machine prepare_fixed<'back, 'slot>(work: LeaseWork<'slot>, backing: @'back mutable [u8]) -> ReadyFixed<'back, 'slot> crashes? Trap {
    let outcome: ReadyFixed<'back, 'slot> = match |activation|::prepare::<LeaseWork<'slot>, u32, lend_local_split, |task|::ActivationStorage::Fixed>(move work, backing) {
        |activation|::ActivationPreparation::Ready { owner } -> move owner,
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
    };
    outcome
}

machine step_fixed_until_park<'back, 'slot>(ready: ReadyFixed<'back, 'slot>) -> ParkedFixed<'back, 'slot>
blocks? crashes? Trap crashes? Abort terminates? {
    let outcome: ParkedFixed<'back, 'slot> = match blocks? |activation|::step_fixed::<LeaseWork<'slot>, u32, lend_local_split>(move ready) {
        |activation|::ActivationStep::Parked { owner } -> move owner,
        |activation|::ActivationStep::Returned { value, retained } -> failed()
    };
    outcome
}

machine step_fixed_until_return<'back, 'slot>(ready: ReadyFixed<'back, 'slot>) -> u32
blocks? crashes? Trap crashes? Abort terminates? {
    let outcome: u32 = match blocks? |activation|::step_fixed::<LeaseWork<'slot>, u32, lend_local_split>(move ready) {
        |activation|::ActivationStep::Returned { value, retained } -> value,
        |activation|::ActivationStep::Parked { owner } -> failed()
    };
    outcome
}

machine open_shared_fixed<'back, 'slot>(parked: ParkedFixed<'back, 'slot>, allowed: SharedPermit<'slot>) -> SharedLeaseFixed<'back, 'slot> crashes? Trap {
    let outcome: SharedLeaseFixed<'back, 'slot> = match |activation|::open_lease::<LeaseWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local_split, |task|::ActivationStorage::Fixed>(
        move parked, move allowed
    ) {
        |activation|::LeaseAttempt::Leased { lease } -> move lease,
        |activation|::LeaseAttempt::Mismatch { owner, permit } -> failed()
    };
    outcome
}

machine open_mut_fixed<'back, 'slot>(parked: ParkedFixed<'back, 'slot>, allowed: MutPermit<'slot>) -> MutLeaseFixed<'back, 'slot> crashes? Trap {
    let outcome: MutLeaseFixed<'back, 'slot> = match |activation|::open_lease::<LeaseWork<'slot>, u32, |reply|::MutableLease, Packet, |generator|::Decision, lend_local_split, |task|::ActivationStorage::Fixed>(
        move parked, move allowed
    ) {
        |activation|::LeaseAttempt::Leased { lease } -> move lease,
        |activation|::LeaseAttempt::Mismatch { owner, permit } -> failed()
    };
    outcome
}

machine drive_fixed<'back, 'slot>(
    shared_slot: @'slot mutable |reply|::ReplySlot,
    mut_slot: @'slot mutable |reply|::ReplySlot,
    retained: @'back mutable [u8]
) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
    let shared_pair: |reply|::LeasePair<'slot, |reply|::SharedLease, Packet, |generator|::Decision> =
        |reply|::new_lease_pair::<|reply|::SharedLease, Packet, |generator|::Decision>(shared_slot);
    let mut_pair: |reply|::LeasePair<'slot, |reply|::MutableLease, Packet, |generator|::Decision> =
        |reply|::new_lease_pair::<|reply|::MutableLease, Packet, |generator|::Decision>(mut_slot);

    let ready: ReadyFixed<'back, 'slot> = prepare_fixed(
        LeaseWork { shared_req: move shared_pair.request, mut_req: move mut_pair.request },
        retained
    );
    let parked1: ParkedFixed<'back, 'slot> = blocks? step_fixed_until_park(move ready);
    let shared_lease: SharedLeaseFixed<'back, 'slot> = open_shared_fixed(move parked1, move shared_pair.permit);
    let view: @Packet = |activation|::lease_get::<LeaseWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local_split, |task|::ActivationStorage::Fixed>(@shared_lease);
    expect(view.a == 17u32 && view.b == 25u32);
    let ready2: ReadyFixed<'back, 'slot> = |activation|::resume_lease::<LeaseWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, lend_local_split, |task|::ActivationStorage::Fixed>(move shared_lease, |generator|::Decision::Continue);

    let parked2: ParkedFixed<'back, 'slot> = blocks? step_fixed_until_park(move ready2);
    mutable mut_lease: MutLeaseFixed<'back, 'slot> = open_mut_fixed(move parked2, move mut_pair.permit);
    let view_mut: @mutable Packet = |activation|::lease_get_mutable::<LeaseWork<'slot>, u32, Packet, |generator|::Decision, lend_local_split, |task|::ActivationStorage::Fixed>(@mutable mut_lease);
    view_mut.a = 30u32;
    view_mut.b = 43u32;
    let ready3: ReadyFixed<'back, 'slot> = |activation|::resume_lease::<LeaseWork<'slot>, u32, |reply|::MutableLease, Packet, |generator|::Decision, lend_local_split, |task|::ActivationStorage::Fixed>(move mut_lease, |generator|::Decision::Stop);

    blocks? step_fixed_until_return(move ready3)
}

public machine main() blocks? crashes? Trap crashes? Abort terminates? {
    mutable shared_slot: |reply|::ReplySlot = |reply|::ReplySlot { anchor: 0u8 };
    mutable mut_slot: |reply|::ReplySlot = |reply|::ReplySlot { anchor: 0u8 };
    mutable fixed_shared_slot: |reply|::ReplySlot = |reply|::ReplySlot { anchor: 0u8 };
    mutable fixed_mut_slot: |reply|::ReplySlot = |reply|::ReplySlot { anchor: 0u8 };
    mutable retained: [u8; 65536];
    mutable fixed_stack: [u8; 65536];
    mutable tiny_exec: [u8; 16];
    mutable exec: [u8; 16384];
    let split_total: u32 = blocks? drive(@mutable shared_slot, @mutable mut_slot, @mutable retained[..], @mutable tiny_exec[..], @mutable exec[..]);
    let fixed_total: u32 = blocks? drive_fixed(@mutable fixed_shared_slot, @mutable fixed_mut_slot, @mutable fixed_stack[..]);
    expect(split_total == 78u32 && fixed_total == 78u32);
}
"#;
    let (psi_output, psi_report) = program::invoke(source, &["run"]);
    assert!(psi_output.status.success(), "{psi_report}");

    let build = r#"
use main.omg as app;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "split_native" };
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_arm64::ProgramEntry, |app|::main);
}
"#;
    for target in [
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "windows_x86_64",
        "windows_arm64",
    ] {
        let (built, diagnostic) = program::project::check(
            &format!("split-native-{target}"),
            &[("build.omg", build), ("main.omg", source)],
            &["build", "--target", target, "build.omg"],
        );
        assert!(
            built,
            "split native build failed for {target}:\n{diagnostic}"
        );
    }

    // Execute the built native binary on the current host and verify native/Psi agreement.
    let scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
        "split-native-host",
        false,
    )
    .unwrap();
    std::fs::write(scratch.path().join("build.omg"), build).unwrap();
    std::fs::write(scratch.path().join("main.omg"), source).unwrap();
    let ran = program::project::build_and_run(scratch.path(), &["build.omg"]);
    assert!(
        ran.status.success(),
        "native split executable failed with {:?}:\nstderr: {}",
        ran.status.code(),
        String::from_utf8_lossy(&ran.stderr)
    );
    assert!(ran.stdout.is_empty() && ran.stderr.is_empty());
}

#[test]
fn a_generic_machine_forwards_a_const_array_extent_to_a_boundary_requirement() {
    let valid = r#"
boundary trait Host {
    machine send_bytes<const Count: u64>(text: @[u8; Count]) -> u64 reaches none;
}

public machine forward<const Count: u64>(text: @[u8; Count]) -> u64
requires Count > 0
reaches none {
    Host::send_bytes::<Count>(text)
}
"#;
    let (output, report) = program::invoke(valid, &["--check"]);
    assert!(output.status.success(), "{report}");

    let mismatched = r#"
boundary trait Host {
    machine send_bytes<const Count: u64>(text: @[u8; Count]) -> u64 reaches none;
}

public machine forward<const Count: u64, const Other: u64>(text: @[u8; Count]) -> u64
requires Count > 0
requires Other > 0
reaches none {
    Host::send_bytes::<Other>(text)
}
"#;
    let (output, report) = program::invoke(mismatched, &["--check"]);
    assert!(!output.status.success(), "{report}");
}
