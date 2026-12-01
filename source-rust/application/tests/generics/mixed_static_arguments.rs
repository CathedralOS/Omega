//! Generic wrappers retain type, const and selected machine arguments.

use super::{program, support};

fn fixture_path(tier: &str, sample: &str) -> std::path::PathBuf {
    support::repository_root()
        .join("source-rust/application/tests/fixtures/calls")
        .join(tier)
        .join(sample)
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
        boundary trait Timer {
            machine tick() reaches none;
            machine tock() reaches none;
        }
        trait Slot<machine Requirement> { machine read() -> u8; }
        TimerSlot satisfies Slot<Timer::tick> { machine read() -> u8 { 5u8 } }
        machine take<const C: Slot<Timer::tick>>() -> u8 { C::read() }
        machine main() crashes? Trap {
            transition take::<TimerSlot>() == 5u8 {
                true -> done(), false -> bad()
            }
            machine done() {}
            machine bad() { crash Trap; }
        }
    "#;
    program::assert_silent_return(source);
    let concrete = source.replace("Timer::tick", "selected");
    let concrete = format!("{concrete}\nmachine selected() {{}}");
    let (output, report) = program::invoke(&concrete, &["--check"]);
    assert!(output.status.success(), "{report}");

    let wrong = source.replace("const C: Slot<Timer::tick>", "const C: Slot<Timer::tock>");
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
use {omega}/language/core/task.omg;
const split_plan: |task|::ActivationStorage = |task|::ActivationStorage::Split;

machine choose<const Plan: |task|::ActivationStorage>() -> u32 {
    match Plan {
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
use {omega}/language/core/task.omg;

machine call<Arguments, T, const Target: |task|::TaskWorker<Arguments, T>>(job: Arguments) -> T
suspends? blocks? {
    suspends? blocks? Target(job)
}
machine positive(arguments: u32) -> bool { arguments > 0u32 }
machine main() crashes? Trap {
    let zero: bool = call::<u32, bool, positive>(0u32);
    let one: bool = call::<u32, bool, positive>(1u32);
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
use {omega}/language/core/task.omg;
machine fixed(arguments: u32) -> u32 suspends? { arguments }
machine work(arguments: u32) -> bool blocks? { arguments == 1u32 }
machine call<const Target: |task|::TaskWorker<u32, bool>>(job: u32) -> bool suspends? blocks? {
    let value: u32 = suspends? fixed(job);
    suspends? blocks? Target(value)
}
machine main() suspends? blocks? {
    let answer: bool = MARK call::<work>(1u32);
}
"#;
    for (marker, missing) in [
        ("suspend", "block acknowledgement"),
        ("block", "suspend acknowledgement"),
    ] {
        let (output, report) = program::invoke(&source.replace("MARK", marker), &["--check"]);
        assert!(!output.status.success(), "{report}");
        assert!(report.contains(missing), "{report}");
    }
}

#[test]
fn choosing_activation_storage_alone_does_not_establish_custody() {
    for (entry, outcome) in [("start", "Task<T>"), ("try_start", "StartOutcome<T, T>")] {
        let source = format!(
            r#"
use {{omega}}/language/core/task.omg;
machine schedule<T, const Worker: |task|::TaskWorker<T, T>, const Plan: |task|::ActivationStorage>(job: T) -> |task|::{outcome}
reaches |task|::TaskRuntime invokes |task|::TaskRuntime crashes Trap crashes Abort {{
    |task|::TaskRuntime::{entry}::<T, T, Worker, Plan>(job)
}}
machine main() {{}}
"#
        );
        let (output, report) = program::invoke(&source, &["--check"]);
        assert!(!output.status.success(), "{entry}: {report}");
        assert!(report.contains("execution custody"), "{entry}: {report}");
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
    match Plan { Storage::Fixed -> 1u32, Storage::Split -> 2u32 }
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
    assert!(report.contains("different callback contract"), "{report}");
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
machine invert(value: bool) -> bool reaches none { !value }
machine keep<T>(value: T) -> T reaches none { value }
machine main() crashes? Trap {
    let inverted: bool = again::<bool, invert>(false);
    let unchanged: bool = again::<bool, keep<bool>>(false);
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
machine restricted(value: bool) -> bool requires value reaches none { value }
machine main() { let result: bool = again::<bool, restricted>(false); }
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
domain bool::TrueOnly requires self == true;

trait Player {
    machine play(v: u32) -> u32 reaches none;
}
trait Gate {
    machine open(flag: bool) -> bool reaches none;
}

data Transform = machine(v: u32) -> u32 reaches none;
data Holder<const u32: u64> {
    value: u32 in u32::Small;
}

Impl satisfies Player {
    machine play(v: u32) -> u32 reaches none { v +% 1u32 }
}
GateImpl satisfies Gate {
    machine open(flag: bool) -> bool reaches none { flag }
}

machine u32(v: u32) -> u32 reaches none { v +% 3u32 }
machine apply<const F: Transform>(v: u32) -> u32 reaches none { F(v) }
machine preview_record<const u32: Player>(v: u32 in u32::Small) -> u32 reaches none {
    u32::play(v as -u32::Small)
}
machine preview_impl_binder<u32 satisfies Player>(v: u32 in u32::Small) -> u32 reaches none {
    u32::play(v as -u32::Small)
}
machine preview_callable<const u32: Transform>(v: u32 in u32::Small) -> u32 reaches none {
    u32(v as -u32::Small)
}
machine preview_gate<const bool: Gate>(flag: bool in bool::TrueOnly) -> bool reaches none {
    bool::open(flag as -bool::TrueOnly)
}

machine main() crashes? Trap {
    let holder: Holder<7u64> = Holder { value: 5u32 as +u32::Small };
    let v: u32 in u32::Small = holder.value;
    let from_record: u32 = preview_record::<Impl>(v);
    let from_impl_binder: u32 = preview_impl_binder::<Impl>(v);
    let from_callable: u32 = preview_callable::<u32>(v);
    let from_apply: u32 = apply::<u32>(v as -u32::Small);
    let flag: bool in bool::TrueOnly = true as +bool::TrueOnly;
    let opened: bool = preview_gate::<GateImpl>(flag);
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
use {omega}/language/core/activation.omg;
use {omega}/language/core/never.omg;
use {omega}/language/core/task.omg;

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
    match blocks? |activation|::step_fixed::<u32, u32, worker>(move ready) {
        |activation|::ActivationStep::Returned { value, retained } -> value,
        |activation|::ActivationStep::Parked { owner } -> failed()
    }
}

machine run_forwarded<'storage>(backing: @'storage mutable [u8]) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
    match prepare_for::<|task|::ActivationStorage::Fixed>(7u32, backing) {
        |activation|::ActivationPreparation::Ready { owner } -> blocks? step_ready(move owner),
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
    }
}

machine main() blocks? crashes? Trap crashes? Abort terminates? {
    let mutable stack: [u8; 65536];
    let outcome: u32 = blocks? run_forwarded(@mutable stack[..]);
    transition outcome == 18u32 { true -> done(), false -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    program::assert_silent_return(forwarded);

    // Negative twin: forwarding an unrelated enum carrier into ReadyActivation/prepare rejects.
    let wrong_carrier = r#"
use {omega}/language/core/activation.omg;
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
        "use {omega}/language/core/task.omg;\nmachine work() suspends Fixed {}\nmachine main() {}\n",
        "use {omega}/language/core/task.omg;\nmachine work() suspends Split {}\nmachine main() {}\n",
        "use {omega}/language/core/task.omg;\nmachine work() suspends(Split) {}\nmachine main() {}\n",
        "use {omega}/language/core/task.omg;\nmachine work() storage Split suspends? {}\nmachine main() {}\n",
    ] {
        let (output, report) = program::invoke(invalid, &["--check"]);
        assert!(!output.status.success(), "{invalid}\n{report}");
    }
}

#[test]
fn selecting_split_activation_storage_rejects_explicitly_without_fallback_to_fixed() {
    let source = r#"
use {omega}/language/core/activation.omg;
use {omega}/language/core/never.omg;
use {omega}/language/core/task.omg;

machine worker(input: u32) -> u32 reaches none { input +% 1u32 }
machine failed() -> |never|::Never reaches none crashes Trap { crash Trap; }

machine run_split<'storage>(
    retained: @'storage mutable [u8],
    execution: @mutable [u8]
) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
    match |activation|::prepare::<u32, u32, worker, |task|::ActivationStorage::Split>(1u32, retained) {
        |activation|::ActivationPreparation::Ready { owner } -> step_it(move owner, execution),
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
    }
    machine step_it<'back>(
        ready: |activation|::ReadyActivation<'back, u32, u32, worker, |task|::ActivationStorage::Split>,
        execution: @mutable [u8]
    ) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
        match blocks? |activation|::step_split::<u32, u32, worker>(move ready, execution) {
            |activation|::ActivationStep::Returned { value, retained } -> value,
            |activation|::ActivationStep::Parked { owner } -> failed()
        }
    }
}

public machine main() blocks? crashes? Trap crashes? Abort terminates? {
    let mutable retained: [u8; 256];
    let mutable execution: [u8; 4096];
    let out: u32 = blocks? run_split(@mutable retained[..], @mutable execution[..]);
    transition out == 2u32 { true -> done(), false -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    // Psi interpreter realizes Split in Stage 3.
    let (output, report) = program::invoke(source, &["run"]);
    assert!(output.status.success(), "{report}");

    // Native build admission still refuses unrealized Split explicitly with no fallback to Fixed until Stage 4.
    let build = r#"
use main.omg as app;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "split_rejected" };
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
}
"#;
    let (built, diagnostic) = program::project::check(
        "split-activation-storage-rejected",
        &[("build.omg", build), ("main.omg", source)],
        &["build", "--target", "linux_x86_64", "build.omg"],
    );
    assert!(!built, "{diagnostic}");
    assert!(
        diagnostic.contains("Split") && diagnostic.contains("Fixed is never substituted"),
        "{diagnostic}"
    );
}

#[test]
fn one_entry_machine_runs_under_both_fixed_and_split_activation_storage_in_one_program() {
    let source = r#"
use {omega}/language/core/activation.omg;
use {omega}/language/core/never.omg;
use {omega}/language/core/reply.omg;
use {omega}/language/core/task.omg;

data Req<'slot> =
    |reply|::Publication<'slot> in |reply|::Issued<|reply|::RequestRole, u32>;
data Permit<'slot> =
    |reply|::Publication<'slot> in |reply|::Issued<|reply|::AnswerRole, u32>;

data Work<'slot> {
    seed: u32;
    req: Req<'slot>;
}

// Deep non-parking call chain: must execute on execution backing under Split
// and leave no per-activation retained reservation after it returns.
machine deep_4(a: u64, b: u64, c: u64, d: u64) -> u32 reaches none {
    ((a +% b +% c +% d) & 0xffu64) as u32
}
machine deep_3(x: u64, y: u64, z: u64) -> u32 reaches none {
    deep_4(x, y, z, x +% 1u64) +% 1u32
}
machine deep_2(x: u64, y: u64) -> u32 reaches none {
    deep_3(x, y, x +% y) +% 2u32
}
machine deep_1(x: u64) -> u32 reaches none {
    deep_2(x, x +% 3u64) +% 3u32
}

// One entry machine started under both Fixed and Split plans.
machine shared_worker<'slot>(work: Work<'slot>) -> u32 reaches none suspends? {
    let before: u32 = deep_1(work.seed as u64);
    let reply: u32 = suspends? |activation|::park::<u32>(move work.req);
    let after: u32 = deep_1((work.seed +% reply) as u64);
    before +% reply +% after
}

machine failed() -> |never|::Never reaches none crashes Trap { crash Trap; }
machine expect(ok: bool) reaches none crashes Trap {
    transition ok { true -> done(), false -> failed() }
    machine done() {}
}

machine run_fixed<'back, 'slot>(
    work: Work<'slot>,
    permit: Permit<'slot>,
    backing: @'back mutable [u8]
) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
    match |activation|::prepare::<Work<'slot>, u32, shared_worker, |task|::ActivationStorage::Fixed>(move work, backing) {
        |activation|::ActivationPreparation::Ready { owner } -> step_first(move owner, move permit),
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
    }
    machine step_first<'b, 's>(
        ready: |activation|::ReadyActivation<'b, Work<'s>, u32, shared_worker, |task|::ActivationStorage::Fixed>,
        permit: Permit<'s>
    ) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
        match blocks? |activation|::step_fixed::<Work<'s>, u32, shared_worker>(move ready) {
            |activation|::ActivationStep::Parked { owner } -> answer_and_finish(move owner, move permit),
            |activation|::ActivationStep::Returned { value, retained } -> failed()
        }
    }
    machine answer_and_finish<'b, 's>(
        parked: |activation|::SuspendedActivation<'b, Work<'s>, u32, shared_worker, |task|::ActivationStorage::Fixed>,
        permit: Permit<'s>
    ) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
        match |activation|::resume::<Work<'s>, u32, u32, shared_worker, |task|::ActivationStorage::Fixed>(move parked, move permit, 10u32) {
            |activation|::ResumeAttempt::Ready { owner } -> step_second(move owner),
            |activation|::ResumeAttempt::Mismatch { owner, permit, value } -> failed()
        }
    }
    machine step_second<'b, 's>(
        ready: |activation|::ReadyActivation<'b, Work<'s>, u32, shared_worker, |task|::ActivationStorage::Fixed>
    ) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
        match blocks? |activation|::step_fixed::<Work<'s>, u32, shared_worker>(move ready) {
            |activation|::ActivationStep::Returned { value, retained } -> value,
            |activation|::ActivationStep::Parked { owner } -> failed()
        }
    }
}

machine run_split<'back, 'slot>(
    work: Work<'slot>,
    permit: Permit<'slot>,
    retained: @'back mutable [u8],
    execution: @mutable [u8]
) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
    match |activation|::prepare::<Work<'slot>, u32, shared_worker, |task|::ActivationStorage::Split>(move work, retained) {
        |activation|::ActivationPreparation::Ready { owner } -> step_first(move owner, move permit, execution),
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
    }
    machine step_first<'b, 's>(
        ready: |activation|::ReadyActivation<'b, Work<'s>, u32, shared_worker, |task|::ActivationStorage::Split>,
        permit: Permit<'s>,
        execution: @mutable [u8]
    ) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
        match blocks? |activation|::step_split::<Work<'s>, u32, shared_worker>(move ready, execution) {
            |activation|::ActivationStep::Parked { owner } -> answer_and_finish(move owner, move permit, execution),
            |activation|::ActivationStep::Returned { value, retained } -> failed()
        }
    }
    machine answer_and_finish<'b, 's>(
        parked: |activation|::SuspendedActivation<'b, Work<'s>, u32, shared_worker, |task|::ActivationStorage::Split>,
        permit: Permit<'s>,
        execution: @mutable [u8]
    ) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
        match |activation|::resume::<Work<'s>, u32, u32, shared_worker, |task|::ActivationStorage::Split>(move parked, move permit, 10u32) {
            |activation|::ResumeAttempt::Ready { owner } -> step_second(move owner, execution),
            |activation|::ResumeAttempt::Mismatch { owner, permit, value } -> failed()
        }
    }
    machine step_second<'b, 's>(
        ready: |activation|::ReadyActivation<'b, Work<'s>, u32, shared_worker, |task|::ActivationStorage::Split>,
        execution: @mutable [u8]
    ) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
        match blocks? |activation|::step_split::<Work<'s>, u32, shared_worker>(move ready, execution) {
            |activation|::ActivationStep::Returned { value, retained } -> value,
            |activation|::ActivationStep::Parked { owner } -> failed()
        }
    }
}

machine verify_fixed_rejects_tight_retained<'back, 'slot>(
    work: Work<'slot>,
    retained: @'back mutable [u8]
) -> bool crashes Trap {
    match |activation|::prepare::<Work<'slot>, u32, shared_worker, |task|::ActivationStorage::Fixed>(move work, retained) {
        |activation|::ActivationPreparation::Ready { owner } -> failed(),
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> true
    }
}

machine main() blocks? crashes? Trap crashes? Abort terminates? {
    let mutable fixed_slot: |reply|::ReplySlot = |reply|::ReplySlot { anchor: 0u8 };
    let mutable split_slot: |reply|::ReplySlot = |reply|::ReplySlot { anchor: 0u8 };
    let mutable tight_slot: |reply|::ReplySlot = |reply|::ReplySlot { anchor: 0u8 };
    let fixed_pair: |reply|::Pair<'_, u32> = |reply|::new_pair::<u32>(@mutable fixed_slot);
    let split_pair: |reply|::Pair<'_, u32> = |reply|::new_pair::<u32>(@mutable split_slot);
    let tight_pair: |reply|::Pair<'_, u32> = |reply|::new_pair::<u32>(@mutable tight_slot);

    // Tight retained backing (48 bytes) covers shared_worker's parking frame
    // alone, NOT deep_1 -> deep_2 -> deep_3 -> deep_4 (~120 bytes).
    // Fixed must reject it; Split must accept it using separate execution backing.
    let mutable fixed_stack: [u8; 4096];
    let mutable tight_retained_for_fixed: [u8; 48];
    let mutable tight_retained_for_split: [u8; 48];
    let mutable split_execution: [u8; 4096];

    let fixed_rejected: bool = verify_fixed_rejects_tight_retained(
        Work { seed: 5u32, req: move tight_pair.request },
        @mutable tight_retained_for_fixed[..]
    );
    expect(fixed_rejected);

    let fixed_result: u32 = blocks? run_fixed(
        Work { seed: 5u32, req: move fixed_pair.request },
        move fixed_pair.permit,
        @mutable fixed_stack[..]
    );
    let split_result: u32 = blocks? run_split(
        Work { seed: 5u32, req: move split_pair.request },
        move split_pair.permit,
        @mutable tight_retained_for_split[..],
        @mutable split_execution[..]
    );
    expect(fixed_result == split_result);
}
"#;
    let (output, report) = program::invoke(source, &["run"]);
    assert!(output.status.success(), "{report}");

    // Negative twin: supplying an execution slice smaller than Split execution demand
    // must reject explicitly instead of spilling into retained backing.
    let too_small_exec = source.replace(
        "let mutable split_execution: [u8; 4096];",
        "let mutable split_execution: [u8; 4];",
    );
    let (output, report) = program::invoke(&too_small_exec, &["run"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("execution backing is smaller than execution demand"),
        "{report}"
    );
}

#[test]
fn split_activation_storage_preserves_buffer_across_park_runs_child_fixed_and_enforces_budget_and_executor_plan() {
    let source = r#"
use {omega}/language/core/activation.omg;
use {omega}/language/core/never.omg;
use {omega}/language/core/reply.omg;
use {omega}/language/core/task.omg;

data Packet { a: u32; b: u32; }

data MutReq<'slot> =
    |reply|::Publication<'slot> in |reply|::Issued<|reply|::LeaseRequestRole<|reply|::MutableLease, Packet>, u32>;
data MutPermit<'slot> =
    |reply|::Publication<'slot> in |reply|::Issued<|reply|::LeaseAnswerRole<|reply|::MutableLease, Packet>, u32>;

data SplitWork<'slot> {
    seed: u32;
    mut_req: MutReq<'slot>;
}

machine deep_leaf(x: u32) -> u32 reaches none { x +% 3u32 }
machine deep_mid(x: u32) -> u32 reaches none { deep_leaf(x +% 2u32) }
machine deep_top(x: u32) -> u32 reaches none { deep_mid(x +% 1u32) }

machine child_fixed_worker(input: u32) -> u32 reaches none { input +% 100u32 }

machine failed() -> |never|::Never reaches none crashes Trap { crash Trap; }
machine expect(ok: bool) reaches none crashes Trap {
    transition ok { true -> done(), false -> failed() }
    machine done() {}
}

machine run_child_fixed(input: u32) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
    let mutable child_stack: [u8; 4096];
    match |activation|::prepare::<u32, u32, child_fixed_worker, |task|::ActivationStorage::Fixed>(input, @mutable child_stack[..]) {
        |activation|::ActivationPreparation::Ready { owner } -> finish_child(move owner),
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
    }
    machine finish_child<'b>(
        ready: |activation|::ReadyActivation<'b, u32, u32, child_fixed_worker, |task|::ActivationStorage::Fixed>
    ) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
        match blocks? |activation|::step_fixed::<u32, u32, child_fixed_worker>(move ready) {
            |activation|::ActivationStep::Returned { value, retained } -> value,
            |activation|::ActivationStep::Parked { owner } -> failed()
        }
    }
}

// Split activation that:
// 1. Calls a deep non-parking chain (on execution backing),
// 2. Keeps a local buffer `packet` in its parking frame and lends it mutably across a park,
// 3. Starts and completes a child Fixed activation from inside the Split activation.
machine split_parent<'slot>(work: SplitWork<'slot>) -> u32
blocks? crashes? Trap crashes? Abort suspends? terminates? {
    let non_parking: u32 = deep_top(work.seed);
    let mutable packet: Packet = Packet { a: non_parking, b: 10u32 };
    let delta: u32 = suspends? |activation|::park_mutable::<Packet, u32>(move work.mut_req, @mutable packet);
    let child_out: u32 = blocks? run_child_fixed(packet.a +% packet.b);
    child_out +% delta
}

machine drive<'back, 'slot>(
    slot: @'slot mutable |reply|::ReplySlot,
    retained: @'back mutable [u8],
    execution: @mutable [u8]
) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
    let pair: |reply|::LeasePair<'slot, |reply|::MutableLease, Packet, u32> =
        |reply|::new_lease_pair::<|reply|::MutableLease, Packet, u32>(slot);
    match |activation|::prepare::<SplitWork<'slot>, u32, split_parent, |task|::ActivationStorage::Split>(
        SplitWork { seed: 4u32, mut_req: move pair.request },
        retained
    ) {
        |activation|::ActivationPreparation::Ready { owner } -> first_step(move owner, move pair.permit, execution),
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
    }
    machine first_step<'b, 's>(
        ready: |activation|::ReadyActivation<'b, SplitWork<'s>, u32, split_parent, |task|::ActivationStorage::Split>,
        permit: MutPermit<'s>,
        execution: @mutable [u8]
    ) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
        match blocks? |activation|::step_split::<SplitWork<'s>, u32, split_parent>(move ready, execution) {
            |activation|::ActivationStep::Parked { owner } -> mutate_and_resume(move owner, move permit, execution),
            |activation|::ActivationStep::Returned { value, retained } -> failed()
        }
    }
    machine mutate_and_resume<'b, 's>(
        parked: |activation|::SuspendedActivation<'b, SplitWork<'s>, u32, split_parent, |task|::ActivationStorage::Split>,
        permit: MutPermit<'s>,
        execution: @mutable [u8]
    ) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
        match |activation|::open_lease::<SplitWork<'s>, u32, |reply|::MutableLease, Packet, u32, split_parent, |task|::ActivationStorage::Split>(
            move parked, move permit
        ) {
            |activation|::LeaseAttempt::Leased { lease } -> edit_and_finish(move lease, execution),
            |activation|::LeaseAttempt::Mismatch { owner, permit } -> failed()
        }
    }
    machine edit_and_finish<'b, 's>(
        mutable lease: |activation|::SuspensionLease<'b, 's, SplitWork<'s>, u32, |reply|::MutableLease, Packet, u32, split_parent, |task|::ActivationStorage::Split>,
        execution: @mutable [u8]
    ) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
        let view: @mutable Packet = |activation|::lease_get_mutable::<SplitWork<'s>, u32, Packet, u32, split_parent, |task|::ActivationStorage::Split>(@mutable lease);
        expect(view.a == 10u32 && view.b == 10u32);
        view.b = 30u32;
        let ready: |activation|::ReadyActivation<'b, SplitWork<'s>, u32, split_parent, |task|::ActivationStorage::Split> =
            |activation|::resume_lease::<SplitWork<'s>, u32, |reply|::MutableLease, Packet, u32, split_parent, |task|::ActivationStorage::Split>(move lease, 5u32);
        match blocks? |activation|::step_split::<SplitWork<'s>, u32, split_parent>(move ready, execution) {
            |activation|::ActivationStep::Returned { value, retained } -> value,
            |activation|::ActivationStep::Parked { owner } -> failed()
        }
    }
}

machine main() blocks? crashes? Trap crashes? Abort terminates? {
    let mutable slot: |reply|::ReplySlot = |reply|::ReplySlot { anchor: 0u8 };
    let mutable retained: [u8; 4096];
    let mutable execution: [u8; 4096];
    let out: u32 = blocks? drive(@mutable slot, @mutable retained[..], @mutable execution[..]);
    // non_parking = 4+1+2+3 = 10; packet.b mutated to 30; child_out = (10+30)+100 = 140; + delta 5 = 145.
    expect(out == 145u32);
}
"#;
    let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "split-activation-storage-stage3",
        false,
    )
    .unwrap();
    let psi_path = directory.path().join("split_stage3.psi");
    let (output, report) = program::invoke(source, &["--emit-psi", psi_path.to_str().unwrap()]);
    assert!(output.status.success(), "{report}");
    let bytes = std::fs::read(&psi_path).unwrap();
    let artifact = std::sync::Arc::new(
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap(),
    );
    let host = psi_authorization::HostProducerTrust::accept("split stage 3 test host");
    let authorized =
        psi_authorization::authorize_terminal_artifact(artifact, Some(&host)).unwrap();
    let program = terminal_interpreter::TerminalProgram::from_authorized(&authorized).unwrap();
    let entry = program
        .entries()
        .next()
        .expect("main entry")
        .machine();

    // 1. Full run: buffer address preserved across park, child Fixed activation completes,
    //    and non-parking calls execute on execution backing (peak >= 3 frames).
    let mut full = program
        .instantiate(
            entry,
            &[],
            terminal_interpreter::TerminalStructuralInputs::default(),
            None,
        )
        .unwrap();
    assert!(matches!(
        full.invoke(&mut terminal_work::WorkMeter::unbounded()),
        Ok(terminal_interpreter::TerminalExecutionStatus::Complete(_))
    ));
    assert_eq!(full.active_execution_lease_count(), 0);
    assert!(full.try_release_execution_backing().is_ok());
    assert!(
        full.last_split_peak_execution_frames() >= 3,
        "expected deep_top -> deep_mid -> deep_leaf to run on execution backing, got peak {}",
        full.last_split_peak_execution_frames()
    );
    assert_eq!(full.last_split_retained_frames(), 0);

    // 2. Interpreter budget pause must NOT release execution backing: attempting to
    //    release execution backing while paused on budget rejects, and resuming
    //    continues on the same execution lease until completion.
    let mut paused = program
        .instantiate(
            entry,
            &[],
            terminal_interpreter::TerminalStructuralInputs::default(),
            None,
        )
        .unwrap();
    let mut saw_budget_pause_with_lease = false;
    for _ in 0..10_000 {
        match paused
            .invoke(&mut terminal_work::WorkMeter::with_budget(1))
            .unwrap()
        {
            terminal_interpreter::TerminalExecutionStatus::SponsorExhausted(_) => {
                if paused.active_execution_lease_count() > 0 {
                    saw_budget_pause_with_lease = true;
                    let release_err = paused
                        .try_release_execution_backing()
                        .expect_err("budget pause must reject releasing execution backing");
                    assert!(
                        format!("{release_err:?}").contains("budget pause"),
                        "unexpected error: {release_err:?}"
                    );
                    break;
                }
            }
            terminal_interpreter::TerminalExecutionStatus::Complete(_) => break,
            other => panic!("unexpected status while stepping budget: {other:?}"),
        }
    }
    assert!(
        saw_budget_pause_with_lease,
        "expected to pause on budget while Split execution backing was leased"
    );
    assert!(matches!(
        paused.invoke(&mut terminal_work::WorkMeter::unbounded()),
        Ok(terminal_interpreter::TerminalExecutionStatus::Complete(_))
    ));
    assert_eq!(paused.active_execution_lease_count(), 0);
    assert!(paused.try_release_execution_backing().is_ok());

    // 3. Reject resuming an activation on an executor that lacks its plan.
    let mut moved = program
        .instantiate(
            entry,
            &[],
            terminal_interpreter::TerminalStructuralInputs::default(),
            None,
        )
        .unwrap();
    let mut paused_split = false;
    for _ in 0..10_000 {
        match moved
            .invoke(&mut terminal_work::WorkMeter::with_budget(1))
            .unwrap()
        {
            terminal_interpreter::TerminalExecutionStatus::SponsorExhausted(_) => {
                if moved.active_execution_lease_count() > 0 {
                    paused_split = true;
                    break;
                }
            }
            terminal_interpreter::TerminalExecutionStatus::Complete(_) => break,
            other => panic!("unexpected status: {other:?}"),
        }
    }
    assert!(paused_split, "expected to pause inside Split activation");
    moved
        .set_supported_activation_storage(
            terminal_interpreter::SupportedActivationStoragePlans::fixed_only(),
        )
        .unwrap();
    let resume_err = moved
        .invoke(&mut terminal_work::WorkMeter::unbounded())
        .expect_err("resuming Split on Fixed-only executor must reject");
    assert!(
        format!("{resume_err:?}").contains("lacks its storage plan"),
        "unexpected error: {resume_err:?}"
    );

    // 4. Reject preparing Split on a Fixed-only executor without falling back to Fixed.
    let mut fixed_only = program
        .instantiate(
            entry,
            &[],
            terminal_interpreter::TerminalStructuralInputs::default(),
            None,
        )
        .unwrap();
    fixed_only
        .set_supported_activation_storage(
            terminal_interpreter::SupportedActivationStoragePlans::fixed_only(),
        )
        .unwrap();
    let prep_err = fixed_only
        .invoke(&mut terminal_work::WorkMeter::unbounded())
        .expect_err("preparing Split on Fixed-only executor must reject");
    let prep_msg = format!("{prep_err:?}");
    assert!(
        prep_msg.contains("Split") && prep_msg.contains("Fixed is never substituted"),
        "unexpected error: {prep_msg}"
    );
}

