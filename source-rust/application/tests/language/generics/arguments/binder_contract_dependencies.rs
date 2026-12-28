// We verify that static binder contract dependencies (reach, suspension, blocking, crashes, termination, and `F::ensures` result relations) propagate through forwarding, combinators, recursion, and cross-module imports, and reject tampering.

use super::program;

const COMBINATOR_PRELUDE: &str = r#"
boundary trait Clock {}

data Step = machine(value: u32) -> u32 suspends? blocks? reaches Clock;

public machine apply<const Action: Step>(value: u32) -> u32 suspends? blocks? {
    suspends? blocks? Action(value)
}

public machine forward<const Selected: Step>(value: u32) -> u32 suspends? blocks? {
    suspends? blocks? apply::<Selected>(value)
}

public machine compose<const First: Step, const Second: Step>(value: u32) -> u32
suspends? blocks? {
    let mid: u32 = suspends? blocks? First(value);
    suspends? blocks? Second(mid)
}

public machine choose<const Left: Step, const Right: Step>(pick_left: bool8, value: u32) -> u32
suspends? blocks? {
    transition pick_left {
        true -> suspends? blocks? run_left(value),
        false -> suspends? blocks? run_right(value)
    }
    machine run_left(v: u32) -> u32 suspends? blocks? {
        suspends? blocks? Left(v)
    }
    machine run_right(v: u32) -> u32 suspends? blocks? {
        suspends? blocks? Right(v)
    }
}

public machine quiet(value: u32) -> u32 reaches none { value }
public machine sleeper(value: u32) -> u32 suspends? reaches none { value }
public machine waiter(value: u32) -> u32 blocks? reaches none { value }
public machine emitter(value: u32) -> u32 reaches Clock { value }
"#;

#[test]
fn forward_preserves_reach_suspension_and_blocking_through_renamed_binders_and_refuses_tampering() {
    // Quiet selection specializes `forward` to quiet and `reaches none`.
    let quiet_program = format!(
        r#"{COMBINATOR_PRELUDE}
machine main() reaches none crashes? Trap {{
    let out: u32 = forward::<quiet>(7u32);
    transition out == 7u32 {{ true -> done(), false -> wrong() }}
    machine done() {{}}
    machine wrong() crashes? Trap {{ crash Trap; }}
}}
"#
    );
    let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "forwarded-binder-effects",
        false,
    )
    .unwrap();
    let path = directory.path().join("forward.psi");
    let (output, report) = program::invoke(&quiet_program, &["--emit-psi", path.to_str().unwrap()]);
    assert!(output.status.success(), "{report}");
    let saved =
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&std::fs::read(path).unwrap())
            .unwrap();
    let module = saved.semantic_module();
    let forwarded_owners = module
        .machines
        .iter()
        .filter(|machine| {
            machine
                .closed_reach_application
                .as_ref()
                .is_some_and(|application| {
                    !application.forwarded_calls.is_empty()
                        && application.suspension_dependency.parameters == [0]
                        && application.blocking_dependency.parameters == [0]
                        && !application.suspension_dependency.concrete
                        && !application.blocking_dependency.concrete
                        && application.reach_dependency.concrete.is_empty()
                        && application.reach_dependency.parameters == [0]
                })
        })
        .collect::<Vec<_>>();
    assert_eq!(
        forwarded_owners.len(),
        1,
        "forward<quiet> owns the forwarded binder terms across reach, suspension, and blocking"
    );
    assert!(!forwarded_owners[0].published_may_suspend && !forwarded_owners[0].published_may_block);
    assert!(forwarded_owners[0].published_service_ceiling.is_empty());

    // Tampering `forward`'s operational dependency must be caught by body validation.
    let mut tampered = module.clone();
    let owner = tampered
        .machines
        .iter_mut()
        .find(|machine| machine.id == forwarded_owners[0].id)
        .unwrap();
    let owner_contract = owner.contract.clone();
    let application = owner.closed_reach_application.as_mut().unwrap();
    application.suspension_dependency.parameters.clear();
    application.template_commitment = terminal_psi::closed_reach_template_commitment(
        application.template_base_commitment,
        application.parameters(),
        &application.suspension_dependency,
        &application.blocking_dependency,
        &application.crash_dependencies,
        &application.termination_dependency,
        &application.write_frame_dependency,
        |service| {
            module
                .interfaces
                .services
                .iter()
                .find(|row| row.id == service)
                .and_then(|row| module.identities.text(row.identity))
        },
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
        terminal_semantics::closed_reach::validate_closed_reach_applications(&tampered),
        Err("closed callback dependency omits an operational effect of its body"),
    );

    // Tampering `forwarded_calls` (dropping it while keeping the structural reach dependency)
    // must be caught because the structural dependency loses its exact call occurrence.
    let mut dropped_forward = module.clone();
    let owner = dropped_forward
        .machines
        .iter_mut()
        .find(|machine| machine.id == forwarded_owners[0].id)
        .unwrap();
    owner
        .closed_reach_application
        .as_mut()
        .unwrap()
        .forwarded_calls
        .clear();
    assert_eq!(
        terminal_semantics::closed_reach::validate_closed_reach_applications(&dropped_forward),
        Err("closed reach structural dependency has no exact call occurrence"),
    );

    program::assert_silent_return(&quiet_program);

    // Suspending selection requires `suspend` at caller; omitting it is refused.
    let suspend_ok = format!(
        r#"{COMBINATOR_PRELUDE}
machine main() suspends? reaches none {{
    let out: u32 = suspends? forward::<sleeper>(1u32);
}}
"#
    );
    let (output, report) = program::invoke(&suspend_ok, &["--check"]);
    assert!(output.status.success(), "{report}");

    let suspend_missing = format!(
        r#"{COMBINATOR_PRELUDE}
machine main() suspends? reaches none {{
    let out: u32 = forward::<sleeper>(1u32);
}}
"#
    );
    let (output, report) = program::invoke(&suspend_missing, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("requires a `suspends?` or `suspends` acknowledgement"),
        "{report}"
    );

    // Blocking selection requires `block` at caller; omitting it is refused.
    let block_ok = format!(
        r#"{COMBINATOR_PRELUDE}
machine main() blocks? reaches none {{
    let out: u32 = blocks? forward::<waiter>(1u32);
}}
"#
    );
    let (output, report) = program::invoke(&block_ok, &["--check"]);
    assert!(output.status.success(), "{report}");

    let block_missing = format!(
        r#"{COMBINATOR_PRELUDE}
machine main() blocks? reaches none {{
    let out: u32 = forward::<waiter>(1u32);
}}
"#
    );
    let (output, report) = program::invoke(&block_missing, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("requires a `blocks?` or `blocks` acknowledgement"),
        "{report}"
    );

    // Service-reaching selection propagates `Clock`; `reaches none` caller is refused.
    let reach_ok = format!(
        r#"{COMBINATOR_PRELUDE}
machine main() reaches Clock {{
    let out: u32 = forward::<emitter>(1u32);
}}
"#
    );
    let (output, report) = program::invoke(&reach_ok, &["--check"]);
    assert!(output.status.success(), "{report}");

    let reach_exceeded = format!(
        r#"{COMBINATOR_PRELUDE}
machine main() reaches none {{
    let out: u32 = forward::<emitter>(1u32);
}}
"#
    );
    let (output, report) = program::invoke(&reach_exceeded, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("Clock"), "{report}");
}

#[test]
fn compose_and_choose_combine_binder_reach_suspension_and_blocking() {
    // Both quiet -> quiet and `reaches none`.
    let quiet_both = format!(
        r#"{COMBINATOR_PRELUDE}
machine main() reaches none crashes? Trap {{
    let a: u32 = compose::<quiet, quiet>(3u32);
    let b: u32 = choose::<quiet, quiet>(true, 4u32);
    transition a == 3u32 && b == 4u32 {{ true -> done(), false -> wrong() }}
    machine done() {{}}
    machine wrong() crashes? Trap {{ crash Trap; }}
}}
"#
    );
    program::assert_silent_return(&quiet_both);

    // `compose::<sleeper, waiter>` requires both `suspend` and `block`.
    let composed_both = format!(
        r#"{COMBINATOR_PRELUDE}
machine main() suspends? blocks? reaches none {{
    let out: u32 = suspends? blocks? compose::<sleeper, waiter>(1u32);
}}
"#
    );
    let (output, report) = program::invoke(&composed_both, &["--check"]);
    assert!(output.status.success(), "{report}");

    for (marker, missing) in [
        (
            "suspends?",
            "requires a `blocks?` or `blocks` acknowledgement",
        ),
        (
            "blocks?",
            "requires a `suspends?` or `suspends` acknowledgement",
        ),
    ] {
        let missing_marker = format!(
            r#"{COMBINATOR_PRELUDE}
machine main() suspends? blocks? reaches none {{
    let out: u32 = {marker} compose::<sleeper, waiter>(1u32);
}}
"#
        );
        let (output, report) = program::invoke(&missing_marker, &["--check"]);
        assert!(!output.status.success(), "{report}");
        assert!(report.contains(missing), "{report}");
    }

    // `choose::<quiet, sleeper>(true, 1u32)` still statically suspends even on the quiet arm.
    let choose_suspends_missing = format!(
        r#"{COMBINATOR_PRELUDE}
machine main() suspends? reaches none {{
    let out: u32 = choose::<quiet, sleeper>(true, 1u32);
}}
"#
    );
    let (output, report) = program::invoke(&choose_suspends_missing, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("requires a `suspends?` or `suspends` acknowledgement"),
        "{report}"
    );

    // `choose::<emitter, quiet>` reaches `Clock`; `reaches none` caller is refused.
    let choose_reach_exceeded = format!(
        r#"{COMBINATOR_PRELUDE}
machine main() reaches none {{
    let out: u32 = choose::<emitter, quiet>(false, 1u32);
}}
"#
    );
    let (output, report) = program::invoke(&choose_reach_exceeded, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("Clock"), "{report}");
}

#[test]
fn recursive_wrapper_converges_on_binder_reach_and_blocking() {
    let prelude = format!(
        r#"{COMBINATOR_PRELUDE}
data SyncStep = machine(value: u32) -> u32 blocks? reaches Clock;
machine repeat<const Action: SyncStep>(remaining: u32, value: u32) -> u32
blocks? terminates? {{
    transition remaining == 0u32 {{
        true -> value,
        false -> blocks? step(remaining, value)
    }}
    machine step(r: u32, v: u32) -> u32
    requires r > 0u32
    blocks? terminates? {{
        let next: u32 = blocks? Action(v);
        transition {{ _ -> blocks? repeat::<Action>(r - 1u32, next) }}
    }}
}}
"#
    );

    let quiet_run = format!(
        r#"{prelude}
machine main() reaches none crashes? Trap terminates? {{
    let out: u32 = repeat::<quiet>(3u32, 9u32);
    transition out == 9u32 {{ true -> done(), false -> wrong() }}
    machine done() {{}}
    machine wrong() crashes? Trap {{ crash Trap; }}
}}
"#
    );
    program::assert_silent_return(&quiet_run);

    let block_ok = format!(
        r#"{prelude}
machine main() blocks? reaches none terminates? {{
    let out: u32 = blocks? repeat::<waiter>(2u32, 1u32);
}}
"#
    );
    let (output, report) = program::invoke(&block_ok, &["--check"]);
    assert!(output.status.success(), "{report}");

    let block_missing = format!(
        r#"{prelude}
machine main() blocks? reaches none terminates? {{
    let out: u32 = repeat::<waiter>(2u32, 1u32);
}}
"#
    );
    let (output, report) = program::invoke(&block_missing, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("requires a `blocks?` or `blocks` acknowledgement"),
        "{report}"
    );

    let reach_exceeded = format!(
        r#"{prelude}
machine main() reaches none terminates? {{
    let out: u32 = repeat::<emitter>(2u32, 1u32);
}}
"#
    );
    let (output, report) = program::invoke(&reach_exceeded, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("Clock"), "{report}");
}

#[test]
fn authored_operational_ceiling_remains_conservative_for_unused_binder() {
    let base = r#"
data Step = machine(value: u32) -> u32 suspends? blocks? reaches none;
machine idle<const Unused: Step>(value: u32) -> u32 suspends? reaches none {
    value
}
machine quiet(value: u32) -> u32 reaches none { value }
"#;
    let valid_source = format!(
        r#"{base}
machine main() suspends? reaches none {{
    let out: u32 = suspends? idle::<quiet>(4u32);
}}
"#
    );
    let (output, report) = program::invoke(&valid_source, &["--check"]);
    assert!(output.status.success(), "{report}");

    let missing_suspend = format!(
        r#"{base}
machine main() suspends? reaches none {{
    let out: u32 = idle::<quiet>(4u32);
}}
"#
    );
    let (output, report) = program::invoke(&missing_suspend, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("requires a `suspends?` or `suspends` acknowledgement"),
        "{report}"
    );
}

#[test]
fn imported_forwarding_wrappers_preserve_binder_dependencies_across_modules() {
    let module_a = r#"
public data Step = machine(value: u32) -> u32 suspends? blocks? reaches none;
public machine apply<const Action: Step>(value: u32) -> u32 suspends? blocks? {
    suspends? blocks? Action(value)
}
"#;
    let module_b = r#"
use a.omg;
public machine forward<const Selected: |a|::Step>(value: u32) -> u32
suspends? blocks? {
    suspends? blocks? |a|::apply::<Selected>(value)
}
"#;
    let main_quiet = r#"
use b.omg;
machine quiet(value: u32) -> u32 reaches none { value }
machine main() reaches none crashes? Trap {
    let out: u32 = |b|::forward::<quiet>(5u32);
    transition out == 5u32 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    let scratch_ok = program::project::stage(
        "imported-binder-quiet",
        &[
            ("a.omg", module_a),
            ("b.omg", module_b),
            ("main.omg", main_quiet),
        ],
    );
    let (output, report) = program::observations::run(&scratch_ok, &["--check"], &["main.omg"]);
    assert!(output.status.success(), "{report}");

    let main_sleeper_missing = r#"
use b.omg;
machine sleeper(value: u32) -> u32 suspends? reaches none { value }
machine main() suspends? reaches none {
    let out: u32 = |b|::forward::<sleeper>(5u32);
}
"#;
    let scratch_fail = program::project::stage(
        "imported-binder-sleeper",
        &[
            ("a.omg", module_a),
            ("b.omg", module_b),
            ("main.omg", main_sleeper_missing),
        ],
    );
    let (output, report) = program::observations::run(&scratch_fail, &["--check"], &["main.omg"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("requires a `suspends?` or `suspends` acknowledgement"),
        "{report}"
    );
}

const CRASH_PRELUDE: &str = r#"
data OpenStep = machine(value: u32) -> u32 reaches none crashes? Trap crashes? Abort;
data TrapStep = machine(value: u32) -> u32 reaches none crashes? Trap;
data SafeStep = machine(value: u32) -> u32 reaches none;

public machine crash_apply<const Action: OpenStep>(value: u32) -> u32
reaches none crashes? Trap crashes? Abort {
    Action(value)
}

public machine crash_forward<const Selected: OpenStep>(value: u32) -> u32
reaches none crashes? Trap crashes? Abort {
    crash_apply::<Selected>(value)
}

public machine crash_compose<const First: OpenStep, const Second: OpenStep>(value: u32) -> u32
reaches none crashes? Trap crashes? Abort {
    let mid: u32 = First(value);
    Second(mid)
}

public machine crash_choose<const Left: OpenStep, const Right: OpenStep>(
    pick_left: bool8,
    value: u32
) -> u32
reaches none crashes? Trap crashes? Abort {
    transition pick_left {
        true -> run_left(value),
        false -> run_right(value)
    }
    machine run_left(v: u32) -> u32 crashes? Trap crashes? Abort { Left(v) }
    machine run_right(v: u32) -> u32 crashes? Trap crashes? Abort { Right(v) }
}

machine open_private<const Action: OpenStep>(value: u32) -> u32
crashes? Trap crashes? Abort {
    Action(value)
}

public machine crash_idle<const Unused: TrapStep>(value: u32) -> u32
reaches none crashes? Trap {
    value
}

public machine safe(value: u32) -> u32 reaches none { value }
public machine trapper(value: u32) -> u32 reaches none crashes? Trap {
    transition value == 0u32 { true -> bad(), false -> ok(value) }
    machine bad() -> u32 crashes? Trap { crash Trap; }
    machine ok(v: u32) -> u32 { v }
}
public machine aborter(value: u32) -> u32 reaches none crashes? Abort {
    transition value == 0u32 { true -> bad(), false -> ok(value) }
    machine bad() -> u32 crashes? Abort { crash Abort; }
    machine ok(v: u32) -> u32 { v }
}
"#;

#[test]
fn crash_dependencies_keep_selected_guards_at_actual_inputs() {
    let declarations = format!(
        r#"{CRASH_PRELUDE}
machine zero(value: u32) -> u32 reaches none crashes? Abort value == 0u32 {{
    transition value == 0u32 {{ true -> {{ crash Abort; }}, false -> value }}
}}
public machine second<const Action: OpenStep>(unused: u32, job: u32) -> u32
reaches none crashes? Trap crashes? Abort {{
    Action(job)
}}
public machine both<const Action: OpenStep>(first: u32, last: u32) -> u32
reaches none crashes? Trap crashes? Abort {{
    _ = Action(first);
    Action(last)
}}
"#
    );
    let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "guarded-callback-contract",
        false,
    )
    .unwrap();
    let path = directory.path().join("both.psi");
    let source =
        format!("{declarations}\nmachine main() reaches none {{ _ = both::<zero>(1u32, 3u32); }}");
    let (output, report) = program::invoke(&source, &["--emit-psi", path.to_str().unwrap()]);
    assert!(output.status.success(), "{report}");
    let artifact =
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&std::fs::read(path).unwrap())
            .unwrap();
    let mut wrapper = artifact
        .semantic_module()
        .machines
        .iter()
        .find(|machine| {
            machine.closed_reach_application.is_some()
                && machine
                    .crash_routes
                    .iter()
                    .any(|bucket| bucket.alternatives.len() == 2)
        })
        .expect("both calls contribute guards")
        .clone();
    let matches = terminal_semantics::calls::operational_dependencies::declared_crash_routes_match;
    assert!(matches(&wrapper.contract, Some(&wrapper)));
    wrapper.crash_routes[0].alternatives.pop();
    assert!(!matches(&wrapper.contract, Some(&wrapper)));

    for (expression, accepted) in [
        ("crash_forward::<zero>(3u32)", true),
        ("crash_forward::<zero>(0u32)", false),
        ("second::<zero>(0u32, 3u32)", true),
        ("second::<zero>(3u32, 0u32)", false),
        ("both::<zero>(1u32, 3u32)", true),
        ("both::<zero>(0u32, 3u32)", false),
        ("both::<zero>(3u32, 0u32)", false),
        ("crash_forward::<aborter>(3u32)", false),
        ("crash_compose::<safe, zero>(0u32)", false),
    ] {
        let source = format!("{declarations}\nmachine main() reaches none {{ _ = {expression}; }}");
        let (output, report) = program::invoke(&source, &["--check"]);
        assert_eq!(output.status.success(), accepted, "{expression}: {report}");
        if !accepted {
            assert!(report.contains("Abort"), "{expression}: {report}");
        }
    }
}

#[test]
fn crash_dependencies_specialize_through_forward_compose_and_choose_and_refuse_tampering() {
    // Safe callback specializes public `crashes Trap crashes Abort` wrappers
    // and private inferred wrappers over deferred `OpenStep` to crash-free.
    let safe_program = format!(
        r#"{CRASH_PRELUDE}
machine checked_safe() -> u32 reaches none {{
    let a: u32 = crash_forward::<safe>(1u32);
    let b: u32 = crash_compose::<safe, safe>(a);
    let c: u32 = crash_choose::<safe, safe>(true, b);
    open_private::<safe>(c)
}}
machine main() reaches none crashes? Trap {{
    let out: u32 = checked_safe();
    transition out == 1u32 {{ true -> done(), false -> wrong() }}
    machine done() {{}}
    machine wrong() crashes? Trap {{ crash Trap; }}
}}
"#
    );
    let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "forwarded-crash-effects",
        false,
    )
    .unwrap();
    let path = directory.path().join("crash.psi");
    let (output, report) = program::invoke(&safe_program, &["--emit-psi", path.to_str().unwrap()]);
    assert!(output.status.success(), "{report}");
    let saved =
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&std::fs::read(path).unwrap())
            .unwrap();
    let module = saved.semantic_module();
    let forwarded_owners = module
        .machines
        .iter()
        .filter(|machine| {
            machine
                .closed_reach_application
                .as_ref()
                .is_some_and(|application| {
                    !application.forwarded_calls.is_empty()
                        && application.crash_dependencies[0].parameters == [0]
                        && application.crash_dependencies[1].parameters == [0]
                        && !application.crash_dependencies[0].concrete
                        && !application.crash_dependencies[1].concrete
                        && application.telescope.len() == 1
                })
        })
        .collect::<Vec<_>>();
    assert_eq!(
        forwarded_owners.len(),
        1,
        "crash_forward<safe> owns both per-cause crash dependencies"
    );
    assert!(forwarded_owners[0].crash_routes.is_empty());

    // Tampering `crash_dependencies[0]` must be caught by body validation.
    let mut tampered = module.clone();
    let owner = tampered
        .machines
        .iter_mut()
        .find(|machine| machine.id == forwarded_owners[0].id)
        .unwrap();
    let owner_contract = owner.contract.clone();
    let application = owner.closed_reach_application.as_mut().unwrap();
    application.crash_dependencies[0].parameters.clear();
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
        terminal_semantics::closed_reach::validate_closed_reach_applications(&tampered),
        Err("closed callback dependency omits an operational effect of its body"),
    );

    program::assert_silent_return(&safe_program);

    // Per-cause specialization: `trapper` publishes `Trap` only (admitted by
    // `crashes Trap`, rejected by `crashes none` and by `crashes Abort`).
    let trap_ok = format!(
        r#"{CRASH_PRELUDE}
machine main() reaches none crashes? Trap {{
    let a: u32 = crash_forward::<trapper>(1u32);
    let b: u32 = crash_compose::<safe, trapper>(a);
    let c: u32 = crash_choose::<safe, trapper>(true, b);
    let d: u32 = open_private::<trapper>(c);
}}
"#
    );
    let (output, report) = program::invoke(&trap_ok, &["--check"]);
    assert!(output.status.success(), "{report}");

    for (label, caller_clause, call_expression) in [
        (
            "forward trapper in",
            "crashes none",
            "crash_forward::<trapper>(1u32)",
        ),
        (
            "forward trapper in crashes Abort",
            "crashes Abort",
            "crash_forward::<trapper>(1u32)",
        ),
        (
            "forward aborter in crashes Trap",
            "crashes Trap",
            "crash_forward::<aborter>(1u32)",
        ),
        (
            "compose trapper in",
            "crashes none",
            "crash_compose::<safe, trapper>(1u32)",
        ),
        (
            "choose trapper in",
            "crashes none",
            "crash_choose::<safe, trapper>(true, 1u32)",
        ),
        (
            "private open trapper in",
            "crashes none",
            "open_private::<trapper>(1u32)",
        ),
        (
            "conservative authored crash_idle in",
            "crashes none",
            "crash_idle::<safe>(1u32)",
        ),
    ] {
        let negative = format!(
            r#"{CRASH_PRELUDE}
machine main() reaches none {caller_clause} {{
    let out: u32 = {call_expression};
}}
"#
        );
        let (output, report) = program::invoke(&negative, &["--check"]);
        assert!(!output.status.success(), "{label}: {report}");
    }

    // Public wrapper omitting `crashes` (= `crashes none`) cannot call an
    // omitted-crash (deferred) requirement.
    let public_omits_crash = format!(
        r#"{CRASH_PRELUDE}
public machine bad_public<const Action: OpenStep>(value: u32) -> u32 reaches none {{
    Action(value)
}}
machine main() reaches none {{
    let out: u32 = bad_public::<safe>(1u32);
}}
"#
    );
    let (output, report) = program::invoke(&public_omits_crash, &["--check"]);
    assert!(!output.status.success(), "{report}");

    // `crashes none` requirement rejects a trapping callback.
    let safe_bound_rejected = format!(
        r#"{CRASH_PRELUDE}
machine needs_safe<const Action: SafeStep>(value: u32) -> u32 reaches none {{
    Action(value)
}}
machine main() reaches none crashes? Trap {{
    let out: u32 = needs_safe::<trapper>(1u32);
}}
"#
    );
    let (output, report) = program::invoke(&safe_bound_rejected, &["--check"]);
    assert!(!output.status.success(), "{report}");

    // `crashes Trap` requirement rejects an aborting callback.
    let trap_bound_rejects_abort = format!(
        r#"{CRASH_PRELUDE}
machine needs_trap<const Action: TrapStep>(value: u32) -> u32 reaches none crashes? Trap {{
    Action(value)
}}
machine main() reaches none crashes? Trap crashes? Abort {{
    let out: u32 = needs_trap::<aborter>(1u32);
}}
"#
    );
    let (output, report) = program::invoke(&trap_bound_rejects_abort, &["--check"]);
    assert!(!output.status.success(), "{report}");
}

#[test]
fn guarded_crash_composition_uses_requirement_guarantee_not_selected_body() {
    let positive_requirement = r#"
data PositiveStep = machine(value: u32) -> u32 ensures result > 0u32 reaches none;
data NonZeroStep = machine(value: u32) -> u32 reaches none crashes? Trap value == 0u32;

machine compose_checked<const F: PositiveStep, const G: NonZeroStep>(value: u32) -> u32
reaches none {
    let mid: u32 = F(value);
    G(mid)
}

machine plus_one(value: u32) -> u32 ensures result > 0u32 reaches none {
    transition value < 100u32 { true -> small(value), false -> cap() }
    machine small(v: u32) -> u32 requires v < 100u32 ensures result > 0u32 { v + 1u32 }
    machine cap() -> u32 ensures result > 0u32 { 1u32 }
}
machine guard_zero(value: u32) -> u32 reaches none crashes? Trap value == 0u32 {
    transition value == 0u32 { true -> bad(), false -> ok(value) }
    machine bad() -> u32 crashes? Trap { crash Trap; }
    machine ok(v: u32) -> u32 { v }
}
machine main() reaches none crashes? Trap {
    let out: u32 = compose_checked::<plus_one, guard_zero>(4u32);
    transition out == 5u32 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    program::assert_silent_return(positive_requirement);

    // Negative twin: when `F`'s requirement omits `ensures result > 0u32`,
    // `plus_one`'s stronger published guarantee must NOT discharge `compose_checked`.
    let weak_requirement = positive_requirement.replace(
        "data PositiveStep = machine(value: u32) -> u32 ensures result > 0u32 reaches none;",
        "data PositiveStep = machine(value: u32) -> u32 reaches none;",
    );
    let (output, report) = program::invoke(&weak_requirement, &["--check"]);
    assert!(!output.status.success(), "{report}");
}

const TERMINATION_PRELUDE: &str = r#"
data SilentStep = machine(value: u32) -> u32 reaches none terminates?;
data TermStep = machine(value: u32) -> u32 reaches none;

public machine term_apply<const Action: SilentStep>(value: u32) -> u32
reaches none {
    Action(value)
}

public machine term_forward<const Selected: SilentStep>(value: u32) -> u32
reaches none {
    term_apply::<Selected>(value)
}

public machine term_compose<const First: SilentStep, const Second: SilentStep>(value: u32) -> u32
reaches none {
    let mid: u32 = First(value);
    Second(mid)
}

public machine term_choose<const Left: SilentStep, const Right: SilentStep>(
    pick_left: bool8,
    value: u32
) -> u32
reaches none {
    transition pick_left {
        true -> run_left(value),
        false -> run_right(value)
    }
    machine run_left(v: u32) -> u32 { Left(v) }
    machine run_right(v: u32) -> u32 { Right(v) }
}

public machine omits_term<const Unused: SilentStep>(value: u32) -> u32 reaches none terminates? {
    value
}

public machine promising(value: u32) -> u32 reaches none { value }
public machine silent_acyclic(value: u32) -> u32 reaches none terminates? { value }
public machine divergent(value: u32) -> u32 reaches none terminates? {
    transition { _ -> divergent(value) }
}
"#;

#[test]
fn termination_premises_propagate_through_forward_compose_and_choose_and_refuse_tampering() {
    // Promising callbacks discharge the binder premise across apply, forward,
    // compose, and choose, satisfying a `terminates` caller and running cleanly.
    let promising_program = format!(
        r#"{TERMINATION_PRELUDE}
machine checked_terminates() -> u32 reaches none {{
    let a: u32 = term_forward::<promising>(2u32);
    let b: u32 = term_compose::<promising, promising>(a);
    term_choose::<promising, promising>(true, b)
}}
machine main() reaches none crashes? Trap {{
    let out: u32 = checked_terminates();
    transition out == 2u32 {{ true -> done(), false -> wrong() }}
    machine done() {{}}
    machine wrong() crashes? Trap {{ crash Trap; }}
}}
"#
    );
    let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "forwarded-termination-effects",
        false,
    )
    .unwrap();
    let path = directory.path().join("term.psi");
    let (output, report) =
        program::invoke(&promising_program, &["--emit-psi", path.to_str().unwrap()]);
    assert!(output.status.success(), "{report}");
    let saved =
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&std::fs::read(path).unwrap())
            .unwrap();
    let module = saved.semantic_module();
    let forwarded_owners = module
        .machines
        .iter()
        .filter(|machine| {
            machine
                .closed_reach_application
                .as_ref()
                .is_some_and(|application| {
                    !application.forwarded_calls.is_empty()
                        && application.termination_dependency.parameters == [0]
                        && !application.termination_dependency.concrete
                        && application.telescope.len() == 1
                })
        })
        .collect::<Vec<_>>();
    assert_eq!(
        forwarded_owners.len(),
        1,
        "term_forward<promising> retains its termination binder premise"
    );
    assert_eq!(
        forwarded_owners[0].contract.termination,
        semantic_vocabulary::Termination::Terminates
    );
    let premised_commitment = forwarded_owners[0]
        .closed_reach_application
        .as_ref()
        .unwrap()
        .template_commitment;

    // Tampering `termination_dependency` (clearing the binder premise) is caught.
    let mut tampered = module.clone();
    let owner = tampered
        .machines
        .iter_mut()
        .find(|machine| machine.id == forwarded_owners[0].id)
        .unwrap();
    let owner_contract = owner.contract.clone();
    let application = owner.closed_reach_application.as_mut().unwrap();
    application.termination_dependency.parameters.clear();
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
        terminal_semantics::closed_reach::validate_closed_reach_applications(&tampered),
        Err("closed callback dependency omits an operational effect of its body"),
    );

    // Changing the body to remove the binder premise changes the published
    // template commitment even with an identical `terminates` header.
    let idle_program = promising_program.replace("term_apply::<Selected>(value)", "value");
    let idle_path = directory.path().join("term_idle.psi");
    let (output, report) =
        program::invoke(&idle_program, &["--emit-psi", idle_path.to_str().unwrap()]);
    assert!(output.status.success(), "{report}");
    let idle_saved =
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&std::fs::read(idle_path).unwrap())
            .unwrap();
    let idle_commitment = idle_saved
        .semantic_module()
        .machines
        .iter()
        .find_map(|machine| {
            let reach_application = machine.closed_reach_application.as_ref()?;
            (reach_application.telescope.len() == 1
                && reach_application.forwarded_calls.is_empty()
                && reach_application.calls.is_empty()
                && !reach_application.termination_dependency.concrete
                && reach_application
                    .termination_dependency
                    .parameters
                    .is_empty())
            .then_some(reach_application.template_commitment)
        })
        .expect("idle term_forward specialization");
    assert_ne!(
        premised_commitment, idle_commitment,
        "removing a termination binder premise must change the template commitment"
    );

    program::assert_silent_return(&promising_program);

    // Silent selections (both acyclic-without-`terminates` and divergent) remain
    // admissible when the caller does not require `terminates`.
    let silent_admissible = format!(
        r#"{TERMINATION_PRELUDE}
machine main() reaches none terminates? {{
    let a: u32 = term_forward::<silent_acyclic>(1u32);
    let b: u32 = term_compose::<promising, silent_acyclic>(a);
    let c: u32 = term_choose::<promising, silent_acyclic>(true, b);
    let d: u32 = term_forward::<divergent>(c);
}}
"#
    );
    let (output, report) = program::invoke(&silent_admissible, &["--check"]);
    assert!(output.status.success(), "{report}");

    // A caller requiring `terminates` rejects every silent/downgraded application
    // and also rejects a generic that omitted `terminates` even with `promising`.
    for (label, call_expression) in [
        (
            "forward silent_acyclic",
            "term_forward::<silent_acyclic>(1u32)",
        ),
        ("forward divergent", "term_forward::<divergent>(1u32)"),
        (
            "compose silent",
            "term_compose::<promising, silent_acyclic>(1u32)",
        ),
        (
            "choose silent",
            "term_choose::<promising, silent_acyclic>(true, 1u32)",
        ),
        (
            "generic omitting terminates",
            "omits_term::<promising>(1u32)",
        ),
    ] {
        let rejected = format!(
            r#"{TERMINATION_PRELUDE}
machine main() reaches none {{
    let out: u32 = {call_expression};
}}
"#
        );
        let (output, report) = program::invoke(&rejected, &["--check"]);
        assert!(!output.status.success(), "{label}: {report}");
    }

    // A requirement authoring `terminates` rejects a silent callback selection.
    let strict_req_rejected = format!(
        r#"{TERMINATION_PRELUDE}
machine needs_term<const Action: TermStep>(value: u32) -> u32
reaches none {{
    Action(value)
}}
machine main() reaches none {{
    let out: u32 = needs_term::<silent_acyclic>(1u32);
}}
"#
    );
    let (output, report) = program::invoke(&strict_req_rejected, &["--check"]);
    assert!(!output.status.success(), "{report}");

    // A generic authoring `terminates` cannot call a fixed non-terminating helper.
    let fixed_divergent = format!(
        r#"{TERMINATION_PRELUDE}
machine bad_term<const Action: SilentStep>(value: u32) -> u32
reaches none {{
    let d: u32 = divergent(value);
    Action(d)
}}
machine main() reaches none {{
    let out: u32 = bad_term::<promising>(1u32);
}}
"#
    );
    let (output, report) = program::invoke(&fixed_divergent, &["--check"]);
    assert!(!output.status.success(), "{report}");
}

#[test]
fn callback_result_relations_forward_specialize_and_stay_opaque_in_generic_checking() {
    // Direct forwarding, multi-layer forwarding through a renamed binder, and
    // specialization from a stronger published callback guarantee (`result == value + 1u64`)
    // than the requirement (`result >= value`).
    let program = r#"
public data Nondecreasing = machine(value: u64) -> u64
    requires value < 100u64
    ensures result >= value
    reaches none
;

public machine forward<const F: Nondecreasing>(x: u64) -> u64
requires x < 100u64
ensures F::ensures(x, result)
reaches none
 {
    F(x)
}

public machine forward_again<const Selected: Nondecreasing>(x: u64) -> u64
requires x < 100u64
ensures Selected::ensures(x, result)
reaches none
 {
    forward::<Selected>(x)
}

public machine choose_rel<const Left: Nondecreasing, const Right: Nondecreasing>(
    pick_left: bool8,
    x: u64
) -> u64
requires x < 100u64
ensures (pick_left && Left::ensures(x, result)) || (!pick_left && Right::ensures(x, result))
reaches none
 {
    transition pick_left {
        true -> Left(x),
        false -> Right(x)
    }
}

machine inc(value: u64) -> u64
requires value < 100u64
ensures result == value + 1u64
reaches none
 {
    value + 1u64
}

machine plus_two(value: u64) -> u64
requires value < 100u64
ensures result == value + 2u64
reaches none
 {
    value + 2u64
}

machine require_five(v: u64) requires v == 5u64 reaches none {}
machine require_six(v: u64) requires v == 6u64 reaches none {}

machine main() reaches none {
    let a: u64 = forward::<inc>(4u64);
    require_five(a);
    let b: u64 = forward_again::<inc>(4u64);
    require_five(b);
    let c: u64 = choose_rel::<inc, plus_two>(false, 4u64);
    require_six(c);
}
"#;
    program::assert_silent_return(program);

    // Negative twin 1: private body strength (`value + 1u64`) not published in
    // `opaque_inc`'s `ensures` (`result >= value`) must NOT prove `out == 5u64`.
    let private_body_not_leaked = r#"
public data Nondecreasing = machine(value: u64) -> u64
    requires value < 100u64
    ensures result >= value
    reaches none
;

public machine forward<const F: Nondecreasing>(x: u64) -> u64
requires x < 100u64
ensures F::ensures(x, result)
reaches none
 {
    F(x)
}

machine opaque_inc(value: u64) -> u64
requires value < 100u64
ensures result >= value
reaches none
 {
    value + 1u64
}

machine require_five(v: u64) requires v == 5u64 reaches none {}

machine main() reaches none {
    let a: u64 = forward::<opaque_inc>(4u64);
    require_five(a);
}
"#;
    let (output, report) = program::invoke(private_body_not_leaked, &["--check"]);
    assert!(!output.status.success(), "{report}");

    // Negative twin 2: generic body cannot assume a property only `inc` publishes.
    let assumes_selection_in_generic = r#"
public data Nondecreasing = machine(value: u64) -> u64
    requires value < 100u64
    ensures result >= value
    reaches none
;

public machine bad_forward<const F: Nondecreasing>(x: u64) -> u64
requires x < 100u64
ensures result == x + 1u64
reaches none
 {
    F(x)
}

machine inc(value: u64) -> u64
requires value < 100u64
ensures result == value + 1u64
reaches none
 {
    value + 1u64
}

machine main() reaches none {
    let a: u64 = bad_forward::<inc>(4u64);
}
"#;
    let (output, report) = program::invoke(assumes_selection_in_generic, &["--check"]);
    assert!(!output.status.success(), "{report}");

    // Negative twin 3: discarding `F(x)` and returning an unrelated constant
    // does not transfer `F::ensures` to `result`.
    let discarded_result = r#"
public data Nondecreasing = machine(value: u64) -> u64
    requires value < 100u64
    ensures result >= value
    reaches none
;

public machine discard_bad<const F: Nondecreasing>(x: u64) -> u64
requires x < 100u64
ensures F::ensures(x, result)
reaches none
 {
    _ = F(x);
    0u64
}

machine inc(value: u64) -> u64
requires value < 100u64
ensures result == value + 1u64
reaches none
 {
    value + 1u64
}

machine main() reaches none {
    let a: u64 = discard_bad::<inc>(4u64);
}
"#;
    let (output, report) = program::invoke(discarded_result, &["--check"]);
    assert!(!output.status.success(), "{report}");

    // Negative twins 4 & 5: proof-only rejection in runtime code and no `F::requires`.
    let runtime_use = r#"
public data Nondecreasing = machine(value: u64) -> u64
    requires value < 100u64
    ensures result >= value
    reaches none
;

public machine bad_runtime<const F: Nondecreasing>(x: u64) -> bool8
requires x < 100u64
reaches none
 {
    F::ensures(x, x)
}

machine inc(value: u64) -> u64
requires value < 100u64
ensures result == value + 1u64
reaches none
 {
    value + 1u64
}

machine main() reaches none {
    let b: bool8 = bad_runtime::<inc>(4u64);
}
"#;
    let (output, report) = program::invoke(runtime_use, &["--check"]);
    assert!(!output.status.success(), "{report}");

    let requires_projection = r#"
public data Nondecreasing = machine(value: u64) -> u64
    requires value < 100u64
    ensures result >= value
    reaches none
;

public machine bad_proj<const F: Nondecreasing>(x: u64) -> u64
requires F::requires(x)
reaches none
 {
    F(x)
}

machine inc(value: u64) -> u64
requires value < 100u64
ensures result == value + 1u64
reaches none
 {
    value + 1u64
}

machine main() reaches none {
    let a: u64 = bad_proj::<inc>(4u64);
}
"#;
    let (output, report) = program::invoke(requires_projection, &["--check"]);
    assert!(!output.status.success(), "{report}");
}

#[test]
fn callback_result_relations_compose_through_witness_and_hold_on_crashing_or_silent_paths() {
    // Two calls with a non-transitive relation compose through the explicit
    // intermediate witness (`StepChain { mid, out }`), and specialization
    // substitutes both selected callbacks' published guarantees.
    let composed_clean = r#"
public data SmallStep = machine(value: u64) -> u64
    requires value < 50u64
    ensures result < 50u64
    reaches none
;

public data StepChain {
    mid: u64;
    out: u64;
}

public machine chain<const F: SmallStep, const G: SmallStep>(x: u64) -> StepChain
requires x < 50u64
ensures F::ensures(x, result.mid) && G::ensures(result.mid, result.out)
reaches none
 {
    let mid: u64 = F(x);
    let out: u64 = G(mid);
    StepChain { mid: mid, out: out }
}

machine inc_small(value: u64) -> u64
requires value < 50u64
ensures (value < 49u64 && result == value + 1u64) || (value == 49u64 && result == 49u64)
ensures result < 50u64
reaches none
 {
    transition value < 49u64 { true -> ok(value), false -> stay() }
    machine ok(v: u64) -> u64 requires v < 49u64 ensures result == v + 1u64 && result < 50u64 { v + 1u64 }
    machine stay() -> u64 ensures result == 49u64 && result < 50u64 { 49u64 }
}

machine dbl_small(value: u64) -> u64
requires value < 50u64
ensures (value < 25u64 && result == value + value) || (value >= 25u64 && result == 49u64)
ensures result < 50u64
reaches none
 {
    transition value < 25u64 { true -> dbl(value), false -> cap() }
    machine dbl(v: u64) -> u64 requires v < 25u64 ensures result == v + v && result < 50u64 { v + v }
    machine cap() -> u64 ensures result == 49u64 && result < 50u64 { 49u64 }
}

machine require_ten(v: u64) requires v == 10u64 reaches none {}

machine main() reaches none {
    let pair: StepChain = chain::<inc_small, dbl_small>(4u64);
    require_ten(pair.out);
}
"#;
    program::assert_silent_return(composed_clean);

    // Negative twin: two calls `F(F(x))` do NOT collapse into `F::ensures(x, result)`.
    let non_transitive_collapse = r#"
public data SmallStep = machine(value: u64) -> u64
    requires value < 50u64
    ensures result < 50u64
    reaches none
;

public machine bad_collapse<const F: SmallStep>(x: u64) -> u64
requires x < 50u64
ensures F::ensures(x, result)
reaches none
 {
    let mid: u64 = F(x);
    F(mid)
}

machine id(value: u64) -> u64
requires value < 50u64
ensures result == value
reaches none
 { value }

machine main() reaches none {
    let out: u64 = bad_collapse::<id>(4u64);
}
"#;
    let (output, report) = program::invoke(non_transitive_collapse, &["--check"]);
    assert!(!output.status.success(), "{report}");

    // Negative twin: intermediate violating second call's input requirement rejects.
    let unclosed_intermediate = r#"
public data AnyStep = machine(value: u64) -> u64
    requires value < 50u64
    reaches none
;

public machine unclosed<const F: AnyStep, const G: AnyStep>(x: u64) -> u64
requires x < 50u64
reaches none
 {
    let mid: u64 = F(x);
    G(mid)
}

machine id(value: u64) -> u64
requires value < 50u64
ensures result == value
reaches none
 { value }

machine main() reaches none {
    let out: u64 = unclosed::<id, id>(4u64);
}
"#;
    let (output, report) = program::invoke(unclosed_intermediate, &["--check"]);
    assert!(!output.status.success(), "{report}");

    // Crashing or silent callback still supplies `F::ensures(x, result)` on
    // normal return, and implies no termination progress.
    let crashing_and_silent = r#"
public data MaybeCrashStep = machine(value: u64) -> u64
    requires value < 100u64
    reaches none
    crashes? Trap
    crashes? Abort
    terminates?;

public machine forward_open<const F: MaybeCrashStep>(x: u64) -> u64
requires x < 100u64
ensures F::ensures(x, result)
reaches none
crashes? Trap
crashes? Abort
terminates? {
    F(x)
}

machine trap_or_inc(value: u64) -> u64
requires value < 100u64
ensures result == value + 1u64
reaches none
crashes? Trap
terminates? {
    transition value == 0u64 { true -> bad(), false -> ok(value) }
    machine bad() -> u64 crashes Trap { crash Trap; }
    machine ok(v: u64) -> u64 requires v < 100u64 ensures result == v + 1u64 { v + 1u64 }
}

machine require_five(v: u64) requires v == 5u64 reaches none {}

machine main() reaches none crashes? Trap terminates? {
    let out: u64 = forward_open::<trap_or_inc>(4u64);
    require_five(out);
}
"#;
    program::assert_silent_return(crashing_and_silent);

    // Negative twin: `F::ensures` implies no termination guarantee.
    let implies_no_progress = crashing_and_silent.replace(
        "machine main() reaches none crashes? Trap terminates? {",
        "machine main() reaches none crashes? Trap {",
    );
    let (output, report) = program::invoke(&implies_no_progress, &["--check"]);
    assert!(!output.status.success(), "{report}");
}

#[test]
fn borrowed_callback_result_relation_follows_the_supplied_borrow() {
    let generic = r#"
public data Reader = machine(value: @u64) -> u64 reaches none;

public machine forward<const F: Reader>(x: @u64, y: @u64) -> u64
ensures F::ensures(x, result)
reaches none { F(x) }

"#;
    let open = format!("{generic}machine main() reaches none {{}}");
    let (output, report) = program::invoke(&open, &["--check"]);
    assert!(output.status.success(), "{report}");
    let twin = open.replace("F::ensures(x, result)", "F::ensures(y, result)");
    let (output, report) = program::invoke(&twin, &["--check"]);
    assert!(!output.status.success() && report.contains("cannot prove ensures contract for exit from forward at statement 0: ensures(y, result)"), "{report}");

    let selected = r#"
machine read(value: @u64) -> u64 ensures result == $value reaches none { $value }

machine require_four(value: u64) requires value == 4u64 reaches none {}
machine main() reaches none {
    let x: u64 = 4u64;
    let y: u64 = 9u64;
    require_four(forward::<read>(@x, @y));
}
"#;
    let source = [generic, selected].concat();
    let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "borrowed-callback-result",
        false,
    )
    .unwrap();
    let path = directory.path().join("forward.psi");
    let (output, report) = program::invoke(&source, &["--emit-psi", path.to_str().unwrap()]);
    assert!(output.status.success(), "{report}");
    let saved =
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&std::fs::read(path).unwrap())
            .unwrap();
    let module = saved.semantic_module();
    let forward = module
        .machines
        .iter()
        .find(|machine| machine.contract.parameter_order.len() == 2)
        .unwrap();
    let read = module
        .machines
        .iter()
        .find(|machine| {
            machine.contract.parameter_order.len() == 1 && !machine.contract.ensures.is_empty()
        })
        .unwrap();
    assert_eq!(forward.contract.ensures.len(), 1);
    assert_eq!(
        forward.contract.ensures[0].proposition,
        read.contract.ensures[0].proposition
    );
    let (output, report) = program::observations::run(&directory, &["run"], &["forward.psi"]);
    assert_eq!(output.status.code(), Some(0), "{report}");
    assert!(
        output.stdout.is_empty(),
        "saved Psi stdout: {:?}",
        output.stdout
    );
    assert!(
        output.stderr.is_empty(),
        "saved Psi stderr: {:?}",
        output.stderr
    );
    program::assert_silent_return(&source);
}

#[test]
fn borrowed_callback_result_relation_keeps_the_selected_scalar_field() {
    let source = r#"public data Words { first: u64; second: u64; }
public data ReadWord = machine(value: @u64) -> u64 reaches none;

public machine forward<const F: ReadWord>(words: @Words) -> u64
ensures F::ensures(@words.first, result)
reaches none { F(@words.first) }

machine read_word(value: @u64) -> u64 ensures result == $value reaches none { $value }
machine require_seven(value: u64) requires value == 7u64 reaches none {}
machine main() reaches none {
    let words: Words = Words { first: 7u64, second: 9u64 };
    require_seven(forward::<read_word>(@words));
}
"#;
    program::assert_silent_return(source);
    let wrong = source.replace("F::ensures(@words.first", "F::ensures(@words.second");
    // On a specific reader, equal field contents could prove the concrete
    // return value. The generic callback received only the first field.
    let (generic, _) = wrong.split_once("machine read_word").unwrap();
    let equal_fields = generic.replace(
        "ensures F::ensures",
        "requires words.first == words.second\nensures F::ensures",
    );
    let unselected = format!("{equal_fields}machine main() reaches none {{}}");
    for example in [wrong, unselected] {
        let (output, report) = program::invoke(&example, &["--check"]);
        assert!(!output.status.success(), "{report}");
        assert!(
            report.contains("cannot prove ensures contract for exit from forward"),
            "{report}"
        );
        assert!(!report.contains("not supported yet"), "{report}");
    }
}

#[test]
fn borrowed_callback_result_relation_preserves_borrowed_record_and_nested_field() {
    let record_source = r#"public data Words { first: u64; second: u64; }
public data Outer { left: Words; right: Words; }
public data ReadWords = machine(words: @Words) -> u64 reaches none;

public machine forward_pair<const F: ReadWords>(a: @Words, b: @Words) -> u64
ensures F::ensures(a, result)
reaches none { F(a) }

public machine forward_nested<const F: ReadWords>(outer: @Outer) -> u64
ensures F::ensures(@outer.left, result)
reaches none { F(@outer.left) }

machine first_word(words: @Words) -> u64 ensures result == words.first reaches none { words.first }
machine require_three(value: u64) requires value == 3u64 reaches none {}
machine require_five(value: u64) requires value == 5u64 reaches none {}
machine main() reaches none {
    let a: Words = Words { first: 3u64, second: 4u64 };
    let b: Words = Words { first: 8u64, second: 9u64 };
    require_three(forward_pair::<first_word>(@a, @b));
    let outer: Outer = Outer {
        left: Words { first: 5u64, second: 6u64 },
        right: Words { first: 11u64, second: 12u64 },
    };
    require_five(forward_nested::<first_word>(@outer));
}
"#;
    program::assert_silent_return(record_source);

    let wrong_pair = record_source.replace("F::ensures(a, result)", "F::ensures(b, result)");
    let (output, report) = program::invoke(&wrong_pair, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove ensures contract for exit from forward_pair"),
        "{report}"
    );
    assert!(!report.contains("not supported yet"), "{report}");

    let wrong_nested = record_source.replace(
        "F::ensures(@outer.left, result)",
        "F::ensures(@outer.right, result)",
    );
    let (output, report) = program::invoke(&wrong_nested, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove ensures contract for exit from forward_nested"),
        "{report}"
    );
    assert!(!report.contains("not supported yet"), "{report}");
}

#[test]
fn borrowed_callback_result_relation_preserves_borrowed_slice_and_chained_forwarding() {
    let slice_source = r#"public data ReadSlice = machine(items: @[u64]) -> u64 reaches none;

public machine inner_forward<const F: ReadSlice>(items: @[u64]) -> u64
ensures F::ensures(items, result)
reaches none { F(items) }

public machine outer_forward<const F: ReadSlice>(xs: @[u64], ys: @[u64]) -> u64
ensures F::ensures(xs, result)
reaches none { inner_forward::<F>(xs) }

machine slice_len(items: @[u64]) -> u64 ensures result == items.length reaches none { items.length }
machine require_three(value: u64) requires value == 3u64 reaches none {}
machine main() reaches none {
    let a: [u64; 3] = [1u64, 2u64, 3u64];
    let b: [u64; 2] = [4u64, 5u64];
    let xs: @[u64] = @a[..];
    let ys: @[u64] = @b[..];
    require_three(outer_forward::<slice_len>(xs, ys));
}
"#;
    program::assert_silent_return(slice_source);

    let wrong_slice = slice_source.replace("F::ensures(xs, result)", "F::ensures(ys, result)");
    let (output, report) = program::invoke(&wrong_slice, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove ensures contract for exit from outer_forward"),
        "{report}"
    );
    assert!(!report.contains("not supported yet"), "{report}");
}

#[test]
fn borrowed_callback_result_relation_tracks_the_runtime_element_index() {
    let wrapper = r#"
public data Reader = machine(value: @u64) -> u64 reaches none;
public machine forward<const F: Reader>(words: @[u64; 2], which: u64, other: u64) -> u64
requires which < 2u64 && other < 2u64
ensures F::ensures(@words[which], result)
reaches none { F(@words[which]) }
"#;
    let selected = r#"
machine read(value: @u64) -> u64 ensures result == $value reaches none { $value }
machine expect(value: u64, wanted: u64) requires value == wanted reaches none {}
machine main() reaches none {
    let words: [u64; 2] = [7u64, 9u64];
    expect(forward::<read>(@words, 0u64, 1u64), 7u64);
    expect(forward::<read>(@words, 1u64, 0u64), 9u64);
}
"#;
    program::assert_silent_return(&[wrapper, selected].concat());
    let open = [wrapper, "machine main() reaches none {}"].concat();
    let (output, report) = program::invoke(&open, &["--check"]);
    assert!(output.status.success(), "{report}");
    let wrong = open.replace("F::ensures(@words[which]", "F::ensures(@words[other]");
    let (output, report) = program::invoke(&wrong, &["--check"]);
    assert!(
        !output.status.success()
            && report.contains("cannot prove ensures contract for exit from forward")
            && report.contains("words[other]"),
        "{report}"
    );
}

#[test]
fn an_indexed_callback_requirement_needs_a_bound_for_its_borrow() {
    let source = r#"public data Reader = machine(value: @u64) -> u64 reaches none;
public machine verify<const F: Reader>(words: @[u64; 2], which: u64, got: u64)
requires which < 2u64
requires F::ensures(@words[which], got)
reaches none {}
machine main() reaches none {}
"#;
    let (bounded, report) = program::invoke(source, &["--check"]);
    assert!(bounded.status.success(), "{report}");
    let unbounded = source.replace("requires which < 2u64\n", "");
    let (output, report) = program::invoke(&unbounded, &["--check"]);
    assert!(
        !output.status.success()
            && report.contains("contract index is not proved within its collection extent"),
        "{report}"
    );
}

#[test]
fn an_entry_callback_relation_expires_when_its_borrowed_element_is_overwritten() {
    let source = r#"
public data Reader = machine(value: @u64) -> u64 reaches none;
public machine forward<const F: Reader>(words: @mutable [u64; 2], known: u64, next: u64)
requires F::ensures(@words[0u64], known)
ensures F::ensures(@words[0u64], known)
reaches none { words[1u64] = next; }
machine main() reaches none {}
"#;
    let (output, report) = program::invoke(source, &["--check"]);
    assert!(output.status.success(), "{report}");
    let overwritten = source.replace("words[1u64] = next", "words[0u64] = next");
    let (output, report) = program::invoke(&overwritten, &["--check"]);
    assert!(
        !output.status.success()
            && report.contains("cannot prove ensures contract for exit from forward"),
        "{report}"
    );
}

#[test]
fn boundary_callback_delegation_specializes_mapped_crashes_wrappers_and_providers() {
    let target = target::TargetProfile::host().target_name();
    let make_build = |provider: &str| {
        format!(
            r#"
use main.omg as app;

public machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "boundary_delegation" }};
    Build::bind(builder, {target}::ProgramEntry, |app|::main);
    Build::select_provider::<|app|::Runner, |app|::{provider}>(builder, {target});
}}
"#
        )
    };

    let shared_decls = r#"
public data Worker = machine(x: u64) -> u64 suspends? blocks? crashes? Trap crashes? Abort terminates?;

public boundary trait Runner {
    machine run<const F: Worker>(x: u64) -> u64
        reaches none
        blocks? from F
        crashes? Abort from F(x);
}

public HonestRunner satisfies Runner {
    machine run<const F: Worker>(x: u64) -> u64
        reaches none
        blocks?
        crashes? Abort {
        blocks? F(x)
    }
}

machine pure_worker(x: u64) -> u64 reaches none {
    x +% 1u64
}

machine guarded_abort(n: u64) -> u64
reaches none
crashes? Abort n == 0u64 {
    transition n == 0u64 {
        true -> fail(),
        false -> ok(n +% 10u64)
    }
    machine fail() -> u64 reaches none crashes Abort { crash Abort; }
    machine ok(v: u64) -> u64 reaches none { v }
}

machine waiter(x: u64) -> u64
reaches none
blocks? {
    x +% 2u64
}

machine wrap<const F: Worker>(x: u64) -> u64
reaches Runner
invokes Runner
blocks?
crashes? Abort {
    blocks? Runner::run::<F>(x)
}
"#;

    // 1. Pure worker + guarded_abort(10u64) through checked wrapper and HonestRunner:
    // caller declares NEITHER `blocks?` NOR `crashes? Abort`, and runs on both Psi and native!
    let main_ok = format!(
        r#"{shared_decls}
public machine main()
reaches Runner
invokes Runner
crashes? Trap {{
    let a: u64 = wrap::<pure_worker>(20u64);
    let b: u64 = wrap::<guarded_abort>(10u64);
    transition a == 21u64 && b == 20u64 {{
        true -> ok(),
        false -> wrong()
    }}
    machine ok() {{}}
    machine wrong() crashes? Trap {{ crash Trap; }}
}}
"#
    );
    let project_ok = program::project::stage(
        "boundary-delegation-ok",
        &[
            ("build.omg", &make_build("HonestRunner")),
            ("main.omg", &main_ok),
        ],
    );
    let psi_ok = program::project::observe(
        project_ok.path(),
        &[
            "run",
            "--target",
            target,
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
    );
    assert_eq!(
        psi_ok.status.code(),
        Some(0),
        "Psi failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&psi_ok.stdout),
        String::from_utf8_lossy(&psi_ok.stderr)
    );
    let native_ok = program::project::build_and_run(
        project_ok.path(),
        &[
            "--target",
            target,
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
    );
    assert_eq!(
        native_ok.status.code(),
        Some(0),
        "Native failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&native_ok.stdout),
        String::from_utf8_lossy(&native_ok.stderr)
    );

    // Emit Psi and verify `operational_dependencies` on Runner::run and `forwarded_boundary_calls`
    // on `wrap`, plus tamper rejection when `forwarded_boundary_calls` is cleared.
    let psi_path = project_ok.path().join("out.psi");
    let emit = program::project::observe(
        project_ok.path(),
        &[
            "--emit-psi",
            psi_path.to_str().unwrap(),
            "--target",
            target,
            "main.omg",
        ],
    );
    assert!(
        emit.status.success(),
        "emit-psi failed:\n{}",
        String::from_utf8_lossy(&emit.stderr)
    );
    let saved =
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&std::fs::read(&psi_path).unwrap())
            .unwrap();
    let module = saved.semantic_module();
    let delegated_boundaries: Vec<_> = module
        .interfaces
        .boundary_machines
        .iter()
        .filter(|boundary| {
            boundary
                .declaration
                .as_ref()
                .is_some_and(|checked| checked.operational_dependencies.is_some())
        })
        .collect();
    assert!(
        !delegated_boundaries.is_empty(),
        "specialized Runner::run boundary must publish operational_dependencies"
    );
    let forwarded_wrappers: Vec<_> = module
        .machines
        .iter()
        .filter(|machine| {
            machine
                .closed_reach_application
                .as_ref()
                .is_some_and(|reach_application| {
                    !reach_application.forwarded_boundary_calls.is_empty()
                })
        })
        .collect();
    assert!(
        !forwarded_wrappers.is_empty(),
        "checked wrapper `wrap` must publish forwarded_boundary_calls"
    );
    // Tamper 1: clearing `forwarded_boundary_calls` on the abort-carrying specialization
    // (`wrap<guarded_abort>`) turns `Runner::run`'s `Abort` into a concrete effect that
    // exceeds `wrap`'s parameter-only `crash_dependencies[Abort]` and must be refused.
    let abort_wrapper_id = forwarded_wrappers
        .iter()
        .find(|machine| {
            machine
                .crash_routes
                .iter()
                .any(|bucket| bucket.cause == semantic_vocabulary::CrashCause::Abort)
        })
        .expect("wrap<guarded_abort> must appear in forwarded_wrappers")
        .id;
    let mut tampered = module.clone();
    tampered
        .machines
        .iter_mut()
        .find(|machine| machine.id == abort_wrapper_id)
        .unwrap()
        .closed_reach_application
        .as_mut()
        .unwrap()
        .forwarded_boundary_calls
        .clear();
    assert_eq!(
        terminal_semantics::closed_reach::validate_closed_reach_applications(&tampered),
        Err("closed callback dependency omits an operational effect of its body"),
    );

    // Tamper 2: dropping `blocking_dependency.parameters` on `wrap` while `forwarded_boundary_calls`
    // is present must be refused because the delegated boundary requires binder 0.
    let mut dropped_dependency = module.clone();
    let owner = dropped_dependency
        .machines
        .iter_mut()
        .find(|machine| machine.id == forwarded_wrappers[0].id)
        .unwrap();
    let owner_contract = owner.contract.clone();
    let application = owner.closed_reach_application.as_mut().unwrap();
    application.blocking_dependency.parameters.clear();
    application.template_commitment = terminal_psi::closed_reach_template_commitment(
        application.template_base_commitment,
        application.parameters(),
        &application.suspension_dependency,
        &application.blocking_dependency,
        &application.crash_dependencies,
        &application.termination_dependency,
        &application.write_frame_dependency,
        |service| {
            module
                .interfaces
                .services
                .iter()
                .find(|row| row.id == service)
                .and_then(|row| module.identities.text(row.identity))
        },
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
        terminal_semantics::closed_reach::validate_closed_reach_applications(&dropped_dependency),
        Err("closed callback dependency omits an operational effect of its body"),
    );

    // 2. Guarded zero input triggers Abort: refused when caller omits `crashes? Abort`.
    let main_abort_missing = format!(
        r#"{shared_decls}
public machine main()
reaches Runner
invokes Runner {{
    let _b: u64 = wrap::<guarded_abort>(0u64);
}}
"#
    );
    let project_abort_missing = program::project::stage(
        "boundary-delegation-abort-missing",
        &[
            ("build.omg", &make_build("HonestRunner")),
            ("main.omg", &main_abort_missing),
        ],
    );
    let check_abort_missing = program::project::observe(
        project_abort_missing.path(),
        &[
            "run",
            "--target",
            target,
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
    );
    let abort_missing_stderr = String::from_utf8_lossy(&check_abort_missing.stderr);
    assert!(
        !check_abort_missing.status.success()
            && abort_missing_stderr.contains("uncovered Abort crash route"),
        "wrap::<guarded_abort>(0u64) must fail with uncovered Abort crash route:\n{abort_missing_stderr}"
    );

    // 3. Blocking worker requires `blocks?`: refused when caller omits `blocks?`.
    let main_block_missing = format!(
        r#"{shared_decls}
public machine main()
reaches Runner
invokes Runner {{
    let _w: u64 = wrap::<waiter>(5u64);
}}
"#
    );
    let project_block_missing = program::project::stage(
        "boundary-delegation-block-missing",
        &[
            ("build.omg", &make_build("HonestRunner")),
            ("main.omg", &main_block_missing),
        ],
    );
    let check_block_missing = program::project::observe(
        project_block_missing.path(),
        &[
            "run",
            "--target",
            target,
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
    );
    let block_missing_stderr = String::from_utf8_lossy(&check_block_missing.stderr);
    assert!(
        !check_block_missing.status.success() && block_missing_stderr.contains("call may block"),
        "wrap::<waiter>(5u64) must fail with missing blocking ceiling:\n{block_missing_stderr}"
    );

    // 4. Dishonest provider shifting mapped argument `F(x +% 1u64)` against `crashes? Abort from F(x)`
    // must be rejected during conformance checking!
    let main_shift = format!(
        r#"{main_ok}
public DishonestShiftRunner satisfies Runner {{
    machine run<const F: Worker>(x: u64) -> u64
        reaches none
        blocks?
        crashes? Abort {{
        blocks? F(x +% 1u64)
    }}
}}
"#
    );
    let project_shift = program::project::stage(
        "boundary-delegation-dishonest-shift",
        &[
            ("build.omg", &make_build("DishonestShiftRunner")),
            ("main.omg", &main_shift),
        ],
    );
    let check_shift = program::project::observe(
        project_shift.path(),
        &[
            "run",
            "--target",
            target,
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
    );
    let shift_stderr = String::from_utf8_lossy(&check_shift.stderr);
    assert!(
        !check_shift.status.success() && shift_stderr.contains("DishonestShiftRunner::run"),
        "DishonestShiftRunner violating mapped argument fidelity `F(x)` must be rejected:\n{shift_stderr}"
    );

    // 5. Dishonest provider aborting unconditionally when `F` is `pure_worker` must be rejected!
    let main_pure_only = format!(
        r#"{shared_decls}
public DishonestAbortRunner satisfies Runner {{
    machine run<const F: Worker>(x: u64) -> u64
        reaches none
        crashes? Abort {{
        crash Abort;
    }}
}}
public machine main()
reaches Runner
invokes Runner {{
    let _a: u64 = Runner::run::<pure_worker>(20u64);
}}
"#
    );
    let project_dishonest_abort = program::project::stage(
        "boundary-delegation-dishonest-abort",
        &[
            ("build.omg", &make_build("DishonestAbortRunner")),
            ("main.omg", &main_pure_only),
        ],
    );
    let check_dishonest_abort = program::project::observe(
        project_dishonest_abort.path(),
        &[
            "run",
            "--target",
            target,
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
    );
    let abort_stderr = String::from_utf8_lossy(&check_dishonest_abort.stderr);
    assert!(
        !check_dishonest_abort.status.success()
            && abort_stderr.contains("DishonestAbortRunner::run"),
        "DishonestAbortRunner adding unattributed Abort for pure_worker must be rejected:\n{abort_stderr}"
    );
}

#[test]
fn boundary_callback_delegation_stage03_rejects_invalid_binders_and_mapped_arguments() {
    let cases = [
        (
            r#"
            data W = machine(x: u64) -> u64 crashes? Abort;
            boundary machine bad<const F: W>(x: u64) -> u64 suspends? from Missing;
            machine main() reaches none {}
            "#,
            "Missing",
        ),
        (
            r#"
            boundary machine bad<T>(x: u64) -> u64 blocks? from T;
            machine main() reaches none {}
            "#,
            "static callback",
        ),
        (
            r#"
            data W = machine(x: u64) -> u64 crashes? Abort;
            boundary machine bad<const F: W>(x: u64) -> u64 crashes? Abort from F(x, x);
            machine main() reaches none {}
            "#,
            "argument",
        ),
        (
            r#"
            data W = machine(x: u64) -> u64 crashes? Abort;
            boundary machine bad<const F: W>(x: u64) -> u64 crashes? Abort from F(true);
            machine main() reaches none {}
            "#,
            "does not match",
        ),
    ];
    for (source, expected) in cases {
        let (output, report) = program::invoke(source, &["--check"]);
        assert!(
            !output.status.success() && report.contains(expected),
            "expected Stage 03 diagnostic containing `{expected}`:\n{report}"
        );
    }
}
