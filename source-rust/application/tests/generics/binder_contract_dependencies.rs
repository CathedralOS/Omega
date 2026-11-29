//! Static binder contract dependencies propagate through forwarding,
//! combinators, recursion, authored ceilings, and cross-module imports.

use super::program;

const COMBINATOR_PRELUDE: &str = r#"
boundary trait Clock {}

data Step = machine(value: u32) -> u32 suspends blocks reaches Clock crashes none;

machine apply<const Action: Step>(value: u32) -> u32 suspends blocks crashes none {
    suspend block Action(value)
}

machine forward<const Selected: Step>(value: u32) -> u32 suspends blocks crashes none {
    suspend block apply::<Selected>(value)
}

machine compose<const First: Step, const Second: Step>(value: u32) -> u32
suspends blocks crashes none {
    let mid: u32 = suspend block First(value);
    suspend block Second(mid)
}

machine choose<const Left: Step, const Right: Step>(pick_left: bool, value: u32) -> u32
suspends blocks crashes none {
    transition pick_left {
        true -> suspend block run_left(value),
        false -> suspend block run_right(value)
    }
    machine run_left(v: u32) -> u32 crashes none {
        suspend block Left(v)
    }
    machine run_right(v: u32) -> u32 crashes none {
        suspend block Right(v)
    }
}

machine quiet(value: u32) -> u32 reaches none crashes none { value }
machine sleeper(value: u32) -> u32 suspends reaches none crashes none { value }
machine waiter(value: u32) -> u32 blocks reaches none crashes none { value }
machine emitter(value: u32) -> u32 reaches Clock crashes none { value }
"#;

#[test]
fn forward_preserves_reach_suspension_and_blocking_through_renamed_binders_and_refuses_tampering() {
    // Quiet selection specializes `forward` to quiet and `reaches none`.
    let quiet_program = format!(
        r#"{COMBINATOR_PRELUDE}
machine main() reaches none crashes Trap {{
    let out: u32 = forward::<quiet>(7u32);
    transition out == 7u32 {{ true -> done(), false -> wrong() }}
    machine done() {{}}
    machine wrong() crashes Trap {{ crash Trap; }}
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
    let application = owner.closed_reach_application.as_mut().unwrap();
    application.suspension_dependency.parameters.clear();
    application.template_commitment = terminal_psi::closed_reach_template_commitment(
        application.template_base_commitment,
        application.parameters(),
        &application.suspension_dependency,
        &application.blocking_dependency,
        |service| {
            module
                .interfaces
                .services
                .iter()
                .find(|row| row.id == service)
                .and_then(|row| module.identities.text(row.identity))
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
machine main() suspends reaches none crashes none {{
    let out: u32 = suspend forward::<sleeper>(1u32);
}}
"#
    );
    let (output, report) = program::invoke(&suspend_ok, &["--check"]);
    assert!(output.status.success(), "{report}");

    let suspend_missing = format!(
        r#"{COMBINATOR_PRELUDE}
machine main() suspends reaches none crashes none {{
    let out: u32 = forward::<sleeper>(1u32);
}}
"#
    );
    let (output, report) = program::invoke(&suspend_missing, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("suspend acknowledgement"), "{report}");

    // Blocking selection requires `block` at caller; omitting it is refused.
    let block_ok = format!(
        r#"{COMBINATOR_PRELUDE}
machine main() blocks reaches none crashes none {{
    let out: u32 = block forward::<waiter>(1u32);
}}
"#
    );
    let (output, report) = program::invoke(&block_ok, &["--check"]);
    assert!(output.status.success(), "{report}");

    let block_missing = format!(
        r#"{COMBINATOR_PRELUDE}
machine main() blocks reaches none crashes none {{
    let out: u32 = forward::<waiter>(1u32);
}}
"#
    );
    let (output, report) = program::invoke(&block_missing, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("block acknowledgement"), "{report}");

    // Service-reaching selection propagates `Clock`; `reaches none` caller is refused.
    let reach_ok = format!(
        r#"{COMBINATOR_PRELUDE}
machine main() reaches Clock crashes none {{
    let out: u32 = forward::<emitter>(1u32);
}}
"#
    );
    let (output, report) = program::invoke(&reach_ok, &["--check"]);
    assert!(output.status.success(), "{report}");

    let reach_exceeded = format!(
        r#"{COMBINATOR_PRELUDE}
machine main() reaches none crashes none {{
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
machine main() reaches none crashes Trap {{
    let a: u32 = compose::<quiet, quiet>(3u32);
    let b: u32 = choose::<quiet, quiet>(true, 4u32);
    transition a == 3u32 && b == 4u32 {{ true -> done(), false -> wrong() }}
    machine done() {{}}
    machine wrong() crashes Trap {{ crash Trap; }}
}}
"#
    );
    program::assert_silent_return(&quiet_both);

    // `compose::<sleeper, waiter>` requires both `suspend` and `block`.
    let composed_both = format!(
        r#"{COMBINATOR_PRELUDE}
machine main() suspends blocks reaches none crashes none {{
    let out: u32 = suspend block compose::<sleeper, waiter>(1u32);
}}
"#
    );
    let (output, report) = program::invoke(&composed_both, &["--check"]);
    assert!(output.status.success(), "{report}");

    for (marker, missing) in [
        ("suspend", "block acknowledgement"),
        ("block", "suspend acknowledgement"),
    ] {
        let missing_marker = format!(
            r#"{COMBINATOR_PRELUDE}
machine main() suspends blocks reaches none crashes none {{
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
machine main() suspends reaches none crashes none {{
    let out: u32 = choose::<quiet, sleeper>(true, 1u32);
}}
"#
    );
    let (output, report) = program::invoke(&choose_suspends_missing, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("suspend acknowledgement"), "{report}");

    // `choose::<emitter, quiet>` reaches `Clock`; `reaches none` caller is refused.
    let choose_reach_exceeded = format!(
        r#"{COMBINATOR_PRELUDE}
machine main() reaches none crashes none {{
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
data SyncStep = machine(value: u32) -> u32 blocks reaches Clock crashes none;
machine repeat<const Action: SyncStep>(remaining: u32, value: u32) -> u32
blocks crashes none {{
    transition remaining == 0u32 {{
        true -> value,
        false -> block step(remaining, value)
    }}
    machine step(r: u32, v: u32) -> u32
    requires r > 0u32
    crashes none {{
        let next: u32 = block Action(v);
        transition {{ _ -> block repeat::<Action>(r - 1u32, next) }}
    }}
}}
"#
    );

    let quiet_run = format!(
        r#"{prelude}
machine main() reaches none crashes Trap {{
    let out: u32 = repeat::<quiet>(3u32, 9u32);
    transition out == 9u32 {{ true -> done(), false -> wrong() }}
    machine done() {{}}
    machine wrong() crashes Trap {{ crash Trap; }}
}}
"#
    );
    program::assert_silent_return(&quiet_run);

    let block_ok = format!(
        r#"{prelude}
machine main() blocks reaches none crashes none {{
    let out: u32 = block repeat::<waiter>(2u32, 1u32);
}}
"#
    );
    let (output, report) = program::invoke(&block_ok, &["--check"]);
    assert!(output.status.success(), "{report}");

    let block_missing = format!(
        r#"{prelude}
machine main() blocks reaches none crashes none {{
    let out: u32 = repeat::<waiter>(2u32, 1u32);
}}
"#
    );
    let (output, report) = program::invoke(&block_missing, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("block acknowledgement"), "{report}");

    let reach_exceeded = format!(
        r#"{prelude}
machine main() reaches none crashes none {{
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
data Step = machine(value: u32) -> u32 suspends blocks reaches none crashes none;
machine idle<const Unused: Step>(value: u32) -> u32 suspends reaches none crashes none {
    value
}
machine quiet(value: u32) -> u32 reaches none crashes none { value }
"#;
    let ok = format!(
        r#"{base}
machine main() suspends reaches none crashes none {{
    let out: u32 = suspend idle::<quiet>(4u32);
}}
"#
    );
    let (output, report) = program::invoke(&ok, &["--check"]);
    assert!(output.status.success(), "{report}");

    let missing_suspend = format!(
        r#"{base}
machine main() suspends reaches none crashes none {{
    let out: u32 = idle::<quiet>(4u32);
}}
"#
    );
    let (output, report) = program::invoke(&missing_suspend, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("suspend acknowledgement"), "{report}");
}

#[test]
fn imported_forwarding_wrappers_preserve_binder_dependencies_across_modules() {
    let module_a = r#"
public data Step = machine(value: u32) -> u32 suspends blocks reaches none crashes none;
public machine apply<const Action: Step>(value: u32) -> u32 suspends blocks crashes none {
    suspend block Action(value)
}
"#;
    let module_b = r#"
use a.omg;
public machine forward<const Selected: |a|::Step>(value: u32) -> u32
suspends blocks crashes none {
    suspend block |a|::apply::<Selected>(value)
}
"#;
    let main_quiet = r#"
use b.omg;
machine quiet(value: u32) -> u32 reaches none crashes none { value }
machine main() reaches none crashes Trap {
    let out: u32 = |b|::forward::<quiet>(5u32);
    transition out == 5u32 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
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
machine sleeper(value: u32) -> u32 suspends reaches none crashes none { value }
machine main() suspends reaches none crashes none {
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
    assert!(report.contains("suspend acknowledgement"), "{report}");
}
