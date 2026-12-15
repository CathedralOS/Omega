//! A suspension crossing identifies where a callee may park. An immediate
//! return carries the callee's effects into its caller's next operation.

use super::{AWAIT_CHANGE, execute_unit, reject_deadlock};

fn suspending_call(body: &str) -> String {
    format!(
        "{AWAIT_CHANGE}
        machine reset(signal: @Signal) suspends? {{ signal.word.store(1, Publish); }}
        machine change(signal: @Signal) suspends? {{ {body} }}
        machine build_entry() suspends? terminates? {{
            mutable signal: Signal;
            signal.word.store(1, Publish);
            suspends? change(@signal);
            await_change(@signal);
        }}"
    )
}

#[test]
fn a_suspending_callee_that_releases_immediately_allows_progress() {
    execute_unit(&suspending_call("signal.word.store(0, Publish);"));
}

#[test]
fn direct_suspension_requires_matching_evidence_and_no_mandatory_park() {
    let source = suspending_call("signal.word.store(0, Publish);");
    let verdict = crate::tests::build_purpose::judge_build_published(
        &source,
        &[],
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    let crate::RouteVerdict::Accepted(accepted) = verdict else {
        panic!("{verdict:?}")
    };
    let artifact = accepted.publish().unwrap().artifact;
    let module = artifact.semantic_module();
    assert_eq!(
        terminal_codec::first_unreviewed_row(module, module.entry),
        None
    );
    let mut damaged = module.clone();
    damaged.execution.suspension_call_sites.clear();
    assert_eq!(
        terminal_codec::first_unreviewed_row(&damaged, damaged.entry),
        Some((0, 121))
    );
    let mut damaged = module.clone();
    let target = terminal_psi::TerminalSuspensionCallTarget::Machine(damaged.machines[0].id);
    damaged.execution.suspension_call_sites[0].target = target;
    damaged.execution.suspension_call_plans[0].target = target;
    assert_eq!(
        terminal_codec::first_unreviewed_row(&damaged, damaged.entry),
        Some((0, 121))
    );
    let mut damaged = module.clone();
    damaged.machines[0].declared_must_suspend = true;
    assert_eq!(
        terminal_codec::first_unreviewed_row(&damaged, damaged.entry),
        Some((0, 121))
    );
}

#[test]
fn an_immediate_return_with_the_flag_still_held_reaches_the_wait() {
    reject_deadlock(&suspending_call(""));
}

#[test]
fn a_nested_suspending_call_can_reestablish_the_blocking_value() {
    reject_deadlock(&suspending_call(
        "signal.word.store(0, Publish); suspends? reset(signal);",
    ));
}
