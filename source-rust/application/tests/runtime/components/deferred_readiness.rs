// We verify that `ProgressStart::Readiness` certifies only the remaining private
// wait after a parked suspension crossing and rejects unsafe alternatives
// without dispatching either guest.

use super::{components, project};
use psi_provider_selections::{
    PausedCall, ProgressScope, ProgressStart, invocation_progress_failure,
};
use std::{fs, path::Path};
use terminal_psi::TargetMachineCallable;
use terminal_semantics::synchronization::ProgressFailure;

#[test]
fn a_parked_call_certifies_only_the_remaining_private_wait() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/synchronization/run/independent_wait");
    let read = |path| fs::read_to_string(root.join(path)).unwrap();
    let scratch = project::stage(
        "deferred-private-wait",
        &[
            ("supplier/build.omg", &read("supplier/build.omg")),
            ("supplier/main.omg", &read("supplier/main.omg")),
            ("application/build.omg", &read("application/build.omg")),
        ],
    );
    let supplier = components::inspect(&scratch.path().join("supplier"), "wait_for_clear");
    let candidate = supplier
        .semantic_module()
        .interfaces
        .provider_candidates
        .iter()
        .find(|row| {
            supplier
                .semantic_module()
                .identities
                .text(row.provider_identity)
                .is_some_and(|text| components::is_provider(text, "ObservedWait"))
        })
        .unwrap();
    let app = scratch.path().join("application");
    let cases = [
        ("0", false, "", None),
        ("1", false, "", Some(ProgressFailure::Unproved)),
        ("0", true, "", Some(ProgressFailure::Unproved)),
        (
            "0",
            false,
            "Gate::observe(@signal);",
            Some(ProgressFailure::Unproved),
        ),
        (
            "0",
            false,
            "mutable other: |signals|::Signal; Gate::observe(@other);",
            None,
        ),
    ]
    .map(|(value, lends_at_park, lends_before, expected)| {
        let (params, args) = if lends_at_park {
            ("s: @|signals|::Signal", "@signal")
        } else {
            ("", "")
        };
        let source = format!(
            "use {{signals}}/main.omg as signals;
public boundary trait Gate {{
    machine ready({params}) reaches none suspends?;
    machine observe(s: @|signals|::Signal) reaches none;
}}
public machine work() reaches |signals|::Wait + Gate terminates? suspends? {{
    mutable signal: |signals|::Signal;
    signal.word.store({value}, Publish);
    {lends_before}
    suspends? Gate::ready({args});
    |signals|::Wait::until_clear(@signal);
}}
machine main() {{}}"
        );
        (source, expected, false)
    });
    // An entry replay still sees the held arm. Only the other arm can reach this park.
    let pruned = r"use {signals}/main.omg as signals;
public boundary trait Gate { machine ready() reaches none suspends?; }
public machine work(choose: bool) reaches |signals|::Wait + Gate terminates? suspends? {
    match choose {
        true -> {
            mutable signal: |signals|::Signal;
            signal.word.store(0, Publish);
            suspends? Gate::ready();
            |signals|::Wait::until_clear(@signal);
        },
        false -> {
            mutable signal: |signals|::Signal;
            signal.word.store(1, Publish);
            |signals|::Wait::until_clear(@signal);
        },
    }
}
machine main() {}";
    for (source, expected, pruned_held_arm) in
        cases.into_iter().chain([(pruned.to_owned(), None, true)])
    {
        project::write(&app, &[("main.omg", &source)]);
        let receiver = components::inspect(&app, "work");
        let module = receiver.semantic_module();
        let Some(TargetMachineCallable::Machine(entry)) = module.entry else {
            panic!("missing work entry")
        };
        let installed = components::admit(&receiver, &supplier, candidate);
        let (parked, boundary) = module
            .machine(entry)
            .unwrap()
            .blocks
            .iter()
            .find_map(|block| {
                block.operations.iter().find_map(|op| {
                    op.suspension_crossing?;
                    let TargetMachineCallable::Boundary(boundary) =
                        op.declared_invocation()?.callee
                    else {
                        return None;
                    };
                    Some((
                        PausedCall {
                            machine: entry,
                            block: block.id,
                            operation: op.id,
                        },
                        boundary,
                    ))
                })
            })
            .unwrap();
        if pruned_held_arm {
            assert_eq!(
                invocation_progress_failure(
                    receiver.view(),
                    ProgressStart::Entry(entry),
                    ProgressScope::Executable,
                    [&installed],
                    |_| None
                )
                .map(|failure| failure.cause),
                Some(ProgressFailure::Unproved),
            );
        }
        let validate = |parked, callers: &[PausedCall], boundary| {
            invocation_progress_failure(
                receiver.view(),
                ProgressStart::Readiness {
                    entry,
                    callers,
                    parked,
                    boundary,
                },
                ProgressScope::Executable,
                [&installed],
                |_| None,
            )
            .map(|f| f.cause)
        };
        assert_eq!(validate(parked, &[], boundary), expected, "{source}");
        assert_eq!(
            validate(parked, &[parked], boundary),
            Some(ProgressFailure::UnprovedContinuation)
        );
        assert_eq!(
            validate(parked, &[], installed.receiving_boundary()),
            Some(ProgressFailure::UnprovedContinuation)
        );
    }
}
