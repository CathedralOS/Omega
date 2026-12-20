#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use super::linear_component::verify;

const FALLIBLE_PROVIDER: &str = r#"
use {omega}/language/core/concurrency/synchronization.omg;
use {omega}/language/core/concurrency/wait_wake.omg;

public boundary trait Respond {
    machine run<'storage>(
        request: |synchronization|::Await<'storage, u64> in |synchronization|::Await::Waiting<u64>,
        reply: |synchronization|::Obligation<'storage, u64> in |synchronization|::Obligation::Pending<u64>
    )
        reaches |wait_wake|::WaitWake blocks? terminates? crashes? Trap crashes? Abort;
}
public Answer satisfies Respond {
    machine run<'storage>(
        request: |synchronization|::Await<'storage, u64> in |synchronization|::Await::Waiting<u64>,
        reply: |synchronization|::Obligation<'storage, u64> in |synchronization|::Obligation::Pending<u64>
    )
        reaches |wait_wake|::WaitWake blocks? terminates? crashes? Trap crashes? Abort {
        let value: u64 = blocks? |synchronization|::wait::<u64>(move request);
        |synchronization|::fulfill::<u64>(move reply, value +% 1u64);
    }
}
"#;

const FALLIBLE_CALLER: &str = r#"
    mutable response_slot: |synchronization|::Slot<u64>;
    let request: |synchronization|::Completion<'storage, u64> = |synchronization|::oneshot::<u64>(slot);
    let response: |synchronization|::Completion<u64> = |synchronization|::oneshot::<u64>(@mutable response_slot);
    |synchronization|::fulfill::<u64>(move request.obligation, 41u64);
    blocks? |signals|::Respond::run(move request.awaiter, move response.obligation);
    let result: u64 = blocks? |synchronization|::wait::<u64>(move response.awaiter);
    transition result == 42u64 { true -> {}, false -> { crash Trap; } }"#;

// The boundary advertises a recoverable trap while taking ownership of
// the reply obligation. The caller cannot rely on a particular implementation.
#[test]
fn fallible_reply_provider_cannot_take_an_outstanding_obligation() {
    for mode in ["Independent", "Fused"] {
        verify(
            mode,
            "Respond",
            "Answer",
            FALLIBLE_PROVIDER,
            FALLIBLE_CALLER,
            Some("recoverable crash"),
        );
    }
}

// Keep both halves of the handoff in checked Omega. The selected provider
// computes the response under a crash-free contract while the debt is live.
const PROVIDER: &str = r#"
public boundary trait Respond {
    machine answer(request: u64) -> u64 reaches none;
}
public Answer satisfies Respond {
    machine answer(request: u64) -> u64 { request +% 1u64 }
}
"#;
const CALLER: &str = r#"
    mutable response_slot: |synchronization|::Slot<u64>;
    let request: |synchronization|::Completion<'storage, u64> = |synchronization|::oneshot::<u64>(slot);
    let response: |synchronization|::Completion<u64> = |synchronization|::oneshot::<u64>(@mutable response_slot);
    |synchronization|::fulfill::<u64>(move request.obligation, 41u64);
    blocks? run(move request.awaiter, move response.obligation);
    let result: u64 = blocks? |synchronization|::wait::<u64>(move response.awaiter);
    transition result == 42u64 { true -> {}, false -> { crash Trap; } }
    machine run<'handoff>(
        request: |synchronization|::Await<'handoff, u64> in |synchronization|::Await::Waiting<u64>,
        reply: |synchronization|::Obligation<'handoff, u64> in |synchronization|::Obligation::Pending<u64>
    )
        reaches |wait_wake|::WaitWake + |signals|::Respond blocks? terminates? crashes? Trap crashes? Abort {
        let value: u64 = blocks? |synchronization|::wait::<u64>(move request);
        |synchronization|::fulfill::<u64>(move reply, |signals|::Respond::answer(value));
    }"#;

#[test]
fn fused_request_reply_returns_on_both_engines() {
    verify("Fused", "Respond", "Answer", PROVIDER, CALLER, None);
}

#[test]
fn independent_request_reply_returns_on_both_engines() {
    verify("Independent", "Respond", "Answer", PROVIDER, CALLER, None);
}

#[test]
fn request_and_reply_require_the_request_before_the_blocking_handoff() {
    let caller = CALLER;
    let publish = "|synchronization|::fulfill::<u64>(move request.obligation, 41u64);";
    let late = caller
        .replace(publish, "")
        .replace("let result:", &format!("{publish}\n    let result:"));
    for mode in ["Fused", "Independent"] {
        verify(mode, "Respond", "Answer", PROVIDER, &late, Some("deadlock"));
        verify(
            mode,
            "Respond",
            "Answer",
            PROVIDER,
            &caller.replace(publish, ""),
            Some("component disposition needs an established active case"),
        );
    }
}
