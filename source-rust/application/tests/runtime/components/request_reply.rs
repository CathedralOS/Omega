#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use super::linear_component::verify;

const PROVIDER: &str = r#"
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

const CALLER: &str = r#"
    mutable response_slot: |synchronization|::Slot<u64>;
    let request: |synchronization|::Completion<'storage, u64> = |synchronization|::oneshot::<u64>(slot);
    let response: |synchronization|::Completion<u64> = |synchronization|::oneshot::<u64>(@mutable response_slot);
    |synchronization|::fulfill::<u64>(move request.obligation, 41u64);
    blocks? |signals|::Respond::run(move request.awaiter, move response.obligation);
    let result: u64 = blocks? |synchronization|::wait::<u64>(move response.awaiter);
    transition result == 42u64 { true -> {}, false -> { crash Trap; } }"#;

#[test]
fn fused_request_reply_returns_on_both_engines() {
    check_protocol("Fused");
}

#[test]
fn request_and_reply_require_the_request_before_the_blocking_handoff() {
    check_protocol("Independent");
}

fn check_protocol(mode: &str) {
    let caller = CALLER;
    verify(mode, "Respond", "Answer", PROVIDER, caller, None);
    let publish = "|synchronization|::fulfill::<u64>(move request.obligation, 41u64);";
    let late = caller
        .replace(publish, "")
        .replace("let result:", &format!("{publish}\n    let result:"));
    verify(mode, "Respond", "Answer", PROVIDER, &late, Some("deadlock"));
    verify(
        mode,
        "Respond",
        "Answer",
        PROVIDER,
        &caller.replace(publish, ""),
        Some("linear value is still held"),
    );
}
