#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use super::linear_component::verify;

const PROVIDER: &str = r#"
public boundary trait Protect {
    machine hold<'storage>(lock: @'storage |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64>) -> |synchronization|::Guard<'storage, u64> in |synchronization|::Guard::Held<u64>
        reaches |wait_wake|::WaitWake blocks? terminates? crashes? Trap crashes? Abort;
}
public Factory satisfies Protect {
    machine hold<'storage>(lock: @'storage |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64>) -> |synchronization|::Guard<'storage, u64> in |synchronization|::Guard::Held<u64>
        reaches |wait_wake|::WaitWake blocks? terminates? crashes? Trap crashes? Abort {
        blocks? |synchronization|::acquire::<u64>(lock)
    }
}
"#;

const CALLER: &str = r#"
    let outer: |synchronization|::Guard<'storage, u64> in |synchronization|::Guard::Held<u64> = blocks? |signals|::Protect::hold(first);
    let kept: |synchronization|::Guard<'storage, u64> in |synchronization|::Guard::Held<u64> = move outer;
    let inner: |synchronization|::Guard<'storage, u64> in |synchronization|::Guard::Held<u64> = blocks? |synchronization|::acquire::<u64>(second);
    |synchronization|::release::<u64>(move inner);
    |synchronization|::release::<u64>(move kept);"#;

#[test]
fn fused_guard_factory_returns_on_both_engines() {
    check_protocol("Fused");
}

#[test]
fn a_returned_guard_keeps_its_lock_identity_until_release() {
    check_protocol("Independent");
}

fn check_protocol(mode: &str) {
    let caller = CALLER;
    verify(mode, "Protect", "Factory", PROVIDER, caller, None);
    let same = caller.replace("acquire::<u64>(second)", "acquire::<u64>(first)");
    verify(
        mode,
        "Protect",
        "Factory",
        PROVIDER,
        &same,
        Some("deadlock"),
    );
    let release = "|synchronization|::release::<u64>(move kept);";
    let early = same
        .replace(release, "")
        .replace("let inner:", &format!("{release}\n    let inner:"));
    verify(mode, "Protect", "Factory", PROVIDER, &early, None);
}

#[test]
fn a_returned_lock_borrow_preserves_the_selected_input() {
    let provider = r#"
public data BorrowedLock<'storage> {
    selected: @'storage |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64>;
}
public boundary trait Loan {
    machine lend<'storage>(left: @'storage |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64>, right: @'storage |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64>) -> BorrowedLock<'storage> reaches none;
}
public Loans satisfies Loan {
    machine lend<'storage>(left: @'storage |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64>, right: @'storage |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64>) -> BorrowedLock<'storage> {
        BorrowedLock { selected: right }
    }
}
"#;
    let caller = r#"
    let borrowed: |signals|::BorrowedLock<'storage> = |signals|::Loan::lend(first, second);
    let outer: |synchronization|::Guard<'storage, u64> in |synchronization|::Guard::Held<u64> = blocks? |synchronization|::acquire::<u64>(first);
    let inner: |synchronization|::Guard<'storage, u64> in |synchronization|::Guard::Held<u64> = blocks? |synchronization|::acquire::<u64>(borrowed.selected);
    |synchronization|::release::<u64>(move inner);
    |synchronization|::release::<u64>(move outer);"#;
    let alias = provider.replace("selected: right", "selected: left");
    let release = "|synchronization|::release::<u64>(move outer);";
    let early = caller
        .replace(release, "")
        .replace("let inner:", &format!("{release}\n    let inner:"));
    for mode in ["Independent", "Fused"] {
        verify(mode, "Loan", "Loans", provider, caller, None);
        verify(mode, "Loan", "Loans", &alias, caller, Some("deadlock"));
        verify(mode, "Loan", "Loans", &alias, &early, None);
    }
}
