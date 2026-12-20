#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use super::linear_component::verify;

const PROVIDER: &str = r#"
public boundary trait Protect {
    machine pair<'storage>(first: @'storage |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64>, second: @'storage |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64>)
        reaches |wait_wake|::WaitWake blocks? terminates? crashes? Trap crashes? Abort;
}
public GuardedPair satisfies Protect {
    machine pair<'storage>(first: @'storage |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64>, second: @'storage |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64>)
        reaches |wait_wake|::WaitWake blocks? terminates? crashes? Trap crashes? Abort {
        let outer: |synchronization|::Guard<'storage, u64> in |synchronization|::Guard::Held<u64> = blocks? |synchronization|::acquire::<u64>(first);
        let inner: |synchronization|::Guard<'storage, u64> in |synchronization|::Guard::Held<u64> = blocks? |synchronization|::acquire::<u64>(second);
        |synchronization|::release::<u64>(move inner);
        |synchronization|::release::<u64>(move outer);
    }
}
"#;

const CALLER: &str = "blocks? |signals|::Protect::pair(first, second);";

#[test]
fn fused_guard_order_returns_on_both_engines() {
    super::linear_component::verify_fused("Protect", "GuardedPair", PROVIDER, CALLER);
}

#[test]
fn independent_guards_use_the_callers_resource_identity() {
    let caller = CALLER;
    verify("Protect", "GuardedPair", PROVIDER, caller, None);
    let alias = caller.replace("first, second", "first, first");
    verify("Protect", "GuardedPair", PROVIDER, &alias, Some("deadlock"));
    let release = "|synchronization|::release::<u64>(move outer);";
    let early = PROVIDER
        .replace(release, "")
        .replace("let inner:", &format!("{release}\n        let inner:"));
    verify("Protect", "GuardedPair", &early, &alias, None);
}
