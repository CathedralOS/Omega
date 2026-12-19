// Synchronization tests verifying that owned lock guards release their exact
// lock on ordinary cleanup and fail deadlock checking when release is omitted,
// premature, or targets a different flag.

use super::program;

const GUARD: &str =
    include_str!("../../../../../tests/fixtures/synchronization/run/owned_guard/main.omg");

fn assert_deadlock(source: &str) {
    let (result, diagnostic) = program::invoke(source, &["--check"]);
    assert!(!result.status.success(), "{diagnostic}");
    assert!(
        diagnostic.contains("synchronization deadlock"),
        "{diagnostic}"
    );
}

#[test]
fn returning_from_the_guard_owner_releases_its_lock() {
    program::assert_silent_return(GUARD);
}

#[test]
fn leaving_the_flag_set_in_cleanup_blocks_the_next_acquisition() {
    let source = GUARD.replace(
        "flag.held.store(0, Publish);",
        "flag.held.store(1, Publish);",
    );
    assert_deadlock(&source);
}

#[test]
fn reacquisition_inside_the_guard_scope_precedes_cleanup() {
    let source = GUARD
        .replace(
            "= lock(flag);",
            "= lock(flag);\n    acquire(guard.flag);\n    unlock(move guard);",
        )
        .replace("use_once(@flag);\n    acquire(@flag);", "use_once(@flag);");
    assert_deadlock(&source);
}

#[test]
fn cleaning_up_another_lock_does_not_release_the_held_flag() {
    let declarations = GUARD.split_once("machine main()").unwrap().0;
    let source = format!(
        "{declarations}
        machine protect_other<'storage>(held: @'storage Flag, other: @'storage Flag) terminates? {{
            acquire(held);
            let guard: Guard<'storage> = Guard {{ flag: other }};
        }}
        machine main() terminates? {{
            mutable held: Flag;
            mutable other: Flag;
            protect_other(@held, @other);
            acquire(@held);
        }}"
    );
    assert_deadlock(&source);
}

#[test]
fn unread_guards_hold_locks_until_reverse_order_scope_exit() {
    let source =
        include_str!("../../../../../tests/fixtures/synchronization/run/lexical_guard/main.omg");
    program::assert_silent_return(source);
    assert_deadlock(&source.replace("expect(first.held.load(Receive), 1);", "acquire(first);"));
}

fn assert_strict_order(consistent: &str, inverted: &str) {
    let (result, diagnostic) = program::invoke(consistent, &["--check"]);
    assert!(result.status.success(), "{diagnostic}");
    let (result, diagnostic) = program::invoke(inverted, &["--check"]);
    assert!(!result.status.success(), "{diagnostic}");
    assert!(
        diagnostic.contains("lock acquisition order forms a cycle"),
        "{diagnostic}"
    );
}

#[test]
fn machine_lock_order_follows_actual_arguments() {
    let inverted = include_str!(
        "../../../../../tests/fixtures/synchronization/reject/machine_lock_order/main.omg"
    );
    let consistent = inverted.replace("reverse(@first, @second)", "reverse(@second, @first)");
    assert_strict_order(&consistent, inverted);
}

#[test]
fn prepared_workers_share_one_lock_order() {
    let inverted = include_str!(
        "../../../../../tests/fixtures/synchronization/reject/activation_lock_order/main.omg"
    );
    let consistent = inverted.replace("u8, worker_ba", "u8, worker_ab");
    assert_strict_order(&consistent, inverted);
}
