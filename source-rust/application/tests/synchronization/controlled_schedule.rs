//! Controlled-schedule native and Psi execution tests exercising ordered lock
//! acquisition, contention retries, release, wakeup, and reentry.

use super::program;

#[test]
fn ordered_two_lock_acquire_release_and_reentry_agree_in_psi_and_native() {
    let source = r#"
        data Flag { held: AtomicU32; }
        data Pair { first: Flag; second: Flag; }

        machine acquire(flag: @Flag) {
            let prior: u32 = flag.held.swap(1, ReceivePublish);
            transition prior == 1 {
                true -> acquire(flag),
                _ -> acquired()
            }
            machine acquired() {}
        }

        machine release(flag: @Flag) {
            flag.held.store(0, Publish);
        }

        machine enter_ordered(pair: @Pair) {
            acquire(@pair.first);
            acquire(@pair.second);
            release(@pair.second);
            release(@pair.first);
        }

        machine main() crashes Trap {
            let mutable pair: Pair;
            enter_ordered(@pair);
            enter_ordered(@pair);
            let first: u32 = pair.first.held.load(Receive);
            let second: u32 = pair.second.held.load(Receive);
            transition first == 0 && second == 0 {
                true -> done(),
                _ -> wrong()
            }
            machine done() {}
            machine wrong() { crash Trap; }
        }
    "#;
    program::assert_silent_return(source);

    // Negative twin: omitting release of the first lock deadlocks on reentry.
    let missing_release = source.replace("            release(@pair.first);\n", "");
    let (outcome, diagnostic) = program::invoke(&missing_release, &["--check"]);
    assert!(!outcome.status.success(), "{diagnostic}");
    assert!(
        diagnostic.contains("synchronization deadlock"),
        "{diagnostic}"
    );
}

#[test]
fn atomic_wait_registration_wakeup_and_reacquisition_agree_in_psi_and_native() {
    let source = r#"
        use {omega}/language/core/layout.omg;

        data WaitCell { state: AtomicU32; }

        machine try_claim(cell: @WaitCell) -> u32 {
            let attempt: |layout|::AtomicCompareExchangeOutcome<u32> =
                cell.state.compare_exchange(0, 1, ReceivePublish, Receive);
            transition attempt {
                |layout|::AtomicCompareExchangeOutcome::Exchanged -> claimed(),
                |layout|::AtomicCompareExchangeOutcome::Mismatched { observed } -> busy(observed)
            }
            machine claimed() -> u32 { 0 }
            machine busy(observed: u32) -> u32 { observed }
        }

        machine acquire(cell: @WaitCell) {
            let attempt: |layout|::AtomicCompareExchangeOutcome<u32> =
                cell.state.compare_exchange(0, 1, ReceivePublish, Receive);
            transition attempt {
                |layout|::AtomicCompareExchangeOutcome::Exchanged -> done(),
                |layout|::AtomicCompareExchangeOutcome::Mismatched { observed } -> acquire(cell)
            }
            machine done() {}
        }

        machine main() crashes Trap {
            let mutable cell: WaitCell;
            // Contended initial observation: cell is held (1), so try_claim observes 1.
            cell.state.store(1, Publish);
            let observed: u32 = try_claim(@cell);
            // Release wakes the waiting claimant; acquire then claims and transitions 0 -> 1.
            cell.state.store(0, Publish);
            acquire(@cell);
            let after_claim: u32 = cell.state.load(Receive);
            // Release again and verify reentry succeeds cleanly.
            cell.state.store(0, Publish);
            acquire(@cell);
            let after_reentry: u32 = cell.state.load(Receive);
            transition observed == 1 && after_claim == 1 && after_reentry == 1 {
                true -> ok(),
                _ -> wrong()
            }
            machine ok() {}
            machine wrong() { crash Trap; }
        }
    "#;
    program::assert_silent_return(source);

    // Negative twin: omitting the wakeup release before acquire must reject before execution.
    let no_wakeup = source.replace(
        "            // Release wakes the waiting claimant; acquire then claims and transitions 0 -> 1.\n            cell.state.store(0, Publish);\n",
        "",
    );
    let (outcome, diagnostic) = program::invoke(&no_wakeup, &["--check"]);
    assert!(!outcome.status.success(), "{diagnostic}");
    assert!(
        diagnostic.contains("synchronization deadlock"),
        "{diagnostic}"
    );
}
