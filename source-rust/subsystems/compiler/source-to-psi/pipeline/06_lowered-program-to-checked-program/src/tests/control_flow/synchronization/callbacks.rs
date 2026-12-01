use super::{execute_unit, reject_deadlock};

// The callback is a runtime machine value. Either handler has the same checked
// signature; the selected descriptor determines which lock its body reacquires.
const SYNCHRONOUS_HANDLER: &str = r"
data Lock { word: AtomicU32; }
data Locks { primary: Lock; auxiliary: Lock; }
data Handler = machine(locks: @Locks) reaches none terminates?;

machine acquire(lock: @Lock) terminates? {
    let previous: u32 = lock.word.swap(1, ReceivePublish);
    transition previous == 1 {
        true -> acquire(lock),
        _ -> done()
    }
    machine done() {}
}

machine primary_handler(locks: @Locks) terminates? {
    acquire(@locks.primary);
    locks.primary.word.store(0, Publish);
}

machine auxiliary_handler(locks: @Locks) terminates? {
    acquire(@locks.auxiliary);
    locks.auxiliary.word.store(0, Publish);
}

machine service(handler: Handler, locks: @Locks) terminates? {
    acquire(@locks.primary);
    handler(locks);
    locks.primary.word.store(0, Publish);
}

machine build_entry() terminates? {
    let mutable locks: Locks;
    locks.primary.word.store(0, Publish);
    locks.auxiliary.word.store(0, Publish);
    let handler: Handler = auxiliary_handler;
    service(handler, @locks);
}
";

#[test]
fn a_synchronous_callback_can_acquire_an_independent_lock() {
    execute_unit(SYNCHRONOUS_HANDLER);
}

#[test]
fn a_callback_waiting_for_its_callers_held_lock_deadlocks() {
    let reentry = SYNCHRONOUS_HANDLER.replace("= auxiliary_handler;", "= primary_handler;");
    reject_deadlock(&reentry);
}

#[test]
fn a_callback_can_reacquire_the_lock_its_caller_already_released() {
    let released = SYNCHRONOUS_HANDLER
        .replace("= auxiliary_handler;", "= primary_handler;")
        .replace(
            "handler(locks);\n    locks.primary.word.store(0, Publish);",
            "locks.primary.word.store(0, Publish);\n    handler(locks);",
        );
    execute_unit(&released);
}

#[test]
fn two_invocations_of_one_service_keep_their_individual_callback_selections() {
    let reentered = SYNCHRONOUS_HANDLER.replace(
        "service(handler, @locks);",
        "service(handler, @locks);\n    let next: Handler = primary_handler;\n    service(next, @locks);",
    );
    reject_deadlock(&reentered);

    let read_only = reentered.replace(
        "acquire(@locks.primary);\n    locks.primary.word.store(0, Publish);",
        "let observed: u32 = locks.primary.word.load(Receive);",
    );
    execute_unit(&read_only);
}

fn runtime_choice() -> String {
    let source = SYNCHRONOUS_HANDLER
        .replace("machine build_entry()", "machine build_entry(input: u32)")
        .replace("= auxiliary_handler;", "= choose(input);");
    format!(
        "{source}
        machine choose(input: u32) -> Handler terminates? {{
            transition input == 0 {{ true -> first(), _ -> second() }}
            machine first() -> Handler terminates? {{ primary_handler }}
            machine second() -> Handler terminates? {{ auxiliary_handler }}
        }}"
    )
}

#[test]
fn a_runtime_callback_choice_checks_each_handler_on_the_callers_locks() {
    let source = runtime_choice();
    super::expect_unproved_progress_at(&source, "acquire");
    let released = source.replace(
        "handler(locks);\n    locks.primary.word.store(0, Publish);",
        "locks.primary.word.store(0, Publish);\n    handler(locks);",
    );
    for input in [0, 1] {
        super::execute_with_input(&released, input);
    }
}

#[test]
fn a_wait_after_dispatch_accounts_for_writes_by_every_selected_handler() {
    let source = runtime_choice()
        .replace(
            "acquire(@locks.primary);\n    locks.primary.word.store(0, Publish);",
            "locks.primary.word.store(0, Publish);",
        )
        .replace(
            "acquire(@locks.auxiliary);",
            "locks.primary.word.store(0, Publish);",
        )
        .replace(
            "handler(locks);",
            "handler(locks);\n    acquire(@locks.primary);",
        );
    for input in [0, 1] {
        super::execute_with_input(&source, input);
    }
    let retains_primary = source.replace(
        "locks.primary.word.store(0, Publish);\n    locks.auxiliary.word.store(0, Publish);",
        "locks.auxiliary.word.store(0, Publish);",
    );
    super::expect_unproved_progress_at(&retains_primary, "acquire");
}

#[test]
fn an_unknown_callback_cannot_discharge_a_later_local_wait() {
    let (service, _) = SYNCHRONOUS_HANDLER
        .split_once("machine build_entry")
        .unwrap();
    let source = format!(
        "{service}
        machine build_entry(handler: Handler) terminates? {{
            let mutable locks: Locks;
            locks.primary.word.store(1, Publish);
            handler(@locks);
            acquire(@locks.primary);
        }}"
    );
    super::expect_unproved_progress_at(&source, "acquire");
}
