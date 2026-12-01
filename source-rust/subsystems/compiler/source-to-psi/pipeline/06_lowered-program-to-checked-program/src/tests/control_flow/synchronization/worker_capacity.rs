//! Two parents have queued their children. Only the dispatcher can assign a
//! slot to a child and publish its completion for the waiting parent.
use super::{execute_with_input, expect_unproved_progress_at, reject_deadlock};

const POOL: &str =
    include_str!("../../../../tests/fixtures/synchronization/positive/queued_children/main.omg");
const YIELD_SLOT: &str = "pool.second.held.store(0, Publish);";

#[test]
fn queued_children_need_a_slot_that_their_waiting_parents_release() {
    let held = POOL.replace(YIELD_SLOT, "");
    assert_ne!(held, POOL);
    reject_deadlock(&held.replace("reverse != 0", "false"));
    for reverse in [0, 1] {
        execute_with_input(POOL, reverse);
    }
}

#[test]
fn dispatch_must_complete_the_child_that_the_parent_waits_for() {
    let missing_completion = POOL.replace("job.complete.store(1, Publish);", "");
    assert_ne!(missing_completion, POOL);
    reject_deadlock(&missing_completion.replace("reverse != 0", "true"));
}

#[test]
fn a_runtime_choice_to_keep_the_slot_needs_a_progress_proof() {
    let source = POOL
        .replace(YIELD_SLOT, "pool.second.held.store(reverse, Publish);")
        .replace("reverse != 0", "false");
    expect_unproved_progress_at(&source, "load");
}

#[test]
fn a_pool_shared_with_the_caller_needs_evidence_of_a_runnable_worker() {
    let (dispatch, _) = POOL.split_once("machine build_entry(").unwrap();
    let source = format!(
        "{dispatch} machine build_entry(pool: @Pool) terminates? {{
            let mutable child: Job;
            child.queued.store(1, Publish);
            run_queued(pool, @child);
        }}"
    );
    super::requires_an_external_enabler(&source, "load");
}

#[test]
fn a_parent_can_help_its_queued_child_using_its_own_slot() {
    let source = POOL
        .replace(YIELD_SLOT, "")
        .replace(
            "true -> run_queued(pool, job),",
            "true -> help(pool, job, queued),",
        )
        .replace(
            "    machine dispatch(",
            "    machine help(pool: @Pool, job: @Job, queued: u32) terminates? {
            transition queued == 1 { true -> complete_job(job), false -> run_queued(pool, job) }
        }
        machine dispatch(",
        );
    for reverse in [0, 1] {
        execute_with_input(&source, reverse);
    }
}
