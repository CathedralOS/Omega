//! First-floor exclusive lock-order summaries, cycle detection, and polynomial
//! branching behavior on compiled Omega programs.

use super::super::build_purpose::judge_build_published;
use super::reject_deadlock;
use crate::RouteVerdict;
use terminal_semantics::synchronization::{
    LockResource, ProgressFailure, check_concurrent_lock_order, lock_order_summary,
};

const LOCK_PAIR: &str = r#"
data Lock { word: AtomicU32; }

machine acquire(lock: @Lock) {
    let previous: u32 = lock.word.swap(1, ReceivePublish);
    transition previous == 1 {
        true -> acquire(lock),
        _ -> done()
    }
    machine done() {}
}

machine release(lock: @Lock) {
    lock.word.store(0, Publish);
}

machine ab(first: @Lock, second: @Lock) {
    acquire(first);
    acquire(second);
    release(second);
    release(first);
}

machine ba(first: @Lock, second: @Lock) {
    acquire(second);
    acquire(first);
    release(first);
    release(second);
}

machine build_entry() {
    let mutable a: Lock;
    let mutable b: Lock;
    ab(@a, @b);
    ba(@a, @b);
}
"#;

fn find_machine(
    module: &terminal_psi::TerminalModule,
    name: &str,
) -> semantic_vocabulary::MachineId {
    let matches_name = |text: &str| {
        text == name
            || text.ends_with(&format!("::{name}"))
            || text.contains(&format!("::{name}\\)"))
            || text.contains(&format!("::{name}<"))
            || text.contains(&format!("::{name}("))
    };
    module
        .machines
        .iter()
        .find(|m| {
            m.declaration
                .as_ref()
                .and_then(|d| module.identities.text(d.callable))
                .is_some_and(matches_name)
        })
        .map(|m| m.id)
        .unwrap_or_else(|| {
            let names: Vec<_> = module
                .machines
                .iter()
                .map(|m| {
                    (
                        m.id,
                        m.declaration
                            .as_ref()
                            .and_then(|d| module.identities.text(d.callable)),
                    )
                })
                .collect();
            panic!("machine `{name}` not found in module; available: {names:?}")
        })
}

#[test]
fn lock_order_summaries_compose_across_concurrent_participants_and_aliases() {
    let RouteVerdict::Accepted(accepted) = judge_build_published(
        LOCK_PAIR,
        &[],
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap() else {
        panic!("sequential private LOCK_PAIR should be accepted");
    };
    let publication = accepted.publish().unwrap();
    let module = publication.artifact.semantic_module();

    let ab_id = find_machine(module, "ab");
    let ba_id = find_machine(module, "ba");

    let ab_summary = lock_order_summary(module, ab_id, |_| None).expect("ab summary");
    let ba_summary = lock_order_summary(module, ba_id, |_| None).expect("ba summary");

    assert_eq!(ab_summary.constraints.len(), 1, "{ab_summary:?}");
    assert_eq!(ab_summary.constraints[0].before.parameter, 0);
    assert_eq!(ab_summary.constraints[0].after.parameter, 1);

    assert_eq!(ba_summary.constraints.len(), 1, "{ba_summary:?}");
    assert_eq!(ba_summary.constraints[0].before.parameter, 1);
    assert_eq!(ba_summary.constraints[0].after.parameter, 0);

    let first = Some(LockResource::local(0, Vec::new()));
    let second = Some(LockResource::local(1, Vec::new()));

    // Same lock order (both acquire first before second): acyclic.
    assert_eq!(
        check_concurrent_lock_order(&[
            (&ab_summary, &[first.clone(), second.clone()]),
            (&ba_summary, &[second.clone(), first.clone()]),
        ]),
        None
    );

    // Opposite lock order (ab takes first < second, ba takes second < first): cycle.
    let cycle = check_concurrent_lock_order(&[
        (&ab_summary, &[first.clone(), second.clone()]),
        (&ba_summary, &[first.clone(), second]),
    ])
    .expect("expected AB-BA lock-order cycle");
    assert_eq!(cycle.cause, ProgressFailure::LockOrderCycle);

    // Aliased arguments (ab takes first < first): self-reacquisition deadlock.
    let aliased = check_concurrent_lock_order(&[(&ab_summary, &[first.clone(), first])])
        .expect("expected alias deadlock");
    assert_eq!(aliased.cause, ProgressFailure::Deadlock);
}

#[test]
fn polynomial_branching_detects_held_lock_reacquisition_without_path_explosion() {
    // 16 sequential independent branches produce 2^16 = 65,536 paths.
    // Union-join lock-order dataflow handles this in polynomial time.
    let mut branches = String::new();
    for i in 0..16 {
        branches.push_str(&format!("    branch_{i}(bit, @aux);\n"));
    }
    let mut helpers = String::new();
    for i in 0..16 {
        helpers.push_str(&format!(
            "machine branch_{i}(bit: bool, aux: @Lock) {{
                transition bit {{
                    true -> take_{i}(aux),
                    false -> skip_{i}()
                }}
                machine take_{i}(aux: @Lock) {{ acquire(aux); release(aux); }}
                machine skip_{i}() {{}}
            }}\n"
        ));
    }
    let source = format!(
        r#"
data Lock {{ word: AtomicU32; }}
machine acquire(lock: @Lock) {{
    let previous: u32 = lock.word.swap(1, ReceivePublish);
    transition previous == 1 {{
        true -> acquire(lock),
        _ -> done()
    }}
    machine done() {{}}
}}
machine release(lock: @Lock) {{
    lock.word.store(0, Publish);
}}
{helpers}
machine build_entry(bit: bool) {{
    let mutable primary: Lock;
    let mutable aux: Lock;
    acquire(@primary);
{branches}    acquire(@primary);
    release(@primary);
}}
"#
    );
    reject_deadlock(&source);
}

#[test]
fn owned_guard_cleanup_releases_exact_lock_in_lock_order_summary() {
    let source = r#"
data Lock { word: AtomicU32; }
data Guard<'s> dropped by unlock { lock: @'s Lock; }

machine acquire(lock: @Lock) {
    let previous: u32 = lock.word.swap(1, ReceivePublish);
    transition previous == 1 {
        true -> acquire(lock),
        _ -> done()
    }
    machine done() {}
}

machine unlock<'s>(guard: Guard<'s>) {
    let { lock } = move guard;
    lock.word.store(0, Publish);
}

machine lock_guard<'s>(lock: @'s Lock) -> Guard<'s> {
    acquire(lock);
    Guard { lock: lock }
}

machine nested<'s>(first: @'s Lock, second: @'s Lock) {
    let outer: Guard<'s> = lock_guard(first);
    let inner: Guard<'s> = lock_guard(second);
    let retained: Guard<'s> = move outer;
}

machine sequential<'s>(first: @'s Lock, second: @'s Lock) {
    let outer: Guard<'s> = lock_guard(first);
    let inner: Guard<'s> = lock_guard(second);
}

machine build_entry() {
    let mutable a: Lock;
    let mutable b: Lock;
    nested(@a, @b);
    sequential(@a, @b);
}
"#;
    let verdict =
        judge_build_published(source, &[], terminal_codec::TerminalPublication::Portable).unwrap();
    let RouteVerdict::Accepted(accepted) = verdict else {
        panic!("valid guard program should be accepted: {verdict:?}");
    };
    let publication = accepted.publish().unwrap();
    let module = publication.artifact.semantic_module();

    let nested = lock_order_summary(module, find_machine(module, "nested"), |_| None)
        .expect("nested summary");
    assert_eq!(nested.constraints.len(), 1, "{nested:?}");
    assert_eq!(nested.constraints[0].before.parameter, 0);
    assert_eq!(nested.constraints[0].after.parameter, 1);

    let sequential = lock_order_summary(module, find_machine(module, "sequential"), |_| None)
        .expect("sequential summary");
    assert!(
        sequential.constraints.is_empty(),
        "released guard must not constrain later lock: {sequential:?}"
    );
}
