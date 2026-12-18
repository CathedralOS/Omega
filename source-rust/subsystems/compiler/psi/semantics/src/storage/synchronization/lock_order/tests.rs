// Unit and randomized differential tests for lock-order cycle detection,
// record-field joins, interrupt preemption, and lock-signal protocol soundness.

use super::*;

fn id(n: u64) -> (MachineId, OperationId) {
    (MachineId::new(n).unwrap(), OperationId::new(n).unwrap())
}

fn lock(n: usize) -> LockResource {
    LockResource::local(n, Vec::new())
}

fn edge(a: usize, b: usize, witness: u64) -> LockOrderEdge<LockResource> {
    let (machine, operation) = id(witness);
    LockOrderEdge {
        before: lock(a),
        after: lock(b),
        machine,
        operation,
    }
}

#[test]
fn acyclic_lock_order_passes_and_cycles_are_classified() {
    // Linear chain 0 < 1 < 2 < 3 is acyclic.
    let chain = vec![edge(0, 1, 1), edge(1, 2, 2), edge(2, 3, 3)];
    assert_eq!(find_cycle(&chain), None);

    // AB-BA 2-cycle reports LockOrderCycle.
    let ab_ba = vec![edge(0, 1, 1), edge(1, 0, 2)];
    let failure = find_cycle(&ab_ba).expect("expected cycle");
    assert_eq!(failure.cause, ProgressFailure::LockOrderCycle);

    // 3-cycle 0 < 1 < 2 < 0 reports LockOrderCycle.
    let three_cycle = vec![edge(0, 1, 1), edge(1, 2, 2), edge(2, 0, 3)];
    let failure = find_cycle(&three_cycle).expect("expected 3-cycle");
    assert_eq!(failure.cause, ProgressFailure::LockOrderCycle);

    // Self-loop 0 < 0 reports Deadlock.
    let self_loop = vec![edge(0, 1, 1), edge(1, 1, 2)];
    let failure = find_cycle(&self_loop).expect("expected self-loop deadlock");
    assert_eq!(failure.cause, ProgressFailure::Deadlock);
}

#[test]
fn helper_order_resolves_the_locks_stored_in_a_record() {
    let (machine, operation) = id(1);
    let place = PlaceId::new(1).unwrap();
    let field = |n| StructuralPathSegment::Field(terminal_psi::TerminalIdentityIndex(n));
    let subject = |n| LockSubject {
        parameter: 0,
        path: vec![field(n), StructuralPathSegment::Referent],
    };
    let template = LockOrderSummary {
        constraints: vec![LockOrderEdge {
            before: subject(1),
            after: subject(2),
            machine,
            operation,
        }],
        ..LockOrderSummary::default()
    };
    let mut places = Facts::default();
    places.insert(
        place,
        LockBinding::Record {
            fields: vec![
                (vec![field(1)], LockTargets::One(lock(4))),
                (vec![field(2)], LockTargets::One(lock(5))),
            ],
            guard: None,
        },
    );
    let mut constraints = Vec::new();
    let apply = |places: &Facts<PlaceId, LockBinding>, constraints: &mut Vec<_>| {
        apply_callee_summary(
            &template,
            &[StructuralArgument::whole(
                place,
                terminal_psi::StructuralAccess::Owned,
            )],
            places,
            machine,
            operation,
            &mut Vec::new(),
            &mut Vec::new(),
            &mut MaskState::MayUnmasked,
            &mut false,
            &mut Vec::new(),
            constraints,
            &mut Vec::new(),
            &mut Vec::new(),
        )
    };
    apply(&places, &mut constraints).unwrap();
    assert_eq!(constraints, vec![edge(4, 5, 1)]);

    // A helper called after a join contributes both possible orders.
    let alternatives = LockTargets::Several(vec![lock(5), lock(6)]);
    places.insert(
        place,
        LockBinding::Record {
            fields: vec![
                (vec![field(1)], LockTargets::One(lock(4))),
                (vec![field(2)], alternatives),
            ],
            guard: None,
        },
    );
    constraints.clear();
    apply(&places, &mut constraints).unwrap();
    assert_eq!(constraints, vec![edge(4, 5, 1), edge(4, 6, 1)]);
    // A known first field cannot stand in for a missing second field.
    places.insert(
        place,
        LockBinding::Record {
            fields: vec![(vec![field(1)], LockTargets::One(lock(4)))],
            guard: None,
        },
    );
    assert_eq!(
        apply(&places, &mut Vec::new()),
        Err(PrivateWaitFailure {
            machine,
            operation,
            cause: ProgressFailure::Unproved,
        })
    );
}

#[test]
fn concurrent_composition_detects_cross_participant_inversion_and_aliasing() {
    let (m1, o1) = id(1);
    let (m2, o2) = id(2);
    let worker_ab = LockOrderSummary {
        acquires: vec![
            LockSubject {
                parameter: 0,
                path: vec![],
            },
            LockSubject {
                parameter: 1,
                path: vec![],
            },
        ],
        constraints: vec![LockOrderEdge {
            before: LockSubject {
                parameter: 0,
                path: vec![],
            },
            after: LockSubject {
                parameter: 1,
                path: vec![],
            },
            machine: m1,
            operation: o1,
        }],
        ..LockOrderSummary::default()
    };
    let worker_ba = LockOrderSummary {
        acquires: vec![
            LockSubject {
                parameter: 0,
                path: vec![],
            },
            LockSubject {
                parameter: 1,
                path: vec![],
            },
        ],
        constraints: vec![LockOrderEdge {
            before: LockSubject {
                parameter: 1,
                path: vec![],
            },
            after: LockSubject {
                parameter: 0,
                path: vec![],
            },
            machine: m2,
            operation: o2,
        }],
        ..LockOrderSummary::default()
    };

    // Consistent order: worker_ab(A, B) + worker_ba(B, A) -> both A < B -> passes.
    assert_eq!(
        check_concurrent_lock_order(&[
            (&worker_ab, &[Some(lock(0)), Some(lock(1))]),
            (&worker_ba, &[Some(lock(1)), Some(lock(0))]),
        ]),
        None
    );

    // Interpreting this order needs both lock identities, in either position.
    for actuals in [[None, Some(lock(1))], [Some(lock(0)), None]] {
        let failure = check_concurrent_lock_order(&[(&worker_ab, &actuals)])
            .expect("a missing lock identity leaves its ordering obligation unresolved");
        assert_eq!(failure.cause, ProgressFailure::Unproved);
        assert_eq!((failure.machine, failure.operation), (m1, o1));
    }

    // Inverted order: worker_ab(A, B) + worker_ba(A, B) -> A < B and B < A -> LockOrderCycle.
    let inverted = check_concurrent_lock_order(&[
        (&worker_ab, &[Some(lock(0)), Some(lock(1))]),
        (&worker_ba, &[Some(lock(0)), Some(lock(1))]),
    ])
    .expect("expected lock-order cycle");
    assert_eq!(inverted.cause, ProgressFailure::LockOrderCycle);

    // Aliased arguments: worker_ab(A, A) -> A < A -> Deadlock.
    let aliased = check_concurrent_lock_order(&[(&worker_ab, &[Some(lock(0)), Some(lock(0))])])
        .expect("expected alias self-deadlock");
    assert_eq!(aliased.cause, ProgressFailure::Deadlock);
}

#[test]
fn interrupt_preemption_rejects_unmasked_shared_lock_and_accepts_masked_lock() {
    let (m1, o1) = id(1);
    let (m2, o2) = id(2);
    let lock_a = LockSubject {
        parameter: 0,
        path: vec![StructuralPathSegment::FixedIndex(0)],
    };
    let lock_b = LockSubject {
        parameter: 0,
        path: vec![StructuralPathSegment::FixedIndex(1)],
    };

    let handler = LockOrderSummary {
        acquires: vec![lock_a.clone()],
        ..LockOrderSummary::default()
    };

    // Masked work holds lock_a only while masked -> safe against handler preemption.
    let masked_work = LockOrderSummary {
        acquires: vec![lock_a.clone()],
        held_while_unmasked: Vec::new(),
        ..LockOrderSummary::default()
    };
    assert_eq!(check_interrupt_preemption(&masked_work, &[&handler]), None);

    // Unmasked work holds lock_a while interrupts may fire -> single-CPU preemption deadlock.
    let unmasked_work = LockOrderSummary {
        acquires: vec![lock_a.clone()],
        held_while_unmasked: vec![(lock_a.clone(), m1, o1)],
        enables_interrupts: true,
        ..LockOrderSummary::default()
    };
    let deadlock = check_interrupt_preemption(&unmasked_work, &[&handler])
        .expect("expected preemption deadlock");
    assert_eq!(deadlock.cause, ProgressFailure::Deadlock);

    // Cross-context cycle: work has B < A and holds A unmasked, handler acquires B -> A < B < A.
    let cross_work = LockOrderSummary {
        acquires: vec![lock_b.clone(), lock_a.clone()],
        constraints: vec![LockOrderEdge {
            before: lock_b.clone(),
            after: lock_a.clone(),
            machine: m1,
            operation: o1,
        }],
        held_while_unmasked: vec![(lock_a.clone(), m1, o1)],
        enables_interrupts: true,
        ..LockOrderSummary::default()
    };
    let handler_b = LockOrderSummary {
        acquires: vec![lock_b],
        constraints: vec![],
        ..LockOrderSummary::default()
    };
    let _ = (m2, o2);
    let cycle = check_interrupt_preemption(&cross_work, &[&handler_b])
        .expect("expected cross-context lock-order cycle");
    assert_eq!(cycle.cause, ProgressFailure::LockOrderCycle);

    // Unknown/opaque call while holding a lock fails closed when handlers are installed.
    let unknown_work = LockOrderSummary {
        acquires: vec![lock_a],
        unknown_while_holding: Some((m1, o1)),
        ..LockOrderSummary::default()
    };
    let unproved = check_interrupt_preemption(&unknown_work, &[&handler_b])
        .expect("expected unproved progress on unknown call while holding lock");
    assert_eq!(unproved.cause, ProgressFailure::Unproved);
}

#[test]
fn mixed_lock_and_signal_wait_while_holding_lock_rejects_in_either_worker_order() {
    use super::super::spin::Comparison;
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};

    let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let zero = Scalar::Integer {
        scalar_type: u32_ty,
        value: IntegerValue::Unsigned(0),
    };
    let one = Scalar::Integer {
        scalar_type: u32_ty,
        value: IntegerValue::Unsigned(1),
    };
    let eq_one = SpinCondition {
        comparison: Comparison {
            mask: None,
            order: std::cmp::Ordering::Equal,
            pivot: super::super::spin::Operand::Literal(one),
        },
        positive: true,
    };
    let eq_zero = SpinCondition {
        comparison: Comparison {
            mask: None,
            order: std::cmp::Ordering::Equal,
            pivot: super::super::spin::Operand::Literal(zero),
        },
        positive: true,
    };

    // A wait needs both its signal and every lock retained until the signal arrives.
    let (machine, operation) = id(1);
    let symbolic_wait = ProtocolEvent::WaitSignal {
        subject: 0usize,
        while_value: eq_zero,
        held_locks: vec![1usize],
        machine,
        operation,
    };
    for actuals in [[Some(lock(0)), None], [None, Some(lock(1))]] {
        assert!(
            symbolic_wait
                .bind_targets(
                    |slot| actuals[*slot].clone().map(LockTargets::One),
                    &[],
                    &mut Vec::new()
                )
                .is_none()
        );
    }
    assert!(
        symbolic_wait
            .bind_targets(
                |slot| Some(LockTargets::One(lock(*slot))),
                &[],
                &mut Vec::new()
            )
            .is_some()
    );

    let write = ProtocolEvent::WriteSignal {
        subject: (),
        value: one,
        guaranteed: true,
    };
    let choices = LockTargets::Several(vec![lock(1), lock(2)]);
    let mut writes = Vec::new();
    write
        .bind_targets(|_| Some(choices.clone()), &[], &mut writes)
        .unwrap();
    assert_eq!(writes.len(), 2);
    assert!(writes.iter().all(|event| matches!(
        event,
        ProtocolEvent::WriteSignal {
            guaranteed: false,
            ..
        }
    )));
    let mut known_stores = vec![(lock(1), zero), (lock(2), one)];
    let mut held = vec![(lock(1), eq_zero), (lock(2), eq_zero)];
    apply_store_to_targets(&choices, one, &mut held, &mut known_stores);
    assert_eq!(held.len(), 2);
    assert_eq!(known_stores, vec![(lock(2), one)]);

    let wildcard = LockResource::local(5, vec![StructuralPathSegment::AllElements]);
    let element = LockResource::local(5, vec![StructuralPathSegment::FixedIndex(0)]);
    let mut known_stores = vec![(element.clone(), one), (lock(6), one)];
    let mut held = vec![(element.clone(), eq_one)];
    apply_store_to_targets(
        &LockTargets::One(wildcard.clone()),
        zero,
        &mut held,
        &mut known_stores,
    );
    assert_eq!(known_stores, vec![(lock(6), one)]);
    assert_eq!(held, vec![(element.clone(), eq_one)]);
    // The same abstract array path can denote different concrete cells.
    let (machine, operation) = id(1);
    let publication = |subject: LockResource| {
        vec![ProtocolEvent::WriteSignal {
            subject,
            value: one,
            guaranteed: true,
        }]
    };
    let observe = |subject: LockResource| {
        vec![ProtocolEvent::WaitSignal {
            subject,
            while_value: eq_zero,
            held_locks: vec![],
            machine,
            operation,
        }]
    };
    assert!(
        check_worker_protocols(
            &[observe(wildcard.clone()), publication(wildcard.clone())],
            &[]
        )
        .is_some()
    );
    assert!(check_worker_protocols(&[observe(wildcard.clone())], &[(wildcard, one)]).is_some());
    assert!(
        check_worker_protocols(&[observe(element.clone()), publication(element)], &[]).is_none()
    );

    let lock_a = LockResource::local(1, Vec::new());
    let lock_b = LockResource::local(2, Vec::new());
    let signal_done = LockResource::local(3, Vec::new());
    let m1 = MachineId::new(1).unwrap();
    let m2 = MachineId::new(2).unwrap();
    let o1 = OperationId::new(1).unwrap();
    let o2 = OperationId::new(2).unwrap();

    // Waiter: acquire(lock_a); wait(done == 0); release(lock_a);
    let waiter = vec![
        ProtocolEvent::AcquireLock {
            subject: lock_a.clone(),
            while_value: eq_one,
            machine: m1,
            operation: o1,
        },
        ProtocolEvent::WaitSignal {
            subject: signal_done.clone(),
            while_value: eq_zero,
            held_locks: Vec::new(),
            machine: m1,
            operation: o2,
        },
        ProtocolEvent::WriteSignal {
            subject: lock_a.clone(),
            value: zero,
            guaranteed: true,
        },
    ];
    // A second acquisition blocks even if the protocol has no signal waits.
    let twice = vec![waiter[0].clone(), waiter[0].clone()];
    assert!(check_worker_protocols(&[twice], &[]).is_some());
    let released = vec![waiter[0].clone(), waiter[2].clone(), waiter[0].clone()];
    assert_eq!(check_worker_protocols(&[released], &[]), None);

    // Notifier: acquire(lock_a); publish(done = 1); release(lock_a);
    let notifier = vec![
        ProtocolEvent::AcquireLock {
            subject: lock_a.clone(),
            while_value: eq_one,
            machine: m2,
            operation: o1,
        },
        ProtocolEvent::WriteSignal {
            subject: signal_done.clone(),
            value: one,
            guaranteed: true,
        },
        ProtocolEvent::WriteSignal {
            subject: lock_a.clone(),
            value: zero,
            guaranteed: true,
        },
    ];

    // Deadlock must reject in BOTH [waiter, notifier] AND [notifier, waiter] orders!
    assert!(
        check_worker_protocols(&[waiter.clone(), notifier.clone()], &[]).is_some(),
        "[waiter, notifier] lock-signal deadlock must reject"
    );
    assert!(
        check_worker_protocols(&[notifier, waiter.clone()], &[]).is_some(),
        "[notifier, waiter] scheduler-dependent lock-signal deadlock must also reject"
    );

    // Safe twin 1: notifier uses a disjoint lock_b -> passes.
    let notifier_disjoint = vec![
        ProtocolEvent::AcquireLock {
            subject: lock_b.clone(),
            while_value: eq_one,
            machine: m2,
            operation: o1,
        },
        ProtocolEvent::WriteSignal {
            subject: signal_done.clone(),
            value: one,
            guaranteed: true,
        },
        ProtocolEvent::WriteSignal {
            subject: lock_b,
            value: zero,
            guaranteed: true,
        },
    ];
    assert_eq!(
        check_worker_protocols(&[waiter.clone(), notifier_disjoint], &[]),
        None
    );

    // Safe twin 2: signal_done is pre-initialized to 1 before workers start -> passes.
    assert_eq!(
        check_worker_protocols(&[waiter], &[(signal_done, one)]),
        None
    );
}

#[test]
fn differential_randomized_protocol_soundness_against_explicit_state_model_checker() {
    use super::super::spin::Comparison;
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};
    use std::collections::VecDeque;

    let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let zero = Scalar::Integer {
        scalar_type: u32_ty,
        value: IntegerValue::Unsigned(0),
    };
    let one = Scalar::Integer {
        scalar_type: u32_ty,
        value: IntegerValue::Unsigned(1),
    };
    let eq_one = SpinCondition {
        comparison: Comparison {
            mask: None,
            order: std::cmp::Ordering::Equal,
            pivot: super::super::spin::Operand::Literal(one),
        },
        positive: true,
    };
    let eq_zero = SpinCondition {
        comparison: Comparison {
            mask: None,
            order: std::cmp::Ordering::Equal,
            pivot: super::super::spin::Operand::Literal(zero),
        },
        positive: true,
    };

    let lock_res = [
        LockResource::local(1, Vec::new()),
        LockResource::local(2, Vec::new()),
    ];
    let sig_res = [
        LockResource::local(3, Vec::new()),
        LockResource::local(4, Vec::new()),
    ];

    #[derive(Clone, Copy, Debug)]
    enum Op {
        Acq(usize),
        Rel(usize, bool), // (lock_idx, guaranteed)
        Wait(usize),
        Pub(usize, bool), // (sig_idx, guaranteed)
        Reset(usize),
        MayReset(usize),
    }

    // Explicit-state BFS over all scheduler interleavings + nondeterministic conditional
    // skips / resets. Returns `true` iff a reachable deadlock state exists.
    fn has_reachable_deadlock(ops: &[Vec<Op>], init_sigs: [bool; 2]) -> bool {
        type State = ([u8; 3], [u8; 2], [bool; 2]);
        fn pack_state(st: State) -> u64 {
            let (pc, locks, sigs) = st;
            (pc[0] as u64)
                | ((pc[1] as u64) << 8)
                | ((pc[2] as u64) << 16)
                | ((locks[0] as u64) << 24)
                | ((locks[1] as u64) << 32)
                | ((sigs[0] as u64) << 40)
                | ((sigs[1] as u64) << 41)
        }
        struct PackedStateSet {
            slots: Vec<u64>,
            len: usize,
        }
        impl PackedStateSet {
            const EMPTY: u64 = u64::MAX;
            fn new() -> Self {
                Self {
                    slots: vec![Self::EMPTY; 64],
                    len: 0,
                }
            }
            fn insert(&mut self, key: u64) -> bool {
                if (self.len + 1) * 10 >= self.slots.len() * 7 {
                    let new_cap = self.slots.len() * 2;
                    let mut next = vec![Self::EMPTY; new_cap];
                    let mask = new_cap - 1;
                    for &old in &self.slots {
                        if old != Self::EMPTY {
                            let mut idx =
                                (old.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as usize & mask;
                            while next[idx] != Self::EMPTY {
                                idx = (idx + 1) & mask;
                            }
                            next[idx] = old;
                        }
                    }
                    self.slots = next;
                }
                let mask = self.slots.len() - 1;
                let mut idx = (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as usize & mask;
                loop {
                    let slot = self.slots[idx];
                    if slot == Self::EMPTY {
                        self.slots[idx] = key;
                        self.len += 1;
                        return true;
                    }
                    if slot == key {
                        return false;
                    }
                    idx = (idx + 1) & mask;
                }
            }
        }
        let n = ops.len();
        let mut visited = PackedStateSet::new();
        let mut queue: VecDeque<State> = VecDeque::new();
        let start = ([0u8; 3], [0u8; 2], init_sigs);
        visited.insert(pack_state(start));
        queue.push_back(start);

        while let Some((pc, locks, sigs)) = queue.pop_front() {
            let mut any_unfinished = false;
            let mut any_enabled = false;
            for i in 0..n {
                let step_idx = pc[i] as usize;
                if step_idx >= ops[i].len() {
                    continue;
                }
                any_unfinished = true;
                let mut push = |next_pc: [u8; 3], next_locks: [u8; 2], next_sigs: [bool; 2]| {
                    let st = (next_pc, next_locks, next_sigs);
                    if visited.insert(pack_state(st)) {
                        queue.push_back(st);
                    }
                };
                match ops[i][step_idx] {
                    Op::Acq(l) => {
                        if locks[l] == 0 {
                            any_enabled = true;
                            let mut npc = pc;
                            npc[i] += 1;
                            let mut nl = locks;
                            nl[l] = (i as u8) + 1;
                            push(npc, nl, sigs);
                        }
                    }
                    Op::Rel(l, guaranteed) => {
                        any_enabled = true;
                        let mut npc = pc;
                        npc[i] += 1;
                        let mut nl = locks;
                        nl[l] = 0;
                        push(npc, nl, sigs);
                        if !guaranteed {
                            // Conditional release skipped: lock stays held.
                            push(npc, locks, sigs);
                        }
                    }
                    Op::Wait(s) => {
                        if sigs[s] {
                            any_enabled = true;
                            let mut npc = pc;
                            npc[i] += 1;
                            push(npc, locks, sigs);
                        }
                    }
                    Op::Pub(s, guaranteed) => {
                        any_enabled = true;
                        let mut npc = pc;
                        npc[i] += 1;
                        let mut ns = sigs;
                        ns[s] = true;
                        push(npc, locks, ns);
                        if !guaranteed {
                            // Conditional publish skipped.
                            push(npc, locks, sigs);
                        }
                    }
                    Op::Reset(s) => {
                        any_enabled = true;
                        let mut npc = pc;
                        npc[i] += 1;
                        let mut ns = sigs;
                        ns[s] = false;
                        push(npc, locks, ns);
                    }
                    Op::MayReset(s) => {
                        any_enabled = true;
                        let mut npc = pc;
                        npc[i] += 1;
                        let mut ns = sigs;
                        ns[s] = false;
                        push(npc, locks, ns);
                        push(npc, locks, sigs);
                    }
                }
            }
            if any_unfinished && !any_enabled {
                return true;
            }
        }
        false
    }

    // Deterministic xorshift64 PRNG.
    let mut seed: u64 = 0xDEAD_10C4_CAFE_BABEu64;
    let mut next_u64 = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    let mut deadlocks_tested = 0usize;
    let mut safe_accepted = 0usize;
    for case_idx in 0..2000usize {
        let num_workers = if next_u64() % 3 == 0 { 3 } else { 2 };
        let init_sigs = [next_u64() % 4 == 0, next_u64() % 4 == 0];
        let mut worker_ops: Vec<Vec<Op>> = Vec::with_capacity(num_workers);

        for _ in 0..num_workers {
            let len = 1 + (next_u64() % 4) as usize;
            let mut ops = Vec::with_capacity(len + 2);
            let mut held = [false; 2];
            for _ in 0..len {
                match next_u64() % 7 {
                    0 | 1 => {
                        let l = (next_u64() % 2) as usize;
                        if !held[l] {
                            ops.push(Op::Acq(l));
                            held[l] = true;
                        }
                    }
                    2 => {
                        let l = (next_u64() % 2) as usize;
                        if held[l] {
                            let guaranteed = next_u64() % 3 != 0;
                            ops.push(Op::Rel(l, guaranteed));
                            if guaranteed {
                                held[l] = false;
                            }
                        }
                    }
                    3 => ops.push(Op::Wait((next_u64() % 2) as usize)),
                    4 => ops.push(Op::Pub((next_u64() % 2) as usize, next_u64() % 3 != 0)),
                    5 => ops.push(Op::Reset((next_u64() % 2) as usize)),
                    _ => ops.push(Op::MayReset((next_u64() % 2) as usize)),
                }
            }
            for (l, &is_held) in held.iter().enumerate() {
                if is_held {
                    ops.push(Op::Rel(l, true));
                }
            }
            worker_ops.push(ops);
        }

        // Translate into LockOrderEdges + ProtocolEvents (exact mirror of summarize_machine).
        let mut combined_edges: Vec<LockOrderEdge<LockResource>> = Vec::new();
        let mut worker_protocols: Vec<Vec<ProtocolEvent<LockResource>>> = Vec::new();
        for (w_idx, ops) in worker_ops.iter().enumerate() {
            let m = MachineId::new((w_idx + 1) as u64).unwrap();
            let mut held: Vec<usize> = Vec::new();
            let mut events = Vec::new();
            for (op_idx, &op) in ops.iter().enumerate() {
                let o = OperationId::new((op_idx + 1) as u64).unwrap();
                match op {
                    Op::Acq(l) => {
                        for &h in &held {
                            combined_edges.push(LockOrderEdge {
                                before: lock_res[h].clone(),
                                after: lock_res[l].clone(),
                                machine: m,
                                operation: o,
                            });
                        }
                        if !held.contains(&l) {
                            held.push(l);
                        }
                        events.push(ProtocolEvent::AcquireLock {
                            subject: lock_res[l].clone(),
                            while_value: eq_one,
                            machine: m,
                            operation: o,
                        });
                    }
                    Op::Rel(l, guaranteed) => {
                        if guaranteed {
                            held.retain(|&h| h != l);
                        }
                        events.push(ProtocolEvent::WriteSignal {
                            subject: lock_res[l].clone(),
                            value: zero,
                            guaranteed,
                        });
                    }
                    Op::Wait(s) => {
                        events.push(ProtocolEvent::WaitSignal {
                            subject: sig_res[s].clone(),
                            while_value: eq_zero,
                            held_locks: held.iter().map(|&h| lock_res[h].clone()).collect(),
                            machine: m,
                            operation: o,
                        });
                    }
                    Op::Pub(s, guaranteed) => {
                        events.push(ProtocolEvent::WriteSignal {
                            subject: sig_res[s].clone(),
                            value: one,
                            guaranteed,
                        });
                    }
                    Op::Reset(s) => {
                        events.push(ProtocolEvent::WriteSignal {
                            subject: sig_res[s].clone(),
                            value: zero,
                            guaranteed: true,
                        });
                    }
                    Op::MayReset(s) => {
                        events.push(ProtocolEvent::MayResetSignal {
                            subject: sig_res[s].clone(),
                        });
                    }
                }
            }
            worker_protocols.push(events);
        }

        let mut initial_stores = Vec::new();
        for s in 0..2 {
            initial_stores.push((sig_res[s].clone(), if init_sigs[s] { one } else { zero }));
        }

        dedup_edges(&mut combined_edges);
        let checker_rejected = find_cycle(&combined_edges).is_some()
            || check_worker_protocols(&worker_protocols, &initial_stores).is_some();
        let model_deadlocks = has_reachable_deadlock(&worker_ops, init_sigs);

        if model_deadlocks {
            deadlocks_tested += 1;
            assert!(
                checker_rejected,
                "SOUNDNESS ESCAPE on randomized case #{case_idx}!\ninit_sigs={init_sigs:?}\nworker_ops={worker_ops:#?}"
            );
        } else if !checker_rejected {
            safe_accepted += 1;
        }
    }
    assert!(
        deadlocks_tested > 500,
        "fuzzer must exercise many deadlocks: {deadlocks_tested}"
    );
    assert!(
        safe_accepted > 50,
        "checker must also accept safe protocols: {safe_accepted}"
    );
}

#[test]
fn a_join_keeps_every_possible_lock_per_record_field() {
    let target = BlockId::new(1).unwrap();
    let entry = terminal_psi::Block::plain(
        target,
        vec![],
        Terminator::ReturnUnit {
            edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
            cleanup_actions: vec![],
        },
    );

    let place = PlaceId::new(7).unwrap();
    let field = |n| StructuralPathSegment::Field(terminal_psi::TerminalIdentityIndex(n));
    for alternatives in [[2, 3], [3, 2]] {
        let mut places = [Facts::default()];
        let mut block_flags = [0u16];
        let mut held = [vec![]];
        let mut stores = [None];
        let mut masks = [None];
        let mut queue: Vec<u32> = vec![];
        let mut arrivals = Vec::new();
        for (visit, other) in [alternatives[0], alternatives[1], alternatives[1]]
            .into_iter()
            .enumerate()
        {
            let incoming = [(
                place,
                LockBinding::Record {
                    fields: vec![
                        (vec![field(1)], LockTargets::One(lock(1))),
                        (vec![field(2)], LockTargets::One(lock(other))),
                        (vec![field(3)], LockTargets::One(lock(other - 1))),
                    ],
                    guard: None,
                },
            )]
            .into_iter()
            .collect();
            propagate_edge(
                &entry,
                0,
                &JoinEdge {
                    block: (id(1).0, target),
                    previous: &arrivals,
                    incoming: (other, 0),
                    loop_header: false,
                    back_edge: false,
                },
                &[],
                &incoming,
                &[],
                &[],
                MaskState::MayUnmasked,
                &mut block_flags,
                &mut held,
                &mut stores,
                &mut masks,
                &mut places,
                &mut queue,
            );
            if !arrivals.contains(&(other, 0)) {
                arrivals.push((other, 0));
            }
            assert_eq!((block_flags[0] & BLOCK_IN_QUEUE) != 0, visit < 2);
            queue.clear();
            block_flags[0] &= !BLOCK_IN_QUEUE;
        }
        assert_eq!(
            resolve_resource(&places[0], place, &[field(1)]),
            Some(LockTargets::One(lock(1)))
        );
        assert_eq!(
            resolve_resource(&places[0], place, &[field(2)])
                .unwrap()
                .resources(),
            &[lock(2), lock(3)],
            "either reachable branch can supply this field"
        );
        // These two fields select (A, B) or (B, C). They can never select (B, B).
        let (machine, operation) = id(1);
        let subject = |n| LockSubject {
            parameter: 0,
            path: vec![field(n)],
        };
        let order = LockOrderEdge {
            before: subject(3),
            after: subject(2),
            machine,
            operation,
        };
        let mut edges = Vec::new();
        bind_constraints(&mut edges, &[order], |subject| {
            resolve_resource(&places[0], place, &subject.path)
        })
        .unwrap();
        assert_eq!(edges, vec![edge(1, 2, 1), edge(2, 3, 1)]);
        // The same arm numbers on a different join impose no relation.
        let mut independent = LockTargets::One(lock(2));
        independent.join_edge(
            &LockTargets::One(lock(3)),
            (machine, BlockId::new(2).unwrap()),
            &[(2, 0)],
            (3, 0),
        );
        let first = resolve_resource(&places[0], place, &[field(3)]).unwrap();
        assert!(first.can_pair(&lock(2), &independent, &lock(2)));
    }
}

#[test]
fn unheld_unlock_store_cannot_forge_lock_permit_in_adversarial_check() {
    use super::super::spin::Comparison;
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};

    let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let zero = Scalar::Integer {
        scalar_type: u32_ty,
        value: IntegerValue::Unsigned(0),
    };
    let one = Scalar::Integer {
        scalar_type: u32_ty,
        value: IntegerValue::Unsigned(1),
    };
    let eq_one = SpinCondition {
        comparison: Comparison {
            mask: None,
            order: std::cmp::Ordering::Equal,
            pivot: super::super::spin::Operand::Literal(one),
        },
        positive: true,
    };
    let eq_zero = SpinCondition {
        comparison: Comparison {
            mask: None,
            order: std::cmp::Ordering::Equal,
            pivot: super::super::spin::Operand::Literal(zero),
        },
        positive: true,
    };

    let lock_l = lock(1);
    let sig_s = lock(2);
    let (m1, op1) = id(1);
    let (m2, op2) = id(2);
    let (m3, op3) = id(3);

    // W1 holds L while waiting for S.
    let w1 = vec![
        ProtocolEvent::AcquireLock {
            subject: lock_l.clone(),
            while_value: eq_one,
            machine: m1,
            operation: op1,
        },
        ProtocolEvent::WaitSignal {
            subject: sig_s.clone(),
            while_value: eq_zero,
            held_locks: vec![lock_l.clone()],
            machine: m2,
            operation: op2,
        },
        ProtocolEvent::WriteSignal {
            subject: lock_l.clone(),
            value: zero,
            guaranteed: true,
        },
    ];

    // W2 writes L = 0 *before* acquiring L, then acquires L and enables S.
    // That initial unheld L = 0 must not forge a ReleaseCapacity permit when
    // W1 already holds L.
    let w2 = vec![
        ProtocolEvent::WriteSignal {
            subject: lock_l.clone(),
            value: zero,
            guaranteed: true,
        },
        ProtocolEvent::AcquireLock {
            subject: lock_l.clone(),
            while_value: eq_one,
            machine: m3,
            operation: op3,
        },
        ProtocolEvent::WriteSignal {
            subject: sig_s,
            value: one,
            guaranteed: true,
        },
        ProtocolEvent::WriteSignal {
            subject: lock_l,
            value: zero,
            guaranteed: true,
        },
    ];

    let failure = check_worker_protocols(&[w1, w2], &[])
        .expect("deadlocking wait-while-holding-lock must be rejected");
    assert_eq!(failure.cause, ProgressFailure::CapacityExhausted);
}

#[test]
fn runtime_index_wildcard_normalizes_to_all_elements_and_overlaps_fixed_index() {
    let field = |n| StructuralPathSegment::Field(terminal_psi::TerminalIdentityIndex(n));
    let runtime_slot = vec![
        field(1),
        StructuralPathSegment::RuntimeIndex {
            index: semantic_vocabulary::ValueId::new(1).unwrap(),
            obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
        },
        field(2),
    ];
    let fixed_slot_0 = vec![field(1), StructuralPathSegment::FixedIndex(0), field(2)];
    let other_field = vec![field(3), StructuralPathSegment::FixedIndex(0), field(2)];

    let wild_res = LockResource::local(7, Vec::new())
        .extended(&runtime_slot)
        .expect("runtime index extends target as wildcard");
    assert!(wild_res.has_wildcard());
    assert_eq!(LockTargets::One(wild_res.clone()).exact(), None);

    let fixed_res = LockResource::local(7, fixed_slot_0);
    let disjoint_res = LockResource::local(7, other_field);
    assert!(wild_res.conflicts_with(&fixed_res));
    assert!(fixed_res.conflicts_with(&wild_res));
    assert!(!wild_res.conflicts_with(&disjoint_res));
}

#[test]
fn opaque_boundary_call_keeps_nontrivial_summary_without_import_progress_obligation() {
    let (m1, o1) = id(1);

    // Pure lock-context hazards must stay in the exported lock-order summary
    // so callers holding a lock across the import still reject, while callers
    // holding no lock do not owe a synchronization progress discharge.
    for summary in [
        LockOrderSummary {
            opaque_boundary_call: Some((m1, o1)),
            ..LockOrderSummary::default()
        },
        LockOrderSummary {
            enables_interrupts: true,
            ..LockOrderSummary::default()
        },
        LockOrderSummary {
            may_crash: true,
            ..LockOrderSummary::default()
        },
    ] {
        assert!(summary.has_nontrivial_summary());
        assert!(!summary.has_progress_obligation());
        assert!(
            !SelectedCall::ImportedLockOrder(std::sync::Arc::new(summary)).owes_import_progress()
        );
    }

    // Negative twin: lock acquisitions, unresolved callbacks, divergence,
    // worker preparation, non-formal waits, and atomic spin cycles keep both.
    let lock_a = LockSubject {
        parameter: 0,
        path: vec![],
    };
    for summary in [
        LockOrderSummary {
            acquires: vec![lock_a],
            ..LockOrderSummary::default()
        },
        LockOrderSummary {
            unknown_call: Some((m1, o1)),
            ..LockOrderSummary::default()
        },
        LockOrderSummary {
            may_diverge: true,
            ..LockOrderSummary::default()
        },
        LockOrderSummary {
            prepares_workers: true,
            ..LockOrderSummary::default()
        },
        LockOrderSummary {
            nonformal_wait: Some((m1, o1)),
            ..LockOrderSummary::default()
        },
        LockOrderSummary {
            cycle_wait_formals: vec![0],
            ..LockOrderSummary::default()
        },
    ] {
        assert!(summary.has_nontrivial_summary());
        assert!(summary.has_progress_obligation());
        assert!(
            SelectedCall::ImportedLockOrder(std::sync::Arc::new(summary)).owes_import_progress()
        );
    }
}

#[test]
fn held_join_preserves_each_release_condition_in_both_predecessor_orders() {
    use super::super::spin::{Comparison, Operand};

    let waits_for = |value| SpinCondition {
        comparison: Comparison {
            mask: None,
            order: std::cmp::Ordering::Equal,
            pivot: Operand::Literal(Scalar::Boolean(value)),
        },
        positive: true,
    };
    for first in [false, true] {
        let mut held = vec![(lock(1), waits_for(first))];
        let incoming = [(lock(1), waits_for(!first))];
        assert!(
            union_held(&mut held, &incoming),
            "a new condition must revisit the block"
        );
        assert!(!union_held(&mut held, &incoming), "a stable join must stop");
        assert_eq!(
            held,
            [(lock(1), waits_for(false)), (lock(1), waits_for(true))]
        );
        for written in [false, true] {
            let mut remaining = held.clone();
            apply_store_to_targets(
                &LockTargets::One(lock(1)),
                Scalar::Boolean(written),
                &mut remaining,
                &mut Vec::new(),
            );
            assert_eq!(remaining, [(lock(1), waits_for(written))]);
            // The surviving predecessor still contributes 1 -> 2. Reversing
            // the order in a peer therefore still witnesses a cycle.
            let mut edges = vec![edge(2, 1, 1)];
            edges.extend(remaining.into_iter().map(|(before, _)| LockOrderEdge {
                before,
                ..edge(1, 2, 2)
            }));
            assert_eq!(
                find_cycle(&edges).unwrap().cause,
                ProgressFailure::LockOrderCycle
            );
        }
    }
}

#[test]
fn held_join_is_the_set_union_for_sorted_and_unordered_predecessors() {
    use super::super::spin::{Comparison, Operand};
    let facts = (0..6)
        .map(|index| {
            (
                lock(index / 2),
                SpinCondition {
                    comparison: Comparison {
                        mask: None,
                        order: std::cmp::Ordering::Equal,
                        pivot: Operand::Literal(Scalar::Boolean(index % 2 == 1)),
                    },
                    positive: true,
                },
            )
        })
        .collect::<Vec<_>>();
    let subset = |bits: u32| {
        facts
            .iter()
            .enumerate()
            .filter(|(i, _)| bits & (1 << i) != 0)
            .map(|(_, fact)| fact.clone())
            .collect::<Vec<_>>()
    };
    for left in 0..64 {
        for right in 0..64 {
            let expected = subset(left | right);
            let mut incoming = subset(right);
            for _ in 0..2 {
                let mut joined = subset(left);
                assert_eq!(union_held(&mut joined, &incoming), left | right != left);
                assert_eq!(joined, expected);
                assert!(!union_held(&mut joined, &incoming));
                incoming.reverse();
            }
        }
    }
}
