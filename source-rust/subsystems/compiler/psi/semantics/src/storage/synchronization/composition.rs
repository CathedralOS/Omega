// Define the closed multi-participant protocol model (`ProtocolStep`,
// `CapacityPool`, `ProtocolComposition`) checked for progress and capacity
// interleaving by the synchronization kernel.

use super::progress::PrivateWaitFailure;
#[cfg(test)]
use super::progress::ProgressFailure;
use semantic_vocabulary::{MachineId, OperationId};

/// Identifier for a protocol signal, completion event, or wakeup condition.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SignalId(pub u32);

/// Identifier for a finite capacity pool (workers, queue slots, buffer permits, leases).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PoolId(pub u32);

/// One finite capacity pool available to a closed composition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CapacityPool {
    pub id: PoolId, // Unique pool identifier referenced by acquire/release/timeout steps.
    pub capacity: usize, // Initial permit count; 0 means no participant can acquire until released.
}

/// One ordered protocol step performed by a cooperating participant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProtocolStep {
    /// Wait until `signal` has been published/enabled.
    WaitSignal {
        signal: SignalId,
        machine: MachineId,
        operation: OperationId,
    },
    /// Wait until any signal in `signals` is enabled, or until a timeout/cancellation
    /// handler on `timeout_pool` can execute (requires at least 1 available slot).
    WaitAlternative {
        signals: Vec<SignalId>,
        timeout_pool: Option<PoolId>,
        machine: MachineId,
        operation: OperationId,
    },
    /// Publish/enable `signal` (e.g. send message, publish completion, wake waiter).
    EnableSignal(SignalId),
    /// Acquire `permits` from a finite capacity pool (blocks if unavailable).
    AcquireCapacity {
        pool: PoolId,
        permits: usize,
        machine: MachineId,
        operation: OperationId,
    },
    /// Release `permits` back to a finite capacity pool.
    ReleaseCapacity { pool: PoolId, permits: usize },
    /// An opaque/unknown runtime callable that supplies no enabling or release promise.
    OpaqueUnknown {
        machine: MachineId,
        operation: OperationId,
    },
}

/// Published protocol sequence for one independently scheduled participant or provider.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ParticipantProtocol {
    pub steps: Vec<ProtocolStep>,
}

/// Closed composition of cooperating participants, initial signals, and capacity pools.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ProtocolComposition {
    pub initial_signals: Vec<SignalId>, // Signals already latched before any participant steps.
    pub pools: Vec<CapacityPool>,       // Finite permit pools shared across all participants.
    pub participants: Vec<ParticipantProtocol>, // Independently scheduled participant step sequences.
}

impl ProtocolComposition {
    /// Replace one participant's protocol (e.g. provider replacement or upgrade)
    /// and re-check the closed composition.
    #[cfg(test)]
    pub fn with_replacement(mut self, index: usize, replacement: ParticipantProtocol) -> Self {
        if let Some(slot) = self.participants.get_mut(index) {
            *slot = replacement;
        }
        self
    }

    /// Run polynomial-time monotonic fixed-point progress and capacity
    /// interleaving checking over all participants via the unified
    /// synchronization kernel. Returns `None` when every participant can
    /// complete; otherwise returns the first blocked obligation.
    pub fn check(&self) -> Option<PrivateWaitFailure> {
        super::sync_model::check_protocol_composition(
            &self.initial_signals,
            &self.pools,
            &self.participants,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn site(n: u64) -> (MachineId, OperationId) {
        (MachineId::new(n).unwrap(), OperationId::new(n).unwrap())
    }

    #[test]
    fn no_accepted_three_step_pair_has_a_reachable_deadlock() {
        // Exhaustively schedule both workers. Two program counters determine
        // their observed state because publications latch and permits add.
        fn deadlocks(
            workers: &[ParticipantProtocol],
            pc: [usize; 2],
            free: usize,
            ready: bool,
        ) -> bool {
            let mut stopped = true;
            for i in 0..2 {
                let Some(step) = workers[i].steps.get(pc[i]) else {
                    continue;
                };
                let (slots, signal) = match step {
                    ProtocolStep::AcquireCapacity { permits, .. } if *permits <= free => {
                        (free - permits, ready)
                    }
                    ProtocolStep::ReleaseCapacity { permits, .. } => (free + permits, ready),
                    ProtocolStep::EnableSignal(_) => (free, true),
                    ProtocolStep::WaitSignal { .. } if ready => (free, ready),
                    ProtocolStep::WaitAlternative { .. } if ready || free > 0 => (free, ready),
                    _ => continue,
                };
                stopped = false;
                let mut next = pc;
                next[i] += 1;
                if deadlocks(workers, next, slots, signal) {
                    return true;
                }
            }
            stopped && pc != [3, 3]
        }

        let pool = PoolId(0);
        let signal = SignalId(0);
        let (machine, operation) = site(1);
        let acquire = |permits| ProtocolStep::AcquireCapacity {
            pool,
            permits,
            machine,
            operation,
        };
        let release = |permits| ProtocolStep::ReleaseCapacity { pool, permits };
        let actions = [
            acquire(1),
            acquire(2),
            release(1),
            release(2),
            ProtocolStep::EnableSignal(signal),
            ProtocolStep::WaitSignal {
                signal,
                machine,
                operation,
            },
            ProtocolStep::WaitAlternative {
                signals: vec![signal],
                timeout_pool: Some(pool),
                machine,
                operation,
            },
        ];
        let mut workers = Vec::new();
        for first in &actions {
            for second in &actions {
                for third in &actions {
                    let mut held = 0usize;
                    let steps = [first, second, third];
                    if steps.iter().all(|step| {
                        match step {
                            ProtocolStep::AcquireCapacity { permits, .. } => held += permits,
                            ProtocolStep::ReleaseCapacity { permits, .. } if *permits <= held => {
                                held -= permits
                            }
                            ProtocolStep::ReleaseCapacity { .. } => return false,
                            _ => {}
                        }
                        true
                    }) {
                        workers.push(ParticipantProtocol {
                            steps: steps.map(Clone::clone).into(),
                        });
                    }
                }
            }
        }
        let mut accepted = 0;
        let mut unsafe_cases = 0;
        for a in &workers {
            for b in &workers {
                let mut pair = ProtocolComposition {
                    pools: vec![CapacityPool {
                        id: pool,
                        capacity: 0,
                    }],
                    participants: vec![a.clone(), b.clone()],
                    ..Default::default()
                };
                for capacity in 1..=3 {
                    pair.pools[0].capacity = capacity;
                    let stuck = deadlocks(&pair.participants, [0; 2], capacity, false);
                    let admitted = pair.check().is_none();
                    assert!(
                        !(stuck && admitted),
                        "accepted a reachable deadlock: {pair:?}"
                    );
                    unsafe_cases += usize::from(stuck);
                    accepted += usize::from(admitted);
                }
            }
        }
        assert!(accepted > 1000 && unsafe_cases > 1000);
    }

    #[test]
    fn mutually_dependent_completion_promises_reject_while_cyclic_request_reply_passes() {
        let (m1, o1) = site(1);
        let (m2, o2) = site(2);
        let a_done = SignalId(1);
        let b_done = SignalId(2);

        // Mutual circular promise: A waits for B before enabling A; B waits for A before enabling B.
        let mutual = ProtocolComposition {
            initial_signals: vec![],
            pools: vec![],
            participants: vec![
                ParticipantProtocol {
                    steps: vec![
                        ProtocolStep::WaitSignal {
                            signal: b_done,
                            machine: m1,
                            operation: o1,
                        },
                        ProtocolStep::EnableSignal(a_done),
                    ],
                },
                ParticipantProtocol {
                    steps: vec![
                        ProtocolStep::WaitSignal {
                            signal: a_done,
                            machine: m2,
                            operation: o2,
                        },
                        ProtocolStep::EnableSignal(b_done),
                    ],
                },
            ],
        };
        assert_eq!(
            mutual.check().map(|f| f.cause),
            Some(ProgressFailure::CircularCompletion)
        );

        // Cyclic request/reply with valid initial publication: requester publishes request
        // first, then waits for reply; responder waits for request, then publishes reply.
        let req = SignalId(10);
        let rep = SignalId(11);
        let request_reply = ProtocolComposition {
            initial_signals: vec![],
            pools: vec![],
            participants: vec![
                ParticipantProtocol {
                    steps: vec![
                        ProtocolStep::EnableSignal(req),
                        ProtocolStep::WaitSignal {
                            signal: rep,
                            machine: m1,
                            operation: o1,
                        },
                    ],
                },
                ParticipantProtocol {
                    steps: vec![
                        ProtocolStep::WaitSignal {
                            signal: req,
                            machine: m2,
                            operation: o2,
                        },
                        ProtocolStep::EnableSignal(rep),
                    ],
                },
            ],
        };
        assert_eq!(request_reply.check(), None);

        // Provider replacement reversing wait/release order on the requester rejects.
        let reversed = request_reply.with_replacement(
            0,
            ParticipantProtocol {
                steps: vec![
                    ProtocolStep::WaitSignal {
                        signal: rep,
                        machine: m1,
                        operation: o1,
                    },
                    ProtocolStep::EnableSignal(req),
                ],
            },
        );
        assert_eq!(
            reversed.check().map(|f| f.cause),
            Some(ProgressFailure::CircularCompletion)
        );
    }

    #[test]
    fn worker_capacity_exhaustion_and_timeout_executor_availability_are_enforced() {
        let (m1, o1) = site(1);
        let (m2, o2) = site(2);
        let workers = PoolId(1);
        let child_done = SignalId(1);

        // Parent occupies the sole worker slot while waiting for a child that needs that slot.
        let exhausted = ProtocolComposition {
            initial_signals: vec![],
            pools: vec![CapacityPool {
                id: workers,
                capacity: 1,
            }],
            participants: vec![
                ParticipantProtocol {
                    steps: vec![
                        ProtocolStep::AcquireCapacity {
                            pool: workers,
                            permits: 1,
                            machine: m1,
                            operation: o1,
                        },
                        ProtocolStep::WaitSignal {
                            signal: child_done,
                            machine: m1,
                            operation: o1,
                        },
                        ProtocolStep::ReleaseCapacity {
                            pool: workers,
                            permits: 1,
                        },
                    ],
                },
                ParticipantProtocol {
                    steps: vec![
                        ProtocolStep::AcquireCapacity {
                            pool: workers,
                            permits: 1,
                            machine: m2,
                            operation: o2,
                        },
                        ProtocolStep::EnableSignal(child_done),
                        ProtocolStep::ReleaseCapacity {
                            pool: workers,
                            permits: 1,
                        },
                    ],
                },
            ],
        };
        assert_eq!(
            exhausted.check().map(|f| f.cause),
            Some(ProgressFailure::CapacityExhausted)
        );

        // Scheduling the child first succeeds, but the parent can still win the slot.
        let mut child_first = exhausted.clone();
        child_first.participants.reverse();
        assert_eq!(
            child_first.check().map(|f| f.cause),
            Some(ProgressFailure::CapacityExhausted)
        );
        child_first.pools[0].capacity = 2;
        assert_eq!(child_first.check(), None);

        // Releasing the worker slot before waiting allows the child to run and complete.
        let released = exhausted.clone().with_replacement(
            0,
            ParticipantProtocol {
                steps: vec![
                    ProtocolStep::AcquireCapacity {
                        pool: workers,
                        permits: 1,
                        machine: m1,
                        operation: o1,
                    },
                    ProtocolStep::ReleaseCapacity {
                        pool: workers,
                        permits: 1,
                    },
                    ProtocolStep::WaitSignal {
                        signal: child_done,
                        machine: m1,
                        operation: o1,
                    },
                ],
            },
        );
        assert_eq!(released.check(), None);

        // Timeout on an exhausted executor cannot discharge the wait; dedicated timer pool can.
        let timer_pool = PoolId(2);
        let stuck_timeout = ProtocolComposition {
            initial_signals: vec![],
            pools: vec![CapacityPool {
                id: workers,
                capacity: 1,
            }],
            participants: vec![ParticipantProtocol {
                steps: vec![
                    ProtocolStep::AcquireCapacity {
                        pool: workers,
                        permits: 1,
                        machine: m1,
                        operation: o1,
                    },
                    ProtocolStep::WaitAlternative {
                        signals: vec![child_done],
                        timeout_pool: Some(workers),
                        machine: m1,
                        operation: o1,
                    },
                ],
            }],
        };
        assert_eq!(
            stuck_timeout.check().map(|f| f.cause),
            Some(ProgressFailure::CapacityExhausted)
        );

        let runnable_timeout = ProtocolComposition {
            initial_signals: vec![],
            pools: vec![
                CapacityPool {
                    id: workers,
                    capacity: 1,
                },
                CapacityPool {
                    id: timer_pool,
                    capacity: 1,
                },
            ],
            participants: vec![ParticipantProtocol {
                steps: vec![
                    ProtocolStep::AcquireCapacity {
                        pool: workers,
                        permits: 1,
                        machine: m1,
                        operation: o1,
                    },
                    ProtocolStep::WaitAlternative {
                        signals: vec![child_done],
                        timeout_pool: Some(timer_pool),
                        machine: m1,
                        operation: o1,
                    },
                ],
            }],
        };
        assert_eq!(runnable_timeout.check(), None);

        // A guaranteed publication on an independent worker discharges the
        // alternative even when the timeout itself cannot run.
        let mut signaled = stuck_timeout;
        signaled.participants.push(ParticipantProtocol {
            steps: vec![ProtocolStep::EnableSignal(child_done)],
        });
        assert_eq!(signaled.check(), None);
    }

    #[test]
    fn opaque_unknown_runtime_callable_cannot_discharge_waiting_consumer() {
        let (m1, o1) = site(1);
        let (m2, o2) = site(2);
        let done = SignalId(1);
        let unknown = ProtocolComposition {
            initial_signals: vec![],
            pools: vec![],
            participants: vec![
                ParticipantProtocol {
                    steps: vec![ProtocolStep::WaitSignal {
                        signal: done,
                        machine: m1,
                        operation: o1,
                    }],
                },
                ParticipantProtocol {
                    steps: vec![
                        ProtocolStep::OpaqueUnknown {
                            machine: m2,
                            operation: o2,
                        },
                        ProtocolStep::EnableSignal(done),
                    ],
                },
            ],
        };
        assert_eq!(
            unknown.check().map(|f| f.cause),
            Some(ProgressFailure::CircularCompletion)
        );
    }

    #[test]
    fn teardown_release_restores_queue_and_lease_capacity_across_replacement() {
        let (m1, o1) = site(1);
        let (m2, o2) = site(2);
        let queue_slots = PoolId(3);
        let ready = SignalId(20);

        // First phase initializes and acquires the sole queue slot, publishes readiness,
        // and releases the slot during teardown so the second phase can acquire it.
        let balanced = ProtocolComposition {
            initial_signals: vec![],
            pools: vec![CapacityPool {
                id: queue_slots,
                capacity: 1,
            }],
            participants: vec![
                ParticipantProtocol {
                    steps: vec![
                        ProtocolStep::AcquireCapacity {
                            pool: queue_slots,
                            permits: 1,
                            machine: m1,
                            operation: o1,
                        },
                        ProtocolStep::EnableSignal(ready),
                        ProtocolStep::ReleaseCapacity {
                            pool: queue_slots,
                            permits: 1,
                        },
                    ],
                },
                ParticipantProtocol {
                    steps: vec![
                        ProtocolStep::WaitSignal {
                            signal: ready,
                            machine: m2,
                            operation: o2,
                        },
                        ProtocolStep::AcquireCapacity {
                            pool: queue_slots,
                            permits: 1,
                            machine: m2,
                            operation: o2,
                        },
                        ProtocolStep::ReleaseCapacity {
                            pool: queue_slots,
                            permits: 1,
                        },
                    ],
                },
            ],
        };
        assert_eq!(balanced.check(), None);

        // Replacing the initializer with one that leaks the lease during teardown
        // exhausts capacity for the next phase.
        let leaked_teardown = balanced.with_replacement(
            0,
            ParticipantProtocol {
                steps: vec![
                    ProtocolStep::AcquireCapacity {
                        pool: queue_slots,
                        permits: 1,
                        machine: m1,
                        operation: o1,
                    },
                    ProtocolStep::EnableSignal(ready),
                ],
            },
        );
        assert_eq!(
            leaked_teardown.check().map(|f| f.cause),
            Some(ProgressFailure::CapacityExhausted)
        );
    }
}
