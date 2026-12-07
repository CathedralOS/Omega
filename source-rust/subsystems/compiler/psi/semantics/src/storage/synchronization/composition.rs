//! Compositional fixed-point progress checking across cooperating participants.
//!
//! Covers mutually dependent completion promises across packages, cyclic
//! request/reply protocols with checked initial state, provider replacements
//! that reverse wait/release order, finite worker/queue/buffer/lease capacity
//! pools through initialization and teardown, and timeout/cancellation
//! alternatives backed by runnable executors.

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
    pub id: PoolId,
    pub capacity: usize,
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
    pub initial_signals: Vec<SignalId>,
    pub pools: Vec<CapacityPool>,
    pub participants: Vec<ParticipantProtocol>,
}

impl ProtocolComposition {
    /// Replace one participant's protocol (e.g. provider replacement or upgrade)
    /// and re-check the closed composition.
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
