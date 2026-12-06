//! Compositional fixed-point progress checking across cooperating participants.
//!
//! Covers mutually dependent completion promises across packages, cyclic
//! request/reply protocols with checked initial state, provider replacements
//! that reverse wait/release order, finite worker/queue/buffer/lease capacity
//! pools through initialization and teardown, and timeout/cancellation
//! alternatives backed by runnable executors.

use super::progress::{PrivateWaitFailure, ProgressFailure};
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

    /// Run polynomial-time monotonic fixed-point progress checking over all
    /// participants. Returns `None` when every participant can complete;
    /// otherwise returns the first blocked obligation.
    pub fn check(&self) -> Option<PrivateWaitFailure> {
        let mut enabled: Vec<SignalId> = self.initial_signals.clone();
        enabled.sort_unstable();
        enabled.dedup();

        let mut available: Vec<(PoolId, usize)> =
            self.pools.iter().map(|p| (p.id, p.capacity)).collect();
        available.sort_unstable_by_key(|(id, _)| *id);

        let mut pc = vec![0usize; self.participants.len()];

        loop {
            let mut progressed = false;
            for (idx, participant) in self.participants.iter().enumerate() {
                while let Some(step) = participant.steps.get(pc[idx]) {
                    match step {
                        ProtocolStep::EnableSignal(signal) => {
                            if let Err(pos) = enabled.binary_search(signal) {
                                enabled.insert(pos, *signal);
                            }
                            pc[idx] += 1;
                            progressed = true;
                        }
                        ProtocolStep::ReleaseCapacity { pool, permits } => {
                            if let Ok(pos) = available.binary_search_by_key(pool, |(id, _)| *id) {
                                available[pos].1 = available[pos].1.saturating_add(*permits);
                            }
                            pc[idx] += 1;
                            progressed = true;
                        }
                        ProtocolStep::AcquireCapacity { pool, permits, .. } => {
                            if let Ok(pos) = available.binary_search_by_key(pool, |(id, _)| *id)
                                && available[pos].1 >= *permits
                            {
                                available[pos].1 -= *permits;
                                pc[idx] += 1;
                                progressed = true;
                            } else {
                                break;
                            }
                        }
                        ProtocolStep::WaitSignal { signal, .. } => {
                            if enabled.binary_search(signal).is_ok() {
                                pc[idx] += 1;
                                progressed = true;
                            } else {
                                break;
                            }
                        }
                        ProtocolStep::WaitAlternative {
                            signals,
                            timeout_pool,
                            ..
                        } => {
                            let signal_ready =
                                signals.iter().any(|s| enabled.binary_search(s).is_ok());
                            let timeout_runnable = timeout_pool.is_some_and(|pool| {
                                available
                                    .binary_search_by_key(&pool, |(id, _)| *id)
                                    .is_ok_and(|pos| available[pos].1 >= 1)
                            });
                            if signal_ready || timeout_runnable {
                                pc[idx] += 1;
                                progressed = true;
                            } else {
                                break;
                            }
                        }
                        ProtocolStep::OpaqueUnknown { .. } => {
                            // Unknown runtime callables never discharge downstream waits.
                            break;
                        }
                    }
                }
            }
            if !progressed {
                break;
            }
        }

        // Classify any stuck participant in deterministic order: capacity
        // exhaustion takes precedence over signal waits blocked on that
        // exhausted participant, and both precede opaque unknown steps.
        let mut first_capacity = None;
        let mut first_circular = None;
        let mut first_unknown = None;
        for (idx, participant) in self.participants.iter().enumerate() {
            let Some(stuck) = participant.steps.get(pc[idx]) else {
                continue;
            };
            match stuck {
                ProtocolStep::AcquireCapacity {
                    machine, operation, ..
                }
                | ProtocolStep::WaitAlternative {
                    timeout_pool: Some(_),
                    machine,
                    operation,
                    ..
                } => {
                    first_capacity.get_or_insert(PrivateWaitFailure {
                        machine: *machine,
                        operation: *operation,
                        cause: ProgressFailure::CapacityExhausted,
                    });
                }
                ProtocolStep::WaitSignal {
                    machine, operation, ..
                }
                | ProtocolStep::WaitAlternative {
                    timeout_pool: None,
                    machine,
                    operation,
                    ..
                } => {
                    first_circular.get_or_insert(PrivateWaitFailure {
                        machine: *machine,
                        operation: *operation,
                        cause: ProgressFailure::CircularCompletion,
                    });
                }
                ProtocolStep::OpaqueUnknown { machine, operation } => {
                    first_unknown.get_or_insert(PrivateWaitFailure {
                        machine: *machine,
                        operation: *operation,
                        cause: ProgressFailure::UnprovedContinuation,
                    });
                }
                ProtocolStep::EnableSignal(_) | ProtocolStep::ReleaseCapacity { .. } => {}
            }
        }
        if let Some(failure) = first_capacity.or(first_circular).or(first_unknown) {
            return Some(failure);
        }
        self.check_capacity_interleaving_deadlocks()
    }

    /// Detect non-monotonic interleaving deadlocks over capacity pools that a
    /// greedy serial schedule can miss:
    /// 1. Cross-pool acquisition cycles (`A < B` in one participant, `B < A` in another).
    /// 2. Multi-permit same-pool contention where participants hold permits while
    ///    acquiring additional permits from the same pool and their simultaneous
    ///    holds leave fewer permits than the smallest pending re-acquisition.
    fn check_capacity_interleaving_deadlocks(&self) -> Option<PrivateWaitFailure> {
        if self.pools.is_empty() || self.participants.is_empty() {
            return None;
        }
        let mut pool_ids: Vec<PoolId> = self.pools.iter().map(|p| p.id).collect();
        pool_ids.sort_unstable();
        pool_ids.dedup();
        let pool_index = |id: PoolId| pool_ids.binary_search(&id).ok();

        let mut adj: Vec<Vec<(usize, MachineId, OperationId)>> = vec![Vec::new(); pool_ids.len()];
        // Per-pool list of `(held_before_reacquire, requested_permits, machine, operation)`
        // for participants that acquire additional permits while already holding >= 1.
        let mut nested_acquires: Vec<Vec<(usize, usize, MachineId, OperationId)>> =
            vec![Vec::new(); pool_ids.len()];

        for participant in &self.participants {
            let mut held = vec![0usize; pool_ids.len()];
            let mut max_nested_for_participant: Vec<
                Option<(usize, usize, MachineId, OperationId)>,
            > = vec![None; pool_ids.len()];
            for step in &participant.steps {
                match step {
                    ProtocolStep::AcquireCapacity {
                        pool,
                        permits,
                        machine,
                        operation,
                    } if *permits > 0 => {
                        let Some(dst) = pool_index(*pool) else {
                            continue;
                        };
                        for (src, &count) in held.iter().enumerate() {
                            if count > 0 && src != dst {
                                adj[src].push((dst, *machine, *operation));
                            }
                        }
                        if held[dst] > 0 {
                            let candidate = (held[dst], *permits, *machine, *operation);
                            match max_nested_for_participant[dst] {
                                None => max_nested_for_participant[dst] = Some(candidate),
                                Some((prev_held, prev_req, _, _))
                                    if held[dst] > prev_held
                                        || (held[dst] == prev_held && *permits > prev_req) =>
                                {
                                    max_nested_for_participant[dst] = Some(candidate);
                                }
                                Some(_) => {}
                            }
                        }
                        held[dst] = held[dst].saturating_add(*permits);
                    }
                    ProtocolStep::ReleaseCapacity { pool, permits } => {
                        if let Some(idx) = pool_index(*pool) {
                            held[idx] = held[idx].saturating_sub(*permits);
                        }
                    }
                    _ => {}
                }
            }
            for (p_idx, entry) in max_nested_for_participant.into_iter().enumerate() {
                if let Some(entry) = entry {
                    nested_acquires[p_idx].push(entry);
                }
            }
        }

        // 1. Cross-pool cycle detection via iterative 3-color DFS.
        let mut color = vec![0u8; pool_ids.len()];
        for start in 0..pool_ids.len() {
            if color[start] != 0 {
                continue;
            }
            color[start] = 1;
            let mut stack = vec![(start, 0usize)];
            while let Some((u, next_idx)) = stack.last_mut() {
                let u = *u;
                if *next_idx < adj[u].len() {
                    let (v, machine, operation) = adj[u][*next_idx];
                    *next_idx += 1;
                    if color[v] == 1 {
                        return Some(PrivateWaitFailure {
                            machine,
                            operation,
                            cause: ProgressFailure::LockOrderCycle,
                        });
                    }
                    if color[v] == 0 {
                        color[v] = 1;
                        stack.push((v, 0));
                    }
                } else {
                    color[u] = 2;
                    stack.pop();
                }
            }
        }

        // 2. Same-pool multi-permit contention check.
        for (p_idx, entries) in nested_acquires.iter().enumerate() {
            if entries.is_empty() {
                continue;
            }
            let capacity = self
                .pools
                .iter()
                .find(|p| p.id == pool_ids[p_idx])
                .map_or(0, |p| p.capacity);
            let total_held: usize = entries
                .iter()
                .fold(0usize, |acc, &(h, _, _, _)| acc.saturating_add(h));
            let min_req = entries.iter().map(|&(_, req, _, _)| req).min().unwrap_or(0);
            if total_held.saturating_add(min_req) > capacity {
                let (_, _, machine, operation) = entries[0];
                return Some(PrivateWaitFailure {
                    machine,
                    operation,
                    cause: ProgressFailure::CapacityExhausted,
                });
            }
        }
        None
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
