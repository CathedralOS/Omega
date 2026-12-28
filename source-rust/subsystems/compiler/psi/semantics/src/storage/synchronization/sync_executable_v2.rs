// Support module for `synchronization`: encodes structured `PSISYNC\x02` worker
// trees (callbacks, interrupt handlers, and try-lock branches) in prefix order
// with a 64-expanded-node budget per worker.

pub use super::sync_executable::Evidence;

/// Every branch ends in a return. Callback and interrupt bodies return to
/// their explicit continuations. A try runs exactly one of its two arms.
#[derive(Debug)]
pub enum Worker<'a> {
    Return,
    Acquire(u8, &'a Self),
    Release(u8, &'a Self),
    Complete(u8, &'a Self),
    Wait(u8, &'a Self),
    Callback {
        id: u8,
        body: &'a Self,
        resume: &'a Self,
    },
    Irq {
        lock: u8,
        handler: &'a Self,
        resume: &'a Self,
    },
    Try {
        lock: u8,
        success: &'a Self,
        failure: &'a Self,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EncodeError {
    WorkerCount,  // Fewer than 1 or more than 16 workers.
    NodeCount, // Expanded prefix-order node count exceeds 64 (shared subtrees count every visit).
    ResourceId, // Lock, signal, or callback ID outside `1..=15`.
    HandlerEntry, // An `Irq` handler does not begin by acquiring its own declared lock.
}

/// Serialize each tree in prefix order. Count every occurrence of a shared
/// subtree so that the bound also limits expansion and recursion depth.
pub fn encode(workers: &[Worker<'_>], ranks: [u8; 15]) -> Result<Evidence, EncodeError> {
    if !(1..=16).contains(&workers.len()) {
        return Err(EncodeError::WorkerCount);
    }
    let mut executable = b"PSISYNC\x02".to_vec();
    executable.push(workers.len() as u8);
    for worker in workers {
        let count_at = executable.len();
        executable.push(0);
        let mut count = 0;
        worker.append(&mut executable, &mut count)?;
        executable[count_at] = count;
    }
    Ok(Evidence {
        executable,
        certificate: ranks,
    })
}

impl Worker<'_> {
    fn append(&self, bytes: &mut Vec<u8>, count: &mut u8) -> Result<(), EncodeError> {
        if *count >= 64 {
            return Err(EncodeError::NodeCount);
        }
        *count += 1;
        let (opcode, id, first, second) = match *self {
            Self::Return => {
                bytes.extend_from_slice(&[6, 0]);
                return Ok(());
            }
            Self::Acquire(id, next) => (170, id, next, None),
            Self::Release(id, next) => (171, id, next, None),
            Self::Complete(id, next) => (172, id, next, None),
            Self::Wait(id, next) => (173, id, next, None),
            Self::Callback { id, body, resume } => (174, id, body, Some(resume)),
            Self::Irq {
                lock,
                handler,
                resume,
            } => {
                if !matches!(handler, Self::Acquire(id, _) if *id == lock) {
                    return Err(EncodeError::HandlerEntry);
                }
                (175, lock, handler, Some(resume))
            }
            Self::Try {
                lock,
                success,
                failure,
            } => (176, lock, success, Some(failure)),
        };
        if !(1..=15).contains(&id) {
            return Err(EncodeError::ResourceId);
        }
        bytes.extend_from_slice(&[opcode, id]);
        first.append(bytes, count)?;
        if let Some(next) = second {
            next.append(bytes, count)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{EncodeError, Worker::*, encode};

    #[test]
    fn structured_workers_match_shared_image() {
        let workers = [
            Acquire(
                1,
                &Callback {
                    id: 3,
                    body: &Try {
                        lock: 2,
                        success: &Release(2, &Return),
                        failure: &Return,
                    },
                    resume: &Irq {
                        lock: 2,
                        handler: &Acquire(2, &Release(2, &Return)),
                        resume: &Release(1, &Return),
                    },
                },
            ),
            Acquire(2, &Complete(1, &Wait(1, &Release(2, &Return)))),
        ];
        let ranks = [2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
        let evidence = encode(&workers, ranks).unwrap();
        assert_eq!(
            evidence.executable,
            b"PSISYNC\x02\x02\x0c\xaa\x01\xae\x03\xb0\x02\xab\x02\x06\x00\x06\x00\
              \xaf\x02\xaa\x02\xab\x02\x06\x00\xab\x01\x06\x00\
              \x05\xaa\x02\xac\x01\xad\x01\xab\x02\x06\x00"
        );
        assert_eq!(evidence.certificate, ranks);
        assert_eq!(
            encode(&workers, [0; 15]).unwrap().executable,
            evidence.executable
        );
    }

    #[test]
    fn irq_starts_by_acquiring_its_declared_lock() {
        for handler in [Return, Acquire(2, &Return), Release(1, &Return)] {
            let irq = Irq {
                lock: 1,
                handler: &handler,
                resume: &Return,
            };
            assert_eq!(encode(&[irq], [0; 15]), Err(EncodeError::HandlerEntry));
        }
    }

    #[test]
    fn rejects_invalid_ids_even_in_the_second_subtree() {
        for node in [
            Acquire(16, &Return),
            Release(0, &Return),
            Complete(16, &Return),
            Wait(0, &Return),
            Callback {
                id: 0,
                body: &Return,
                resume: &Return,
            },
            Irq {
                lock: 16,
                handler: &Acquire(16, &Return),
                resume: &Return,
            },
            Try {
                lock: 0,
                success: &Return,
                failure: &Return,
            },
        ] {
            let outer = Try {
                lock: 15,
                success: &Return,
                failure: &node,
            };
            assert_eq!(
                encode(&[Return, outer], [0; 15]),
                Err(EncodeError::ResourceId)
            );
        }
    }

    #[test]
    fn bounds_count_every_worker_and_expanded_leaf() {
        assert_eq!(encode(&[], [0; 15]), Err(EncodeError::WorkerCount));
        let workers = [const { Return }; 17];
        assert_eq!(encode(&workers, [0; 15]), Err(EncodeError::WorkerCount));
        assert_eq!(
            encode(&workers[..16], [0; 15]).unwrap().executable.len(),
            57
        );

        // Five levels of shared branches expand to 31 tries and 32 returns.
        let branch = |leaf| Try {
            lock: 1,
            success: leaf,
            failure: leaf,
        };
        let first_branch = branch(&Return);
        let second_branch = branch(&first_branch);
        let third_branch = branch(&second_branch);
        let fourth_branch = branch(&third_branch);
        let fifth_branch = branch(&fourth_branch);
        let full = Complete(15, &fifth_branch);
        let evidence = encode(&[full], [0; 15]).unwrap();
        assert_eq!(evidence.executable[9], 64);
        assert_eq!(evidence.executable.len(), 138);
        let extra = Complete(15, &Complete(15, &fifth_branch));
        assert_eq!(encode(&[extra], [0; 15]), Err(EncodeError::NodeCount));
    }
}
