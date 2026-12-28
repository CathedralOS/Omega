// Support module for `synchronization`: encodes straight-line `PSISYNC\x01`
// worker traces and separate candidate lock-rank certificates for the
// synchronization checker, using an opcode namespace disjoint from saved Psi
// modules.

/// One instruction in a complete, straight-line worker. Locks and latched
/// signals each have their own identity space from 1 through 15.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Instruction {
    Acquire(u8),
    Release(u8),
    Complete(u8),
    Wait(u8),
    Return,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Evidence {
    pub executable: Vec<u8>, // `PSISYNC\x01` header + worker count + per-worker length-prefixed `(opcode, resource)` pairs.
    /// Byte i proposes the rank of lock i + 1. Outer locks rank higher.
    pub certificate: [u8; 15],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EncodeError {
    WorkerCount,      // Fewer than 1 or more than 16 workers.
    InstructionCount, // A worker has 0 or more than 64 instructions (counting the final Return).
    MissingReturn,    // A worker does not end with `Instruction::Return`.
    EarlyReturn,      // `Instruction::Return` appears before the final slot of a worker.
    ResourceId,       // Lock or signal ID outside `1..=15`.
}

/// Encode every instruction in worker order, including the final return.
/// Callers must supply entire workers. Filtering a larger program's events
/// would lose the behavior of omitted calls and control flow.
pub fn encode(workers: &[&[Instruction]], ranks: [u8; 15]) -> Result<Evidence, EncodeError> {
    if !(1..=16).contains(&workers.len()) {
        return Err(EncodeError::WorkerCount);
    }
    let mut executable = b"PSISYNC\x01".to_vec();
    executable.push(workers.len() as u8);
    for worker in workers {
        if !(1..=64).contains(&worker.len()) {
            return Err(EncodeError::InstructionCount);
        }
        let Some((Instruction::Return, body)) = worker.split_last() else {
            return Err(EncodeError::MissingReturn);
        };
        executable.push(worker.len() as u8);
        for &instruction in body {
            let (opcode, resource) = match instruction {
                Instruction::Acquire(id) => (170, id),
                Instruction::Release(id) => (171, id),
                Instruction::Complete(id) => (172, id),
                Instruction::Wait(id) => (173, id),
                Instruction::Return => return Err(EncodeError::EarlyReturn),
            };
            if !(1..=15).contains(&resource) {
                return Err(EncodeError::ResourceId);
            }
            executable.extend_from_slice(&[opcode, resource]);
        }
        executable.extend_from_slice(&[6, 0]);
    }
    Ok(Evidence {
        executable,
        certificate: ranks,
    })
}

#[cfg(test)]
mod tests {
    use super::{EncodeError, Instruction::*, encode};

    #[test]
    fn local_boolean_proposal_matches_the_source_checker() {
        // The independent compiler validates the local store, private
        // fence and true-only load before it can accept this translation.
        let worker = [Complete(1), Wait(1), Return];
        let proposal = encode(&[&worker], [0; 15]).unwrap();
        assert_eq!(
            proposal.executable,
            b"PSISYNC\x01\x01\x03\xac\x01\xad\x01\x06\x00"
        );
    }

    #[test]
    fn two_workers_match_the_shared_executable() {
        let first = [Acquire(1), Acquire(2), Release(2), Release(1), Return];
        let second = [Acquire(2), Release(2), Complete(1), Wait(1), Return];
        let ranks = [2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
        let evidence = encode(&[&first, &second], ranks).unwrap();
        assert_eq!(
            evidence.executable,
            b"PSISYNC\x01\x02\x05\xaa\x01\xaa\x02\xab\x02\xab\x01\x06\x00\x05\xaa\x02\xab\x02\xac\x01\xad\x01\x06\x00"
        );
        assert_eq!(evidence.certificate, ranks);
        // Even contradictory evidence cannot alter the executed bytes.
        let unranked = encode(&[&first, &second], [0; 15]).unwrap();
        assert_eq!(unranked.executable, evidence.executable);
        assert_eq!(unranked.certificate, [0; 15]);
    }

    #[test]
    fn rejects_truncation_and_invalid_resource_ids() {
        let encode_one = |worker: &[_]| encode(&[worker], [0; 15]);
        assert_eq!(encode_one(&[]), Err(EncodeError::InstructionCount));
        assert_eq!(encode_one(&[Acquire(1)]), Err(EncodeError::MissingReturn));
        assert_eq!(encode_one(&[Return, Return]), Err(EncodeError::EarlyReturn));
        for synchronization_operation in [Acquire(0), Release(16), Complete(0), Wait(16)] {
            assert_eq!(
                encode_one(&[synchronization_operation, Return]),
                Err(EncodeError::ResourceId)
            );
        }
    }

    #[test]
    fn bounds_include_the_return_and_apply_to_every_worker() {
        let mut full = [Complete(15); 64];
        full[63] = Return;
        let workers = [&full[..]; 17];
        assert!(encode(&workers[..16], [0; 15]).is_ok());
        assert_eq!(encode(&workers, [0; 15]), Err(EncodeError::WorkerCount));
        assert_eq!(encode(&[], [0; 15]), Err(EncodeError::WorkerCount));
        assert_eq!(
            encode(&[&full, &[Return; 65]], [0; 15]),
            Err(EncodeError::InstructionCount)
        );
    }
}
