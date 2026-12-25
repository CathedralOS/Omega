//! Synchronization inputs and diagnostics shared by source and execution admission.
use semantic_vocabulary::{BlockId, BoundaryMachineId, MachineId, OperationId};

#[derive(Clone, Copy)]
pub struct PausedCall {
    pub machine: MachineId,     // Active machine on the paused call stack.
    pub block: BlockId,         // Block containing the suspended invocation.
    pub operation: OperationId, // Suspended call operation; resumption starts at position + 1.
}

pub enum ProgressStart<'a> {
    Entry(MachineId),
    /// Active call sites from the outermost caller down to the pending host call.
    Readiness {
        entry: MachineId,
        callers: &'a [PausedCall],
        parked: PausedCall,
        boundary: BoundaryMachineId,
    },
}

impl From<MachineId> for ProgressStart<'_> {
    fn from(value: MachineId) -> Self {
        Self::Entry(value)
    }
}

/// An independent export can leave facts about storage received from its
/// caller open. An executable must establish them before entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProgressScope {
    OpenInterface,
    Executable,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProgressFailure {
    /// Every retry observes a value that keeps the wait blocked.
    Deadlock,
    TokenCrash,
    TokenBackEdge,
    TokenEscape,
    TokenSuspend,
    MaskedWait,
    TokenAlias,
    UnknownCallback,
    /// A private cell has no other writer and its first observation could
    /// block. No available fact excludes the retry.
    Unproved,
    /// The activation borrows this resource and has no admitted enabler.
    UnprovedExternal,
    /// This receiving call did not establish the selected supplier's progress condition.
    UnprovedImport,
    /// The unfinished execution path lacks the facts needed to discharge a reachable wait.
    UnprovedContinuation,
    /// Strict lock acquisition constraints form a cycle across concurrent participants.
    LockOrderCycle,
    /// Cooperating participants have mutually dependent completion promises with no enabling start.
    CircularCompletion,
    /// Finite worker, queue, buffer, lease, or timeout capacity is exhausted by waiting participants.
    CapacityExhausted,
}

impl ProgressFailure {
    pub fn detail(self) -> &'static str {
        match self {
            Self::TokenCrash => "a recoverable crash can strand a live synchronization token",
            Self::TokenBackEdge => {
                "a live synchronization token crosses an unranked terminates? back-edge"
            }
            Self::TokenEscape => {
                "a synchronization token escapes into shared storage or foreign code"
            }
            Self::TokenSuspend => {
                "a live synchronization token cannot be held across an internal activation park"
            }
            Self::MaskedWait => "blocking or suspension is forbidden while interrupts are masked",
            Self::TokenAlias => "possibly overlapping resource paths form a token-wait cycle",
            Self::UnknownCallback => "a callback has no checked synchronization contract",
            Self::Deadlock => {
                "the wait keeps retrying on unchanged private atomic storage and no other participant can release it"
            }
            Self::Unproved => {
                "the observed values may keep the wait blocked and no other participant can change the deciding private storage"
            }
            Self::UnprovedContinuation => {
                "the state after the preceding operations does not establish what lets this wait finish"
            }
            Self::UnprovedImport => {
                "the receiving call has no checked discharge of the selected supplier's progress condition"
            }
            Self::UnprovedExternal => {
                "the wait depends on supplied storage and no checked or admitted action establishes progress"
            }
            Self::LockOrderCycle => "synchronization deadlock risk: held tokens form a wait cycle",
            Self::CircularCompletion => {
                "cooperating participants wait on mutually dependent completion obligations with no enabling action"
            }
            Self::CapacityExhausted => {
                "waiting participants exhaust the finite capacity needed by any enabling or timeout action"
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PrivateWaitFailure {
    pub machine: MachineId, // Machine containing the failing wait or unproved continuation.
    pub operation: OperationId, // Operation where progress could not be proved.
    pub cause: ProgressFailure, // Specific reason the wait failed to discharge.
}

impl std::fmt::Display for PrivateWaitFailure {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let header = match self.cause {
            ProgressFailure::Deadlock => "synchronization deadlock",
            ProgressFailure::TokenCrash
            | ProgressFailure::TokenBackEdge
            | ProgressFailure::TokenEscape
            | ProgressFailure::TokenSuspend
            | ProgressFailure::MaskedWait => "synchronization violation",
            ProgressFailure::TokenAlias
            | ProgressFailure::UnknownCallback
            | ProgressFailure::Unproved
            | ProgressFailure::UnprovedExternal
            | ProgressFailure::UnprovedImport
            | ProgressFailure::UnprovedContinuation
            | ProgressFailure::LockOrderCycle
            | ProgressFailure::CircularCompletion
            | ProgressFailure::CapacityExhausted => "cannot prove synchronization progress",
        };
        write!(
            formatter,
            "{header} in machine {} at operation {}: {}",
            self.machine.get(),
            self.operation.get(),
            self.cause.detail()
        )
    }
}
