// Defines target-neutral callable target identities, signature shape mismatches, and published termination/crash policies.

use crate::{BoundaryMachineId, MachineId};

// Call obligations and runtime lowering use the same two declaration
// namespaces. Keeping this existing target identity in the shared vocabulary
// lets check tables name a boundary without depending on the artifact crate.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum TargetMachineCallable {
    Machine(MachineId),
    Boundary(BoundaryMachineId),
}

/// A known mismatch between two already-resolved callable signatures.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CallableShapeMismatch {
    GenericArity { required: usize, actual: usize },
    ParameterArity { required: usize, actual: usize },
    ParameterMode { position: usize },
    ParameterType { position: usize },
    ReturnType,
}

impl From<MachineId> for TargetMachineCallable {
    fn from(machine: MachineId) -> Self {
        Self::Machine(machine)
    }
}

/// The termination promise a callable publishes. A local body proof is kept
/// separately; absence of a promise never asserts that execution will finish.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Termination {
    Terminates,
    NoGuarantee,
}

/// Whether a callable publishes its complete crash routes. An open static
/// requirement grants no closed runtime crash promise.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CallableCrashPolicy {
    Closed,
    Open,
}
