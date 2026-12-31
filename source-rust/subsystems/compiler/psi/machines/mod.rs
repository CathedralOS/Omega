// Executable Psi machines live here: each `TerminalMachine` pairs a
// declaration `MachineContract` with a control-flow graph of `Block`s, where
// every block runs a straight-line sequence of `Operation`s and ends at one
// `Terminator`. Submodules split out call-site views (`calls`), effect and
// write-frame dependency algebras (`effect_contracts`), operation helpers and
// reachability queries (`operations`), low-level primitive payloads
// (`primitives`), and loop-ranking witnesses (`ranking`).
//
// Obligations attach to an `ExecutionSite`: either a specific `OperationId`
// or a `BlockId`, where a block coordinate always means that block's
// terminator — after all of its operations have run and before any outgoing
// edge is selected.

// This module owns only the portable machine IR types and read-only
// projections over them. Lowering from source, obligation checking, and
// native code generation consume these structures from their own crates.

//! Executable Psi machines, their blocks, operations, invocations and successor edges.

mod block;
pub mod body_slab;
pub use body_slab::{
    BlockRow, CompactScalarType, MachineBodySpan, OpRow, Span32, TermRow, WaveBodyBuilder,
    WaveBodySlab, WaveBodyTable,
};
mod calls;
#[path = "effect-contracts/effect_contracts.rs"]
pub mod effect_contracts;
mod machine;
mod module_slab;
mod operation;
mod operations;
mod primitives;
pub(crate) mod ranking;
mod terminator;

pub(crate) use calls::{call_contexts, invocations};
pub use calls::{direct_calls, generic_calls};
pub use module_slab::{
    ModuleSlab, SlabItem, SlabOption, SlabRange, ThinList, pack_slab_items, pack_slab_options,
    pack_slab_ranges, pack_slab_ranges_dedup, pack_thin_lists_dedup, rehome_thin_list,
};
use operations::{operands, operation_result};
pub(crate) use operations::{record_field, scalar_case_field};
pub(crate) use primitives::{atomic, float_result_policy, register_access, trapping_integer};

/// The instruction or terminator whose execution consumes an obligation.
/// A block coordinate names its terminator, after its operations and before
/// choosing an outgoing edge; it never names block entry or one chosen edge.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ExecutionSite {
    Block(semantic_vocabulary::BlockId),
    Operation(semantic_vocabulary::OperationId),
}

impl From<semantic_vocabulary::OperationId> for ExecutionSite {
    fn from(operation: semantic_vocabulary::OperationId) -> Self {
        Self::Operation(operation)
    }
}

pub use atomic::{AtomicAccessEvent, AtomicReadModifyWrite, FenceOrdering, MemoryOrdering};
pub use block::AssemblyExitConstraint;
pub use float_result_policy::FloatResultPolicy;
pub use invocations::{
    BoundaryInvocation, BoundaryInvocationCompletion, CallableInvocation, CallableInvocationInputs,
    ExternalReach, ModuleInvocation, ModuleInvocationInputs,
};
pub use machine::{Block, TerminalMachine, structural_parameter_position};
pub use operation::{
    ByteSequenceOperand, ElementViewRegion, Operation, OperationKind, OperationResult,
    ReferenceStorageView, StorageLocationQuery, StructuralOperationResult,
    StructuralResultClaimBinding, StructuralStoreDisposition,
};
pub use ranking::{
    TerminalBlockNaturalRank, TerminalIntegerRankValue, TerminalNaturalCycle,
    TerminalNaturalRankComparison, TerminalNaturalRankEdge, TerminalRankedScc,
    TerminalSynchronizationRetryCycle, TerminalSynchronizationRetryEdge,
    TerminalSynchronizationRetryKind,
};
pub use record_field::{RecordFieldInitializer, RecordFieldValue};
pub use register_access::RegisterAccessEvent;
pub use scalar_case_field::ScalarCaseField;
pub use semantic_vocabulary::TargetMachineCallable;
pub use terminator::{CrashCause, StructuralCaseSuccessorEdge, SuccessorEdge, Terminator};
pub use trapping_integer::{TrappingIntegerOperation, TrappingIntegerPrimitive};
