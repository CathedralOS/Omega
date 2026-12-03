//! First-floor exclusive lock-order summaries and cycle checking.
//!
//! Each machine body is summarized once, callee-first, by a forward dataflow
//! pass that joins possibly-held locks by union and definitely-written release
//! stores by intersection. Work is polynomial in the size of the body and the
//! locks it touches, with no path-count or lock-count cutoff.

mod analyzer;
mod checks;
#[cfg(test)]
mod tests;
mod transfer;
mod types;

pub use checks::{
    check_concurrent_lock_order, check_interrupt_preemption, check_lock_order, lock_order_summary,
    lock_order_summary_masked,
};
pub use types::{
    LockOrderEdge, LockOrderSummary, LockResource, LockSubject, ReturnedGuardReference,
};
pub(in crate::storage::synchronization) use types::{ProtocolEvent, ReturnedGuardLock};

use analyzer::{Analyzer, GuardBinding, LockBinding, MaskState};
#[cfg(test)]
use checks::{check_worker_protocols, find_cycle};
use checks::{
    dedup_edges, dedup_unmasked, exclusive_acquisition, find_machine_by_reach_arg, insert_edge,
    insert_unmasked, signal_wait, substitute_resource,
};
use transfer::{
    apply_atomic_store, apply_callee_summary, bind_returned_guard, capture_argument_binding,
    declared_callee_may_crash, intersect_stores, match_record_field, must_execute_without_crash,
    propagate_edge, resolve_callback_targets, resolve_reference_or_resource, resolve_resource,
    rpo_reachable_blocks, substitute_binding, substitute_in_bindings, union_held,
};

use super::composition::{
    CapacityPool, ParticipantProtocol, PoolId, ProtocolComposition, ProtocolStep, SignalId,
};
use super::facts::Facts;
use super::progress::{PrivateWaitFailure, ProgressFailure};
use super::selected::{SelectedCall, Summaries};
use super::spin::{CellUpdate, SpinCondition, SpinWait, constant};
use crate::synchronization::Scalar;
use language_core::inline_assembly::AsmInterruptControlKind;
use language_core::sealed_intrinsics::ActivationOperation;
use semantic_vocabulary::{BlockId, BoundaryMachineId, MachineId, OperationId, PlaceId, ValueId};
use terminal_psi::{
    AtomicAccessEvent, CheckedBoundaryExecution, ClosedReachArgument, Operation, OperationKind,
    RegisterAccessEvent, StructuralAccess, StructuralArgument, StructuralPathSegment,
    TargetMachineCallable, TerminalActivationOrigin, TerminalAffineCleanupAction, TerminalMachine,
    TerminalModule, Terminator,
};
