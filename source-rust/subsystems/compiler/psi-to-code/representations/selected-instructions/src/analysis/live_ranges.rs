// Pre-allocation live-range facts (`LiveRangePlan`, `FunctionLiveRanges`,
// `VirtualLiveRange`, `ArchitecturalUnitLiveRange`) and compressed virtual
// interference tables (`VirtualInterferences`).
//
// We assign every block a contiguous `BlockPointDomain` of `LiveRangePoint`
// coordinates so virtual-register fragments, architectural-unit actions,
// tied use-def pairs, and early-clobber constraints all speak the same dense
// point space. Each function's live-range record is wrapped in `Arc` so
// pressure-recovery rewrites only recompute the function they mutate, while
// `interference` stores symmetric virtual-register interference pairs in a
// run-compressed table (`interference.rs`) instead of a flat pair array.

// A `LiveRangePlan` binds directly to the shared `Arc<SelectedInstructionPlan>`
// it describes and records no separate liveness identity: liveness is a pure
// function of the selected plan, so pointer-or-structural agreement on
// `selected` already settles whether live ranges match the current program.

mod interference;
pub use interference::VirtualInterferences;

use crate::LivenessPosition;
use crate::{SelectedBlockId, SelectedInstructionId, VirtualRegisterId};
use optimization_core::OptimizationUnitIdentity;
use register_model::{RegisterClassId, RegisterOperandAccess, RegisterUnitId, RegisterViewId};
use semantic_vocabulary::{BlockId, EdgeId, MachineId, WorkScheduleIdentity};
use target::NativeTarget;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LiveRangePoint(pub u32);

#[derive(Debug, Clone)]
pub struct LiveRangePlan {
    pub selected: std::sync::Arc<crate::SelectedInstructionPlan>,
    pub optimization_unit: OptimizationUnitIdentity,
    pub work_schedule: WorkScheduleIdentity,
    pub target: NativeTarget,
    pub functions: Vec<std::sync::Arc<FunctionLiveRanges>>,
}

impl PartialEq for LiveRangePlan {
    fn eq(&self, other: &Self) -> bool {
        self.target == other.target
            && self.optimization_unit == other.optimization_unit
            && self.work_schedule == other.work_schedule
            && self.functions.len() == other.functions.len()
            && (std::sync::Arc::ptr_eq(&self.selected, &other.selected)
                || self.selected == other.selected)
            && self
                .functions
                .iter()
                .zip(&other.functions)
                .all(|(left, right)| std::sync::Arc::ptr_eq(left, right) || left == right)
    }
}

impl Eq for LiveRangePlan {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionLiveRanges {
    pub machine: MachineId,
    pub block_domains: Vec<BlockPointDomain>,
    pub virtual_registers: Vec<VirtualLiveRange>,
    pub tied_pairs: Vec<DistinctUseDefTie>,
    pub edge_transfers: Vec<EdgeRegisterTransfer>,
    pub copy_affinities: Vec<CopyAffinity>,
    pub consecutive_tuples: Vec<ConsecutiveRegisterTuple>,
    pub early_clobbers: Vec<EarlyClobberConstraint>,
    pub architectural_units: Vec<ArchitecturalUnitLiveRange>,
    pub interference: VirtualInterferences,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct EdgeRegisterTransfer {
    pub source: SelectedBlockId,
    pub target: SelectedBlockId,
    pub psi_edge: EdgeId,
    pub argument: VirtualRegisterId,
    pub parameter: VirtualRegisterId,
    pub class: RegisterClassId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct CopyAffinity {
    pub block: SelectedBlockId,
    pub instruction: SelectedInstructionId,
    pub source: VirtualRegisterId,
    pub destination: VirtualRegisterId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct ConsecutiveRegisterTuple {
    pub count: u8, // Number of active leading entries in `registers` (`<= 4`).
    pub registers: [VirtualRegisterId; 4], // Must be allocated to consecutive physical registers.
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct EarlyClobberConstraint {
    pub block: SelectedBlockId,
    pub position: LivenessPosition,
    pub instruction: SelectedInstructionId,
    pub early_point: LiveRangePoint,
    pub def_operand: u16,
    pub def_virtual_register: VirtualRegisterId,
    pub def_class: RegisterClassId,
    pub def_point: LiveRangePoint,
    pub uses: Vec<EarlyClobberUse>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct EarlyClobberUse {
    pub operand: u16,
    pub virtual_register: VirtualRegisterId,
    pub class: RegisterClassId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct DistinctUseDefTie {
    pub block: SelectedBlockId,
    pub position: LivenessPosition,
    pub instruction: SelectedInstructionId,
    pub use_operand: u16,
    pub use_virtual_register: VirtualRegisterId,
    pub use_point: LiveRangePoint,
    pub def_operand: u16,
    pub def_virtual_register: VirtualRegisterId,
    pub def_point: LiveRangePoint,
    pub class: RegisterClassId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BlockPointDomain {
    pub block: SelectedBlockId,
    pub source_block: BlockId,
    pub start: LiveRangePoint,
    pub end: LiveRangePoint,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VirtualLiveRange {
    pub virtual_register: VirtualRegisterId,
    pub class: RegisterClassId,
    pub occurrences: Vec<VirtualOccurrence>,
    pub fixed_constraints: Vec<VirtualFixedConstraint>,
    pub fragments: Vec<LiveRangeFragment>,
    pub edge_connectors: Vec<LiveRangeEdgeConnector>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VirtualOccurrence {
    pub position: LivenessPosition,
    pub point: LiveRangePoint,
    pub instruction: SelectedInstructionId,
    pub operand: u16,
    pub access: RegisterOperandAccess,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VirtualFixedConstraintSite {
    Entry,
    Operand {
        position: LivenessPosition,
        point: LiveRangePoint,
        instruction: SelectedInstructionId,
        operand: u16,
        access: RegisterOperandAccess,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VirtualFixedConstraint {
    pub site: VirtualFixedConstraintSite,
    pub view: RegisterViewId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LiveRangeFragment {
    pub block: SelectedBlockId,
    pub start: LiveRangePoint,
    pub end: LiveRangePoint,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LiveRangeEdgeConnector {
    pub source: SelectedBlockId,
    pub terminator: SelectedInstructionId,
    pub polarity_ordinal: u8,
    pub psi_edge: Option<EdgeId>,
    pub target: SelectedBlockId,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArchitecturalUnitLiveRange {
    pub unit: RegisterUnitId,
    pub actions: Vec<ArchitecturalUnitAction>,
    pub fragments: Vec<LiveRangeFragment>,
    pub edge_connectors: Vec<LiveRangeEdgeConnector>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ArchitecturalUnitAction {
    pub block: SelectedBlockId,
    pub position: LivenessPosition,
    pub point: LiveRangePoint,
    pub instruction: SelectedInstructionId,
    pub kind: ArchitecturalUnitActionKind,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ArchitecturalUnitActionKind {
    Use,
    Def,
    Clobber,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct VirtualInterference {
    pub lower: VirtualRegisterId, // Canonicalized so `lower < higher` in sorted interference tables.
    pub higher: VirtualRegisterId, // Always strictly greater than `lower` once canonicalized.
}
