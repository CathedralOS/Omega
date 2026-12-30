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

/// Compact half-open slice range `[start, start + len)` into a flat CSR slab on `FunctionLiveRanges`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct LiveRangeSlice {
    pub start: u32,
    pub len: u32,
}

impl LiveRangeSlice {
    pub const EMPTY: Self = Self { start: 0, len: 0 };

    #[inline]
    pub fn from_parts(start: usize, len: usize) -> Self {
        Self {
            start: u32::try_from(start).expect("live-range slab offset fits in u32"),
            len: u32::try_from(len).expect("live-range slab slice length fits in u32"),
        }
    }

    #[inline]
    pub fn as_range(self) -> std::ops::Range<usize> {
        let start = self.start as usize;
        start..start + self.len as usize
    }

    #[inline]
    pub fn is_empty(self) -> bool {
        self.len == 0
    }

    #[inline]
    pub fn len(self) -> usize {
        self.len as usize
    }
}

/// Keep the allocation rows in block order. Index the first interval covering
/// each new stretch of points. Block-local scalar ranges can share a start.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct BlockDomains {
    rows: Box<[BlockPointDomain]>,
    by_end: Box<[usize]>,
}

impl From<Vec<BlockPointDomain>> for BlockDomains {
    fn from(rows: Vec<BlockPointDomain>) -> Self {
        let mut by_end: Vec<_> = (0..rows.len()).collect();
        by_end.sort_unstable_by_key(|&index| (rows[index].start, index));
        let mut covered = LiveRangePoint(0);
        by_end.retain(|&index| {
            let domain = &rows[index];
            if domain.end <= covered || domain.start >= domain.end {
                return false;
            }
            covered = domain.end;
            true
        });
        Self {
            rows: rows.into(),
            by_end: by_end.into(),
        }
    }
}

impl FromIterator<BlockPointDomain> for BlockDomains {
    fn from_iter<Rows: IntoIterator<Item = BlockPointDomain>>(rows: Rows) -> Self {
        rows.into_iter().collect::<Vec<_>>().into()
    }
}

impl std::ops::Deref for BlockDomains {
    type Target = [BlockPointDomain];

    fn deref(&self) -> &Self::Target {
        &self.rows
    }
}

impl<'a> IntoIterator for &'a BlockDomains {
    type Item = &'a BlockPointDomain;
    type IntoIter = std::slice::Iter<'a, BlockPointDomain>;

    fn into_iter(self) -> Self::IntoIter {
        self.rows.iter()
    }
}

#[derive(Debug, Clone)]
pub struct FunctionLiveRanges {
    pub machine: MachineId,
    pub block_domains: BlockDomains,
    pub virtual_registers: Vec<VirtualLiveRange>,
    pub virtual_occurrences: Box<[VirtualOccurrence]>,
    pub virtual_fixed_constraints: Box<[VirtualFixedConstraint]>,
    pub virtual_fragments: Box<[LiveRangeFragment]>,
    pub virtual_edge_connectors: Box<[LiveRangeEdgeConnector]>,
    pub tied_pairs: Vec<DistinctUseDefTie>,
    pub edge_transfers: Vec<EdgeRegisterTransfer>,
    pub copy_affinities: Vec<CopyAffinity>,
    pub consecutive_tuples: Vec<ConsecutiveRegisterTuple>,
    pub early_clobbers: Vec<EarlyClobberConstraint>,
    pub architectural_units: Vec<ArchitecturalUnitLiveRange>,
    pub arch_actions: Box<[ArchitecturalUnitAction]>,
    pub arch_fragments: Box<[LiveRangeFragment]>,
    pub arch_edge_connectors: Box<[LiveRangeEdgeConnector]>,
    pub interference: VirtualInterferences,
}

impl PartialEq for FunctionLiveRanges {
    fn eq(&self, other: &Self) -> bool {
        self.machine == other.machine
            && self.block_domains == other.block_domains
            && self.virtual_registers.len() == other.virtual_registers.len()
            && self.tied_pairs == other.tied_pairs
            && self.edge_transfers == other.edge_transfers
            && self.copy_affinities == other.copy_affinities
            && self.consecutive_tuples == other.consecutive_tuples
            && self.early_clobbers == other.early_clobbers
            && self.architectural_units.len() == other.architectural_units.len()
            && self.interference == other.interference
            && self
                .virtual_registers
                .iter()
                .zip(&other.virtual_registers)
                .all(|(left, right)| {
                    left.virtual_register == right.virtual_register
                        && left.class == right.class
                        && self.occurrences(left) == other.occurrences(right)
                        && self.fixed_constraints(left) == other.fixed_constraints(right)
                        && self.fragments(left) == other.fragments(right)
                        && self.edge_connectors(left) == other.edge_connectors(right)
                })
            && self
                .architectural_units
                .iter()
                .zip(&other.architectural_units)
                .all(|(left, right)| {
                    left.unit == right.unit
                        && self.arch_actions(left) == other.arch_actions(right)
                        && self.arch_fragments(left) == other.arch_fragments(right)
                        && self.arch_edge_connectors(left) == other.arch_edge_connectors(right)
                })
    }
}

impl Eq for FunctionLiveRanges {}

impl FunctionLiveRanges {
    pub fn range_for(&self, register: VirtualRegisterId) -> Option<&VirtualLiveRange> {
        self.virtual_registers
            .get(register.0 as usize)
            .filter(|range| range.virtual_register == register)
    }

    #[inline]
    pub fn occurrences(&self, range: &VirtualLiveRange) -> &[VirtualOccurrence] {
        &self.virtual_occurrences[range.occurrences.as_range()]
    }

    #[inline]
    pub fn fixed_constraints(&self, range: &VirtualLiveRange) -> &[VirtualFixedConstraint] {
        &self.virtual_fixed_constraints[range.fixed_constraints.as_range()]
    }

    #[inline]
    pub fn fragments(&self, range: &VirtualLiveRange) -> &[LiveRangeFragment] {
        &self.virtual_fragments[range.fragments.as_range()]
    }

    #[inline]
    pub fn edge_connectors(&self, range: &VirtualLiveRange) -> &[LiveRangeEdgeConnector] {
        &self.virtual_edge_connectors[range.edge_connectors.as_range()]
    }

    #[inline]
    pub fn arch_actions(&self, unit: &ArchitecturalUnitLiveRange) -> &[ArchitecturalUnitAction] {
        &self.arch_actions[unit.actions.as_range()]
    }

    #[inline]
    pub fn arch_fragments(&self, unit: &ArchitecturalUnitLiveRange) -> &[LiveRangeFragment] {
        &self.arch_fragments[unit.fragments.as_range()]
    }

    #[inline]
    pub fn arch_edge_connectors(
        &self,
        unit: &ArchitecturalUnitLiveRange,
    ) -> &[LiveRangeEdgeConnector] {
        &self.arch_edge_connectors[unit.edge_connectors.as_range()]
    }

    /// Half-open point lookup independent of the block storage order.
    #[inline]
    pub fn block_domain_at(&self, point: LiveRangePoint) -> Option<&BlockPointDomain> {
        let domains = &self.block_domains;
        let index = domains
            .by_end
            .partition_point(|&index| domains[index].end <= point);
        let domain = &domains[*domains.by_end.get(index)?];
        (domain.start <= point).then_some(domain)
    }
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VirtualLiveRange {
    pub virtual_register: VirtualRegisterId,
    pub class: RegisterClassId,
    pub occurrences: LiveRangeSlice,
    pub fixed_constraints: LiveRangeSlice,
    pub fragments: LiveRangeSlice,
    pub edge_connectors: LiveRangeSlice,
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ArchitecturalUnitLiveRange {
    pub unit: RegisterUnitId,
    pub actions: LiveRangeSlice,
    pub fragments: LiveRangeSlice,
    pub edge_connectors: LiveRangeSlice,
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

#[cfg(test)]
mod tests {
    use super::*;

    fn ranges_with_domains(block_domains: Vec<BlockPointDomain>) -> FunctionLiveRanges {
        FunctionLiveRanges {
            machine: MachineId::new(1).unwrap(),
            block_domains: block_domains.into(),
            virtual_registers: Vec::new(),
            virtual_occurrences: Box::new([]),
            virtual_fixed_constraints: Box::new([]),
            virtual_fragments: Box::new([]),
            virtual_edge_connectors: Box::new([]),
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities: Vec::new(),
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
            architectural_units: Vec::new(),
            arch_actions: Box::new([]),
            arch_fragments: Box::new([]),
            arch_edge_connectors: Box::new([]),
            interference: VirtualInterferences::default(),
        }
    }

    #[test]
    fn block_domain_at_handles_hits_and_gaps_in_either_block_order() {
        let first_domain = BlockPointDomain {
            block: SelectedBlockId(0),
            source_block: BlockId::new(1).unwrap(),
            start: LiveRangePoint(0),
            end: LiveRangePoint(4),
        };
        let second_domain = BlockPointDomain {
            block: SelectedBlockId(1),
            source_block: BlockId::new(2).unwrap(),
            start: LiveRangePoint(6),
            end: LiveRangePoint(10),
        };
        let sorted = ranges_with_domains(vec![first_domain, second_domain]);
        assert_eq!(
            sorted
                .block_domain_at(LiveRangePoint(0))
                .map(|domain| domain.block),
            Some(SelectedBlockId(0))
        );
        assert_eq!(
            sorted
                .block_domain_at(LiveRangePoint(3))
                .map(|domain| domain.block),
            Some(SelectedBlockId(0))
        );
        assert_eq!(sorted.block_domain_at(LiveRangePoint(4)), None);
        assert_eq!(sorted.block_domain_at(LiveRangePoint(5)), None);
        assert_eq!(
            sorted
                .block_domain_at(LiveRangePoint(6))
                .map(|domain| domain.block),
            Some(SelectedBlockId(1))
        );
        assert_eq!(sorted.block_domain_at(LiveRangePoint(10)), None);

        let longer = BlockPointDomain {
            start: first_domain.start,
            ..second_domain
        };
        let local = ranges_with_domains(vec![first_domain, longer]);
        assert_eq!(
            local.block_domain_at(LiveRangePoint(3)),
            Some(&first_domain)
        );
        assert_eq!(local.block_domain_at(LiveRangePoint(4)), Some(&longer));
        assert_eq!(local.block_domain_at(LiveRangePoint(10)), None);

        let unsorted = ranges_with_domains(vec![second_domain, first_domain]);
        assert_eq!(
            unsorted
                .block_domain_at(LiveRangePoint(2))
                .map(|domain| domain.block),
            Some(SelectedBlockId(0))
        );
        assert_eq!(
            unsorted
                .block_domain_at(LiveRangePoint(8))
                .map(|domain| domain.block),
            Some(SelectedBlockId(1))
        );
        assert_eq!(unsorted.block_domain_at(LiveRangePoint(5)), None);
    }
}
