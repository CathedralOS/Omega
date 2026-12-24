// Support module defining allocator availability policies, virtual-register legality spans, and fixed-precolored interval/split plans.

use std::sync::Arc;

use optimization_core::{OptimizationUnitIdentity, OptimizationWorkBudget, OptimizationWorkUsage};
use register_model::{
    PhysicalRegisterModelIdentity, RegisterClassId, RegisterViewId,
    TargetRegisterEnvironmentIdentity,
};
use selected_instructions::{
    LiveRangeEdgeConnector, LiveRangePoint, LivenessPosition, SelectedBlockId,
    SelectedInstructionId, SelectedInstructionPlan, VirtualFixedConstraintSite, VirtualRegisterId,
};
use semantic_vocabulary::{MachineId, WorkScheduleIdentity};
use target::NativeTarget;

use crate::digest_encoder::DomainDigestEncoder;

crate::identity_newtype! { pub struct AllocatorAvailabilityIdentity(pub(crate) [u8; 32]); }

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AllocatorAvailabilityPolicy {
    AllEnvironmentAllocatableViewsV1, // Every environment-allocatable view is available
    ExplicitUnconstrainedViewAllowlistV1 {
        views: Vec<RegisterViewId>, // Allowed unconstrained physical register views
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AllocatorAvailabilityPlan {
    pub register_environment: TargetRegisterEnvironmentIdentity, // Register environment digest
    pub physical: PhysicalRegisterModelIdentity,                 // Physical register model digest
    pub policy: AllocatorAvailabilityPolicy,                     // Availability selection policy
    pub classes: Vec<RegisterClassAvailability>, // Class-ID-sorted availability rows
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegisterClassAvailability {
    pub class: RegisterClassId, // Physical register class identity
    pub unconstrained_views: Vec<RegisterViewId>, // Sorted allocatable views for this class
}

// @Volatile: domain tag and byte framing are pinned byte-for-byte in `constraints/tests.rs`.
pub fn allocator_availability_identity(
    plan: &AllocatorAvailabilityPlan,
) -> AllocatorAvailabilityIdentity {
    let mut encoder = DomainDigestEncoder::new(b"omega.terminal-allocator-availability.v1\0");
    encoder.raw(&plan.register_environment.bytes());
    encoder.raw(&plan.physical.bytes());
    match &plan.policy {
        AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1 => encoder.byte(0),
        AllocatorAvailabilityPolicy::ExplicitUnconstrainedViewAllowlistV1 { views } => {
            encoder.byte(1);
            encoder.len(views.len());
            for view in views {
                encoder.u16(view.0);
            }
        }
    }
    encoder.len(plan.classes.len());
    for row in &plan.classes {
        encoder.u16(row.class.0);
        encoder.len(row.unconstrained_views.len());
        for view in &row.unconstrained_views {
            encoder.u16(view.0);
        }
    }
    AllocatorAvailabilityIdentity::from_bytes(encoder.finish())
}

#[derive(Debug, Clone, Eq)]
pub struct AllocationLegalityPlan {
    pub selected: Arc<SelectedInstructionPlan>, // Program whose live ranges this legality covers
    pub register_environment: TargetRegisterEnvironmentIdentity, // Register environment digest
    pub allocator_availability: AllocatorAvailabilityIdentity, // Allocator availability digest
    pub functions: Vec<Arc<FunctionAllocationLegality>>, // Per-function legality rows
}

impl PartialEq for AllocationLegalityPlan {
    fn eq(&self, other: &Self) -> bool {
        self.register_environment == other.register_environment
            && self.allocator_availability == other.allocator_availability
            && self.functions.len() == other.functions.len()
            && self.functions == other.functions
            && (Arc::ptr_eq(&self.selected, &other.selected) || *self.selected == *other.selected)
    }
}

impl AllocationLegalityPlan {
    pub fn virtual_registers(
        &self,
    ) -> impl Iterator<Item = &VirtualRegisterAllocationLegality> + '_ {
        self.functions
            .iter()
            .flat_map(|function| &function.virtual_registers)
    }
}

/// Compact half-open slice range `[start, start + len)` into `FunctionAllocationLegality::spans`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct LegalitySpanSlice {
    pub start: u32,
    pub len: u32,
}

impl LegalitySpanSlice {
    pub const EMPTY: Self = Self { start: 0, len: 0 };

    #[inline]
    pub fn from_parts(start: usize, len: usize) -> Self {
        Self {
            start: u32::try_from(start).expect("legality span slab offset fits in u32"),
            len: u32::try_from(len).expect("legality span slab length fits in u32"),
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

#[derive(Debug, Clone, Eq)]
pub struct FunctionAllocationLegality {
    pub machine: MachineId, // Owning machine identity
    pub virtual_registers: Vec<VirtualRegisterAllocationLegality>, // Virtual-register legality rows
    pub spans: Box<[VirtualLegalitySpan]>, // Flat slab indexed by `VirtualRegisterAllocationLegality::spans`
    pub candidate_sets: Vec<Arc<[RegisterViewId]>>, // Deduplicated view-ID-sorted candidate sets indexed by `candidates_id`
}

impl PartialEq for FunctionAllocationLegality {
    fn eq(&self, other: &Self) -> bool {
        if self.machine != other.machine
            || self.virtual_registers.len() != other.virtual_registers.len()
        {
            return false;
        }
        let same_palette = self.candidate_sets.len() == other.candidate_sets.len()
            && self
                .candidate_sets
                .iter()
                .zip(&other.candidate_sets)
                .all(|(left, right)| Arc::ptr_eq(left, right) || left.as_ref() == right.as_ref());
        self.virtual_registers
            .iter()
            .zip(&other.virtual_registers)
            .all(|(left, right)| {
                if left.virtual_register != right.virtual_register
                    || left.class != right.class
                    || left.spans.len() != right.spans.len()
                    || left.early_clobber_points != right.early_clobber_points
                    || left.entry_transitions != right.entry_transitions
                {
                    return false;
                }
                let left_spans = self.spans(left);
                let right_spans = other.spans(right);
                left_spans.iter().zip(right_spans).all(|(ls, rs)| {
                    ls.block == rs.block
                        && ls.start == rs.start
                        && ls.end == rs.end
                        && ((same_palette && ls.candidates_id == rs.candidates_id)
                            || self.span_candidates(ls) == other.span_candidates(rs))
                })
            })
    }
}

impl FunctionAllocationLegality {
    #[inline]
    pub fn spans(&self, register: &VirtualRegisterAllocationLegality) -> &[VirtualLegalitySpan] {
        &self.spans[register.spans.as_range()]
    }

    #[inline]
    pub fn span_candidates(&self, span: &VirtualLegalitySpan) -> &[RegisterViewId] {
        self.candidate_sets[span.candidates_id as usize].as_ref()
    }

    #[inline]
    pub fn span_candidates_arc(&self, span: &VirtualLegalitySpan) -> &Arc<[RegisterViewId]> {
        &self.candidate_sets[span.candidates_id as usize]
    }

    #[inline]
    pub fn intern_candidate_set(
        sets: &mut Vec<Arc<[RegisterViewId]>>,
        candidates: &Arc<[RegisterViewId]>,
    ) -> u32 {
        if let Some(index) = sets
            .iter()
            .rposition(|existing| Arc::ptr_eq(existing, candidates))
        {
            return index as u32;
        }
        let id = u32::try_from(sets.len()).expect("legality candidate set count fits in u32");
        sets.push(Arc::clone(candidates));
        id
    }

    /// Build a `FunctionAllocationLegality` from per-register span tuples.
    #[allow(clippy::type_complexity)]
    pub fn from_register_spans(
        machine: MachineId,
        rows: impl IntoIterator<
            Item = (
                VirtualRegisterId,
                RegisterClassId,
                Vec<(
                    SelectedBlockId,
                    LiveRangePoint,
                    LiveRangePoint,
                    Arc<[RegisterViewId]>,
                )>,
                Vec<VirtualEarlyClobberPointLegality>,
                Vec<EntryFixedViewTransition>,
            ),
        >,
    ) -> Self {
        let mut virtual_registers = Vec::new();
        let mut spans = Vec::new();
        let mut candidate_sets = Vec::new();
        for (virtual_register, class, raw_spans, early_clobber_points, entry_transitions) in rows {
            let start = spans.len();
            for (block, span_start, span_end, candidates) in raw_spans {
                let candidates_id = Self::intern_candidate_set(&mut candidate_sets, &candidates);
                spans.push(VirtualLegalitySpan {
                    block,
                    start: span_start,
                    end: span_end,
                    candidates_id,
                });
            }
            virtual_registers.push(VirtualRegisterAllocationLegality {
                virtual_register,
                class,
                spans: LegalitySpanSlice::from_parts(start, spans.len() - start),
                early_clobber_points,
                entry_transitions,
            });
        }
        Self {
            machine,
            virtual_registers,
            spans: spans.into_boxed_slice(),
            candidate_sets,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VirtualRegisterAllocationLegality {
    pub virtual_register: VirtualRegisterId, // Virtual register identity
    pub class: RegisterClassId,              // Physical register class
    pub spans: LegalitySpanSlice,            // Slice into `FunctionAllocationLegality::spans`
    pub early_clobber_points: Vec<VirtualEarlyClobberPointLegality>, // Early-clobber legality points
    pub entry_transitions: Vec<EntryFixedViewTransition>, // Incompatible fixed-view transitions
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VirtualLegalitySpan {
    pub block: SelectedBlockId, // Containing block identity
    pub start: LiveRangePoint,  // Span start point (inclusive)
    pub end: LiveRangePoint,    // Span end point (exclusive)
    pub candidates_id: u32,     // Index into `FunctionAllocationLegality::candidate_sets`
}

const _: () = assert!(std::mem::size_of::<VirtualLegalitySpan>() == 16);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VirtualEarlyClobberPointLegality {
    pub block: SelectedBlockId,             // Containing block identity
    pub position: LivenessPosition,         // Liveness instruction position
    pub instruction: SelectedInstructionId, // Instruction identity
    pub operand: u16,                       // Operand ordinal
    pub point: LiveRangePoint,              // Early-clobber live-range point
    pub candidates: Arc<[RegisterViewId]>,  // View-ID-sorted legal early-phase views
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EntryFixedViewTransition {
    pub from_view: RegisterViewId,           // Entry fixed view
    pub to_site: VirtualFixedConstraintSite, // Conflicting fixed constraint site
    pub to_view: RegisterViewId,             // Conflicting fixed view
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FixedPrecoloredIntervalPolicy {
    FixedConstraintPointIntervalsV1, // Fixed constraints occupy [point, point + 1)
}

#[derive(Debug, Clone, Eq)]
pub struct FixedPrecoloredIntervalPlan {
    pub selected: Arc<SelectedInstructionPlan>, // Program the ranges and legality describe
    pub register_environment: TargetRegisterEnvironmentIdentity, // Register environment digest
    pub allocator_availability: AllocatorAvailabilityIdentity, // Allocator availability digest
    pub optimization_unit: OptimizationUnitIdentity, // Optimization unit digest
    pub work_schedule: WorkScheduleIdentity,    // Work schedule identity
    pub policy: FixedPrecoloredIntervalPolicy,  // Interval derivation policy
    pub budget: OptimizationWorkBudget,         // Optimization work budget
    pub usage: OptimizationWorkUsage,           // Optimization work usage
    pub functions: Vec<FunctionFixedPrecoloredIntervals>, // Per-function intervals
}

impl PartialEq for FixedPrecoloredIntervalPlan {
    fn eq(&self, other: &Self) -> bool {
        self.policy == other.policy
            && self.work_schedule == other.work_schedule
            && self.budget == other.budget
            && self.usage == other.usage
            && self.register_environment == other.register_environment
            && self.allocator_availability == other.allocator_availability
            && self.optimization_unit == other.optimization_unit
            && self.functions.len() == other.functions.len()
            && self.functions == other.functions
            && (Arc::ptr_eq(&self.selected, &other.selected) || *self.selected == *other.selected)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionFixedPrecoloredIntervals {
    pub machine: MachineId,                      // Owning machine identity
    pub intervals: Vec<FixedPrecoloredInterval>, // Fixed precolored point intervals
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FixedPrecoloredInterval {
    pub virtual_register: VirtualRegisterId, // Virtual register identity
    pub class: RegisterClassId,              // Physical register class
    pub site: VirtualFixedConstraintSite,    // Fixed constraint site
    pub block: SelectedBlockId,              // Containing block identity
    pub start: LiveRangePoint,               // Interval start point (inclusive)
    pub end: LiveRangePoint,                 // Interval end point (exclusive)
    pub view: RegisterViewId,                // Required physical register view
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FixedPrecoloredSplitRequirementPolicy {
    FixedUseBoundaryRequirementsV1, // Partition acyclic fragment trees when a fixed use empties the domain
}

#[derive(Debug, Clone, Eq)]
pub struct FixedPrecoloredSplitRequirementPlan {
    pub selected: Arc<SelectedInstructionPlan>, // Program the ranges and legality describe
    pub register_environment: TargetRegisterEnvironmentIdentity, // Register environment digest
    pub allocator_availability: AllocatorAvailabilityIdentity, // Allocator availability digest
    pub optimization_unit: OptimizationUnitIdentity, // Optimization unit digest
    pub work_schedule: WorkScheduleIdentity,    // Work schedule identity
    pub target: NativeTarget,                   // Target architecture and format
    pub policy: FixedPrecoloredSplitRequirementPolicy, // Split requirement policy
    pub budget: OptimizationWorkBudget,         // Optimization work budget
    pub usage: OptimizationWorkUsage,           // Optimization work usage
    pub functions: Vec<FunctionFixedPrecoloredSplitRequirements>, // Per-function split requirements
}

impl PartialEq for FixedPrecoloredSplitRequirementPlan {
    fn eq(&self, other: &Self) -> bool {
        self.policy == other.policy
            && self.target == other.target
            && self.work_schedule == other.work_schedule
            && self.budget == other.budget
            && self.usage == other.usage
            && self.register_environment == other.register_environment
            && self.allocator_availability == other.allocator_availability
            && self.optimization_unit == other.optimization_unit
            && self.functions.len() == other.functions.len()
            && self.functions == other.functions
            && (Arc::ptr_eq(&self.selected, &other.selected) || *self.selected == *other.selected)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionFixedPrecoloredSplitRequirements {
    pub machine: MachineId, // Owning machine identity
    pub registers: Vec<FixedPrecoloredRegisterSplitRequirements>, // Per-register split partitions
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FixedPrecoloredRegisterSplitRequirements {
    pub virtual_register: VirtualRegisterId, // Virtual register identity
    pub class: RegisterClassId,              // Physical register class
    pub fragments: Vec<FixedPrecoloredSourceFragmentRequirements>, // Partitioned source fragments
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FixedPrecoloredSourceFragmentRequirements {
    pub block: SelectedBlockId,       // Containing block identity
    pub source_start: LiveRangePoint, // Original fragment start point
    pub source_end: LiveRangePoint,   // Original fragment end point
    pub segments: Vec<FixedPrecoloredSourceSegment>, // Contiguous compatible segments
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FixedPrecoloredSourceSegmentId(pub u32);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FixedPrecoloredSourceSegment {
    pub id: FixedPrecoloredSourceSegmentId, // Dense segment identity
    pub start: LiveRangePoint,              // Segment start point (inclusive)
    pub end: LiveRangePoint,                // Segment end point (exclusive)
    pub candidates: Vec<RegisterViewId>,    // Sorted compatible physical views
    pub opening: FixedPrecoloredSourceSegmentOpening, // Segment boundary opening cause
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FixedPrecoloredSourceSegmentOpening {
    SourceRangeStartV1,
    IncomingSourceEdgeV1 {
        connector: LiveRangeEdgeConnector, // Incoming CFG edge connector
    },
    IncompatibleFixedUseDomainBoundaryV1 {
        incoming: Option<LiveRangeEdgeConnector>, // Optional incoming CFG edge connector
        site: VirtualFixedConstraintSite,         // Fixed use constraint site
        destination_view: RegisterViewId,         // Required destination physical view
    },
}

#[cfg(test)]
mod tests;
