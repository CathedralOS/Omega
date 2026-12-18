// Receipt-free components of a published boundary calling contract: callback
// bindings and layouts, selected opaque uses, and physical ABI placement and
// interrupted-state plans.
//
// `PackagePolicyCallbacks` tracks callback binders, demands, materializations,
// and composed field layouts relative to the containing policy's authored
// native telescope. `PackagePolicyCallingOpaqueUse` records only the selected
// opaque meanings actually used by one calling signature, indexing into the
// containing policy's shape graph. `PackagePolicyPhysicalCallingContract` and
// `PackagePolicyStatePlan` record native ABI placements, register clobbers,
// entry control, and canonical `PackagePolicyMachineStateSet` state classes.
// `application` defines the enclosing `PackagePolicyCallingPlan` and parameter
// catalogs re-exported here.

// Scope boundary: `PackagePolicyPhysicalCallingContract` is not a complete
// boundary policy on its own and carries no callback IDs, selected entries, or
// evidence receipts; exact requirement, target, native telescope, and named
// callback associations live beside it in `PackagePolicyCallingPlan`.

mod application;

use crate::record::accessors::field_projection_accessors;
use crate::record::{
    PackagePolicyClosedConformanceApplication, PackageReviewBoundaryCallingPolicy,
    PackageReviewBoundaryValuePlacement, PackageReviewMachineRegister,
    PackageReviewNominalIdentity, PackageReviewNominalOwner,
    PackageReviewOpaqueRepresentationApplicationOrigin,
    PackageReviewOpaqueRepresentationCopyDisposition,
    PackageReviewOpaqueRepresentationLifecycleDisposition,
    PackageReviewOpaqueRepresentationOccurrence, PackageReviewTypeIdentity,
};
pub use application::{
    PackagePolicyCallingParameter, PackagePolicyCallingPlan, PackagePolicyNativeParameter,
    PackagePolicyNativeParameterOrigin,
};

// Receipt-free callback relationships within one exact calling application.
//
// Native positions in `PackagePolicyCallbackDestination` are relative to the
// containing policy's authored native telescope, and field destinations index
// into the canonical layout catalog retaining the complete named path.
// `PackagePolicyCallbackLayoutApplication` records the authored layout policy
// and target geometry (`Policy<Schema>`), not its evaluator machine or
// generated concrete data name.

#[derive(Debug, Default, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyCallbacks {
    pub binders: Vec<PackagePolicyCallbackBinder>,
    pub demands: Vec<PackagePolicyCallbackDemand>,
    pub materializations: Vec<PackagePolicyCallbackMaterialization>,
    pub(crate) layouts: Vec<PackagePolicyCallbackLayout>, // Indexed by `PackagePolicyCallbackDestination::Field::layout_index`.
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyCallbackBinder {
    pub parameter: PackageReviewNominalIdentity,
    pub static_parameter_ordinal: u32,
    pub static_machine_ordinal: u32,
    pub requirement: PackageReviewNominalIdentity,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackagePolicyCallbackDestination {
    Parameter {
        native_ordinal: u32,
    },
    Field {
        native_ordinal: u32,
        layout_index: u32,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyCallbackDemand {
    pub destination: PackagePolicyCallbackDestination,
    pub requirement: PackageReviewNominalIdentity,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyCallbackMaterialization {
    pub binder_index: u32,
    pub destination: PackagePolicyCallbackDestination,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct PackagePolicyCallbackLayout {
    pub(crate) formal_ordinal: u32,
    pub(crate) native_ordinal: u32,
    pub(crate) root_layout: PackagePolicyCallbackLayoutApplication,
    pub(crate) inline_fields: Vec<PackagePolicyCallbackInlineField>,
    pub(crate) terminal_slot: PackagePolicyClosedConformanceApplication,
    pub(crate) terminal_placements: Vec<layout_plans::LayoutPlacementReport>,
    pub(crate) terminal_byte_size: u64,
    pub(crate) terminal_alignment: u64,
    pub(crate) composed_placements: Vec<layout_plans::LayoutPlacementReport>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct PackagePolicyCallbackLayoutApplication {
    pub(crate) policy: Option<PackageReviewNominalIdentity>,
    pub(crate) schema: PackageReviewTypeIdentity,
    pub(crate) byte_size: u64,
    pub(crate) alignment: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct PackagePolicyCallbackInlineField {
    pub(crate) field: PackageReviewNominalIdentity,
    pub(crate) offset: u64,
    pub(crate) extent: u64,
    pub(crate) alignment: u64,
    pub(crate) child_layout: PackagePolicyCallbackLayoutApplication,
}

impl PackagePolicyCallbacks {
    pub fn whole_parameter(
        binders: Vec<PackagePolicyCallbackBinder>,
        demands: Vec<PackagePolicyCallbackDemand>,
        materializations: Vec<PackagePolicyCallbackMaterialization>,
    ) -> Self {
        Self {
            binders,
            demands,
            materializations,
            layouts: Vec::new(),
        }
    }
}
impl PackagePolicyCallbackBinder {}
impl PackagePolicyCallbackDemand {}
impl PackagePolicyCallbackMaterialization {}
impl PackagePolicyCallbackLayoutApplication {}
impl PackagePolicyCallbackInlineField {}

// Selected opaque meanings actually used by one exact calling signature.
//
// The containing calling policy owns the complete shape graph, and occurrence
// roots refer to that graph rather than to compiler handles or equal-looking
// shapes. Unused selections and producer availability are not calling-use rows.

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyCallingOpaqueUse {
    pub opaque: PackageReviewNominalIdentity,
    pub carrier: PackageReviewNominalIdentity,
    pub selection_owner: PackageReviewNominalOwner,
    pub application: PackagePolicyClosedConformanceApplication,
    pub origin: PackageReviewOpaqueRepresentationApplicationOrigin,
    pub lifecycle: PackageReviewOpaqueRepresentationLifecycleDisposition,
    pub copy_disposition: PackageReviewOpaqueRepresentationCopyDisposition,
    pub occurrences: Vec<PackageReviewOpaqueRepresentationOccurrence>,
}

// Physical placement and interrupted-state promises (`PackagePolicyPhysicalCallingContract`).
//
// This component contains no callback IDs, selected entries, or evidence
// receipts; `parameters` are in native ABI order (including private
// whole-parameter callbacks) and `ordinary_clobbers` are in deduplicated
// canonical register order. `PackagePolicyMachineStateSet` stores a sorted,
// deduplicated set of named state classes rather than compiler bit assignments.

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyPhysicalCallingContract {
    pub policy: PackageReviewBoundaryCallingPolicy,
    pub parameters: Vec<PackageReviewBoundaryValuePlacement>, // In native ABI order, including private whole-parameter callbacks.
    pub result: Option<PackageReviewBoundaryValuePlacement>,
    pub ordinary_clobbers: Vec<PackageReviewMachineRegister>, // Deduplicated canonical register order.
    pub stack_alignment: u16,
    pub shadow_bytes: u16,
    pub entry_control: PackagePolicyEntryControl,
    pub state: PackagePolicyStatePlan,
}

impl PackagePolicyPhysicalCallingContract {
    field_projection_accessors!(copied policy: PackageReviewBoundaryCallingPolicy);

    pub fn parameters(&self) -> &[PackageReviewBoundaryValuePlacement] {
        &self.parameters
    }

    field_projection_accessors!(optional result: Option<&PackageReviewBoundaryValuePlacement>);

    pub fn ordinary_clobbers(&self) -> &[PackageReviewMachineRegister] {
        &self.ordinary_clobbers
    }

    field_projection_accessors!(copied stack_alignment: u16, shadow_bytes: u16);
    field_projection_accessors!(copied entry_control: PackagePolicyEntryControl);
    field_projection_accessors!(borrowed state: &PackagePolicyStatePlan);
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackagePolicyEntryControl {
    CallReturn,
    SupervisorCall {
        number_register: PackageReviewMachineRegister,
        immediate: u16,
    },
    InterruptReturn,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackagePolicyMachineRegime {
    X86Long64,
    Aarch64A64 { exception_level: u8 },
    Wasm32Linear,
    Wasm64Linear,
    Alpha,
    Riscv64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackagePolicyMachineState {
    GeneralRegisters,
    VectorRegisters,
    Flags,
    InstructionPointer,
    StackPointer,
    SegmentState,
    ControlState,
    DebugState,
    ExtendedState,
}

impl PackagePolicyMachineState {
    const ALL: [Self; 9] = [
        Self::GeneralRegisters,
        Self::VectorRegisters,
        Self::Flags,
        Self::InstructionPointer,
        Self::StackPointer,
        Self::SegmentState,
        Self::ControlState,
        Self::DebugState,
        Self::ExtendedState,
    ];

    const fn mask_bit(self) -> u16 {
        match self {
            Self::GeneralRegisters => 1 << 0,
            Self::VectorRegisters => 1 << 1,
            Self::Flags => 1 << 2,
            Self::InstructionPointer => 1 << 3,
            Self::StackPointer => 1 << 4,
            Self::SegmentState => 1 << 5,
            Self::ControlState => 1 << 6,
            Self::DebugState => 1 << 7,
            Self::ExtendedState => 1 << 8,
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyMachineStateSet(Vec<PackagePolicyMachineState>);

impl PackagePolicyMachineStateSet {
    // Accumulate a 9-bit mask and walk `ALL` so the resulting vector is strictly sorted and deduplicated without sorting.
    pub fn new(states: impl IntoIterator<Item = PackagePolicyMachineState>) -> Self {
        let mut mask = 0u16;
        for state in states {
            mask |= state.mask_bit();
        }
        if mask == 0 {
            return Self(Vec::new());
        }
        let mut canonical = Vec::with_capacity(mask.count_ones() as usize);
        for state in PackagePolicyMachineState::ALL {
            if mask & state.mask_bit() != 0 {
                canonical.push(state);
            }
        }
        Self(canonical)
    }

    pub fn as_slice(&self) -> &[PackagePolicyMachineState] {
        &self.0
    }

    #[cfg(any(test, feature = "full-policy-recovery"))]
    pub(crate) fn from_canonical(states: Vec<PackagePolicyMachineState>) -> Option<Self> {
        states
            .windows(2)
            .all(|pair| pair[0] < pair[1])
            .then_some(Self(states))
    }
}

pub type PackagePolicyEntryStack = calling_conventions::EntryStack;

pub type PackagePolicyPreemption = calling_conventions::Preemption;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyStatePlan {
    pub initial_regime: PackagePolicyMachineRegime,
    pub interrupted_state: PackagePolicyMachineStateSet,
    pub saved_state: PackagePolicyMachineStateSet,
    pub restored_state: PackagePolicyMachineStateSet,
    pub permitted_transitive_use: PackagePolicyMachineStateSet,
    pub stack: PackagePolicyEntryStack,
    pub preemption: PackagePolicyPreemption,
}

impl PackagePolicyStatePlan {
    field_projection_accessors!(copied initial_regime: PackagePolicyMachineRegime);
    field_projection_accessors!(borrowed interrupted_state: &PackagePolicyMachineStateSet);
    field_projection_accessors!(borrowed saved_state: &PackagePolicyMachineStateSet);
    field_projection_accessors!(borrowed restored_state: &PackagePolicyMachineStateSet);
    field_projection_accessors!(borrowed permitted_transitive_use: &PackagePolicyMachineStateSet);
    field_projection_accessors!(copied stack: PackagePolicyEntryStack);
    field_projection_accessors!(copied preemption: PackagePolicyPreemption);
}
