#![deny(clippy::wildcard_enum_match_arm)]
// Anchor for target-bound register-allocation representations: legality
// constraints, physical register homes, pressure recovery records, ABI
// preservation requirements, and post-allocation manifests.
//
// We keep every allocation-boundary record independent of any allocating
// algorithm so producers and validators share one vocabulary:
// - `constraints` owns allocator availability (`AllocatorAvailabilityPlan`),
//   virtual-register legality (`AllocationLegalityPlan`), fixed precolored
//   point intervals (`FixedPrecoloredIntervalPlan`), and fixed-precolored
//   split requirements (`FixedPrecoloredSplitRequirementPlan`), keeping
//   incompatible fixed views explicit instead of silently reconciling them.
// - `RegisterHomePlan` (plus weak `RegisterHomePlanHandle`, which names a plan
//   without pinning its per-function tables alive) and
//   `FixedPrecoloredSegmentHomePlan` own per-function physical-view
//   assignments.
// - `AllocatedCalleeSavedRequirementPlan` records allocation-visible ABI
//   preservation requirements and modification witnesses without choosing stack
//   frames or save/restore instructions.
// - `recovery`, `pressure_rematerialization`, and `literal_fold` own spill
//   choices, recovery classifications, `FixedViewCopyPlan` rewrites,
//   rematerialization plans, and literal-fold records.
// - `post_allocation_manifest` and `publication` carry the structural manifest
//   and settled selections forward without hashing the underlying plan graphs.
//
// Scope boundary: this crate defines the data structures, structural equality,
// and lookup helpers at the allocation boundary. It does not run register
// allocation, lay out stack frames, or emit save/restore machine instructions.
//
// Provenance: unit tests live inline in `lib.rs` and in `constraints/tests.rs`,
// `post_allocation_manifest/tests.rs`, and `recovery/tests.rs`; `compile_fail`
// doc-tests on `AllocatedCalleeSavedRequirements` pin the removal of legacy
// forwarding submodules.
#![forbid(unsafe_code)]

pub(crate) use ::wire::digest_encoder;

#[macro_export]
macro_rules! decode_error_display {
    ($error:ty, $description:literal) => {
        impl std::fmt::Display for $error {
            fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                write!(formatter, "{}: {self:?}", $description)
            }
        }

        impl std::error::Error for $error {}
    };
}

#[macro_export]
macro_rules! identity_newtype {
    ($(#[$meta:meta])* $vis:vis struct $name:ident($field_vis:vis [u8; 32]);) => {
        $(#[$meta])*
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
        $vis struct $name($field_vis [u8; 32]);

        impl $name {
            pub const fn from_bytes(bytes: [u8; 32]) -> Self {
                Self(bytes)
            }

            pub const fn bytes(self) -> [u8; 32] {
                self.0
            }
        }
    };
}

pub mod constraints;
pub mod post_allocation_manifest;
pub mod publication;
pub use publication::AllocationPublicationFacts;
pub mod recovery;

pub use constraints::{
    AllocationLegalityPlan, AllocatorAvailabilityIdentity, AllocatorAvailabilityPlan,
    AllocatorAvailabilityPolicy, EntryFixedViewTransition, FixedPrecoloredInterval,
    FixedPrecoloredIntervalPlan, FixedPrecoloredIntervalPolicy,
    FixedPrecoloredRegisterSplitRequirements, FixedPrecoloredSourceFragmentRequirements,
    FixedPrecoloredSourceSegment, FixedPrecoloredSourceSegmentId,
    FixedPrecoloredSourceSegmentOpening, FixedPrecoloredSplitRequirementPlan,
    FixedPrecoloredSplitRequirementPolicy, FunctionAllocationLegality,
    FunctionFixedPrecoloredIntervals, FunctionFixedPrecoloredSplitRequirements, LegalitySpanSlice,
    RegisterClassAvailability, VirtualEarlyClobberPointLegality, VirtualLegalitySpan,
    VirtualRegisterAllocationLegality, allocator_availability_identity,
};
pub use post_allocation_manifest::{
    PostAllocationManifestStage, PostAllocationOptimizationManifest,
    PostAllocationOptimizationManifestError, PostAllocationSelectedTransformation,
    PostAllocationSpillStatus, PostAllocationStatistics, PostAllocationUnavailableData,
};
pub use recovery::{
    FixedViewCopy, FixedViewCopyDestination, FixedViewCopyPlan, FixedViewCopyPolicy,
    FunctionRecoveryClassification, FunctionSpillChoices, NoAdmittedRecoveryReason,
    PressureContender, PressureRecoveryClassification, PressureRematerializationPolicy,
    PressureResident, RecoveryClassification, RecoveryClassificationPlan,
    RecoveryClassificationPolicy, RecoveryFutureUse, RecoveryVictimRole, SpillChoice,
    SpillChoicePlan, SpillChoicePolicy,
};

use std::sync::Arc;

use optimization_core::{OptimizationUnitIdentity, OptimizationWorkBudget, OptimizationWorkUsage};
use register_model::{
    FrameAbiPreservationConvention, PhysicalRegisterModelIdentity, RegisterClassId, RegisterUnitId,
    RegisterViewId, RegisterWriteSemantics, TargetRegisterEnvironmentIdentity,
};
use selected_instructions::{
    CurrentSelectedProgram, PreAllocationMachineEffectPlan, SelectedBlockId, SelectedInstructionId,
    SelectedInstructionPlan, VirtualRegisterId,
};
use semantic_vocabulary::{MachineId, WorkScheduleIdentity};
use target::NativeTarget;

#[derive(Debug, Clone, Eq)]
pub struct AllocatedProgram {
    pub selected: Arc<SelectedInstructionPlan>, // Selected instruction plan
    pub homes: Arc<RegisterHomePlan>,           // Assigned physical register homes
}

impl PartialEq for AllocatedProgram {
    fn eq(&self, other: &Self) -> bool {
        (Arc::ptr_eq(&self.homes, &other.homes) || *self.homes == *other.homes)
            && (Arc::ptr_eq(&self.selected, &other.selected) || *self.selected == *other.selected)
    }
}

impl AllocatedProgram {
    pub fn as_ref(&self) -> AllocatedProgramRef<'_> {
        AllocatedProgramRef {
            selected: &self.selected,
            homes: &self.homes,
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct AllocatedProgramRef<'program> {
    pub selected: &'program SelectedInstructionPlan, // Borrowed selected instruction plan
    pub homes: &'program RegisterHomePlan,           // Borrowed register home plan
}

/// Root custody identities extracted from `LiveRangePlan` so downstream
/// post-allocation lowering verifies root provenance without keeping per-function
/// live-range tables pinned in memory.
#[derive(Debug, Clone)]
pub struct LiveRangeRoots {
    pub selected: Arc<SelectedInstructionPlan>,
    pub optimization_unit: OptimizationUnitIdentity,
    pub work_schedule: WorkScheduleIdentity,
}

/// Root custody identities extracted from `AllocationLegalityPlan` so downstream
/// post-allocation lowering verifies root provenance without keeping per-function
/// legality tables pinned in memory.
#[derive(Debug, Clone)]
pub struct AllocationLegalityRoots {
    pub selected: Arc<SelectedInstructionPlan>,
    pub register_environment: TargetRegisterEnvironmentIdentity,
}

#[derive(Debug, Clone, Copy)]
pub struct AllocatedProgramFacts<'program> {
    pub publication: &'program Arc<AllocationPublicationFacts>,
    pub preservation: &'program AllocatedCalleeSavedRequirements,
    pub environment: &'program register_environment::ValidatedTargetRegisterEnvironment,
    pub selected: CurrentSelectedProgram<'program>, // Current selected program
    pub effects: &'program Arc<PreAllocationMachineEffectPlan>, // Pre-allocation machine effects
    pub ranges: &'program LiveRangeRoots,           // Live-range root provenance
    pub legality: &'program AllocationLegalityRoots, // Allocation-legality root provenance
    pub homes: &'program Arc<RegisterHomePlan>,     // Register-home plan
}

#[derive(Debug, Clone, Eq)]
pub struct RegisterHomePlan {
    pub selected: Arc<SelectedInstructionPlan>, // Program whose virtual registers get these homes
    pub register_environment: TargetRegisterEnvironmentIdentity, // Target register environment digest
    pub allocator_availability: AllocatorAvailabilityIdentity,   // Allocator availability digest
    pub functions: Vec<FunctionRegisterHomes>,                   // Per-function home assignments
}

impl PartialEq for RegisterHomePlan {
    fn eq(&self, other: &Self) -> bool {
        self.register_environment == other.register_environment
            && self.allocator_availability == other.allocator_availability
            && self.functions.len() == other.functions.len()
            && self.functions == other.functions
            && (Arc::ptr_eq(&self.selected, &other.selected) || *self.selected == *other.selected)
    }
}

impl RegisterHomePlan {
    pub fn function(&self, machine: MachineId) -> Option<&FunctionRegisterHomes> {
        let index = self.selected.functions.function_index(machine)?;
        self.functions
            .get(index)
            .filter(|row| row.machine == machine)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionRegisterHomes {
    pub machine: MachineId,                    // Owning machine identity
    pub assignments: Vec<VirtualRegisterHome>, // Virtual-register home assignments
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VirtualRegisterHome {
    pub virtual_register: VirtualRegisterId, // Virtual register identity
    pub class: RegisterClassId,              // Physical register class
    pub view: RegisterViewId,                // Assigned physical register view
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FixedPrecoloredSegmentHomePolicy {
    MostConstrainedLowestCompatibleViewV1, // Place most constrained domain into preferred viable view
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FixedPrecoloredHomeDomainId(pub u32);

#[derive(Debug, Clone, Eq)]
pub struct FixedPrecoloredSegmentHomePlan {
    pub selected: Arc<SelectedInstructionPlan>, // Program the segment homes describe
    pub register_environment: TargetRegisterEnvironmentIdentity, // Register environment digest
    pub allocator_availability: AllocatorAvailabilityIdentity, // Allocator availability digest
    pub optimization_unit: OptimizationUnitIdentity, // Optimization unit digest
    pub work_schedule: WorkScheduleIdentity,    // Work schedule identity
    pub target: NativeTarget,                   // Target architecture and format
    pub policy: FixedPrecoloredSegmentHomePolicy, // Segment-home selection policy
    pub budget: OptimizationWorkBudget,         // Optimization work budget
    pub usage: OptimizationWorkUsage,           // Optimization work usage
    pub functions: Vec<FunctionFixedPrecoloredSegmentHomes>, // Per-function segment homes
}

impl PartialEq for FixedPrecoloredSegmentHomePlan {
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
pub struct FunctionFixedPrecoloredSegmentHomes {
    pub machine: MachineId, // Owning machine identity
    pub assignments: Vec<FixedPrecoloredSourceSegmentHome>, // Source segment home assignments
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FixedPrecoloredSourceSegmentHome {
    pub virtual_register: VirtualRegisterId, // Virtual register identity
    pub class: RegisterClassId,              // Physical register class
    pub source_segment: crate::FixedPrecoloredSourceSegmentId, // Source segment identity
    pub allocation_domain: FixedPrecoloredHomeDomainId, // Function-local allocation domain
    pub view: RegisterViewId,                // Assigned physical register view
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AllocatedCalleeSavedRequirementPolicy {
    AllocatedSelectedWritesIntersectAbiPreservationV1,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CalleeSavedModificationWitness {
    OperandDefinition {
        block: SelectedBlockId,                  // Containing block identity
        instruction: SelectedInstructionId,      // Defining instruction identity
        operand: u16,                            // Operand ordinal
        virtual_register: VirtualRegisterId,     // Defined virtual register
        home_view: RegisterViewId,               // Assigned physical register view
        write_semantics: RegisterWriteSemantics, // Physical register write semantics
    },
    ImplicitDefinition {
        block: SelectedBlockId,             // Containing block identity
        instruction: SelectedInstructionId, // Defining instruction identity
    },
    ImplicitClobber {
        block: SelectedBlockId,             // Containing block identity
        instruction: SelectedInstructionId, // Clobbering instruction identity
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AllocatedCalleeSavedUnitRequirement {
    pub unit: RegisterUnitId, // Modified physical register unit
    pub witnesses: Vec<CalleeSavedModificationWitness>, // Selected traversal witnesses
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionAllocatedCalleeSavedRequirements {
    pub machine: MachineId, // Owning machine identity
    pub modified_units: Vec<AllocatedCalleeSavedUnitRequirement>, // Modified ABI-preserved units
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AllocatedCalleeSavedRequirementPlan {
    pub selected: selected_instructions::SelectedInstructionPlanHandle, // Selected instruction plan
    pub homes: RegisterHomePlanHandle, // Register homes the requirements read
    pub post_allocation_manifest: Arc<PostAllocationOptimizationManifest>, // Allocation manifest
    pub register_environment: TargetRegisterEnvironmentIdentity, // Register environment digest
    pub physical_register_model: PhysicalRegisterModelIdentity, // Physical register model digest
    pub target: NativeTarget,          // Target architecture and format
    pub abi: FrameAbiPreservationConvention, // Frame ABI preservation convention
    pub callee_saved_units: Vec<RegisterUnitId>, // ABI callee-saved register units
    pub policy: AllocatedCalleeSavedRequirementPolicy, // Requirement derivation policy
    pub budget: OptimizationWorkBudget, // Optimization work budget
    pub usage: OptimizationWorkUsage,  // Optimization work usage
    pub functions: Vec<FunctionAllocatedCalleeSavedRequirements>, // Per-function requirements
}

impl AllocatedCalleeSavedRequirementPlan {
    pub fn modified_units(
        &self,
    ) -> impl Iterator<Item = &AllocatedCalleeSavedUnitRequirement> + '_ {
        self.functions
            .iter()
            .flat_map(|function| &function.modified_units)
    }
}

/// The allocation's settled preservation facts, without its executable graph.
/// Later forms share this exact body and compare it structurally.
///
/// Legacy forwarding submodules (`preservation`, `storage`, `view`, `register_homes`)
/// have been removed; import types from the crate root or their owning module:
///
/// ```compile_fail,E0432
/// use register_homes::preservation;
/// ```
///
/// ```compile_fail,E0432
/// use register_homes::register_homes;
/// ```
pub type AllocatedCalleeSavedRequirements = Arc<AllocatedCalleeSavedRequirementPlan>;

/// Names a `RegisterHomePlan` without keeping its per-function home tables alive.
#[derive(Clone)]
pub struct RegisterHomePlanHandle(std::sync::Weak<RegisterHomePlan>);

impl RegisterHomePlanHandle {
    pub fn of(plan: &Arc<RegisterHomePlan>) -> Self {
        Self(Arc::downgrade(plan))
    }

    pub fn names(&self, plan: &RegisterHomePlan) -> bool {
        std::ptr::eq(self.0.as_ptr(), plan) || self.0.upgrade().is_some_and(|named| *named == *plan)
    }

    pub fn upgrade(&self) -> Option<Arc<RegisterHomePlan>> {
        self.0.upgrade()
    }
}

impl PartialEq for RegisterHomePlanHandle {
    fn eq(&self, other: &Self) -> bool {
        std::sync::Weak::ptr_eq(&self.0, &other.0)
            || match (self.0.upgrade(), other.0.upgrade()) {
                (Some(left), Some(right)) => left == right,
                _ => false,
            }
    }
}

impl Eq for RegisterHomePlanHandle {}

impl std::fmt::Debug for RegisterHomePlanHandle {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_tuple("RegisterHomePlanHandle")
            .field(&self.0.as_ptr())
            .finish()
    }
}

mod pressure_rematerialization;
pub use pressure_rematerialization::{
    FunctionPressureRematerialization, PressureRematerializationAction,
    PressureRematerializationPlan, PressureRematerializationRewrite,
};

pub mod literal_fold;

#[cfg(test)]
mod tests {
    use super::{
        AllocatedCalleeSavedRequirementPlan, AllocatedCalleeSavedRequirementPolicy,
        AllocatedCalleeSavedUnitRequirement, AllocationPublicationFacts,
        AllocatorAvailabilityIdentity, CalleeSavedModificationWitness,
        FunctionAllocatedCalleeSavedRequirements, FunctionRegisterHomes,
        PostAllocationManifestStage, PostAllocationOptimizationManifest, PostAllocationSpillStatus,
        PostAllocationStatistics, PostAllocationUnavailableData, RegisterHomePlan,
        RegisterHomePlanHandle, VirtualRegisterHome,
    };
    use optimization_core::{
        OptimizationSelectionIdentity, OptimizationSelections, OptimizationUnitIdentity,
        OptimizationWorkBudget, OptimizationWorkUsage,
    };
    use register_model::{
        FrameAbiPreservationConvention, PhysicalRegisterModelIdentity, RegisterClassId,
        RegisterUnitId, RegisterViewId, TargetRegisterEnvironmentIdentity,
    };
    use selected_instructions::{
        SelectedBlockId, SelectedInstructionId, SelectedInstructionPlanHandle, VirtualRegisterId,
        test_support::placeholder_plan,
    };
    use semantic_vocabulary::MachineId;
    use std::sync::Arc;
    use target::NativeTarget;

    #[test]
    fn register_home_plan_function_lookup_handles_dense_sparse_and_missing() {
        let mut selected = placeholder_plan(1);
        let machine_1 = MachineId::new(1).unwrap();
        let machine_2 = MachineId::new(2).unwrap();
        let machine_9 = MachineId::new(9).unwrap();
        let machine_99 = MachineId::new(99).unwrap();
        Arc::make_mut(&mut selected).functions = [machine_1, machine_2, machine_9]
            .into_iter()
            .map(|machine| selected_instructions::SelectedFunction {
                contracts: Arc::new(selected_instructions::SelectedFunctionContracts {
                    machine,
                    payloads: Default::default(),
                    attachment: None,
                    provenance: Default::default(),
                    structural: None,
                    structural_block_parameters: Vec::new(),
                    local_storage_slots: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    virtual_registers: Vec::new(),
                }),
                entry_block: SelectedBlockId(0),
                blocks: Default::default(),
            })
            .collect();
        let mut plan = RegisterHomePlan {
            selected,
            register_environment: TargetRegisterEnvironmentIdentity::from_bytes([1; 32]),
            allocator_availability: AllocatorAvailabilityIdentity::from_bytes([2; 32]),
            functions: vec![
                FunctionRegisterHomes {
                    machine: machine_1,
                    assignments: vec![VirtualRegisterHome {
                        virtual_register: VirtualRegisterId(0),
                        class: RegisterClassId(0),
                        view: RegisterViewId(1),
                    }],
                },
                FunctionRegisterHomes {
                    machine: machine_2,
                    assignments: vec![VirtualRegisterHome {
                        virtual_register: VirtualRegisterId(1),
                        class: RegisterClassId(0),
                        view: RegisterViewId(2),
                    }],
                },
                FunctionRegisterHomes {
                    machine: machine_9,
                    assignments: vec![VirtualRegisterHome {
                        virtual_register: VirtualRegisterId(2),
                        class: RegisterClassId(0),
                        view: RegisterViewId(3),
                    }],
                },
            ],
        };

        assert_eq!(
            plan.function(machine_1).unwrap().assignments[0].view,
            RegisterViewId(1)
        );
        assert_eq!(
            plan.function(machine_2).unwrap().assignments[0].view,
            RegisterViewId(2)
        );
        assert_eq!(
            plan.function(machine_9).unwrap().assignments[0].view,
            RegisterViewId(3)
        );
        assert!(plan.function(machine_99).is_none());

        plan.functions.swap(0, 2);
        assert!(plan.function(machine_1).is_none());
        assert!(plan.function(machine_9).is_none());
        assert_eq!(
            plan.function(machine_2).unwrap().assignments[0].view,
            RegisterViewId(2)
        );
    }

    #[test]
    fn register_home_plan_handle_and_modified_units_and_publication_facts() {
        let selected = placeholder_plan(1);
        let homes = Arc::new(RegisterHomePlan {
            selected: Arc::clone(&selected),
            register_environment: TargetRegisterEnvironmentIdentity::from_bytes([4; 32]),
            allocator_availability: AllocatorAvailabilityIdentity::from_bytes([6; 32]),
            functions: Vec::new(),
        });
        let clone_homes = Arc::new((*homes).clone());
        let handle = RegisterHomePlanHandle::of(&homes);
        let clone_handle = RegisterHomePlanHandle::of(&clone_homes);
        assert!(handle.names(&homes));
        assert!(handle.names(&clone_homes));
        assert_eq!(handle, clone_handle);
        assert!(handle.upgrade().is_some());

        let budget = OptimizationWorkBudget::new(5, 5, 5, 5, 5).unwrap();
        let manifest = Arc::new(PostAllocationOptimizationManifest {
            stage: PostAllocationManifestStage::RegisterHomes,
            optimization_unit: OptimizationUnitIdentity::from_canonical_bytes(b"unit"),
            selection: OptimizationSelectionIdentity::from_bytes([3; 32]),
            budget_per_pass: budget,
            target: NativeTarget::linux_x64(),
            selected: SelectedInstructionPlanHandle::of(&selected),
            selected_lowering_output: None,
            pre_allocation_output: None,
            selected_transformations: Vec::new(),
            register_environment: TargetRegisterEnvironmentIdentity::from_bytes([4; 32]),
            allocator_availability: AllocatorAvailabilityIdentity::from_bytes([6; 32]),
            homes: handle.clone(),
            spills: PostAllocationSpillStatus::NotRequiredForValidatedHomePlan,
            frame: PostAllocationUnavailableData::Unavailable,
            emission: PostAllocationUnavailableData::Unavailable,
            publication: PostAllocationUnavailableData::Unavailable,
            statistics: PostAllocationStatistics::default(),
        });
        let facts = AllocationPublicationFacts::retain(
            Arc::clone(&manifest),
            OptimizationSelections::default(),
            budget,
        );
        assert_eq!(facts.record(), &manifest);
        assert_eq!(facts.selections(), &OptimizationSelections::default());
        assert_eq!(facts.budget(), budget);

        let reqs = AllocatedCalleeSavedRequirementPlan {
            selected: SelectedInstructionPlanHandle::of(&selected),
            homes: handle,
            post_allocation_manifest: manifest,
            register_environment: TargetRegisterEnvironmentIdentity::from_bytes([4; 32]),
            physical_register_model: PhysicalRegisterModelIdentity::from_bytes([7; 32]),
            target: NativeTarget::linux_x64(),
            abi: FrameAbiPreservationConvention::SystemVAMD64,
            callee_saved_units: vec![RegisterUnitId(3), RegisterUnitId(5)],
            policy: AllocatedCalleeSavedRequirementPolicy::AllocatedSelectedWritesIntersectAbiPreservationV1,
            budget,
            usage: OptimizationWorkUsage::default(),
            functions: vec![
                FunctionAllocatedCalleeSavedRequirements {
                    machine: MachineId::new(1).unwrap(),
                    modified_units: vec![AllocatedCalleeSavedUnitRequirement {
                        unit: RegisterUnitId(3),
                        witnesses: vec![CalleeSavedModificationWitness::ImplicitClobber {
                            block: SelectedBlockId(0),
                            instruction: SelectedInstructionId(1),
                        }],
                    }],
                },
                FunctionAllocatedCalleeSavedRequirements {
                    machine: MachineId::new(2).unwrap(),
                    modified_units: vec![AllocatedCalleeSavedUnitRequirement {
                        unit: RegisterUnitId(5),
                        witnesses: vec![CalleeSavedModificationWitness::ImplicitDefinition {
                            block: SelectedBlockId(1),
                            instruction: SelectedInstructionId(2),
                        }],
                    }],
                },
            ],
        };
        let units: Vec<RegisterUnitId> = reqs.modified_units().map(|item| item.unit).collect();
        assert_eq!(units, vec![RegisterUnitId(3), RegisterUnitId(5)]);
    }
}

/// Dense, worker-local coloring. Unassigned slots cannot be physical view IDs.
#[derive(Default)]
pub struct HomeTable(Vec<u32>);

impl HomeTable {
    pub fn reset(&mut self, count: usize) {
        self.0.clear();
        self.0.resize(count, u32::MAX);
    }
    pub fn retained_bytes(&self) -> usize {
        self.0.capacity() * size_of::<u32>()
    }
    pub fn assign(&mut self, register: VirtualRegisterId, view: RegisterViewId) {
        self.0[register.0 as usize] = u32::from(view.0);
    }
    pub fn assigned(&self, register: VirtualRegisterId) -> Option<RegisterViewId> {
        u16::try_from(*self.0.get(register.0 as usize)?)
            .ok()
            .map(RegisterViewId)
    }
}
