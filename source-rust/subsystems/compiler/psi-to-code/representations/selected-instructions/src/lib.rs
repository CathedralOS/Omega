#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// Pre-allocation target-selected instruction representation (`SelectedInstructionPlan`),
// target machine-effect catalogs (`MachineEffectCatalog`), and pre-allocation
// analysis facts (`LivenessPlan`, `LiveRangePlan`, `PreAllocationMachineEffectPlan`).
//
// We represent the program after target instruction selection and before
// physical register home assignment. `program` owns the copy-on-write function
// and basic-block rosters (`SelectedFunctions`, `SelectedBlocks`), successor
// edges, edge-transport bindings, provenance, and value ranges; `operations`
// owns `VirtualRegister` declarations, `SelectedOperand` register-constraint
// uses, executable `SelectedInstructionKind` forms, atomic forms, and ordinary,
// dynamic, and normalized foreign ABI call contracts; `analysis` owns target
// register-constraint key inventories, compaction, linear-time structural
// invariant verification, reusable scratch tables, liveness, and live-range /
// interference facts; and `effects` owns machine-effect catalogs and
// per-instruction pre-allocation effect plans.

// Target instruction selection fixes concrete machine instruction kinds,
// register classes, fixed ABI register views, tied use-def operands, and
// implicit architectural unit clobbers while leaving values in virtual
// registers. That lets pre-allocation rewrites and register-pressure recovery
// (spilling, live-range splitting, rematerialization, and copy coalescing)
// transform the program before physical home assignment. Because pressure
// recovery evaluates and validates one candidate rewrite per step,
// `SelectedFunctions` and `SelectedBlocks` keep functions and blocks in
// copy-on-write `Arc` entries that preserve their mechanical bitset lookups
// across clones, detaching and invalidating only the function and blocks a
// rewrite mutates. We deliberately do not hash a `SelectedInstructionPlan`:
// stages that need to name the plan they read share its `Arc` (or hold a weak
// `SelectedInstructionPlanHandle`) and compare pointer identity first.

// Produced by `05_target-operations-to-selected-instructions` from
// `LegalizedOperationPlan` and transformed in place by
// `02_selected-instructions-to-selected-instructions` (checked by independent
// validators in `selected-instruction-analyses`). Consumed by
// `03_selected-instructions-to-bound-framed-machine` to assign physical
// register and spill-slot homes (`RegisterHomePlan`). `StagedOptimizedCustodyCore`
// carries the eight upstream pipeline-custody identities that selection,
// selected optimization, and register allocation thread across stage receipts.

pub(crate) use ::wire::codec_bytes;

pub(crate) use ::wire::digest_encoder;

pub mod analysis;
pub mod effects;
pub mod operations;
mod packed_rounds;
pub use packed_rounds::{PackedBinaryRound, PackedTernaryRound, PackedUnaryRound};
mod payloads;
pub mod program;
pub mod slab;
pub use payloads::{AccessorContractHandle, ExactFactHandle, ImageAddressHandle, SelectedPayloads};
mod compact_slots;
pub use compact_slots::{SelectedFrameSlot, SelectedLocalSlot};
mod immediate;
pub use immediate::SelectedInt64Immediate;
pub use slab::{FunctionOptFlags, SelBlock, SelInst, SelOperand, SelSlab, SelSucc};
pub mod test_support;

pub use analysis::{compaction, constraints, invariants, live_ranges, liveness, scratch};
pub use operations::{calls, instructions, values};
pub use program::{control_flow, identity, provenance, structural_case, value_ranges};

pub use calls::inline_path::InlineCallPath;
pub use calls::normalized_foreign::SelectedNormalizedForeignCall;
pub use calls::ordinary::{
    FrameStorageSlotId, LocalStorageSlotId, OutgoingArgumentSlotId, OutgoingArgumentSlotRole,
    SelectedBoundarySettlement, SelectedBoundarySettlementPayload, SelectedCallContract,
    SelectedLocalStorageSlot, SelectedMemoryAccess, SelectedMemoryAccessOrigin,
    SelectedMemoryAccessRole, SelectedOutgoingArgumentSlot, StackSlotReason,
};
pub use constraints::SelectedConstraintKeys;
pub use control_flow::{
    SelectedAddressBase, SelectedBlock, SelectedBlockOrigin, SelectedFunction,
    SelectedFunctionContracts, SelectedScalarReferenceSource, SelectedStructuralBinding,
    SelectedStructuralBlockParameters, SelectedStructuralTransport, SelectedSuccessor,
    SelectedSuccessorRole, SelectedTerminator, SelectedValueBinding, SelectedValueTransport,
    terminator_instruction, terminator_instruction_mut, terminator_successors,
    terminator_successors_mut,
};
pub use effects::{
    BlockMachineEffects, FunctionMachineEffects, ImplicitMachineState, InstructionMachineEffects,
    IsaCatalogValidation, MachineAlternative, MachineAlternativeApplicability,
    MachineAlternativeFamily, MachineAlternativeKey, MachineBarrier, MachineCallEffect,
    MachineCleanupEffect, MachineEffectCatalog, MachineEffectCatalogIdentity,
    MachineEffectCatalogValidationError, MachineEffectDeclaration, MachineEncodedControlEffect,
    MachineEncodedEffects, MachineEncodedMemoryEffect, MachineEncodedStackEffect,
    MachineEncodedTrapBehavior, MachineIdentityBytes, MachineLatencyKnowledge, MachineMemoryEffect,
    MachineSemanticKind, MachineSizeKnowledge, MachineTrapBehavior, PreAllocationMachineEffectPlan,
    PreparedMachineEffectCatalog, alternative_family_tag, canonical_machine_effect_catalog,
    encode_machine_alternative_identity, encode_machine_alternative_key_identity,
    encode_machine_encoded_effects_identity, machine_effect_catalog_identity,
    saturating_family_tag, trapping_family_tag, validate_isa_machine_effect_catalog,
    validate_machine_effect_catalog,
};
pub use identity::{SelectedBlockId, SelectedInstructionId, VirtualRegisterId};
pub use instructions::{
    AccessorScalarForm, FloatResultPolicyForm, FloatResultPolicyKind, FrameSlotAccess,
    FrameSlotAccessKind, IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation,
    IeeeFloatBinaryOperation, IeeeFloatFormat, IeeeFloatIntegerCarrier, IeeeFloatRoundingDirection,
    IeeeFloatToIntegerDomain, InstructionEffect, InstructionSchedulingClass, InstructionSlotRef,
    IntegerWordExtension, MemoryEffect, PackedByteWidth, PackedDifferenceOp, PackedFloatReduceOp,
    PackedIntReduceOp, PackedShuffleFastPattern, RegisterUnitList, RematerializationClass,
    SelectArmTransform, SelectI64Condition, SelectedCallTarget, SelectedImageAddressReference,
    SelectedInstruction, SelectedInstructionKind, SelectedOperands, ShiftDirection, ShiftedAluOp,
    VectorMemoryRole, VectorOpMetadata, VectorWidthBits, float_bit_transfer_properties,
    ieee_float_arithmetic_is_trapping, instruction_position, is_float_bit_transfer,
};
pub use instructions::{
    AlgebraicProperties, ObligationSafety, OperandValueWidth, RematTier, ZeroIdentity,
};
pub use invariants::{
    SelectedFunctionInvariantError, SelectedInvariantScratch, verify_selected_function_invariants,
    verify_selected_function_invariants_with_scratch, verify_selected_function_value_ranges,
    verify_selected_plan_invariants, verify_selected_plan_invariants_delta,
    verify_selected_plan_invariants_with_scratch,
};
pub use live_ranges::{
    ArchitecturalUnitAction, ArchitecturalUnitActionKind, ArchitecturalUnitLiveRange,
    BlockPointDomain, ConsecutiveRegisterTuple, CopyAffinity, DistinctUseDefTie,
    EarlyClobberConstraint, EarlyClobberUse, EdgeRegisterTransfer, FunctionLiveRanges,
    LiveRangeEdgeConnector, LiveRangeFragment, LiveRangePlan, LiveRangePoint, LiveRangeSlice,
    VirtualFixedConstraint, VirtualFixedConstraintSite, VirtualInterference, VirtualInterferences,
    VirtualLiveRange, VirtualOccurrence,
};
pub use liveness::{
    BlockLiveness, EntryDefinition, FunctionLiveness, InstructionLiveness, LivenessPlan,
    LivenessPosition, OperandPosition, SuccessorLiveness,
};
pub use operations::atomic::{AtomicForm, AtomicOperation, AtomicWidth};
pub use program::blocks::{BlockSlotEvent, BlockSlotSummary, InstructionPositions, SelectedBlocks};
pub use program::functions::{SelectedCallSummary, SelectedFunctions};
pub use program::program_contracts::{
    InlinedCalleeRecord, SelectedProgramContracts, SpecializedCalleeRecord,
};
pub use program::value_ranges::{SelectedValueOrder, SelectedValueRanges};
pub use provenance::{SelectedInstructionProvenance, SelectedInstructionProvenanceData};
pub use structural_case::{
    SelectedCaseDispatchSource, SelectedCasePayloadBinding, SelectedCasePayloadTransport,
    SelectedStructuralCaseEdge,
};
pub use target_vocabulary::{
    SaturatingCarrier, SaturatingOperation, TrappingForm, TrappingOperation,
};
pub use terminal_psi::{
    ByteSequencePredicate, ControlRegister, FxStateOperation, GlobalDescriptorTableOperation,
    InterruptControlKind, MemoryFenceKind, PrivilegeExitKind, RegisterOperation,
    RegisterTargetApplicability, SegmentRegister, SegmentReload, SystemRegister,
};
pub use values::{SelectedOperand, VirtualRegister, VirtualRegisterOrigin};

use semantic_vocabulary::{MachineId, WorkScheduleIdentity};
use target::NativeTarget;
use terminal_psi::TerminalPsiIdentity;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedInstructionPlan {
    pub contracts: std::sync::Arc<SelectedProgramContracts>, // Shared across CoW plan clones until program-level contracts change.
    pub psi: TerminalPsiIdentity,
    pub work_schedule: WorkScheduleIdentity,
    pub target: NativeTarget,
    pub entry: MachineId, // Must name a function present in `functions`.
    pub functions: SelectedFunctions,
}

impl SelectedInstructionPlan {
    pub fn uses_private_windows_x64(&self, machine: MachineId) -> bool {
        self.contracts
            .uses_private_windows_x64(self.target, machine)
    }

    pub fn function(&self, machine: MachineId) -> Option<&SelectedFunction> {
        self.functions.function(machine)
    }

    pub fn blocks(&self) -> impl Iterator<Item = &SelectedBlock> + '_ {
        self.functions.iter().flat_map(|function| &function.blocks)
    }

    pub fn instruction_count(&self) -> u64 {
        self.blocks()
            .map(|block| (block.instructions.len() + 1) as u64)
            .sum()
    }
}

/// Immutable outputs of instruction selection and the rewrite phases, kept only
/// for explicit stage replay. A later rewrite can replace a plan and release
/// its last strong reference before allocation publishes its history.
#[derive(Debug)]
pub struct RetainedSelection {
    pub selected: std::sync::Arc<SelectedInstructionPlan>,
    pub after_simd: std::sync::Arc<SelectedInstructionPlan>,
    pub after_addressing: std::sync::Arc<SelectedInstructionPlan>,
    pub after_structural: std::sync::Arc<SelectedInstructionPlan>,
    pub optimized: std::sync::Arc<SelectedInstructionPlan>,
}

/// Names a `SelectedInstructionPlan` without keeping its functions alive.
/// Two handles agree when they name the same plan, or when both plans are
/// still alive and structurally equal.
#[derive(Clone)]
pub struct SelectedInstructionPlanHandle(std::sync::Weak<SelectedInstructionPlan>);

impl SelectedInstructionPlanHandle {
    pub fn of(plan: &std::sync::Arc<SelectedInstructionPlan>) -> Self {
        Self(std::sync::Arc::downgrade(plan))
    }

    pub fn names(&self, plan: &SelectedInstructionPlan) -> bool {
        std::ptr::eq(self.0.as_ptr(), plan) || self.0.upgrade().is_some_and(|named| *named == *plan)
    }

    pub fn upgrade(&self) -> Option<std::sync::Arc<SelectedInstructionPlan>> {
        self.0.upgrade()
    }
}

impl PartialEq for SelectedInstructionPlanHandle {
    fn eq(&self, other: &Self) -> bool {
        std::sync::Weak::ptr_eq(&self.0, &other.0)
            || match (self.0.upgrade(), other.0.upgrade()) {
                (Some(left), Some(right)) => left == right,
                _ => false,
            }
    }
}

impl Eq for SelectedInstructionPlanHandle {}

impl std::fmt::Debug for SelectedInstructionPlanHandle {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_tuple("SelectedInstructionPlanHandle")
            .field(&self.0.as_ptr())
            .finish()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedProgram {
    pub plan: std::sync::Arc<SelectedInstructionPlan>,
    pub optimization_unit: optimization_core::OptimizationUnitIdentity,
    pub work_schedule: WorkScheduleIdentity,
}

impl SelectedProgram {
    pub fn plan(&self) -> &SelectedInstructionPlan {
        &self.plan
    }

    pub fn shared_plan(&self) -> std::sync::Arc<SelectedInstructionPlan> {
        std::sync::Arc::clone(&self.plan)
    }

    pub const fn optimization_unit(&self) -> optimization_core::OptimizationUnitIdentity {
        self.optimization_unit
    }

    pub const fn work_schedule(&self) -> WorkScheduleIdentity {
        self.work_schedule
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CurrentSelectedProgram<'plan> {
    pub plan: &'plan SelectedInstructionPlan,
    pub optimization_unit: optimization_core::OptimizationUnitIdentity,
    pub work_schedule: WorkScheduleIdentity,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StagedOptimizedCustodyCore {
    pub psi: terminal_psi::TerminalPsiIdentity, // Terminal Psi identity of the staged upstream result.
    pub target: target::NativeTarget,           // Native target of the staged upstream result.
    pub entry: semantic_vocabulary::MachineId,  // Entry machine the staged result lowers.
    pub selection: optimization_core::OptimizationSelectionIdentity, // Optimization selections the staged result was lowered under.
    pub budget_per_pass: optimization_core::OptimizationWorkBudget, // Per-pass work budget the staged result was lowered under.
    pub optimization_unit: optimization_core::OptimizationUnitIdentity, // Optimization-unit identity of the staged result.
    pub work_schedule: semantic_vocabulary::WorkScheduleIdentity, // Work-schedule identity of the staged result.
    pub register_environment: register_model::TargetRegisterEnvironmentIdentity, // Validated target-register-environment identity of the staged result.
}

#[macro_export]
macro_rules! staging_custody_core_accessors {
    () => {
        pub const fn psi(self) -> TerminalPsiIdentity {
            self.core.psi
        }

        pub const fn target(self) -> target::NativeTarget {
            self.core.target
        }

        pub const fn entry(self) -> MachineId {
            self.core.entry
        }

        pub const fn selection(self) -> OptimizationSelectionIdentity {
            self.core.selection
        }

        pub const fn budget_per_pass(self) -> OptimizationWorkBudget {
            self.core.budget_per_pass
        }

        pub const fn optimization_unit(self) -> OptimizationUnitIdentity {
            self.core.optimization_unit
        }

        pub const fn work_schedule(self) -> WorkScheduleIdentity {
            self.core.work_schedule
        }

        pub const fn register_environment(
            self,
        ) -> register_model::TargetRegisterEnvironmentIdentity {
            self.core.register_environment
        }

        pub const fn core(self) -> $crate::StagedOptimizedCustodyCore {
            self.core
        }
    };
}
