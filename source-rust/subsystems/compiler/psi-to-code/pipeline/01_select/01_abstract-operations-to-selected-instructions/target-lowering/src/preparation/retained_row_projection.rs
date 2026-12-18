// Test suite verifying that stage-04 preparation projects directly from retained
// `TargetOperationPlan` rows without consulting the prior `AbstractOperationPlan`
// body, and that the custody audit rejects any mutated row.
//
// Submodules partition coverage by operation family: `control_and_calls` (instruction
// metadata, interrupts, terminators, storage contracts, call plans),
// `storage_and_sequences` (byte-view stores, leaf copies, tag tests, sequence lengths,
// element-view reads, primitive stores), and `views_and_selectors` (direct byte
// access, view inputs, reference selectors, qualified numeric executions).

use crate::preparation::BoundaryOriginFacts;
use crate::test_support::*;
use abstract_operations::{AbstractFunctionResult, AbstractOperation, AbstractResult};
use calling_conventions::{CallSignature, CallingPolicy};
use optimization_unit::reconstruct_psi_optimization_unit_seed;
use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, MachineId, ScalarType, StructuralFieldId, ValueId,
    WorkScheduleIdentity,
};
use target::NativeTarget;
use target_operations::{
    TargetCasePointerSlot, TargetFunction, TargetStructuralHomeLayout, TargetStructuralHomeOrigin,
    TargetStructuralHomeRequirement, TargetUnitOperation, TargetUnitScalarArgumentSource,
};
use terminal_psi::{
    StructuralAccess, StructuralFieldType, StructuralMultiplicity, StructuralPathSegment,
    StructuralRecordStorage, StructuralTypeShape, TerminalIdentityTableBuilder, TerminalModule,
};

mod control_and_calls;
mod storage_and_sequences;
mod views_and_selectors;
