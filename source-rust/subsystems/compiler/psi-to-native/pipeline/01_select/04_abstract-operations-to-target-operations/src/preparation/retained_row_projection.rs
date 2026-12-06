//! Tests that preparation projects the rows the target plan already stores.
//!
//! Each test builds the retained target row directly, projects it without the
//! abstract body behind it, and checks that the audit refuses a changed row.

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
