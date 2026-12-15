/*
Boundary execution roles, completion custody, privileged port effects, and settlement records.

We record the physical custody of realized boundary settlements (`BoundarySettlementRecord`),
their admitted provider or compiler-builtin execution roles (`BoundaryExecutionRecord`),
non-authoritative completion-receipt joins (`CompletionProviderCustodyBinding`), and privileged
I/O port effects (`PortEffectRecord`). Object and installation verifiers rederive completion
custody from the enclosing settlement rather than trusting serialized report coordinates.
*/

pub mod cpu_origins;
pub mod fault_origins;
pub mod image_origins;
pub mod physical_settlements;

use crate::ForeignCallScalarArgumentRecord;
use calling_conventions::{ConventionalSumLayout, ValuePlacement};
use semantic_vocabulary::{BoundaryMachineId, EdgeId, OperationId, ScalarType, ServiceId, ValueId};
use target_vocabulary::{
    BoundaryExecutionBinding, BoundaryRealization, BoundaryScalarArgument,
    CompilerBuiltinExecution, CompletionClaimSource, ExternalExecutionBinding,
    NativeBindingExecution, ProviderExecutionBinding,
};
use terminal_psi::{
    CompletionReceipt, StructuralArgument, StructuralOperationResult, StructuralTypeDeclaration,
};

pub mod execution;

pub mod ports;

pub mod settlements;

pub use execution::{
    BoundaryExecutionRecord, CompletionProviderCustodyBinding, ExternalExecutionRecord,
    ProviderExecutionRecord, derive_completion_provider_custody,
};
pub use ports::PortEffectRecord;
pub use settlements::{
    BoundaryByteSequenceArgumentRecord, BoundaryResultRecord, BoundaryScalarResultRecord,
    BoundarySettlementRecord, BoundaryStructuralResultRecord,
};
