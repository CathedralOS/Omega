// Boundary execution roles, completion custody, privileged port effects, and pre-encoding origins.
//
// We group the physical boundary records into seven subordinate modules:
// - `settlements`: realized boundary settlements (`BoundarySettlementRecord`), scalar/structural
//   results, and byte-sequence argument intervals.
// - `execution`: admitted provider, native-binding, and compiler-builtin execution roles
//   (`BoundaryExecutionRecord`, `ExternalExecutionRecord`) plus `derive_completion_provider_custody`.
// - `ports`: privileged I/O port effect intervals (`PortEffectRecord`).
// - `cpu_origins`, `fault_origins`, `image_origins`, and `physical_settlements`: pre-encoding
//   source obligations projected before machine encoding so downstream object and installation
//   verifiers can interpret decoded CPU effects, faults, image addresses, and settlements.

// This module records custody and origin obligations only. Object and installation verifiers
// rederive completion custody from the enclosing settlement via `derive_completion_provider_custody`
// rather than trusting serialized report coordinates, and no source instruction graph is retained
// in the pre-encoding origin tables.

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
