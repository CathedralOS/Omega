// Machine-code call records, argument/result custody, callback address materializations, fixups, and pre-layout call plans.
//
// We group the emitted call evidence and pre-encoding call obligations into nine subordinate modules:
// - `arguments`: scalar and structural argument sources (`InternalUnitScalarArgumentSourceRecord`,
//   `InternalUnitStructuralArgumentSourceRecord`) and physical argument transfer intervals.
// - `callbacks`: symbolic materializations of compiler-private callback addresses
//   (`CallbackAddressMaterialization`).
// - `fixups`: row-relative unresolved internal-machine and normalized-foreign call fields
//   (`SelectedFormInternalMachineFixup`, `SelectedFormNormalizedForeignCallFixup`).
// - `foreign`: per-call MXCSR/FPCR floating-control preservation (`ForeignCallFloatingControlRecord`).
// - `internal`: internal Unit call records (`InternalUnitCallRecord`).
// - `results`: durable scalar result homes (`ForeignCallScalarResultRecord`).
// - `foreign_plans`, `internal_plans`, and `origins`: pre-layout physical obligations and call
//   provenance projected before byte offsets are fixed so downstream publication and verification
//   never need a retained function control graph.

pub mod foreign_plans;
pub mod internal_plans;
pub mod origins;

use crate::{UnitScalarHomeRecord, UnitScalarParameterLocationRecord};
use calling_conventions::{ValuePlacement, ValueShape};
use operation_operands::values::AbstractResult;
use semantic_vocabulary::{
    BlockId, BoundaryMachineId, IntegerType, IntegerValue, MachineId, OperationId, PlaceId,
    ScalarType, StructuralTypeId, ValueId,
};
use target_vocabulary::CallSiteOwner;
use terminal_psi::{
    ClaimTransfer, CompletionReceipt, ProviderCandidateConformance, StructuralPathSegment,
};

pub mod arguments;

pub mod callbacks;

pub mod fixups;

pub mod foreign;

pub mod internal;

pub mod results;

pub use arguments::{
    ForeignCallScalarArgumentRecord, InternalUnitCallArgumentRecord,
    InternalUnitScalarArgumentSourceRecord, InternalUnitScalarCallArgumentRecord,
    InternalUnitStructuralArgumentSourceRecord,
};
pub use callbacks::{
    CallbackAddressDestination, CallbackAddressEncoding, CallbackAddressMaterialization,
};
pub use fixups::{
    SelectedFormCallbackMaterialization, SelectedFormCallbackMaterializationEncoding,
    SelectedFormInternalMachineFixup, SelectedFormInternalMachineFixupKind,
    SelectedFormInternalMachineFixupState, SelectedFormNormalizedForeignCallFixup,
    SelectedFormNormalizedForeignCallFixupKind, SelectedFormNormalizedForeignCallFixupState,
};
pub use foreign::ForeignCallFloatingControlRecord;
pub use internal::{InternalUnitCallRecord, InternalUnitCallSource, unit_call_arguments};
pub use results::ForeignCallScalarResultRecord;
