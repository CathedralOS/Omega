/*
Machine-code call records, argument/result custody, callback address materializations, and fixups.

We group the emitted call evidence into six subordinate modules:
1. `arguments` — scalar and structural argument sources (`InternalUnitScalarArgumentSourceRecord`,
   `InternalUnitStructuralArgumentSourceRecord`) and physical argument transfer intervals.
2. `callbacks` — symbolic materializations of compiler-private callback addresses (`CallbackAddressMaterialization`).
3. `fixups` — row-relative unresolved internal-machine and normalized-foreign call fields
   (`SelectedFormInternalMachineFixup`, `SelectedFormNormalizedForeignCallFixup`).
4. `foreign` — per-call MXCSR/FPCR floating-control preservation
   (`ForeignCallFloatingControlRecord`).
5. `internal` — internal Unit call records (`InternalUnitCallRecord`).
6. `results` — durable scalar result homes (`ForeignCallScalarResultRecord`).
*/

pub mod foreign_plans;
pub mod internal_plans;
pub mod origins;

use crate::{UnitScalarHomeRecord, UnitScalarParameterLocationRecord};
use calling_conventions::{ValuePlacement, ValueShape};
use operation_operands::values::AbstractResult;
use semantic_vocabulary::{
    BlockId, BoundaryMachineId, ClaimId, IntegerType, IntegerValue, MachineId, OperationId,
    PlaceId, ScalarType, StructuralTypeId, ValueId,
};
use target_vocabulary::CallSiteOwner;
use terminal_psi::{
    ClaimTransfer, CompletionReceipt, ProviderCandidateConformance, StructuralPathSegment,
    StructuralResultDeclaration,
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
pub use internal::{
    InternalStructuralCallResult, InternalUnitCallRecord, InternalUnitCallSource,
    unit_call_arguments,
};
pub use results::ForeignCallScalarResultRecord;
