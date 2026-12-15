//! Stage 01 native realization proposals, component imports, and boundary/callback settlements.
//!
//! Stage 01 produces `RetainedTerminalArtifact` and `TerminalNativeRealizationProposal`
//! before any `AbstractOperationPlan` or Stage 02 lowering exists. Keeping these
//! records beside `target-bound-program` lets Stage 01, product publication, and
//! runtime publication consume them without linking `verified-optimization-input`.
#![forbid(unsafe_code)]

pub mod callback_settlement;
#[path = "component_inputs/component_inputs.rs"]
pub mod component_inputs;
#[path = "native_proposal/native_proposal.rs"]
pub mod native_proposal;
pub mod settlement;

pub use callback_settlement::{
    CallbackRegistrarOccurrence, settle_callback_registrar_imports,
    settle_native_callback_placements,
};
pub use component_inputs::{AdmittedNativeComponentCall, ComponentImport};
pub use native_proposal::{
    NativeRootNomination, RetainedTerminalArtifact, TerminalNativeBoundaryApplications,
    TerminalNativeOccurrences, TerminalNativeProposalRequest, TerminalNativeProviders,
    TerminalNativeRealizationProposal,
};
pub use provider_admission::{
    InstalledInterruptNativeEntryProposal, NativeCallbackArgumentProposal, SelectedProviderAdapter,
};
pub use provider_correspondence::callbacks::{
    TerminalCallbackOccurrenceProposal, TerminalCallbackThunkArtifact,
};
pub use settlement::boundary_application_settlement::BoundaryApplicationSettlement;
pub use target_bound_program::NativeExecutionScope;
pub use target_bound_program::entry_settlement::{
    self, NativeProgramEntrySettlement, NativeProgramEntrySettlementError, PhysicalProgramEntry,
    ValidatedNativeProgramEntrySettlement, validate_native_program_entry_settlement,
};
