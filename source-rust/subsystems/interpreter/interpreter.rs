/*
    Work-bounded reference interpreter and host embedding surface for admitted
    Terminal Psi (`PSITERM\0`) artifacts.

    We decode external semantic bytes once or borrow retained compiler artifacts
    into an immutable `TerminalProgram`, instantiate isolated `TerminalInstance`
    or `TerminalExecution` state machines, bind checked host import adapters and
    structural inputs, and step through blocks, operations, and terminators
    under explicit work and storage-cell accounting.
*/

/*
    This engine executes portable Psi using target-neutral semantics. It
    depends only on verified Terminal Psi representations and semantic rules,
    never on Omega backend ABIs or source-tree evaluators. Keeping code
    ownership, affine claim custody, paid runtime-row reservations, and host
    boundary validation in this crate ensures both build-time evaluation and
    differential testing execute the exact portable IR contract.
*/

/*
    Start at `embedding` (`TerminalProgram`, `TerminalInstance`, and
    `TerminalImportAdapter`) for the host embedding lifecycle, or
    `TerminalExecution::start_artifact` below for raw resumable execution.
    `engine_execution`, `engine_calls`, `engine_custody`, `engine_structural`,
    and `engine_terminators` implement the dispatch loop and ownership rules;
    `storage_primitives`, `storage_bytes_and_views`, `storage_providers`,
    `storage_records_and_arrays`, and `storage_references` own runtime storage;
    and `boundary_values`, `boundary_inputs`, `boundary_effects`, and
    `boundary_storage_inputs` govern values and effects crossing the host
    boundary.
*/

#[path = "embedding/boundary_effects.rs"]
mod boundary_effects;
#[path = "embedding/boundary_inputs.rs"]
mod boundary_inputs;
#[path = "embedding/boundary_storage_inputs.rs"]
mod boundary_storage_inputs;
#[path = "embedding/boundary_values.rs"]
mod boundary_values;
#[path = "embedding/call_observations.rs"]
mod call_observations;
#[path = "embedding/layout_target.rs"]
mod layout_target;
#[path = "embedding/suspension.rs"]
mod suspension;
pub use call_observations::{ObservedTerminalCall, TerminalCallObservation};
pub use suspension::TerminalSuspension;
#[path = "instructions/activation.rs"]
mod activation;
#[path = "memory/component_byte_loans.rs"]
mod component_byte_loans;
#[path = "embedding/program.rs"]
mod embedding;
#[path = "instructions/calls.rs"]
mod engine_calls;
#[path = "memory/custody.rs"]
mod engine_custody;
#[path = "instructions/execution.rs"]
mod engine_execution;
#[path = "instructions/structural.rs"]
mod engine_structural;
#[path = "instructions/terminators.rs"]
mod engine_terminators;
#[path = "memory/extents/mod.rs"]
pub mod extents;
#[path = "instructions/frame_store.rs"]
mod frame_store;
#[path = "memory/storage-access/mod.rs"]
pub mod storage_access;
#[path = "memory/bytes_and_views.rs"]
mod storage_bytes_and_views;
#[path = "memory/materialization/mod.rs"]
pub(crate) mod storage_materialization;
#[path = "memory/primitives.rs"]
mod storage_primitives;
#[path = "memory/providers.rs"]
mod storage_providers;
#[path = "memory/records_and_arrays.rs"]
mod storage_records_and_arrays;
#[path = "memory/references.rs"]
mod storage_references;

pub(crate) mod boundary {
    pub(crate) use crate::boundary_effects as effects;
    pub(crate) use crate::boundary_inputs as structural_inputs;
    pub(crate) use crate::boundary_values::{
        entry_results, errors, memory_ordering, native_code_layouts, result_custody, results,
        values,
    };
}

pub(crate) mod engine {
    pub(crate) use crate::engine_calls as calls;
    pub(crate) use crate::engine_custody as custody;
    pub(crate) use crate::engine_execution::{capabilities, execution, scalar_operations};
    pub(crate) use crate::engine_terminators as terminators;
}

pub(crate) mod storage {
    pub(crate) use crate::storage_bytes_and_views::{byte_sequences, element_views};
    pub(crate) use crate::storage_primitives::{
        activation_storage, primitive_storage, runtime_rows, scalar_storage, storage_addresses,
        structural_identities,
    };
    pub(crate) use crate::storage_providers as provider_storage;
    pub(crate) use crate::storage_records_and_arrays::{record, scalar_array, structural_storage};
    pub(crate) use crate::storage_references as reference;
}

pub use boundary::entry_results::TerminalEntryResultRequest;
pub use boundary::memory_ordering::TerminalMemoryOrderingEnvironment;

pub use boundary::effects::byte_buffers::TerminalBoundaryByteBuffer;
pub use boundary::effects::original_storage::{
    TerminalOriginalReferenceValue, TerminalOriginalScalarBackings, TerminalOriginalScalarValue,
    TerminalOriginalStorageLoan, TerminalOriginalStorageRequest, TerminalOriginalStorageRoot,
};
pub use boundary::effects::results::{
    TerminalByteSequenceValue, TerminalEffectResult, TerminalReferencePayload,
    TerminalReferenceResult, TerminalReferenceScalarBacking,
};
pub use boundary::effects::scalar_loans::TerminalBoundaryScalarBuffer;
pub use boundary::effects::storage_inputs::{
    TerminalBoundaryByteViewBuffer, TerminalBoundaryReferenceSelection,
    TerminalBoundaryStorageBuffer, TerminalBoundaryStructuralBuffer,
};
pub use boundary::effects::{
    AdmittedTargetLayouts, ProviderInstallationSelection, TerminalAbandonedEffect,
    TerminalCallStorageRequirements, TerminalDescriptorTableState, TerminalEffect,
    TerminalEffectHandler, TerminalEffectRejection, TerminalProcessorStateEnvironment,
    TerminalRuntimeSupplies, TerminalRuntimeSupplyRequest, TerminalTargetContext,
    TerminalX86FlagsEnvironment, admit_target_layouts, terminal_target_context,
};
pub use boundary::errors::{
    ProviderInstallationError, TerminalArtifactInterpretError, TerminalInterpretError,
};
pub use boundary::native_code_layouts::{
    TerminalNativeCodeLayout, TerminalNativeCodeLayoutEnvironment, TerminalNativeCodeRegion,
};
pub use boundary::results::{
    TerminalCrash, TerminalCrashSite, TerminalEffectWait, TerminalExecutionResult,
    TerminalExecutionStatus, TerminalExternalCompletion, TerminalScalarCaseResult,
    TerminalStructuralResult,
};
pub use boundary::structural_inputs::access_views::TerminalAccessViewEstablishment;
pub use boundary::structural_inputs::byte_arrays::TerminalStructuralByteArrayValue;
pub use boundary::structural_inputs::contents::TerminalStructuralContents;
pub use boundary::structural_inputs::scalar_fields::TerminalStructuralScalarFieldValue;
pub use boundary::structural_inputs::{
    TerminalEstablishedErasedField, TerminalProjectedHostAtom, TerminalStructuralInputs,
};
pub use boundary::values::{
    TerminalAggregateValue, TerminalScalarValue, TerminalStructuralBooleanFieldValue,
    TerminalStructuralPrimitiveValue, TerminalStructuralValue,
};
pub use embedding::adapters::{
    TerminalAdapterError, TerminalImportAdapter, TerminalImportSignature,
    TerminalImportStructuralParameter, TerminalScalarImport, TerminalUnitImport,
};
pub use embedding::instance::{
    TerminalBindingRejection, TerminalComponentBinding, TerminalDiscardStatus, TerminalInstance,
    TerminalInstanceCloseError, TerminalInstanceError, TerminalObservationRoot,
    TerminalOutstandingCustody, TerminalProcessExitAdmission, TerminalStorageObservationError,
    TerminalStorageObservationValue,
};
pub use embedding::program::{
    TerminalInstantiation, TerminalProgram, TerminalProgramEntry, TerminalScalarApplicationRequest,
};
pub use engine::capabilities::{
    TerminalCallableAnalysis, TerminalExecutionRequirements, TerminalExternalCompletionDemand,
    TerminalImportPaths, TerminalUnsupportedCapability,
};
pub use engine::execution::TerminalExecution;
pub use engine::scalar_operations::float_result_policy;
pub use psi_provider_selections::{
    AdmittedProviderSelections, admit_provider_installation,
    admit_provider_installation_from_artifact,
};
pub use storage::byte_sequences::read::TerminalByteRead;
pub use storage::provider_storage::{
    TerminalProviderBacking, TerminalProviderStorageInput, TerminalProviderStorageRejection,
    TerminalProviderStorageRequest, TerminalProviderStorageResolver, TerminalProviderStorageSupply,
    TerminalReturnedProviderStorage,
};
pub use storage::scalar_array::{TerminalScalarArrayResult, TerminalScalarArrayValue};
pub use storage::scalar_storage::{TerminalInvocationScalar, TerminalScalarBacking};
pub use storage::structural_storage::contents::{
    TerminalBoundaryStorageValue, TerminalStorageContents,
};

impl TerminalExecution<'_> {
    /// Start the entry of an artifact the receiving host has authorized.
    /// Bytes alone do not execute; decode them and obtain the host's
    /// [`psi_authorization::AuthorizedTerminalArtifact`] first.
    pub fn start_artifact(
        artifact: &psi_authorization::AuthorizedTerminalArtifact,
        scalar_arguments: &[TerminalScalarValue],
        structural_inputs: TerminalStructuralInputs<'_>,
    ) -> Result<TerminalExecution<'static>, TerminalArtifactInterpretError> {
        crate::embedding::program::TerminalProgram::retain_authorized(artifact).start_execution(
            scalar_arguments,
            structural_inputs,
            None,
        )
    }
}

#[cfg(test)]
#[path = "embedding/reference_completion_tests.rs"]
mod reference_completion_tests;
