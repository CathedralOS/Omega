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
    The interpreter resumes at `instructions/execution/execution.rs`, which
    dispatches each operation and terminator. The execution state lives in
    `instructions/execution/state.rs`. Calls and returns use the frame and
    argument code in `instructions/calls/`; the backing storage lives in
    `memory/`.
*/

mod embedding;
mod instructions;
mod memory;

pub use embedding::call_observations::{ObservedTerminalCall, TerminalCallObservation};
pub use embedding::suspension::TerminalSuspension;
pub use memory::{extents, storage_access};

pub(crate) use embedding::{call_observations, layout_target, suspension};
pub(crate) use instructions::{activation, frame_store};
pub(crate) use memory::primitives::sorted_id_tables::{SortedIdMap, SortedIdSet};
pub(crate) use memory::{
    component_byte_loans, materialization as storage_materialization,
    primitives as storage_primitives, providers as storage_providers,
};

pub(crate) mod boundary {
    pub(crate) use crate::embedding::boundary_effects as effects;
    pub(crate) use crate::embedding::boundary_inputs as structural_inputs;
    pub(crate) use crate::embedding::boundary_values::{
        entry_results, errors, memory_ordering, native_code_layouts, result_custody, results,
        values,
    };
}

pub(crate) mod engine {
    pub(crate) use crate::instructions::calls;
    pub(crate) use crate::instructions::execution::{self, capabilities, scalar_operations};
    pub(crate) use crate::instructions::terminators;
    pub(crate) use crate::memory::custody;
}

pub(crate) mod storage {
    pub(crate) use crate::memory::bytes_and_views::{byte_sequences, element_views};
    pub(crate) use crate::memory::primitives::{
        activation_storage, primitive_storage, runtime_rows, scalar_slots, scalar_storage,
        storage_addresses, structural_identities,
    };
    pub(crate) use crate::memory::providers as provider_storage;
    pub(crate) use crate::memory::records_and_arrays::{record, scalar_array, structural_storage};
    pub(crate) use crate::memory::references as reference;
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
    TerminalEffectHandler, TerminalEffectRejection, TerminalGuestMemory,
    TerminalProcessorStateEnvironment, TerminalRuntimeSupplies, TerminalRuntimeSupplyRequest,
    TerminalTargetContext, TerminalX86FlagsEnvironment, admit_target_layouts,
    terminal_target_context,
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
    TerminalOutstandingCustody, TerminalProcessExitAdmission, TerminalStorageCursor,
    TerminalStorageObservationError, TerminalStorageObservationValue, TerminalStorageWalker,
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
    /// Start an authorized entry with no external import or completion demand.
    /// Use a bound [`TerminalInstance`] for external effects. Raw resume
    /// accepts a fresh handler each time and cannot pin such a binding.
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
