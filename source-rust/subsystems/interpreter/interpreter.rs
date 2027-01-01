// Work-bounded reference interpreter and host embedding surface for admitted
// Terminal Psi (`PSITERM\0`) artifacts.
//
// We decode external semantic bytes once (or borrow retained compiler artifacts)
// into an immutable `TerminalProgram`, instantiate isolated `TerminalInstance`
// or `CertifiedPsi` state machines, bind checked host import adapters and
// structural inputs, and step through blocks, operations, and terminators under
// explicit work and storage-cell accounting.

// Scope boundary: this crate executes portable Psi using target-neutral
// semantics only. It depends on verified Terminal Psi representations and
// `terminal_semantics` rules, never on Omega native backend ABIs or source-tree
// evaluators. Keeping code ownership, affine claim custody, paid runtime-row
// reservations, and host-boundary validation here guarantees that build-time
// evaluation and differential testing execute the exact portable IR contract.

// Navigation: start at `embedding` (`TerminalProgram`, `TerminalInstance`, and
// `TerminalImportAdapter`) for the host embedding lifecycle, or
// `CertifiedPsi::start_artifact` for raw resumable execution. Stepping resumes
// in `instructions/execution/execution.rs`, with frame state in
// `instructions/execution/state.rs`, call/return marshaling in
// `instructions/calls/`, terminator settlement in `instructions/terminators/`,
// and runtime storage tables in `memory/`.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

mod embedding;
mod instructions;
mod memory;

pub use embedding::call_observations::{ObservedTerminalCall, TerminalCallObservation};
pub use embedding::suspension::TerminalSuspension;
pub use memory::{extents, mem_arena, storage_access};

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
        activation_storage, flat_ordered_map, primitive_storage, runtime_rows, scalar_slots,
        scalar_storage, storage_addresses, structural_identities,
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
    TerminalEffectHandler, TerminalEffectMemory, TerminalEffectRejection, TerminalGuestMemory,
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
    TerminalAggregateValue, TerminalScalarValue, TerminalStructuralPrimitiveValue,
    TerminalStructuralValue,
};
pub use embedding::adapters::{
    TerminalImportAdapter, TerminalImportSignature, TerminalImportStructuralParameter,
};
pub use embedding::instance::{
    CertifiedPsi, TerminalBindingRejection, TerminalComponentBinding, TerminalDiscardStatus,
    TerminalInstance, TerminalInstanceCloseError, TerminalInstanceError, TerminalObservationRoot,
    TerminalOutstandingCustody, TerminalProcessExitAdmission, TerminalStorageCursor,
    TerminalStorageObservationError, TerminalStorageObservationValue, TerminalStorageWalker,
};
pub use embedding::program::{
    TerminalInstantiation, TerminalProgram, TerminalProgramEntry, TerminalScalarApplicationRequest,
};
pub use embedding::runtime_callables::{
    RUNTIME_PROVIDER_DESCRIPTOR_BIT, RuntimeCallableByteSliceArgument,
    TerminalRuntimeCallableDispatcher, is_runtime_provider_descriptor,
    runtime_provider_descriptor_id,
};
pub use engine::capabilities::{
    TerminalCallableAnalysis, TerminalExecutionRequirements, TerminalExecutionRequirementsRequest,
    TerminalExternalCompletionDemand, TerminalImportPaths, TerminalUnsupportedCapability,
};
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
pub use storage::scalar_storage::{
    TerminalInvocationScalar, TerminalScalarBacking, TerminalScalarBackingHandle,
};
pub use storage::structural_storage::contents::{
    TerminalBoundaryStorageValue, TerminalStorageContents,
};
