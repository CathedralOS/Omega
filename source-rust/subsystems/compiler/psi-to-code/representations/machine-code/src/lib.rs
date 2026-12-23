#![deny(clippy::wildcard_enum_match_arm)]
// Machine-code representation crate for native instruction encoding, layout,
// and placement.
//
// After register home assignment and post-allocation instruction realization
// (`PostAllocationMachinePlan`), native code moves through three distinct
// resolution levels owned here:
//   1. `encoding` — layout-independent instruction byte rows (`SelectedFormEncoding`),
//      branch alternatives, image-address fixups, entry/import/companion code, and
//      settled encoding context.
//   2. `layout` — function-relative block and instruction layouts (`ResolvedMachineLayout`),
//      x86 branch relaxation records, layout requirements, code-layout attribution,
//      and dense text-section placement (`layout::text_section`).
//   3. `fragments` — realized function fragments (`FunctionFragmentEmissionPlan`),
//      fragment origins, and framed placed-body evidence (`fragments::placed_body`).
//
// Supporting modules carry whole-function exit contracts and frame demands
// (`functions`), target stack-frame layouts (`storage`), internal and foreign
// call plans (`calls`), boundary settlements and physical readback origins
// (`boundary`), and semantic code attribution (`provenance`). The hosted
// compiler mirrors this progression in
// `source/subsystems/compiler/psi-to-code/representations/machine-code/README.md`.

// This crate holds pure representation records and narrow structural helpers;
// it does not encode instructions, solve layouts, or validate stage contracts
// on its own. Records here are non-authoritative data compared and verified by
// downstream stages.

//! Machine-code records for native instruction encoding, layout, and placement.
//!
//! Legacy forwarding submodules (`exit_contract`, `storage::frame_layout`) have
//! been removed; import those types directly from `machine_code`, `functions`,
//! or `storage`:
//!
//! ```compile_fail,E0432
//! use machine_code::exit_contract;
//! ```
//!
//! ```compile_fail,E0432
//! use machine_code::storage::frame_layout;
//! ```
#![forbid(unsafe_code)]

pub mod boundary;
pub mod calls;
#[path = "encoding/encoding.rs"]
pub mod encoding;
#[path = "fragments/fragments.rs"]
pub mod fragments;
pub mod functions;
mod identity_encoding;
#[path = "layout/layout.rs"]
pub mod layout;
pub mod provenance;
#[path = "storage/storage.rs"]
pub mod storage;
#[cfg(feature = "test-support")]
pub mod test_support;

pub(crate) use ::wire::digest_encoder;
pub(crate) use identity_encoding::encode_units;

pub(crate) use ::wire::codec_bytes;

pub use boundary::{
    BoundaryByteSequenceArgumentRecord, BoundaryExecutionRecord, BoundaryResultRecord,
    BoundaryScalarResultRecord, BoundarySettlementRecord, BoundaryStructuralResultRecord,
    CompletionProviderCustodyBinding, ExternalExecutionRecord, PortEffectRecord,
    ProviderExecutionRecord, cpu_origins, derive_completion_provider_custody, execution,
    fault_origins, image_origins, physical_settlements as boundary_settlements, ports, settlements,
};
pub use calls::*;
pub use calls::{
    foreign_plans as foreign_call_plans, internal_plans as internal_call_plans,
    origins as call_origins,
};
pub use encoding::branch_encoding::{
    BranchDisplacementField, BranchPatchError, EncodedBranchAlternative,
    EncodedControlAlternatives, EncodedControlIndex, EncodedControlIndexError,
};
pub use encoding::companion_code::{EncodedAuxiliaryExport, WindowsInternetProviderCode};
pub use encoding::image_addresses::{
    ByteLiteralReference, FunctionFragmentImageAddressFixup, ImageAddressFields,
    PlacedImageAddress, SelectedFormImageAddressFixup,
};
pub use encoding::{
    DeferredControlEncodingReason, InstructionBytes, ResolvedPhysicalAddress,
    SelectedFormAddressHandle, SelectedFormDecodedFootprint, SelectedFormDecodedFootprintHandle,
    SelectedFormEncodedByteSpan, SelectedFormEncodedRowStore, SelectedFormEncoding,
    SelectedFormEncodingCounts, SelectedFormEncodingHandle, SelectedFormEncodingRow,
    SelectedFormEncodingState, SelectedFormMachineDisposition, fixed_activation, hosted_entry,
    image_addresses, import_code, program_context,
};
pub use fragments::{
    FunctionFragment, FunctionFragmentBlockSpan, FunctionFragmentBranchEvidence,
    FunctionFragmentCallbackMaterialization, FunctionFragmentCallbackMaterializationEncoding,
    FunctionFragmentConditionalBranchEvidence, FunctionFragmentConditionalBranchPredicate,
    FunctionFragmentControlProvenance, FunctionFragmentEmissionPlan,
    FunctionFragmentInstructionSpan, FunctionFragmentInternalMachineFixup,
    FunctionFragmentInternalMachineFixupKind, FunctionFragmentInternalMachineFixupState,
    FunctionFragmentNormalizedForeignCallFixup, FunctionFragmentNormalizedForeignCallFixupKind,
    FunctionFragmentNormalizedForeignCallFixupState, FunctionFragmentSuccessorProvenance, fixups,
    origins as fragment_origins, placed_body,
};
pub use functions::{
    WholeFunctionCrashEvidence, WholeFunctionEntryAssumption, WholeFunctionExitContract,
    WholeFunctionExitEvidence, WholeFunctionExitLayoutCustody, WholeFunctionExitPolicy,
    WholeFunctionFrameDisposition, WholeFunctionHardeningPolicy, WholeFunctionProcessExitEvidence,
    WholeFunctionReturnEvidence, WholeFunctionReturnFragmentEvidence, WholeFunctionReturnMechanism,
    WholeFunctionReturnValueEvidence, exit_requirements, frame_demands,
    metadata as function_metadata,
};
pub use layout::text_section::{
    InternalMachineCallResolutionKind, InternalMachineCallResolutionState,
    NormalizedForeignCallResolutionKind, NormalizedForeignCallResolutionState, PlacedBlockSpan,
    PlacedCallbackAddressEncoding, PlacedCallbackAddressMaterialization, PlacedFunctionFragment,
    PlacedInstructionSpan, PlacedInternalMachineCallResolution,
    PlacedNormalizedForeignCallResolution, RelocationFreeTextSectionPlacement,
    TextSectionPlacementPolicy, TextSectionRelocationRequirements,
};
pub use layout::{
    EncodedMachineProgram, FramedMachineProgram, OptimizedMachineLayout, ResolvedBranchEvidence,
    ResolvedConditionalBranchEvidence, ResolvedConditionalBranchPredicate, ResolvedJumpEvidence,
    ResolvedLayoutRoots, ResolvedMachineLayout, ResolvedMachineProgram,
    ResolvedSelectedBlockLayout, ResolvedSelectedFormRow, ResolvedSelectedFunctionLayout,
    SelectedFunctionLayoutPolicy, X86BranchRelaxationIdentity, code_layout,
    requirements as layout_requirements,
};
pub mod callback_stack;
pub use native_stack_demand as physical_stack;
pub use provenance::*;
pub use storage::*;
