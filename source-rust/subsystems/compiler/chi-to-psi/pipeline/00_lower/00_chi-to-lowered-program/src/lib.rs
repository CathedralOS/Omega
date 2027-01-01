#![forbid(unsafe_code)]

//! `chi-to-psi` Stage 00: lowers frontend-free Chi handoff representations
//! (`chi-internal`) into canonical unsealed Terminal Psi (`Elaboration`) and
//! companion check tables (`MachineTables`, `MachineSources`).
//!
//! Scope boundary: this stage has ZERO dependencies on frontend syntax,
//! resolution, typing, or preparation crates. It executes:
//! 1. `components` call-graph condensation, termination rankings, forwarded
//!    scalar consts, and folded cyclic frame types.
//! 2. `lower` SSA block, operation, terminator, and obligation emission.
//! 3. `declare` and `callables` boundary declaration and callable contract
//!    publication.
//! 4. `elaboration` and `sum_disposal` post-lowering storage loop (reference
//!    ends, displaced stores, affine cleanup rosters, claims, write frames,
//!    and suspension crossings).
//! 5. `post_elaboration` envelope, service, provider, callback, and proof-scope
//!    publication.

#[path = "callables/callables.rs"]
pub(crate) mod callables;
#[path = "components/components.rs"]
pub(crate) mod components;
#[path = "declare/declare.rs"]
pub(crate) mod declare;
#[path = "elaboration/elaboration.rs"]
pub mod elaboration;
pub mod external_chi;
#[path = "lower/lower.rs"]
pub(crate) mod lower;
pub(crate) mod outcome;
#[path = "post_elaboration/mod.rs"]
pub mod post_elaboration;
#[path = "publication/publication.rs"]
pub(crate) mod publication;
pub(crate) mod references;
#[path = "elaboration/sum_disposal.rs"]
pub(crate) mod sum_disposal;

pub use chi_internal::handoff::{
    BoundaryRequirementKey, CapturedFrozenTail, DeclaredBoundaryMethod, ExtractedDeclarationForm,
    ExtractedDeclarationFormProgram, ExtractedProviderSelection, ExtractedSideTableBodies,
    FinishedPreludeEntry, FrozenTailElaboration, IndexedHelper, LoweredRequirement,
    LoweredSideTableBodies, PhysicalEntry, SideTableCallSite, SideTableLoweredConformanceMember,
    SideTableLoweredOutput, SideTableLoweredRoots, SideTableProviderMethodInput,
    SideTableProviderSelectionInput, SideTableScratchStats, SourceFileMeta, SourceFileOriginKind,
    SourceOriginMap,
};
pub use elaboration::prelude_storage::FinishedPreludeStorageLedger;
pub use elaboration::wave_bodies::{
    pack_module_wave_bodies, pack_module_wave_bodies_and_clear_blocks, sync_wave_body_slots,
};
pub use post_elaboration::{
    SideTableFinishExtractedOptions, SideTableFinishRequest, arrival_integer,
    attach_native_services, attach_side_table_program_entry_contracts,
    attach_side_table_provider_selections, build_side_table_entry_arrival_witnesses,
    complete_receiver, declared_service_signature, ensure_side_table_structural_scalar,
    finish_extracted_side_table_bodies, finish_lowered_side_table_compilation,
    lower_extracted_declaration_forms, populate_side_table_proof_scope,
};

pub(crate) use chi_internal::{
    ANALYSIS_WAVE, Branch, Ceiling, DesignatedOperands, Elaboration, KEEP_WARM_STORAGE_MACHINES,
    MACHINE_WAVE, MachineNames, MachineSources, PLAN_WAVE, Selected, Signature, SourceOrigin,
    StorageShape, Termination, Unpositioned, Unreachable, Unserved, ValueType, body, canonical,
    declaration_selection, handoff, package_openings, policy, qualifications, read, refuse, reject,
};

#[cfg(any(test, feature = "test-support"))]
pub use chi_internal::Outcome;
#[cfg(not(any(test, feature = "test-support")))]
pub(crate) use chi_internal::Outcome;
#[cfg(any(test, feature = "test-support"))]
pub use lower::suspension::publish_crossings as publish_suspension_crossings;
#[cfg(any(test, feature = "test-support"))]
pub use post_elaboration::native_services_attach::{
    PolicySignatureBuckets, qualify_service_references,
};
#[cfg(any(test, feature = "test-support"))]
pub use post_elaboration::post_storage::assemble_post_storage;
#[cfg(any(test, feature = "test-support"))]
pub use post_elaboration::provider_contracts::{
    attach_provider_contracts, attach_provider_policies,
};
