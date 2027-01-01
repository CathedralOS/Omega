#![forbid(unsafe_code)]
//! Stage 05 (`source-to-chi`): additive side-table extraction from frozen
//! `SyntaxTrees` and Stages 02–04 side-tables into frontend-free internal Chi
//! handoff structures (`chi_internal::handoff::ExtractedSideTableBodies` and
//! `ExtractedDeclarationFormProgram`) consumed by `chi-to-lowered-program`.

#[path = "side_table_lowering/side_table_lowering.rs"]
pub mod side_table_lowering;

pub use side_table_lowering::{
    BoundaryRequirement, BoundaryServiceFact, BuildPreludeDeclarations, ClosedNativeSpecialization,
    DeclaredBoundaryMethod, DeclaredBoundaryMethodExt, ExtractedDeclarationForm,
    ExtractedDeclarationFormProgram, ExtractedProviderSelection, ExtractedSideTableBodies,
    IndexedHelper, LoweredRequirement, NativeServiceAttachInput, NativeServiceInput,
    NativeServicePolicyAttach, PendingTailPlanRecord, PhysicalArrivalScalar,
    PhysicalArrivalStorage, PhysicalEntry, PhysicalEntryType, PreparedProviderSelection,
    SideTableCallSite, SideTableCallingPolicySpec, SideTableEntryContractInput,
    SideTableEntryScope, SideTableExtractRequest, SideTableLoweredConformanceMember,
    SideTableLoweredRoots, SideTableLoweringInput, SideTableOpaqueRepresentationInput,
    SideTableScratchStats, SideTableTarget, SourceOriginMap, boundary_service_fact_from_trait,
    build_source_origin_map, calling_policy_spec_for_trait, complete_receiver,
    declaration_identities, extract_side_table_bodies, extract_side_table_bodies_with_tail_plan,
    extract_side_table_declaration_forms, extract_side_table_declaration_forms_for_sources,
    native_calling_policy,
};

#[cfg(test)]
pub(crate) use chi_internal::Elaboration;
#[cfg(test)]
pub(crate) use side_table_lowering::lower_side_table_compilation;

pub(crate) use chi_internal::{
    Ceiling, ClauseText, MACHINE_WAVE, MachineNames, Piece, Signature, SourceOrigin, Termination,
    Unpositioned, Unserved, ValueType, body, callables, canonical, declaration_selection, declare,
    policy, publication, qualifications, read, reject,
};
