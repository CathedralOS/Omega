// Stage 07 (checked-program-to-psi) turns Stage 06's `CheckedProgram` into a
// published `ProducedTerminalProgram` — either a portable `PSITERM\0` artifact
// or an invocation-local executable program — and seals its Build companions,
// Section 6 interface summaries, and target provider supply to the exact
// custody identity of that program.
//
// The crate is organized around four private submodules:
// - `production`: extracts Build companions from `Elaboration`, prepares and
//   publishes `CheckedProgram`, authenticates generated invocation sites, and
//   packages `ProducedTerminalProgram` and `Section6InterfaceBundle`.
// - `build`: defines the Build companion record shapes (`TerminalBuildBindings`,
//   requests, queries, filesystem calls), publishes lowered declaration
//   operands, checks the host `BuildPlan` receiver, and recovers owned value
//   shapes for native locators.
// - `provider_supply`: walks the call graph to resolve reachable boundary
//   requirements under `Build > NativeBinding > TargetDefault` precedence and
//   seals target provider demand to the published artifact.
// - `source`: attaches authenticated `TerminalSourceSelections` and issues
//   per-declaration entry and calling-policy custody metadata.

// Scope boundary: Stage 07 never manufactures checking authority and never
// re-exports earlier representation crates (`provider-choice-inputs`,
// `lowered-source-publication`, `prepared-source`, `published-source-invocation`).
// Callers import those directly from their owning crates, as enforced by the
// compile-fail doc-tests below, and Stage 07's internal modules stay private.

//! Terminal production retains the new checker's actual accepted closure, its
//! frozen typed owner and the exact artifact/evidence pair.
//! [`AcceptedTerminalSource`] is the production entrance; invocation identity
//! is fixed before lowering and judgment.
//!
//! Retained Build companions describe the data a producer must provide; none
//! manufactures checking authority. Earlier representation crates (such as
//! `provider-choice-inputs`, `lowered-source-publication`, `prepared-source`,
//! and `published-source-invocation`) are imported directly from their owning
//! crates rather than re-exported through Stage 07:
//!
//! ```compile_fail,E0432
//! use checked_program_to_psi::provider_choice_inputs;
//! ```
//!
//! ```compile_fail,E0432
//! use checked_program_to_psi::TerminalSourceCompilation;
//! ```
//!
//! ```compile_fail,E0432
//! use checked_program_to_psi::ClosedLogicalProviderReach;
//! ```
//!
//! ```compile_fail,E0432
//! use checked_program_to_psi::SourceNativeBinding;
//! ```
//!
//! ```compile_fail,E0432
//! use checked_program_to_psi::SourcePackageReviewRequirements;
//! ```
//!
//! ```compile_fail,E0432
//! use checked_program_to_psi::issue_target_provider_demand;
//! ```
//!
//! Internal Stage 07 modules stay private:
//! ```compile_fail,E0603
//! use checked_program_to_psi::provider_supply;
//! ```

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// Crate-wide aliases for sibling stages and the shared test fixtures.
mod build;
mod production;
#[path = "provider_supply/provider_supply.rs"]
mod provider_supply;
mod source;
use source_declarations::declaration_selection;
use source_symbol_table::source_inputs;

pub(crate) use build::bindings::{build_filesystem, build_provider, build_queries, build_requests};
pub use build::receiver::{
    BuildReceiverParameterFact, BuildReceiverRecordSummary, BuildReceiverSourceContext,
    CheckedBuildReceiver, SideTableBuildReceiverContext, SourceFreeBuildReceiverContext,
    StaticBuildReceiverContext,
};
pub use production::accepted::{
    AcceptedTerminalSummary, BoundaryRequirementSourceContext, BoundaryRequirementSourceSummary,
    BuildBackingSummary, DeclaredBoundaryRequirement, DeclaredRequirementApplication,
    PreparedTerminalPublication, SideTableBoundaryRequirementContext,
    SideTableBoundaryRequirementEntry, SourceFreeBoundaryRequirementContext,
    SourceFreeBuildBackingSupply, StaticBoundaryRequirementContext,
    boundary_requirements_declared_with_context, build_backing_supply_from_summaries,
    dependency_calls_from_summaries, publish_checked_program, unsafe_services_from_identities,
};
pub use production::invocation_site::{
    InvocationCallKindSummary, InvocationSiteCallSummary, InvocationSiteSourceContext,
    InvocationSiteSourceSummary, SideTableInvocationSiteContext, SourceFreeInvocationSiteContext,
    StaticInvocationSiteContext, check_invocation_with_context, check_invocation_with_summary,
    issue_source_free_invocation,
};
pub use source::selections::TerminalSourceSelections;

pub use build::bindings::{
    ProviderSelectionOption, TerminalBuildBindingCall, TerminalBuildBindingOperand,
    TerminalBuildBindingOperation, TerminalBuildBindings, TerminalBuildNativeLocator,
    TerminalBuildNativeLocatorKind, TerminalBuildProviderRequirement,
    TerminalBuildSelectionRequest, TerminalBuildValueCase, TerminalBuildValueField,
    TerminalBuildValueShape,
};
pub use build_filesystem::{
    TerminalBuildFilesystem, TerminalBuildFilesystemCall, TerminalBuildFilesystemOperation,
};
pub use build_provider::{BuildProviderDeclaration, ProducedBuildProvider};
pub use build_queries::{TerminalBuildQueryCall, TerminalBuildQueryOperation};
pub use build_requests::{
    BuildCallSite, TerminalBuildRequestCall, TerminalBuildRequestOperation, TerminalBuildRequests,
};
pub use production::custody::{
    ProducedTerminalProgram, Section6InterfaceBundle, TerminalProductionCustody,
    derive_interface_summary_from_checked_program, emit_modular_psi_from_checked_program,
    emit_section6_interface_bundle_from_checked_program,
};
pub use provider_supply::{
    PreparedTargetSupply, ProviderSupply, PublishedTargetProviders, SideTableMachineProvenance,
    SideTableTargetSupplyContext, SourceFreeTargetSupplyContext, SourceProviderDemand,
    SupplyAuthority, SupplyPurpose, SupplySelection, TargetSupplyRequest,
    TargetSupplySourceContext, UnchosenSupply, choose_supply,
};

#[cfg(test)]
pub(crate) fn empty_test_machine(
    id: semantic_vocabulary::MachineId,
    entry: semantic_vocabulary::BlockId,
    contract_id: semantic_vocabulary::ContractId,
) -> terminal_psi::TerminalMachine {
    terminal_psi::TerminalMachine {
        call_formations: Vec::new(),
        assembly_target_requirement: terminal_psi::RegisterTargetApplicability::default(),
        id,
        attachment: None,
        ranked_scc: None,
        structural_places: Vec::new(),
        block_entry_claims: Vec::new(),
        loan_completions: Vec::new(),
        content_identity_reshuffles: Vec::new(),
        content_partition_compositions: Vec::new(),
        entry,
        blocks: Vec::new(),
        contract: terminal_psi::MachineContract {
            id: contract_id,
            declaration: None,
            selected_application: None,
            parameters: Vec::new(),
            parameter_order: Vec::new(),
            structural_parameters: Vec::new(),
            result: terminal_psi::TerminalMachineResult::Unit,
            result_lifetimes: None,
            entry_claims: Vec::new(),
            declared_service_reach: None,
            declared_synchronous_entries: None,
            declared_crash_routes: None,
            declared_suspension: None,
            declared_blocking: None,
            declared_must_suspend: false,
            declared_must_block: false,
            declared_must_crash: false,
            published_may_suspend: false,
            published_may_block: false,
            closed_reach_application: None,
            published_service_ceiling: Vec::new(),
            published_synchronous_entries: Vec::new(),
            published_writes: None,
            termination: semantic_vocabulary::Termination::NoGuarantee,
            content_entry_claims: Vec::new(),
            crash_routes: Vec::new(),
            erased_scalar_formals: Vec::new(),
            erased_proof_formals: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            termination_premises: Vec::new(),
            requires: Vec::new(),
            source_checked_requires: Vec::new(),
            ensures: Vec::new(),
            outcome_specific_ensures: Vec::new(),
        },
    }
}

pub use psi_publication_records::{ExportedDataObject, ExportedDataRelocation};
