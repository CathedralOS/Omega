//! Stage 05: lower prepared typed trees (`PreparedTypedTrees`) into an unsealed
//! Terminal Psi module, its check tables, and source correspondence
//! (`LoweredSourcePublication`).
//!
//! Read the stage top-down:
//! - [`lower`] (`compilation`): single production entry point accepting a
//!   [`CompilationLowering`], [`RosterLowering`], or [`RosterClosureLowering`].
//! - `elaboration`: source-form reading, conformance and callable witnesses,
//!   body lowering, and storage-plan finalization (`forms`, `witnesses`,
//!   `finish`, `program`, `storage`).
//! - `read` -> `body` -> `lower`: per-construct reading of typed trees into
//!   closed bodies, then lowering into Terminal Psi blocks, operations, edges,
//!   and proof obligations.
//! - `compilation/` also assembles the mathematical signature and identity tables.
//! - `elaboration/` expands unmatched sum disposal while finalizing storage.
//! - `publication/` builds qualification and proof records for the result.
//!
//! Input and output representations (`prepared-source`,
//! `lowered-source-publication`, `terminal-check-tables`) are imported directly
//! from their owning crates rather than re-exported through Stage 05:
//!
//! ```compile_fail,E0432
//! use prepared_typed_trees_to_lowered_program::PreparedTypedTrees;
//! ```
//!
//! ```compile_fail,E0432
//! use prepared_typed_trees_to_lowered_program::LoweredSourcePublication;
//! ```
//!
//! ```compile_fail,E0432
//! use prepared_typed_trees_to_lowered_program::provider_selections;
//! ```
//!
//! ```compile_fail,E0432
//! use prepared_typed_trees_to_lowered_program::source_roster;
//! ```
//!
//! Internal test-only entry points are unavailable on the production surface:
//!
//! ```compile_fail,E0432
//! use prepared_typed_trees_to_lowered_program::elaborate;
//! ```
//!
//! ```compile_fail,E0432
//! use prepared_typed_trees_to_lowered_program::prepare_compilation;
//! ```
//!
//! ```compile_fail,E0432
//! use prepared_typed_trees_to_lowered_program::lower_bodies;
//! ```
//!
//! Lowering cannot forge its own input from raw `FrozenTypedTrees` or invoke
//! stage 04's private issuer:
//!
//! ```compile_fail,E0308
//! use std::sync::Arc;
//! use lowered_source_publication::Compilation;
//! use prepared_typed_trees_to_lowered_program::{CompilationLowering, lower};
//! use typed_trees::source_state::FrozenTypedTrees;
//! fn bypass(snapshot: Arc<FrozenTypedTrees>, roots: Compilation<'_>) {
//!     let _ = lower(CompilationLowering {
//!         owner: snapshot,
//!         compilation: roots,
//!         publication: terminal_codec::TerminalPublication::Portable,
//!     });
//! }
//! ```
//!
//! ```compile_fail,E0433
//! let _ = prepared_source_issuer::PREPARATION;
//! ```

#![forbid(unsafe_code)]

// Crate-wide aliases for sibling stages and the shared test fixtures.
use source_declarations::{declaration_selection, source_selections};
#[cfg(test)]
use source_symbol_table::source_inputs;
use source_symbol_table::{source_symbols, source_tables};
use typed_trees::source_state;

// Stage orchestration: compilation (single entry) -> elaboration -> read/body/lower.
#[path = "body/body.rs"]
mod body;
#[path = "callables/callables.rs"]
mod callables;
mod canonical;
#[path = "compilation/compilation.rs"]
mod compilation;
#[path = "components/components.rs"]
mod components;
#[path = "declare/declare.rs"]
mod declare;
#[path = "elaboration/elaboration.rs"]
mod elaboration;
#[path = "compilation/identity_tables.rs"]
mod identity_tables;
#[path = "lower/lower.rs"]
mod lower;
#[path = "compilation/mathematics.rs"]
mod mathematics;
mod policy;
#[path = "publication/publication.rs"]
mod publication;
#[path = "publication/qualifications.rs"]
mod qualifications;
#[path = "read/read.rs"]
mod read;
mod references;
#[path = "read/shared.rs"]
mod shared;
#[path = "side_table_lowering/side_table_lowering.rs"]
pub mod side_table_lowering;
#[path = "elaboration/sum_disposal.rs"]
mod sum_disposal;
mod unserved;

// Single production entry and request/handle types.
pub use compilation::{
    CompilationLowering, DemandedCompilationLowering, DemandedRosterClosureLowering,
    DemandedRosterLowering, LoweredRosterClosure, LoweringRequest, RosterClosureLowering,
    RosterConcreteWitnessLowering, RosterLowering, lower,
};
pub use side_table_lowering::{
    SideTableCallSite, SideTableEntryContractInput, SideTableLoweredConformanceMember,
    SideTableLoweringInput, SideTableProviderMethodInput, SideTableProviderSelectionInput,
    SideTableScratchStats, attach_side_table_program_entry_contracts,
    attach_side_table_provider_selections, lower_from_side_tables,
    lower_from_side_tables_entry_only, lower_from_side_tables_with_calls,
    lower_from_side_tables_with_extra_roots,
    lower_from_side_tables_with_extra_roots_and_conformances, lower_from_side_tables_with_metrics,
    lower_from_side_tables_with_metrics_and_publication, lower_from_side_tables_with_publication,
    lower_side_table_declaration_forms,
};

// Crate-internal orchestration and representation imports.
pub(crate) use callables::formations::check_bound_callable_shapes;
pub(crate) use elaboration::{
    CalleeSummaries, CalleeSummary, WitnessInputs, callable_refinement_body,
    elaborate_source_with_address_type_and_demand_for, is_generic_template,
    prepare_call_components, prepare_callback_witness, prepare_generic_forms, prepare_witness,
    read_bodies, selected_witness_is_declared, template_of,
};
#[cfg(test)]
pub(crate) use elaboration::{
    capture_source_questions, finish_reading, install_storage_plan, lower_program,
};
#[cfg(test)]
pub(crate) use shared::shared_reading;
pub(crate) use shared::{SharedReading, WidthParameterTypes};
pub(crate) use terminal_check_tables::{Construct, Refusal};
pub(crate) use unserved::{CallbackWitness, refuse, reject};

// Internal lowering types and test-only entries exposed only under test-support.
#[cfg(any(test, feature = "test-support"))]
pub use body::outcome::Outcome;
#[cfg(not(any(test, feature = "test-support")))]
pub(crate) use body::outcome::Outcome;

#[cfg(any(test, feature = "test-support"))]
pub use body::{
    ArmGuard, Axis, Body, Borrowed, BorrowedReferent, CaseSelector, CaseType, Ceiling,
    CollectionContract, CrashCeiling, DomainInstance, Expression, ExpressionKind, MatchOperand,
    Policy, Qualification, Ranking, RecordField, RecordType, Selector, Signature, Statement,
    StorageShape, Strict, Target, Termination, ValueType, self_place,
};
#[cfg(not(any(test, feature = "test-support")))]
pub(crate) use body::{
    Borrowed, Ceiling, Expression, ExpressionKind, RecordType, Signature, StorageShape,
    Termination, ValueType,
};

#[cfg(any(test, feature = "test-support"))]
pub use callables::headers::{CallableCrashPolicy, CallableHeader};
#[cfg(any(test, feature = "test-support"))]
pub use callables::static_contracts::{
    StaticCallableEnvelope, StaticConformanceQuestion, StaticImplementation,
    StaticRequirementSchema, StaticSchemaQuestion, StaticServiceCeiling,
};

#[cfg(any(test, feature = "test-support"))]
pub use compilation::prepare_compilation;

#[cfg(any(test, feature = "test-support"))]
pub use declare::external_providers::ExternalProviderCandidate;
#[cfg(not(any(test, feature = "test-support")))]
pub(crate) use declare::external_providers::ExternalProviderCandidate;

#[cfg(not(any(test, feature = "test-support")))]
pub(crate) use elaboration::lower_generic;
#[cfg(any(test, feature = "test-support"))]
pub use elaboration::{
    CallableDeclaration, elaborate, elaborate_alternatives, elaborate_callable_witness,
    elaborate_closure, elaborate_for, elaborate_generic, elaborate_generic_forms,
    elaborate_witness, lower_bodies, lower_generic,
};

#[cfg(any(test, feature = "test-support"))]
pub use lowered_source_publication::{
    Compilation, DesignatedOperands, LoweredSourcePublication, RequirementInvocation,
    RequirementReview, RequirementReviewMetadata, RequirementService, SourceCorrespondence,
    SourceDependencyCallSummary, SourceFormCorrespondence,
};
#[cfg(not(any(test, feature = "test-support")))]
pub(crate) use lowered_source_publication::{
    Compilation, DesignatedOperands, SourceCorrespondence, SourceDependencyCallSummary,
    SourceFormCorrespondence,
};

#[cfg(any(test, feature = "test-support"))]
pub use publication::SourceOrigin;
#[cfg(not(any(test, feature = "test-support")))]
pub(crate) use publication::SourceOrigin;

#[cfg(any(test, feature = "test-support"))]
pub use publication::reach::ServiceReach;

#[cfg(not(any(test, feature = "test-support")))]
pub(crate) use lowered_source_publication::CallingPolicySelections;
#[cfg(any(test, feature = "test-support"))]
pub use lowered_source_publication::{CallingPolicySelections, ProgramEntryContractSelection};

#[cfg(any(test, feature = "test-support"))]
pub use crate::source_state::trait_definition::Supply;
#[cfg(not(any(test, feature = "test-support")))]
pub(crate) use crate::source_state::trait_definition::Supply;

#[cfg(any(test, feature = "test-support"))]
pub use terminal_check_tables::compilation::{
    CallableArrivalWitness, CallableInputOrigin, NominalPremiseOrigin,
};
#[cfg(not(any(test, feature = "test-support")))]
pub(crate) use terminal_check_tables::compilation::{
    CallableArrivalWitness, CallableInputOrigin, NominalPremiseOrigin,
};

#[cfg(any(test, feature = "test-support"))]
pub use terminal_check_tables::contracts::RequirementCeilings;

#[cfg(any(test, feature = "test-support"))]
pub use terminal_check_tables::names::{Binder, ClauseText, MachineNames, Piece};
#[cfg(not(any(test, feature = "test-support")))]
pub(crate) use terminal_check_tables::names::{ClauseText, MachineNames, Piece};

#[cfg(any(test, feature = "test-support"))]
pub use terminal_check_tables::program::{
    Branch, ConformanceWitness, Elaboration, MachineSources, PredicateSource, Selected,
    SuppliedRequirement, Unpositioned, Unreachable,
};
#[cfg(not(any(test, feature = "test-support")))]
pub(crate) use terminal_check_tables::program::{
    Branch, ConformanceWitness, Elaboration, MachineSources, PredicateSource, Selected,
    SuppliedRequirement, Unpositioned, Unreachable,
};

#[cfg(any(test, feature = "test-support"))]
pub use unserved::Unserved;
#[cfg(not(any(test, feature = "test-support")))]
pub(crate) use unserved::Unserved;

#[cfg(test)]
#[path = "tests/tests.rs"]
mod tests;
