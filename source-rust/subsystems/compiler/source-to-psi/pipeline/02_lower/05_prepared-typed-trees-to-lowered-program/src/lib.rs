#![forbid(unsafe_code)]

// Stage 05 lowers frozen `SyntaxTrees` together with the additive side tables
// (`ResolvedSideTable`, `TypedSideTable`, `PreparedSideTable`) into an unsealed
// Terminal Psi `Elaboration` and its companion check tables (`MachineTables` and
// `MachineSources`).
//
// Entry flows through `side_table_lowering` into `elaboration`, which orchestrates
// four passes in order:
// 1. `components` builds the call graph, finds strongly connected components, carries
//    termination rankings through helper calls, and discovers forwarded scalar consts
//    and folded frame types for cyclic components.
// 2. `lower` translates each machine body into SSA blocks, operations, terminators,
//    and obligations (`OperationSafety`, `CallRequirement`, `NormalGuarantee`,
//    `ArrivalInvariant`, `CrashCoverage`) in lockstep with `MachineSources`.
// 3. `declare` and `callables` publish bodyless boundary declarations, callable
//    contracts, and domain-separated contract commitments.
// 4. `elaboration::storage` and `sum_disposal` run the post-lowering storage loop:
//    expanding unmatched sum disposals, installing reference-end markers, expanding
//    displaced stores, planning affine cleanup rosters, and publishing claims, write
//    frames, and suspension crossings.

// Scope boundary: this stage creates proof obligations and records where each one
// arises, but never discharges them and never seals a module. Verdict and proof
// checking belong to Stage 06 (`06_lowered-program-to-checked-program`), which
// independently reconstructs store dispositions, write frames, and disposal schedules
// from the lowered Terminal Psi operations.

use source_declarations::declaration_selection;
#[cfg(test)]
use source_symbol_table::source_symbols;
use typed_trees::source_state;

#[path = "body/body.rs"]
mod body;
#[path = "callables/callables.rs"]
mod callables;
mod canonical;
#[path = "components/components.rs"]
mod components;
#[path = "declare/declare.rs"]
mod declare;
#[path = "elaboration/elaboration.rs"]
mod elaboration;
#[path = "lower/lower.rs"]
mod lower;
mod policy;
#[path = "publication/publication.rs"]
mod publication;
#[path = "publication/qualifications.rs"]
mod qualifications;
#[path = "read/read.rs"]
mod read;
mod references;
#[path = "side_table_lowering/side_table_lowering.rs"]
pub mod side_table_lowering;
#[path = "elaboration/sum_disposal.rs"]
mod sum_disposal;
mod unserved;

pub use elaboration::prelude_storage::FinishedPreludeStorageLedger;
pub use side_table_lowering::{
    BuildPreludeDeclarations, BuildPreludeLoweringReuse, SideTableCallSite,
    SideTableEntryContractInput, SideTableLoweredConformanceMember, SideTableLoweringInput,
    SideTableOpaqueRepresentationInput, SideTableProviderMethodInput,
    SideTableProviderSelectionInput, SideTableScratchStats, SideTableTarget,
    attach_side_table_program_entry_contracts, attach_side_table_provider_selections,
    build_side_table_entry_arrival_witnesses, lower_from_side_tables,
    lower_from_side_tables_entry_only, lower_from_side_tables_entry_only_with_providers,
    lower_from_side_tables_initializer, lower_from_side_tables_initializer_with_providers,
    lower_from_side_tables_with_calls, lower_from_side_tables_with_extra_roots,
    lower_from_side_tables_with_extra_roots_and_conformances,
    lower_from_side_tables_with_extra_roots_conformances_and_calls,
    lower_from_side_tables_with_metrics, lower_from_side_tables_with_metrics_and_publication,
    lower_from_side_tables_with_providers_and_publication,
    lower_from_side_tables_with_providers_publication_and_calls,
    lower_from_side_tables_with_providers_publication_calls_and_prelude,
    lower_from_side_tables_with_publication, lower_side_table_declaration_forms,
    lower_side_table_declaration_forms_for_sources,
};

pub(crate) use publication::SourceOrigin;
pub(crate) use unserved::{Unserved, refuse, reject};

#[cfg(any(test, feature = "test-support"))]
pub use body::outcome::Outcome;
#[cfg(not(any(test, feature = "test-support")))]
pub(crate) use body::outcome::Outcome;

pub(crate) use body::{Ceiling, RecordType, Signature, StorageShape, Termination, ValueType};

pub(crate) use terminal_check_tables::names::{ClauseText, MachineNames, Piece};
pub(crate) use terminal_check_tables::program::{
    Branch, Elaboration, MachineSources, Selected, Unpositioned, Unreachable,
};

pub(crate) use lowered_source_publication::DesignatedOperands;
