#![forbid(unsafe_code)]

//! Stage 05: lower frozen `SyntaxTrees` + additive side tables
//! (`ResolvedSideTable`, `TypedSideTable`, `PreparedSideTable`) into an
//! unsealed Terminal Psi `Elaboration` and check tables.

use source_declarations::declaration_selection;
#[cfg(test)]
use source_symbol_table::source_inputs;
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

pub use side_table_lowering::{
    SideTableCallSite, SideTableEntryContractInput, SideTableLoweredConformanceMember,
    SideTableLoweringInput, SideTableOpaqueRepresentationInput, SideTableProviderMethodInput,
    SideTableProviderSelectionInput, SideTableScratchStats, SideTableTarget,
    attach_side_table_program_entry_contracts, attach_side_table_provider_selections,
    lower_from_side_tables, lower_from_side_tables_entry_only, lower_from_side_tables_initializer,
    lower_from_side_tables_with_calls, lower_from_side_tables_with_extra_roots,
    lower_from_side_tables_with_extra_roots_and_conformances, lower_from_side_tables_with_metrics,
    lower_from_side_tables_with_metrics_and_publication, lower_from_side_tables_with_publication,
    lower_side_table_declaration_forms,
};

pub(crate) use elaboration::prepare_call_components;
pub(crate) use publication::SourceOrigin;
pub(crate) use terminal_check_tables::{Construct, Refusal};
pub(crate) use unserved::{Unserved, refuse, reject};

#[cfg(any(test, feature = "test-support"))]
pub use body::outcome::Outcome;
#[cfg(not(any(test, feature = "test-support")))]
pub(crate) use body::outcome::Outcome;

pub(crate) use body::{
    Borrowed, Ceiling, Expression, ExpressionKind, RecordType, Signature, StorageShape,
    Termination, ValueType,
};

pub(crate) use terminal_check_tables::names::{ClauseText, MachineNames, Piece};
pub(crate) use terminal_check_tables::program::{
    Branch, ConformanceWitness, Elaboration, MachineSources, PredicateSource, Selected,
    SuppliedRequirement, Unpositioned, Unreachable,
};

pub(crate) use lowered_source_publication::DesignatedOperands;

#[cfg(test)]
pub(crate) use body::{CrashCeiling, Policy};
