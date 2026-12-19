//! Authored declaration selections carried from resolved source through typing and lowering.
#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// We anchor the `source_declarations` crate here, grouping authored
// declaration selection targets (`declaration_selection`), mutable
// resolution/typing selection ledgers (`source_selections`), domain
// establishment routes (`domain_contracts`), and machine supply and
// termination contracts (`machine_contracts`).

// Scope boundary: these types carry source-resolution facts into typing and
// lowering. Mutable occurrence coordinates and copy partitions in
// `source_selections` remain internal to source compilation and never cross
// into published products.

pub mod declaration_selection;
mod domain_contracts;
mod machine_contracts;
pub use domain_contracts::{DomainEstablishmentRoute, DomainSemanticRole, DomainSemanticRoles};
pub use machine_contracts::{
    MachineSupplyMode, MachineTerminationPlan, ProgressPremise, ProgressSubject, RankRange,
    RankingViewSelection, RankingWitness, TerminationGuarantee, TerminationInterface,
};
pub mod source_selections;
