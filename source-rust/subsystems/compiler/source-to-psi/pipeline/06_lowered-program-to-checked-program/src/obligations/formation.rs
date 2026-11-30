//! A condition cannot justify arithmetic needed to state that condition.
//! Form declarations before their clauses enter proof knowledge. These local
//! logical observations have no runtime representation or transferable receipt;
//! every partial computation uses the ordinary scalar goal and proof kernel.

mod checking;
mod clause_applications;
mod clauses;
mod content_projections;
mod replay;
mod scope;

use semantic_vocabulary::{ContentPlaceVersion as Version, MachineId, PlaceId, Proposition};
use terminal_check_tables::{Checked, Construct, RefusalReason};
use terminal_psi::TerminalModule;
use terminal_semantics::substitution::clauses::ClauseBindings;

use scope::{BindingError, Facts, Scope};

pub(crate) use checking::contract;
#[cfg(test)]
pub(crate) use checking::module;
pub(crate) use replay::FormedModule;
pub use replay::{ReplayScope, prepare_replay};
