//! Read physical register writes from current instructions and assignments.
//!
//! Allocation derives its preservation candidate with this traversal; explicit
//! replay joins the original function roster independently before comparing the
//! candidate. These are witnesses and work counts, not allocation authority.

pub use error::AllocatedCalleeSavedRequirementError;
use register_homes::{
    AllocatedCalleeSavedUnitRequirement, CalleeSavedModificationWitness,
    FunctionAllocatedCalleeSavedRequirements,
};
pub use state::DirectTraversal;
pub use work::{extent, usage};

pub(crate) mod state;
pub(crate) mod work;

pub(crate) mod error;
