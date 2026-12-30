// Direct traversal of physical register writes across selected instructions and
// assigned register homes (`DirectTraversal`, `usage`, `extent`).
//
// `state::DirectTraversal` walks each function's blocks, instructions,
// `Def`/`UseDef` operands, implicit definitions, and clobbers against the
// target's callee-saved register-unit set, recording every callee-saved
// modification witness and exact traversal step counts. `work` turns those
// counters into an `OptimizationWorkUsage` receipt checked against the pass
// budget.

// Scope boundary: this module only produces modification witnesses and work
// counts — it is not allocation authority. Register allocation derives its
// preservation candidate with this traversal, and explicit verification joins
// the original function roster independently before comparing candidates.

pub use error::AllocatedCalleeSavedRequirementError;
use register_homes::{
    AllocatedCalleeSavedUnitRequirement, CalleeSavedModificationWitness,
    FunctionAllocatedCalleeSavedRequirements,
};
pub use state::{DirectTraversal, FunctionWriteWalk, StreamedWriteWalk};
pub use work::{extent, usage};

pub(crate) mod state;
pub(crate) mod work;

pub(crate) mod error;
