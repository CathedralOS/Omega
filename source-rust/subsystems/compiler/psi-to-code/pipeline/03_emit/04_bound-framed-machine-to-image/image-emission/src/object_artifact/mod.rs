// We define the sealed `ObjectArtifact` carrier and all artifact-level analyses
// that run on it before or during image emission:
// - `carriers`: `ObjectArtifact` and its placed function, private-body, stack,
//   attribution, port-effect, and boundary-settlement records.
// - `memory`: read-only AArch64 bulk-memory and frame-slot inspection over the
//   root publication.
// - `stack_demand`: whole-program and callback-closure stack-demand derivation
//   plus carried physical-stack validation.
// - `installed_stack`: interrupt-arrival stack composition, fault-exclusion
//   checks, and physical-entry root-stack reserve enforcement.
// - `replay`: boundary custody verification (`byte_sequence_custody`,
//   `completion_receipts`, `runtime_scalar_custody`).
//
// Scope boundary: constructing an `ObjectArtifact` from Stage 14 fragments
// lives in `crate::function_fragments`, and mutating it to embed private
// callback bodies lives in `crate::object::private_object_composition`.

mod carriers;
mod memory;
pub use memory::{BlockMemory, FunctionMemory};
#[path = "installed_stack/installed_stack.rs"]
pub(crate) mod installed_stack;
pub(crate) mod replay;
pub(crate) mod stack_demand;

pub use carriers::{
    NativeInstructionSourceRows, ObjectArtifact, ObjectBoundarySettlement, ObjectCodeAttribution,
    ObjectFunction, ObjectPrivateFunctionEntry, ObjectScalarCallStack, ObjectUnitCallStack,
    PrivateFunctionObject, PrivateObjectSymbolBinding,
};
pub(crate) use carriers::{
    ObjectCompilerPrivateFunction, ObjectPortEffect, ObjectScalarStack, ObjectUnitStack,
};
pub use published_object::{ObjectForeignCall, place_foreign_call};
