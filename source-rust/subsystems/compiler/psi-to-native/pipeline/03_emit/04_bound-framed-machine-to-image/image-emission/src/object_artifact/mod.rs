/*
We define the sealed `ObjectArtifact` carrier, its function, attribution,
foreign-call, and byte-literal pool records, stack-demand derivation
(`derive_stack_demand`), installed interrupt stack composition
(`installed_stack`), normalized foreign-call provenance verification, and
boundary/structural replay checks.
*/

mod carriers;
mod memory;
pub use memory::{BlockMemory, FunctionMemory};
#[path = "installed_stack/installed_stack.rs"]
pub(crate) mod installed_stack;
pub(crate) mod replay;
pub(crate) mod stack_demand;
#[cfg(test)]
pub(crate) mod test_support;

pub use carriers::{
    NativeInstructionSourceRows, ObjectArtifact, ObjectBoundarySettlement, ObjectCodeAttribution,
    ObjectFunction, ObjectPrivateFunctionEntry, ObjectScalarCallStack, ObjectUnitCallStack,
    PrivateFunctionObject, PrivateObjectSymbolBinding,
};
pub(crate) use carriers::{
    ObjectCompilerPrivateFunction, ObjectPortEffect, ObjectScalarStack, ObjectUnitStack,
};
pub use published_object::{ObjectForeignCall, place_foreign_call};
