/*
We define the sealed `ObjectArtifact` carrier, its function, attribution,
foreign-call, and byte-literal pool records, stack-demand derivation
(`derive_stack_demand`), installed interrupt stack composition
(`installed_stack`), normalized foreign-call provenance verification, and
boundary/structural replay checks.
*/

mod carriers;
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
pub use published_object::{
    ObjectForeignCall, derive_normalized_foreign_call_custody, fragment_instruction_span,
    place_foreign_call, resolve_instruction_sequence,
};
