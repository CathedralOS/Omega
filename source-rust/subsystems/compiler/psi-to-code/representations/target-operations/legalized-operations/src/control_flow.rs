// Legalized scalar control-flow graphs and structural case-branch successors.
//
// This module re-exports the legalized CFG IR (`LegalizedScalarFunction`,
// blocks, instructions, terminators, and value bindings) from `scalar_graph`
// alongside shared arithmetic/payload records from `target_vocabulary`. It
// also defines `LegalizedStructuralCaseSuccessor`, which carries the case tag,
// extracted scalar payloads, structural bindings, affine cleanup actions, and
// work settlements for one arm of a `StructuralCase` terminator.

mod scalar_graph;
pub mod slab;
pub use scalar_graph::{
    LegalizedCasePointerSlot, LegalizedDescriptorOrigin, LegalizedNormalizedForeignCall,
    LegalizedPrivilegeExitRegisters, LegalizedRuntimeIndexOperand, LegalizedSaturatingOperator,
    LegalizedScalarArgument, LegalizedScalarBlock, LegalizedScalarCall, LegalizedScalarComparison,
    LegalizedScalarFunction, LegalizedScalarInstruction, LegalizedScalarInstructionKind,
    LegalizedScalarParameter, LegalizedScalarReturn, LegalizedScalarReturnValue,
    LegalizedScalarSuccessor, LegalizedScalarTerminator, LegalizedStructuralBinding,
    LegalizedStructuralCaseSource, LegalizedValueDefinition,
};
pub use slab::{LegalizedOp32, LegalizedOpMeta, LegalizedOpView, LegalizedSlab};

use operation_evidence::provenance::WorkSettlement;
use semantic_vocabulary::{BlockId, EdgeId, StructuralCaseId};

pub use target_vocabulary::{
    LegalizedStructuralCasePayload, SaturatingCarrier, SaturatingOperation, TrappingForm,
    TrappingOperation,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LegalizedStructuralCaseSuccessor {
    pub edge: EdgeId,
    pub target: BlockId,
    pub case: StructuralCaseId,
    pub case_tag: u64, // Discriminant value matched to select this arm.
    pub payloads: std::sync::Arc<[LegalizedStructuralCasePayload]>,
    pub structural_bindings: std::sync::Arc<[LegalizedStructuralBinding]>,
    pub cleanup_actions: std::sync::Arc<[terminal_psi::TerminalAffineCleanupAction]>,
    pub cleanup_calls: std::sync::Arc<[(target_vocabulary::CallSiteOwner, LegalizedScalarCall)]>,
    pub work: std::sync::Arc<[WorkSettlement]>,
}
