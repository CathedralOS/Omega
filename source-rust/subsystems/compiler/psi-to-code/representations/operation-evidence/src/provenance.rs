// Shared Psi provenance, work-settlement, effect-ordering, value-definition, and ownership-event records preserved across native lowering forms.

use semantic_vocabulary::{BlockId, ClaimId, EdgeId, OperationId, ScalarType, ValueId};
use terminal_psi::TerminalAffineCleanupAction;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PsiProvenance {
    Operation(OperationId),
    Edge(EdgeId),
}

impl From<OperationId> for PsiProvenance {
    fn from(operation: OperationId) -> Self {
        Self::Operation(operation)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct WorkSettlement {
    pub site: PsiProvenance,
    pub units: u64, // Logical work units charged to `site`.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EffectLink {
    pub input: u64,  // Effect token consumed by this row.
    pub output: u64, // Effect token produced by this row to preserve effect order.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ValueDefinitionSite {
    FunctionParameter(u32),
    BlockParameter {
        block: BlockId,
        position: u32,
    },
    /// A block argument introduced by native lowering. Its value ID only
    /// identifies transport between selected blocks, never a Psi scalar.
    TransportParameter {
        block: BlockId,
        position: u32,
    },
    Node {
        block: BlockId,
        node: u32,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ValueDefinition {
    pub value: ValueId,
    pub scalar_type: ScalarType,
    pub site: ValueDefinitionSite,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OwnershipEvent {
    ClaimTransfer(Vec<ClaimId>),
    ClaimCompletion(Vec<terminal_psi::CompletionReceipt>),
    Cleanup(Vec<TerminalAffineCleanupAction>),
    StructuralReturn(Vec<ClaimId>),
    CrashFrontier(Vec<ClaimId>),
    ExternalCompletionFrontier(Vec<ClaimId>),
}
