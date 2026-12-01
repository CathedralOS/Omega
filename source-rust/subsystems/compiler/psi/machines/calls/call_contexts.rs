//! Acknowledgements belong to source calls, while suspension crossings belong
//! to execution. A redundant marker creates no pause. Tail-call frame reuse
//! must retain the called interface even when execution uses a jump.

use semantic_vocabulary::{EdgeId, MachineId, OperationId};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CallSite {
    Operation(OperationId),
    Edge(EdgeId),
}

/// The exact executable owner of an invocation. Cleanup belongs to its
/// selected edge and action ordinal, independently of ordinary operation IDs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum InvocationOwner {
    Operation(OperationId),
    InvokeNoNormal(EdgeId),
    Cleanup { edge: EdgeId, action_ordinal: u32 },
}

impl From<InvocationOwner> for semantic_vocabulary::InvocationSite {
    fn from(owner: InvocationOwner) -> Self {
        match owner {
            InvocationOwner::Operation(operation) => Self::Operation(operation),
            InvocationOwner::InvokeNoNormal(edge) => Self::InvokeNoNormal(edge),
            InvocationOwner::Cleanup {
                edge,
                action_ordinal,
            } => Self::Cleanup {
                edge,
                action_ordinal,
            },
        }
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CallOrigin {
    #[default]
    Authored,
    CompilerGenerated,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CallAcknowledgement {
    pub origin: CallOrigin,
    pub acknowledges_suspend: bool,
    pub acknowledges_block: bool,
    pub suspend_modality: language_core::OperationalModality,
    pub block_modality: language_core::OperationalModality,
    /// The original call occupies a position in which suspension is legal.
    /// Lowering arguments to separate operations does not create that position.
    pub suspension_position: bool,
}

impl CallAcknowledgement {
    /// An internal call acknowledges the complete envelope. Its caller's
    /// contract, access and suspension obligations remain independently checked.
    pub const fn generated() -> Self {
        Self {
            origin: CallOrigin::CompilerGenerated,
            acknowledges_suspend: true,
            acknowledges_block: true,
            suspend_modality: language_core::OperationalModality::May,
            block_modality: language_core::OperationalModality::May,
            suspension_position: true,
        }
    }

    pub const fn effective_suspend_modality(self) -> language_core::OperationalModality {
        match self.suspend_modality {
            language_core::OperationalModality::Never if self.acknowledges_suspend => {
                language_core::OperationalModality::May
            }
            other => other,
        }
    }

    pub const fn effective_block_modality(self) -> language_core::OperationalModality {
        match self.block_modality {
            language_core::OperationalModality::Never if self.acknowledges_block => {
                language_core::OperationalModality::May
            }
            other => other,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CallFormation {
    pub site: CallSite,
    pub acknowledgement: CallAcknowledgement,
    /// Only a call lowered to a jump needs to name its otherwise erased callee.
    pub tail_callee: Option<MachineId>,
}
