// Support module defining call-site identities, waiting acknowledgements, and tail-call formation records.

//! Acknowledgements belong to source calls, while suspension crossings belong
//! to execution. A redundant marker creates no pause. Tail-call frame reuse
//! must retain the called interface even when execution uses a jump.

use semantic_vocabulary::{EdgeId, MachineId, OperationId};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CallSite {
    Operation(OperationId), // Ordinary returning call instruction.
    Edge(EdgeId),           // Non-returning call or tail-call jump edge.
}

/// The exact executable owner of an invocation. Cleanup belongs to its
/// selected edge and action ordinal, independently of ordinary operation IDs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum InvocationOwner {
    Operation(OperationId),
    InvokeNoNormal(EdgeId),
    Cleanup { edge: EdgeId, action_ordinal: u32 },
}

impl InvocationOwner {
    /// A direct invocation occupies its step alone. Cleanup actions share
    /// the terminator step, distinguished by edge and action ordinal.
    pub const fn is_direct(self) -> bool {
        matches!(self, Self::Operation(_) | Self::InvokeNoNormal(_))
    }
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
            suspend_modality: language_core::OperationalModality::May,
            block_modality: language_core::OperationalModality::May,
            suspension_position: true,
        }
    }

    /// Returns whether either waiting axis carries an acknowledgement.
    pub const fn has_waiting_acknowledgement(self) -> bool {
        self.suspend_modality.is_possible() || self.block_modality.is_possible()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CallFormation {
    pub site: CallSite,
    pub acknowledgement: CallAcknowledgement,
    /// Only a call lowered to a jump needs to name its otherwise erased callee.
    pub tail_callee: Option<MachineId>,
}
