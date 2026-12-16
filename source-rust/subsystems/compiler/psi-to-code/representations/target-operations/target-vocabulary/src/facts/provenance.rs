// Terminal Psi provenance, call-site ownership, and the program entry origin.
// Ordinary calls belong to Terminal operations, nominal cleanup calls retain their ownership edge and action ordinal, external completions own their terminal edge, and static-interrupt installation helpers keep the source operation alongside their distinct `Validate` or `Work` role.

use semantic_vocabulary::{EdgeId, InvocationSite, OperationId};

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct TerminalPsiProvenance {
    pub operations: Vec<OperationId>, // Ordered Terminal Psi operations refined into one target function.
    pub edges: Vec<EdgeId>, // Ordered Terminal Psi control edges refined into one target function.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum InstallationCallRole {
    Validate,
    Work,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CallSiteOwner {
    Operation(OperationId),
    InvokeNoNormal(EdgeId),
    ExternalCompletion(EdgeId),
    CleanupAction {
        edge: EdgeId,
        action_ordinal: u32,
    },
    Installation {
        operation: OperationId,
        role: InstallationCallRole,
    },
}

impl CallSiteOwner {
    pub const fn operation(self) -> Option<OperationId> {
        match self {
            Self::Operation(operation) | Self::Installation { operation, .. } => Some(operation),
            Self::InvokeNoNormal(_) | Self::ExternalCompletion(_) | Self::CleanupAction { .. } => {
                None
            }
        }
    }

    pub const fn edge(self) -> Option<EdgeId> {
        match self {
            Self::Operation(_) | Self::Installation { .. } => None,
            Self::InvokeNoNormal(edge)
            | Self::ExternalCompletion(edge)
            | Self::CleanupAction { edge, .. } => Some(edge),
        }
    }

    #[cfg(test)]
    pub const fn cleanup_action_ordinal(self) -> Option<u32> {
        match self {
            Self::Operation(_)
            | Self::Installation { .. }
            | Self::InvokeNoNormal(_)
            | Self::ExternalCompletion(_) => None,
            Self::CleanupAction { action_ordinal, .. } => Some(action_ordinal),
        }
    }
}

impl From<InvocationSite> for CallSiteOwner {
    fn from(site: InvocationSite) -> Self {
        match site {
            InvocationSite::InvokeNoNormal(edge) => Self::InvokeNoNormal(edge),
            InvocationSite::Operation(operation) => Self::Operation(operation),
            InvocationSite::ExternalCompletion(edge) => Self::ExternalCompletion(edge),
            InvocationSite::Cleanup {
                edge,
                action_ordinal,
            } => Self::CleanupAction {
                edge,
                action_ordinal,
            },
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProgramEntryOrigin {
    pub boundary: semantic_vocabulary::BoundaryMachineId,
    pub entry: semantic_vocabulary::MachineId,
    pub source_signature: [u8; 32],
}

#[cfg(test)]
mod tests;
