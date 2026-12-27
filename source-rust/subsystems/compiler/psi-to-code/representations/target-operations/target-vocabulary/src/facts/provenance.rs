// Terminal Psi provenance and disjoint call-site ownership.

use semantic_vocabulary::{EdgeId, InvocationSite, OperationId};

#[derive(Debug, Clone, Eq, Default)]
pub struct TerminalPsiProvenance {
    pub operations: std::sync::Arc<[OperationId]>, // Ordered Terminal Psi operations refined into one target function.
    pub edges: std::sync::Arc<[EdgeId]>, // Ordered Terminal Psi control edges refined into one target function.
}

impl PartialEq for TerminalPsiProvenance {
    fn eq(&self, other: &Self) -> bool {
        (std::sync::Arc::ptr_eq(&self.operations, &other.operations)
            || self.operations == other.operations)
            && (std::sync::Arc::ptr_eq(&self.edges, &other.edges) || self.edges == other.edges)
    }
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

#[cfg(test)]
mod tests;
