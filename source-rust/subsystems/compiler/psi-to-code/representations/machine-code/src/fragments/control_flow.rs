// Semantic control-flow provenance and branch-evidence aliases attached to function-fragment instructions.

use super::*;

pub type FunctionFragmentBranchEvidence = ResolvedBranchEvidence;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FunctionFragmentControlProvenance {
    EliminateEmpty {
        psi_edge: EdgeId,
    },
    OperationTrap {
        operation: semantic_vocabulary::OperationId,
    },
    Crash {
        psi_edge: EdgeId,
        cause: terminal_psi::CrashCause,
    },
    PrivilegeExit {
        psi_edge: EdgeId,
    },
    HostedExitProcess {
        completion_edge: EdgeId,
    },
    None,
    Jump {
        successor: std::sync::Arc<FunctionFragmentSuccessorProvenance>,
    },
    InternalCall {
        target: selected_instructions::SelectedCallTarget,
        owner: target_vocabulary::CallSiteOwner,
    },
    TailCall {
        target: selected_instructions::SelectedCallTarget,
        owner: target_vocabulary::CallSiteOwner,
        psi_return_edge: EdgeId,
    },
    NormalizedForeignCall {
        invocation_site: semantic_vocabulary::InvocationSite,
        boundary: BoundaryMachineId,
        ordinal: u32,
    },
    ConditionalBranch {
        predicate: FunctionFragmentConditionalBranchPredicate,
        when_taken: std::sync::Arc<FunctionFragmentSuccessorProvenance>,
        when_fallthrough: std::sync::Arc<FunctionFragmentSuccessorProvenance>,
    },
    Return {
        psi_return_edge: EdgeId,
    },
}

pub type FunctionFragmentConditionalBranchPredicate = ResolvedConditionalBranchPredicate;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionFragmentSuccessorProvenance {
    pub role: selected_instructions::SelectedSuccessorRole,
    pub psi_edge: Option<EdgeId>,
    pub block: SelectedBlockId,
    pub source_target: BlockId,
    pub bindings: Vec<ValueBinding>,
    pub work: Vec<WorkSettlement>,
}

pub type FunctionFragmentConditionalBranchEvidence = ResolvedConditionalBranchEvidence;
