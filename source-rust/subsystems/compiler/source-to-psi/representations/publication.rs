//! The accepted program and the Build operations reported by Psi publication.

// Re-export facade surfacing publication outputs from checked_program_to_psi,
// lowered_source_publication, and prepared_source under representations::publication.
pub use checked_program_to_psi::{
    AcceptedTerminalSummary, BuildBackingSummary, BuildCallSite, CheckedBuildReceiver,
    DeclaredBoundaryRequirement, ProducedBuildProvider, ProducedTerminalProgram,
    ProviderSelectionOption, SourceFreeBuildBackingSupply, SourceProviderDemand,
    TerminalBuildBindingCall, TerminalBuildBindingOperand, TerminalBuildBindingOperation,
    TerminalBuildBindings, TerminalBuildFilesystemCall, TerminalBuildFilesystemOperation,
    TerminalBuildNativeLocatorKind, TerminalBuildProviderRequirement, TerminalBuildQueryCall,
    TerminalBuildQueryOperation, TerminalBuildRequestCall, TerminalBuildRequestOperation,
    TerminalBuildRequests, TerminalBuildSelectionRequest, TerminalBuildValueShape,
};

pub use lowered_source_publication::{RequirementInvocation, RequirementService};
pub use prepared_source::ConstantRead;
