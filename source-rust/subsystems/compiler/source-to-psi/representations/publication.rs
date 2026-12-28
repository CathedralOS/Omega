//! The accepted program and the Build operations reported by Psi publication.

// Re-export facade surfacing publication outputs from checked_program_to_psi,
// lowered_source_publication, and prepared_source under representations::publication.
pub use checked_program_to_psi::{
    BuildBackingSummary, BuildCallSite, CheckedBuildReceiver, DeclaredBoundaryRequirement,
    ProducedBuildProvider, ProducedTerminalProgram, ProviderSelectionOption,
    SourceFreeBuildBackingSupply, SourceProviderDemand, TerminalBuildBindingCall,
    TerminalBuildBindingOperand, TerminalBuildBindingOperation, TerminalBuildBindings,
    TerminalBuildFilesystemCall, TerminalBuildFilesystemOperation, TerminalBuildNativeLocatorKind,
    TerminalBuildProviderRequirement, TerminalBuildQueryCall, TerminalBuildQueryOperation,
    TerminalBuildRequestCall, TerminalBuildRequestOperation, TerminalBuildRequests,
    TerminalBuildSelectionRequest, TerminalBuildValueShape,
};

pub use lowered_source_publication::{RequirementInvocation, RequirementService};
pub use prepared_source::ConstantRead;

/// Inspection retains the invocation's source capture after publication.
/// Stage 07 only produces the accepted program.
#[derive(Debug)]
pub struct AcceptedTerminalSummary {
    published: checked_program_to_psi::AcceptedTerminalSummary,
    sources: std::sync::Arc<crate::source_inputs::SourceMap>,
}

impl AcceptedTerminalSummary {
    pub(crate) fn new(
        published: checked_program_to_psi::AcceptedTerminalSummary,
        sources: std::sync::Arc<crate::source_inputs::SourceMap>,
    ) -> Self {
        Self { published, sources }
    }

    pub fn from_verified_stdlib_build(
        published: checked_program_to_psi::AcceptedTerminalSummary,
        sources: std::sync::Arc<crate::source_inputs::SourceMap>,
    ) -> Self {
        Self { published, sources }
    }

    pub fn source_map(&self) -> Option<&std::sync::Arc<crate::source_inputs::SourceMap>> {
        Some(&self.sources)
    }

    pub(crate) fn into_published(self) -> checked_program_to_psi::AcceptedTerminalSummary {
        self.published
    }
}

impl std::ops::Deref for AcceptedTerminalSummary {
    type Target = checked_program_to_psi::AcceptedTerminalSummary;
    fn deref(&self) -> &Self::Target {
        &self.published
    }
}
