// Support helpers on `PreparedBuildEvaluation` that observe or settle a
// source/workspace `BuildDeclaration` bound to the activation's original
// captured source.

use super::{CompileFailure, PreparedBuildEvaluation};
use diagnostics::Diagnostic;
use package_compilation::CapturedLocalSource;
use package_compilation::build_declarations::BuildDeclaration;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceBuildDeclaration {
    capture: CapturedLocalSource, // Original unbound source snapshot captured before Build ran.
    declaration: BuildDeclaration,
    settled: bool, // True only after `settle_workspace_declaration` completes output obligations.
}

impl SourceBuildDeclaration {
    pub fn source_capture(&self) -> &CapturedLocalSource {
        &self.capture
    }
    pub fn declaration(&self) -> &BuildDeclaration {
        &self.declaration
    }
    pub fn is_settled(&self) -> bool {
        self.settled
    }
}

impl PreparedBuildEvaluation {
    fn require_catalog_acquisition(
        &self,
        returned: &crate::build_execution::ReturnedBuild,
    ) -> Result<CapturedLocalSource, CompileFailure> {
        self.validate_return(returned)?;
        returned.original_acquisition().cloned().ok_or_else(|| {
            CompileFailure::source_completion(
                vec![Diagnostic::error(
                    "workspace catalog requires the Build's original unbound source acquisition",
                ).with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid)],
                self.source_completion_accounting.clone(),
            )
        })
    }

    /// Observe the named declaration of the returned activation before source resolution.
    pub fn observe_source_declaration(
        &self,
        returned: &crate::build_execution::ReturnedBuild,
    ) -> Result<SourceBuildDeclaration, CompileFailure> {
        let capture = self.require_catalog_acquisition(returned)?;
        let declaration = returned.declaration().cloned().ok_or_else(|| {
            CompileFailure::source_completion(
                vec![
                    Diagnostic::error("source Build returned no named declaration")
                        .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
                ],
                self.source_completion_accounting.clone(),
            )
        })?;
        Ok(SourceBuildDeclaration {
            capture,
            declaration,
            settled: false,
        })
    }

    /// Finish the activation and its output obligations before issuing a workspace member roster.
    pub fn settle_workspace_declaration(
        self,
        returned: crate::build_execution::ReturnedBuild,
    ) -> Result<SourceBuildDeclaration, CompileFailure> {
        let capture = self.require_catalog_acquisition(&returned)?;
        let evaluated = self.settle(returned, None, true)?;
        let Some(declaration @ BuildDeclaration::Workspace(_)) =
            evaluated.configuration.project_declaration.as_ref()
        else {
            return Err(CompileFailure::source_completion(
                vec![
                    Diagnostic::error("source catalog requires a completed workspace declaration")
                        .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
                ],
                evaluated.source_completion_accounting,
            ));
        };
        Ok(SourceBuildDeclaration {
            capture,
            declaration: declaration.clone(),
            settled: true,
        })
    }
}
