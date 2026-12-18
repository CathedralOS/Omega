// Support module for `published_application` that rejoins a nominated program
// entry with its published artifact and settled provider plans.
use crate::program_entry::{
    PublishedEntryNomination, SelectedCompilerProgramEntry,
    plan_published_entry_calling_conventions_with_analyses,
};
use crate::{PublishedSelection, SelectedExecution};
use declaration_scope::ProductDeclarationScope;
use diagnostics::Diagnostic;
use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
use std::sync::Arc;
use terminal_codec::CanonicalTerminalArtifact;

pub(super) struct PublishedNativeEntry<'a> {
    artifact: &'a Arc<CanonicalTerminalArtifact>, // Effective artifact whose program identity was verified against `providers`.
    nomination: &'a PublishedEntryNomination, // Entry nomination checked against original program and target profile.
    providers: &'a build_providers::selections::SelectedProviderPlanFacts, // Settled provider plans for calling-convention evaluation.
}

impl<'a> PublishedNativeEntry<'a> {
    pub fn for_program<Publisher>(
        artifact: &'a Arc<CanonicalTerminalArtifact>,
        execution: &'a PublishedSelection<Publisher, SelectedExecution>,
    ) -> Result<Self, Vec<Diagnostic>> {
        let refuse = |reason: String| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ProgramEntryInvalid),
            ]
        };
        let realization = execution.realization();
        realization
            .require_program(artifact.view().identity())
            .map_err(refuse)?;
        let nomination = execution.entry_nomination()?;
        if nomination.program() != execution.original_program()
            || Some(nomination.source_signature().target_slot().owner) != execution.target_profile()
        {
            return Err(refuse(
                "entry nomination belongs to a different source program or deployment target"
                    .into(),
            ));
        }
        Ok(Self {
            artifact,
            nomination,
            providers: realization.plans(),
        })
    }

    pub fn schema_declaration(&self) -> terminal_psi::TerminalIdentityIndex {
        self.nomination.schema_declaration()
    }
    pub(super) fn settle_calling_plans_with_analyses(
        self,
        requester: DeclarationCustody,
        permissions: Option<&ProductDeclarationScope>,
        shared_analyses: Option<&crate::execution::CallAnalysesAccess<'_, '_>>,
    ) -> Result<SelectedCompilerProgramEntry, Vec<Diagnostic>> {
        plan_published_entry_calling_conventions_with_analyses(
            self.nomination,
            self.artifact,
            self.providers,
            requester,
            permissions,
            shared_analyses,
        )
    }
}
