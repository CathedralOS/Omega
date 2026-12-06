//! Source correspondence retained by the driver, outside Terminal judgments.

pub(crate) mod calling;
pub(crate) mod claims;
pub(crate) mod proof_scope;
pub(crate) mod reach;
#[path = "selection_questions/selection_questions.rs"]
pub(crate) mod selection_questions;

use crate::Elaboration;
use semantic_vocabulary::MachineId;
use terminal_check_tables::{Construct, Refusal, RefusalReason, RefusalSite};

pub(crate) fn identity(machine: MachineId, detail: impl Into<String>) -> Refusal {
    identity_at(machine, Construct::Machine, detail)
}

pub(crate) fn identity_at(
    machine: MachineId,
    concerns: Construct,
    detail: impl Into<String>,
) -> Refusal {
    Refusal {
        reason: RefusalReason::ForeignIdentity,
        site: RefusalSite::Machine(machine, concerns),
        source_span: None,
        detail: detail.into(),
        obligation: None,
    }
}

pub use lowered_source_publication::DesignatedOperands;
pub(crate) use lowered_source_publication::{
    RequirementReview, RequirementReviewMetadata, RequirementService, SourceFormCorrespondence,
};

pub(crate) struct PreparedProgram<'source> {
    pub program: Elaboration,
    pub outcomes: arena::IdTable<MachineId, crate::body::outcome::Outcome>,
    pub source_envelopes: arena::IdTable<MachineId, Option<reach::SourceEnvelope>>,
    pub has_type_alternative: bool,
    pub source: SourceFormCorrespondence,
    pub selected_calls: Vec<crate::compilation::SelectedSourceCall<'source>>,
    pub prepared_applications: Vec<(MachineId, crate::declare::PreparedApplication)>,
    pub forwarded_calls: arena::IdTable<MachineId, Vec<terminal_psi::ClosedForwardedCall>>,
    pub callback_witnesses: Vec<crate::CallbackWitness>,
    pub selected_boundary_providers:
        std::collections::BTreeMap<(u32, u32), Option<symbols::SymbolHandle>>,
    pub installed_interrupt_sites: Vec<(MachineId, semantic_vocabulary::OperationId, usize)>,
    pub pending_publication: Option<PendingSourcePublication<'source>>,
}

/// Exact reader outputs whose publication depends on the real proof scope.
/// Provider schemas follow calling schemas, matching their shared source order.
pub(crate) struct PendingSourcePublication<'source> {
    pub source: &'source crate::source_state::TypedTrees,
    pub context: MachineId,
    pub calling: Option<(
        crate::read::calling::SourceCallingPolicies,
        crate::read::storage_metadata::PreparedCallingDescriptions,
    )>,
    pub providers: Option<crate::declare::provider_selections::SourceProviderSelections<'source>>,
}

impl PreparedProgram<'_> {
    /// Extraction cannot discard source obligations that have not been published.
    pub(crate) fn require_check_form(&self) -> terminal_check_tables::Checked<()> {
        if let Some(pending) = &self.pending_publication {
            let calling = pending
                .calling
                .as_ref()
                .is_some_and(|(policies, descriptions)| {
                    !policies.requests.is_empty()
                        || !policies.signatures.is_empty()
                        || !policies.entries.is_empty()
                        || !descriptions.signatures.is_empty()
                });
            let providers = pending
                .providers
                .as_ref()
                .is_some_and(|prepared| !prepared.rows.is_empty());
            if calling || providers {
                return Err(identity(
                    pending.context,
                    format!(
                        "a check form still owes source publication (calling declarations: {calling}; provider declarations: {providers}); actual proof-scope publication is required"
                    ),
                ));
            }
        }
        if let Some(selected) = self.selected_calls.first() {
            return Err(identity(
                selected.key.0,
                "a check form still has exact selected-call publication associations",
            ));
        }
        Ok(())
    }

    pub(crate) fn finalize_check_form(mut self) -> terminal_check_tables::Checked<Self> {
        if let Some((owner, _)) = self.prepared_applications.first() {
            return Err(identity(
                *owner,
                "check-form source publication needs its completed specialization headers",
            ));
        }
        let Some(pending) = self.pending_publication.as_ref() else {
            self.require_check_form()?;
            return Ok(self);
        };
        let typed = pending.source;
        if self.selected_calls.is_empty() {
            self.selected_calls = crate::compilation::prepare_selected_signatures(
                typed,
                &self.program,
                &self.source,
            )?;
        }
        // The record and its exact selected calls are consumed by the same
        // publisher as a primary closure, after this form's headers are closed.
        let selected = std::mem::take(&mut self.selected_calls);
        let pending = self.pending_publication.take();
        finalize_source(typed, &mut self.program, &selected, pending)?;
        self.require_check_form()?;
        Ok(self)
    }

    pub(crate) fn into_check_form(self) -> terminal_check_tables::Checked<Elaboration> {
        let prepared = self.finalize_check_form()?;
        prepared.require_check_form()?;
        Ok(prepared.program)
    }
}

/// Called once after any specialization headers are closed. This is the only
/// source-publication dependency order: real proof scope, calling, providers.
pub(crate) fn finalize_source(
    typed: &crate::source_state::TypedTrees,
    program: &mut Elaboration,
    selected_calls: &[crate::compilation::SelectedSourceCall<'_>],
    pending: Option<PendingSourcePublication<'_>>,
) -> terminal_check_tables::Checked<()> {
    if let Some(pending) = &pending
        && !std::ptr::eq(typed, pending.source)
    {
        return Err(identity(
            pending.context,
            "pending source publication belongs to another frozen source owner",
        ));
    }
    crate::publication::proof_scope::declare(typed, program, selected_calls)?;
    if let Some(pending) = pending {
        if let Some((policies, descriptions)) = pending.calling {
            crate::publication::calling::publish(
                typed,
                pending.context,
                &policies,
                &descriptions,
                program,
            )?;
        }
        if let Some(providers) = pending.providers {
            crate::declare::provider_selections::publish(pending.context, &providers, program)?;
        }
    }
    Ok(())
}

/// Reading and lowering retain the exact typed occurrence until its emitted
/// call coordinate is recorded. The Terminal checker receives only the
/// diagnostic position, while source publication keeps the typed association.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SourceOrigin {
    Authored(source_text::SourceSpan),
    AuthoredNode {
        source_member: MachineId,
        owner: symbols::SymbolHandle,
        node: crate::source_state::SourceNode,
        span: Option<source_text::SourceSpan>,
    },
    Unpositioned(crate::Unpositioned),
}

impl SourceOrigin {
    pub fn span(self) -> Option<source_text::SourceSpan> {
        match self {
            Self::Authored(span) => Some(span),
            Self::AuthoredNode { span, .. } => span,
            Self::Unpositioned(_) => None,
        }
    }

    pub fn source_member(self) -> Option<MachineId> {
        match self {
            Self::AuthoredNode { source_member, .. } => Some(source_member),
            Self::Authored(_) | Self::Unpositioned(_) => None,
        }
    }

    pub fn node(self) -> Option<(symbols::SymbolHandle, crate::source_state::SourceNode)> {
        match self {
            Self::AuthoredNode { owner, node, .. } => Some((owner, node)),
            Self::Authored(_) | Self::Unpositioned(_) => None,
        }
    }

    pub(crate) fn of(span: source_text::SourceSpan) -> Self {
        if span.span.start < span.span.end {
            Self::Authored(span)
        } else {
            Self::Unpositioned(crate::Unpositioned::SpanAbsent)
        }
    }
}

impl From<SourceOrigin> for terminal_check_tables::program::SourceOrigin {
    fn from(source: SourceOrigin) -> Self {
        match source {
            SourceOrigin::Authored(span) => Self::Authored(span),
            SourceOrigin::AuthoredNode {
                span: Some(span), ..
            } => Self::Authored(span),
            SourceOrigin::AuthoredNode { span: None, .. } => {
                Self::Unpositioned(crate::Unpositioned::SpanAbsent)
            }
            SourceOrigin::Unpositioned(reason) => Self::Unpositioned(reason),
        }
    }
}
