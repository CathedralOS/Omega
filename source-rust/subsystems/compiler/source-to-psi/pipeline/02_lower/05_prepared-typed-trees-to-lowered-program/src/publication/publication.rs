//! Source correspondence retained for side-table lowering.

pub(crate) mod claims;
pub(crate) mod reach;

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

/// Source position retained during lowering until emitted into Terminal Psi.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SourceOrigin {
    Authored(source_text::SourceSpan),
    Unpositioned(crate::Unpositioned),
}

impl SourceOrigin {
    pub fn span(self) -> Option<source_text::SourceSpan> {
        match self {
            Self::Authored(span) => Some(span),
            Self::Unpositioned(_) => None,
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
            SourceOrigin::Unpositioned(reason) => Self::Unpositioned(reason),
        }
    }
}
