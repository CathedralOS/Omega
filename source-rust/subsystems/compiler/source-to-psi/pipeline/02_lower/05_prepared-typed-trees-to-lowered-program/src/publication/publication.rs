// Publication anchor for side-table lowering: owns source-correspondence tags
// (`SourceOrigin`), `ForeignIdentity` refusal constructors (`identity` and
// `identity_at`), and the post-lowering publication submodules (`claims`,
// `reach`) that attach linear claim rows and callable reach envelopes onto
// `TerminalModule`. `SourceOrigin` preserves whether a lowered operation or
// block came from a non-empty authored span (`start < end`) or a
// compiler-synthesized site so diagnostics and Stage 06 can report exact sites.

// Scope boundary: this module only attaches source coordinates and lowered
// publication metadata. It confers no checked status — Stage 06 independently
// reconstructs and verifies every published claim, qualification, and reach
// envelope from the lowered module.

pub(crate) mod claims;
pub(crate) mod reach;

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
        detail: detail.into().into_boxed_str(),
        obligation: None,
    }
}

/// Source position retained during lowering until emitted into Terminal Psi.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SourceOrigin {
    Authored(source_text::SourceSpan), // Non-empty authored span (start < end).
    Unpositioned(crate::Unpositioned), // Compiler-synthesized or span-absent site.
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
