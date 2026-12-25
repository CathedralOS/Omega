// We record authored and published behavior exclusions (crash causes, physical
// authority classes, and services) requested by a Build activation.

use semantic_vocabulary::{CrashCause, TerminalAuthorityClass};
use symbols::SymbolHandle;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AuthoredBehaviorExclusionKind {
    CrashCause {
        cause: CrashCause,
        case_symbol: SymbolHandle,
    },
    PhysicalAuthorityClass {
        class: TerminalAuthorityClass,
        case_symbol: SymbolHandle,
    },
    Service {
        identity: Box<str>,
        name: Box<str>,
        service_symbol: SymbolHandle,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AuthoredBehaviorExclusion {
    pub kind: AuthoredBehaviorExclusionKind,
    pub selecting_machine: SymbolHandle, // Authenticated by the source checker before publication.
    pub source_span: source_text::SourceSpan, // Retained for admission diagnostics.
}

/// The checked constraint carried from source publication into native admission.
/// The source checker has already authenticated the selecting machine and enum case.
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct PublishedBehaviorExclusion {
    pub kind: PublishedBehaviorExclusionKind, // Symbol handles stripped; safe to serialize across stages.
    pub source_span: source_text::SourceSpan,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum PublishedBehaviorExclusionKind {
    CrashCause(CrashCause),
    PhysicalAuthorityClass(TerminalAuthorityClass),
    Service(Box<str>),
}

impl From<&AuthoredBehaviorExclusion> for PublishedBehaviorExclusion {
    fn from(request: &AuthoredBehaviorExclusion) -> Self {
        let kind = match &request.kind {
            AuthoredBehaviorExclusionKind::CrashCause { cause, .. } => {
                PublishedBehaviorExclusionKind::CrashCause(*cause)
            }
            AuthoredBehaviorExclusionKind::PhysicalAuthorityClass { class, .. } => {
                PublishedBehaviorExclusionKind::PhysicalAuthorityClass(*class)
            }
            AuthoredBehaviorExclusionKind::Service { identity, .. } => {
                PublishedBehaviorExclusionKind::Service(identity.clone())
            }
        };
        Self {
            kind,
            source_span: request.source_span,
        }
    }
}
