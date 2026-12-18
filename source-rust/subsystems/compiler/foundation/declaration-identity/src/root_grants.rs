// Authored root-grant records preserving the declaring machine, package, source span, and exact subject for binding verification.

use crate::SymbolHandle;
use source_text::SourceSpan;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AuthoredRootGrant {
    pub selector: String, // Authored display text; settlement uses `subject`.
    pub subject: RootGrantSubject, // Semantic target being granted.
    pub subject_package: Option<source_provenance::PackageKeyIdentity>, // Owning package when the subject is package-scoped.
    pub selecting_machine: SymbolHandle, // Declaring machine that authored the grant.
    pub source_span: SourceSpan,         // Authored site for diagnostics.
    // Canonical names of targets whose Build rows select a granted provider;
    // empty when selected for every target or when `subject` is not a provider.
    pub selected_targets: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RootGrantSubject {
    Provider {
        declaration: String,
        application: Option<String>,
    },
    BoundaryRequirement {
        declaration: String,
        callable: String,
    },
    AcceptedMachine {
        declaration: String,
        machine: SymbolHandle,
    },
}
