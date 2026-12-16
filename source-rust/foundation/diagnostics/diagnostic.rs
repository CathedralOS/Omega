//! Errors, warnings and notes returned by Omega subsystems.
#![forbid(unsafe_code)]

use source_text::SourceSpan;
use std::fmt;
use std::path::PathBuf;

mod line_cursor;
mod message;
mod provision;
mod refusal_kind;
mod text;

pub use line_cursor::{LineColumn, LineCursor, resolve_line_column};
pub use message::{bracketed_display_names, error_in_context, join_messages};
pub use provision::{CoverageForm, ExceededProvision};
pub use refusal_kind::{
    BuildRefusalKind, CheckingRefusalKind, CliRefusalKind, DriverRefusalKind, LexRefusalKind,
    LoweringRefusalKind, NativeRefusalKind, PackageRefusalKind, ParseRefusalKind,
    PreparationRefusalKind, PsiRefusalKind, PublicationRefusalKind, RefusalKind,
    ResolutionRefusalKind, TypingRefusalKind,
};
pub use text::{
    WriteDiagnosticList, display_diagnostic_path, write_bounded_diagnostics, write_diagnostics,
    write_full_diagnostic, write_one_diagnostic,
};

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct Diagnostic {
    pub severity: DiagnosticSeverity,
    pub message: String,
    pub refusal_kind: Option<RefusalKind>,
    pub stage: Option<DiagnosticStage>,
    pub build_context: Option<BuildDiagnosticContext>,
    pub exceeded_provision: Option<ExceededProvision>, // Present when refusal stopped at a named private provision (`Incomplete` outcome).
    pub source_span: Option<SourceSpan>, // Optional authored source location attached when declaration spans survive.
    pub resolved_location: Option<ResolvedSourceLocation>, // Span resolved against the compilation's retained source map while alive.
}

/// The source operation that first returned this diagnostic.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum DiagnosticStage {
    Lexing,
    Parsing,
    Resolution,
    Typing,
    Preparation,
    Lowering,
    Checking,
}

impl DiagnosticStage {
    pub fn attribute(self, mut diagnostics: Vec<Diagnostic>) -> Vec<Diagnostic> {
        for diagnostic in &mut diagnostics {
            diagnostic.stage.get_or_insert(self);
        }
        diagnostics
    }

    #[inline]
    pub const fn label(self) -> &'static str {
        match self {
            Self::Lexing => "lexing",
            Self::Parsing => "parsing",
            Self::Resolution => "name resolution",
            Self::Typing => "typing",
            Self::Preparation => "source preparation",
            Self::Lowering => "lowering",
            Self::Checking => "lowered-form checking",
        }
    }
}

/// The innermost Build operation whose failure is being reported.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum BuildDiagnosticContext {
    PreparingDependency,
    ResumingBuild,
    RunningRegisteredTests,
}

impl BuildDiagnosticContext {
    #[inline]
    pub const fn label(self) -> &'static str {
        match self {
            Self::PreparingDependency => "preparing the dependency",
            Self::ResumingBuild => "resuming the Build after dependency preparation",
            Self::RunningRegisteredTests => "running registered tests",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct ResolvedSourceLocation {
    pub package: Option<String>,
    pub path: PathBuf,
    pub line: u32,
    pub column: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum DiagnosticSeverity {
    Error,
    Warning, // Surfaced to the user without failing the build (Decision-12 relaxation for non-proof deadness).
    Note, // A second location of the diagnostic before it (the call an unreachable statement follows); never fails the build.
}

impl DiagnosticSeverity {
    #[inline]
    pub(crate) const fn prefix(self) -> &'static str {
        match self {
            Self::Error => "error: ",
            Self::Warning => "warning: ",
            Self::Note => "note: ",
        }
    }
}

impl Diagnostic {
    pub fn error(message: impl Into<String>) -> Self {
        Self {
            severity: DiagnosticSeverity::Error,
            message: message.into(),
            refusal_kind: None,
            stage: None,
            build_context: None,
            exceeded_provision: None,
            source_span: None,
            resolved_location: None,
        }
    }

    pub fn incomplete(message: impl Into<String>, provision: ExceededProvision) -> Self {
        Self {
            exceeded_provision: Some(provision),
            ..Self::error(message)
        }
    }

    pub fn warning(message: impl Into<String>) -> Self {
        Self {
            severity: DiagnosticSeverity::Warning,
            ..Self::error(message)
        }
    }

    /// A further location of the diagnostic listed just before this one.
    pub fn note(message: impl Into<String>) -> Self {
        Self {
            severity: DiagnosticSeverity::Note,
            ..Self::error(message)
        }
    }

    pub fn with_refusal_kind(mut self, refusal_kind: impl Into<RefusalKind>) -> Self {
        self.refusal_kind = Some(refusal_kind.into());
        self
    }

    pub fn with_source_span(mut self, source_span: SourceSpan) -> Self {
        self.source_span = Some(source_span);
        self
    }

    #[inline]
    pub const fn is_error(&self) -> bool {
        matches!(self.severity, DiagnosticSeverity::Error)
    }
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(self.severity.prefix())?;
        formatter.write_str(&self.message)
    }
}
