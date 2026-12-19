#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// We define `Diagnostic`, the uniform error, warning, and note carrier returned
// across every Omega subsystem (frontend stages, lowered-form checker, native
// compiler, Build, Psi codec, package manager, and CLI).
//
// Each diagnostic carries a `DiagnosticSeverity` (`Error` fails the build;
// `Warning` surfaces without failing; `Note` attaches a companion location to
// the preceding diagnostic) and a human-readable `message`. Optional metadata
// layers on as the diagnostic travels up the pipeline: `refusal_kind` gives
// negative tests and tools a stable machine-readable ID without altering rendered
// text; `stage` pins the first source stage that emitted it (`DiagnosticStage::attribute`
// uses `get_or_insert` so outer stages never overwrite the origin); `build_context`
// records the innermost Build operation; `exceeded_provision` marks an `Incomplete`
// outcome stopped at a named budget; and `source_span` / `resolved_location` carry
// raw byte spans and resolved `(package, path, line, column)` coordinates. All
// core types implement `record_storage::Record` so diagnostics cross process and
// artifact boundaries intact.

// Scope boundary: this crate owns diagnostic records, refusal catalogs, provision
// records, byte-offset line/column resolution, and plain/bounded text rendering.
// It does not own source-file storage, terminal ANSI styling, or multi-line
// source-snippet rendering; callers resolve `SourceSpan` against their retained
// source map while alive and attach `ResolvedSourceLocation`.

// Submodules: `refusal_kind.rs` (per-subsystem refusal enums and stable IDs),
// `provision.rs` (`CoverageForm` and `ExceededProvision`), `line_cursor.rs`
// (incremental byte-offset to `(line, column)` resolution), `text.rs` (plain and
// bounded/escaped rendering plus Windows verbatim path stripping), and `message.rs`
// (`Display` helper macros and list/message joiners).

use source_text::SourceSpan;
use std::fmt;
use std::path::PathBuf;

mod line_cursor;
mod message;
mod provision;
mod refusal_kind;
mod text;

pub use line_cursor::{DiagnosticLineCursor, LineColumn, LineCursor, resolve_line_column};
pub use message::{bracketed_display_names, error_in_context, join_messages};
pub use provision::{CoverageForm, ExceededProvision};
pub use refusal_kind::{
    BuildRefusalKind, CheckingRefusalKind, CliRefusalKind, DriverRefusalKind, LexRefusalKind,
    LoweringRefusalKind, NativeRefusalKind, PackageRefusalKind, ParseRefusalKind,
    PreparationRefusalKind, PsiRefusalKind, PublicationRefusalKind, RefusalKind,
    ResolutionRefusalKind, TypingRefusalKind,
};
pub use text::{
    WriteDiagnosticList, display_diagnostic_path, located_message, write_bounded_diagnostics,
    write_diagnostics, write_full_diagnostic, write_one_diagnostic,
};

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct Diagnostic {
    pub severity: DiagnosticSeverity, // `Error` fails the build; `Warning` and `Note` do not.
    pub message: String, // Human-readable text; escaped and length-capped on bounded renders.
    pub refusal_kind: Option<RefusalKind>, // Stable machine-readable ID for tests/tooling; does not alter rendered text.
    pub stage: Option<DiagnosticStage>, // First source stage that emitted this diagnostic; preserved via `get_or_insert`.
    pub build_context: Option<BuildDiagnosticContext>, // Innermost Build operation active when raised.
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
    pub line: u32,   // One-based line number.
    pub column: u32, // One-based byte column within the line.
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
    #[cold]
    #[inline(never)]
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

    #[cold]
    #[inline(never)]
    pub fn incomplete(message: impl Into<String>, provision: ExceededProvision) -> Self {
        Self {
            exceeded_provision: Some(provision),
            ..Self::error(message)
        }
    }

    #[cold]
    #[inline(never)]
    pub fn warning(message: impl Into<String>) -> Self {
        Self {
            severity: DiagnosticSeverity::Warning,
            ..Self::error(message)
        }
    }

    /// A further location of the diagnostic listed just before this one.
    #[cold]
    #[inline(never)]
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
    #[cold]
    #[inline(never)]
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(self.severity.prefix())?;
        formatter.write_str(&self.message)
    }
}
