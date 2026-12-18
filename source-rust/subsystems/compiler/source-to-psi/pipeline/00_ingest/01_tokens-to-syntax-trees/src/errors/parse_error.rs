// Defines `ParseError` and converts it into a `diagnostics::Diagnostic` with
// optional file/line/column formatting.

use diagnostics::ParseRefusalKind;
use source_text::SourceSpan;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseError {
    pub kind: ParseRefusalKind,
    pub message: String,
    pub source_span: SourceSpan,
    pub(crate) location: Option<(std::path::PathBuf, source_text::SourcePosition)>, // Attached by the driver once source text and path are available.
}

impl ParseError {
    #[cold]
    #[inline(never)]
    pub(crate) fn with_kind(
        kind: ParseRefusalKind,
        message: impl Into<String>,
        source_span: SourceSpan,
    ) -> Self {
        Self {
            kind,
            message: message.into(),
            source_span,
            location: None,
        }
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn at_source_span(message: impl Into<String>, source_span: SourceSpan) -> Self {
        Self::with_kind(ParseRefusalKind::InvalidSyntax, message, source_span)
    }
}

impl ParseError {
    /// Formats the source location captured by the stage with its error message.
    pub fn with_location(
        mut self,
        path: std::path::PathBuf,
        position: source_text::SourcePosition,
    ) -> Self {
        self.location = Some((path, position));
        self
    }

    #[cold]
    #[inline(never)]
    pub fn into_diagnostic(self) -> diagnostics::Diagnostic {
        let diagnostic =
            match self.location {
                Some((path, position)) => diagnostics::Diagnostic::error(
                    diagnostics::located_message(&path, position, &self.message),
                ),
                None => diagnostics::Diagnostic::error(self.message),
            };
        diagnostic.with_refusal_kind(self.kind)
    }
}
