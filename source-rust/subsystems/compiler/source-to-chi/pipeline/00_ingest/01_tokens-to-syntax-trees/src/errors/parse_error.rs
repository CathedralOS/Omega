// Defines `ParseError` and converts it into a `diagnostics::Diagnostic` with
// optional file/line/column formatting.

use diagnostics::ParseRefusalKind;
use source_text::SourceSpan;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseError {
    pub kind: ParseRefusalKind,
    pub message: std::sync::Arc<str>,
    pub source_span: SourceSpan,
    pub(crate) location: Option<(std::sync::Arc<std::path::Path>, source_text::SourcePosition)>, // Attached by the driver once source text and path are available.
}

impl ParseError {
    #[cold]
    #[inline(never)]
    pub(crate) fn with_kind(
        kind: ParseRefusalKind,
        message: impl Into<std::sync::Arc<str>>,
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
    pub(crate) fn at_source_span(
        message: impl Into<std::sync::Arc<str>>,
        source_span: SourceSpan,
    ) -> Self {
        Self::with_kind(ParseRefusalKind::InvalidSyntax, message, source_span)
    }
}

impl ParseError {
    /// Formats the source location captured by the stage with its error message.
    pub fn with_location(
        mut self,
        path: impl Into<std::sync::Arc<std::path::Path>>,
        position: source_text::SourcePosition,
    ) -> Self {
        self.location = Some((path.into(), position));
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
                None => diagnostics::Diagnostic::error(self.message.as_ref()),
            };
        diagnostic.with_refusal_kind(self.kind)
    }
}

impl ParseError {
    pub(crate) fn dispatch_issue(issue: syntax_trees::dispatch::Violation) -> Self {
        Self::at_source_span(issue.to_string(), issue.span)
    }
}
