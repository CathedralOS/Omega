// Source-backed, owned, and bit-exact materialized representations of
// floating-point literal spellings with cross-owner equality and relocation.

use crate::{RetainedSource, SyntaxTextContext, SyntaxTextOwner};
use arena::Handle;
use source_text::SourceSpan;

#[derive(Clone, record_storage::Record)]
pub struct FloatSpelling {
    text: FloatSpellingText,
    source_span: SourceSpan,
}

// Retained text handles are page-independent; see `Identifier`.
impl crate::SyntaxRelocate for FloatSpelling {
    fn relocate(&mut self, relocation: &crate::PageRelocation) {
        crate::SyntaxRelocate::relocate(&mut self.source_span, relocation);
    }
}

#[derive(Clone, record_storage::Record)]
enum FloatSpellingText {
    Owned(Box<str>),                      // Generated or negated spelling stored inline.
    SourceBacked(Handle<RetainedSource>), // Zero-allocation slice into `SyntaxTextContext` using `source_span.span`.
    Materialized(numeric_literals::FloatLiteral), // Bit-exact float (preserving NaN payloads and format landing across negation).
}

impl FloatSpelling {
    pub fn new(text: impl Into<String>, source_span: SourceSpan) -> Self {
        Self {
            text: FloatSpellingText::Owned(text.into().into_boxed_str()),
            source_span,
        }
    }

    pub fn generated(text: impl Into<String>) -> Self {
        Self::new(text, SourceSpan::default())
    }

    pub fn materialized(value: numeric_literals::FloatLiteral, source_span: SourceSpan) -> Self {
        Self {
            text: FloatSpellingText::Materialized(value),
            source_span,
        }
    }

    pub fn literal(
        &self,
        context: &impl SyntaxTextContext,
    ) -> Option<numeric_literals::FloatLiteral> {
        match &self.text {
            FloatSpellingText::Materialized(value) => Some(value.clone()),
            FloatSpellingText::Owned(_) | FloatSpellingText::SourceBacked(_) => {
                numeric_literals::FloatLiteral::parse(self.as_str(context))
            }
        }
    }

    pub fn negated(&self, context: &impl SyntaxTextContext, source_span: SourceSpan) -> Self {
        match &self.text {
            FloatSpellingText::Materialized(literal) => {
                Self::materialized(literal.negated(), source_span)
            }
            FloatSpellingText::Owned(_) | FloatSpellingText::SourceBacked(_) => Self::new(
                numeric_literals::negated_float_spelling(self.as_str(context)),
                source_span,
            ),
        }
    }

    pub fn source_backed(source: Handle<RetainedSource>, source_span: SourceSpan) -> Self {
        Self {
            text: FloatSpellingText::SourceBacked(source),
            source_span,
        }
    }

    pub fn as_str<'text>(&'text self, context: &'text impl SyntaxTextContext) -> &'text str {
        match &self.text {
            FloatSpellingText::Owned(text) => text,
            FloatSpellingText::Materialized(value) => value.text(),
            FloatSpellingText::SourceBacked(source) => {
                let span = self.source_span.span;
                &context.source_text(*source)[span.start..span.end]
            }
        }
    }
}

impl crate::SyntaxEquivalent for FloatSpelling {
    fn same_syntax(&self, other: &Self, left: &SyntaxTextOwner, right: &SyntaxTextOwner) -> bool {
        match (&self.text, &other.text) {
            (FloatSpellingText::Materialized(l), FloatSpellingText::Materialized(r)) => l == r,
            // Materialized floats carry exact bit patterns (including NaN payloads), so
            // they never match an unmaterialized text spelling.
            (FloatSpellingText::Materialized(_), _) | (_, FloatSpellingText::Materialized(_)) => {
                false
            }
            // Same text owner, same source handle, and identical byte span guarantee equal slices.
            (FloatSpellingText::SourceBacked(ls), FloatSpellingText::SourceBacked(rs))
                if std::ptr::eq(left, right)
                    && ls == rs
                    && self.source_span.span == other.source_span.span =>
            {
                true
            }
            _ => self.as_str(left) == other.as_str(right),
        }
    }
}

impl From<&str> for FloatSpelling {
    fn from(text: &str) -> Self {
        Self::generated(text)
    }
}

impl From<String> for FloatSpelling {
    fn from(text: String) -> Self {
        Self::generated(text)
    }
}

impl std::fmt::Debug for FloatSpelling {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut value = formatter.debug_struct("FloatSpelling");
        match &self.text {
            FloatSpellingText::Owned(text) => {
                value.field("text", text);
            }
            FloatSpellingText::SourceBacked(source) => {
                value.field("source", source);
            }
            FloatSpellingText::Materialized(literal) => {
                value.field("materialized", literal);
            }
        }
        value.field("source_span", &self.source_span).finish()
    }
}

#[cfg(test)]
mod tests;
