use std::fmt;
use std::ops::Deref;
use std::sync::Arc;

use source_text::SourceSpan;

#[derive(Clone, Default, Eq, record_storage::Record)]
pub struct DiagnosticName {
    text: DiagnosticNameText,
    source_span: SourceSpan,
}

#[derive(Clone, Default, PartialEq, Eq)]
enum DiagnosticNameText {
    #[default]
    Missing,
    Static(&'static str),
    Generated(Arc<str>),
}

impl record_storage::Record for DiagnosticNameText {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        match self {
            Self::Missing => 0u8.write(output),
            Self::Static(text) => {
                1u8.write(output)?;
                output.sequence(text.len())?;
                output.extend(text.as_bytes())
            }
            Self::Generated(text) => {
                2u8.write(output)?;
                text.write(output)
            }
        }
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        match u8::read(input)? {
            0 => Ok(Self::Missing),
            1 => {
                let text = String::read(input)?;
                if text.is_empty() {
                    Ok(Self::Missing)
                } else {
                    let layout = std::alloc::Layout::array::<u8>(text.len())
                        .ok()
                        .and_then(record_storage::shared_allocation_bytes)
                        .ok_or_else(|| input.error("shared text allocation layout overflow"))?;
                    input.allocate(layout)?;
                    Ok(Self::Generated(Arc::from(text)))
                }
            }
            2 => Ok(Self::Generated(Arc::<str>::read(input)?)),
            tag => Err(input.error(format!("invalid diagnostic name text tag {tag}"))),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SharedNameText<'a> {
    Missing,
    Static(&'static str),
    Shared(&'a Arc<str>),
}

impl DiagnosticName {
    pub fn new(text: impl Into<String>, source_span: SourceSpan) -> Self {
        let text = text.into();
        let text = if text.is_empty() {
            DiagnosticNameText::Missing
        } else {
            DiagnosticNameText::Generated(Arc::from(text))
        };
        Self { text, source_span }
    }

    pub fn from_str(text: &str, source_span: SourceSpan) -> Self {
        let text = if text.is_empty() {
            DiagnosticNameText::Missing
        } else {
            DiagnosticNameText::Generated(Arc::from(text))
        };
        Self { text, source_span }
    }

    pub fn generated(text: impl Into<String>) -> Self {
        Self::new(text, SourceSpan::default())
    }

    pub fn generated_static(text: &'static str) -> Self {
        let text = if text.is_empty() {
            DiagnosticNameText::Missing
        } else {
            DiagnosticNameText::Static(text)
        };
        Self {
            text,
            source_span: SourceSpan::default(),
        }
    }

    pub fn as_str(&self) -> &str {
        match &self.text {
            DiagnosticNameText::Missing => "",
            DiagnosticNameText::Static(text) => text,
            DiagnosticNameText::Generated(text) => text.as_ref(),
        }
    }

    pub fn shared_text(&self) -> SharedNameText<'_> {
        match &self.text {
            DiagnosticNameText::Missing => SharedNameText::Missing,
            DiagnosticNameText::Static(text) => SharedNameText::Static(text),
            DiagnosticNameText::Generated(text) => SharedNameText::Shared(text),
        }
    }

    pub fn source_span(&self) -> SourceSpan {
        self.source_span
    }

    pub fn is_self_receiver(&self) -> bool {
        language_core::is_self_receiver(self.as_str())
    }

    pub fn is_source_backed(&self) -> bool {
        self.source_span.span.start != self.source_span.span.end
    }
}

impl From<&str> for DiagnosticName {
    fn from(text: &str) -> Self {
        Self::from_str(text, SourceSpan::default())
    }
}

impl Deref for DiagnosticName {
    type Target = str;

    fn deref(&self) -> &Self::Target {
        self.as_str()
    }
}

impl fmt::Display for DiagnosticName {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(self.as_str())
    }
}

impl fmt::Debug for DiagnosticName {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), formatter)
    }
}

impl PartialEq for DiagnosticName {
    fn eq(&self, other: &Self) -> bool {
        let lhs = self.as_str();
        let rhs = other.as_str();
        (lhs.len() == rhs.len() && std::ptr::eq(lhs.as_ptr(), rhs.as_ptr())) || lhs == rhs
    }
}

impl PartialEq<&str> for DiagnosticName {
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == *other
    }
}

impl PartialEq<str> for DiagnosticName {
    fn eq(&self, other: &str) -> bool {
        self.as_str() == other
    }
}

impl PartialEq<DiagnosticName> for &str {
    fn eq(&self, other: &DiagnosticName) -> bool {
        *self == other.as_str()
    }
}

#[cfg(test)]
mod tests {
    use super::DiagnosticName;
    use source_text::{SourceSpan, Span};

    #[test]
    fn copied_names_own_spelling_and_preserve_provenance() {
        let mut spelling = String::from("naïve::name");
        let source_span = SourceSpan::new(Default::default(), Span::new(7, 19));
        let name = DiagnosticName::from_str(&spelling, source_span);
        let cloned = name.clone();
        assert_ne!(name.as_str().as_ptr(), spelling.as_ptr());
        assert_eq!(name.as_str().as_ptr(), cloned.as_str().as_ptr());
        spelling.clear();
        drop(spelling);

        assert_eq!(name.as_str(), "naïve::name");
        assert_eq!(name.source_span(), source_span);
        assert!(name.is_source_backed());
        assert_eq!(name, DiagnosticName::generated_static("naïve::name"));
        assert_eq!(name.to_string(), "naïve::name");
        assert_eq!(format!("{name:?}"), "\"naïve::name\"");
        assert_eq!(DiagnosticName::from(""), DiagnosticName::default());
    }

    #[test]
    fn record_round_trip_preserves_missing_static_and_generated_names() {
        let span = SourceSpan::new(Default::default(), Span::new(2, 9));
        let samples = [
            DiagnosticName::default(),
            DiagnosticName::generated_static(""),
            DiagnosticName::generated_static("static_name"),
            DiagnosticName::from_str("source_name", span),
            DiagnosticName::generated("generated_name"),
        ];
        for sample in samples {
            let encoded =
                record_storage::encode(&sample, record_storage::RecordLimits::default()).unwrap();
            let decoded: DiagnosticName =
                record_storage::decode(&encoded, record_storage::RecordLimits::default()).unwrap();
            assert_eq!(decoded, sample);
            assert_eq!(decoded.source_span(), sample.source_span());
        }
    }
}
