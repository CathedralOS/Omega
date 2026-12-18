// Support module defining `Identifier`, source-backed path joining, and `JoinedSyntaxPath`.

use crate::text_owner::{RetainedSource, SyntaxTextContext};
use arena::Handle;
use std::fmt;

use source_text::SourceSpan;

#[derive(Clone, Default, record_storage::Record)]
pub struct Identifier {
    text: IdentifierText,
    source_span: SourceSpan, // For `SourceBacked`, `span` slices directly into `RetainedSource::text`.
}

#[derive(Clone, Default, record_storage::Record)]
enum IdentifierText {
    #[default]
    Missing,
    Owned(Box<str>), // Synthesized or normalized spelling decoupled from raw source bytes.
    SourceBacked {
        source: Handle<RetainedSource>, // :RetainedTextGeneration
    },
}

// :RetainedTextGeneration
// Retained text handles name process-wide text generations, not the
// syntax page, so only the identifier's source span moves.
impl crate::SyntaxRelocate for Identifier {
    #[inline(always)]
    fn relocate(&mut self, relocation: &crate::PageRelocation) {
        crate::SyntaxRelocate::relocate(&mut self.source_span, relocation);
    }
}

impl Identifier {
    /// Validate the complete authored locator before interpreting its components.
    pub fn locator<'text>(
        &'text self,
        context: &'text impl SyntaxTextContext,
    ) -> Option<semantic_vocabulary::SourceLocator<'text>> {
        semantic_vocabulary::SourceLocator::parse(self.as_str(context))
    }

    /// Joins a nonempty path from one source, retaining its full authored span.
    pub fn from_path(context: &impl SyntaxTextContext, members: &[Self]) -> Self {
        let (first, last) = match members {
            [] => panic!("joined identifier path must contain a name"),
            [single] => return single.clone(),
            [first, .., last] => (first, last),
        };
        let mut location = first.source_span;
        debug_assert_eq!(location.source_id, last.source_span.source_id);
        location.span.end = last.source_span.span.end;

        // A path can skip trivia or type arguments. Only borrow its full span
        // when every gap is exactly the separator we would have written.
        if let IdentifierText::SourceBacked { source } = first.text
            && Self::matches_source_path(context.source_text(source), source, members)
        {
            return Self::source_backed(source, location);
        }
        Self::new(members.joined_path_in(context), location)
    }

    fn matches_source_path(text: &str, source: Handle<RetainedSource>, members: &[Self]) -> bool {
        let mut previous_end = 0;
        for (index, member) in members.iter().enumerate() {
            let location = member.source_span;
            let span = location.span;
            let IdentifierText::SourceBacked { source: handle } = member.text else {
                return false;
            };
            if handle != source
                || location.source_id != members[0].source_span.source_id
                || span.start >= span.end
                || text.get(span.start..span.end).is_none()
                || (index != 0 && text.get(previous_end..span.start) != Some("::"))
            {
                return false;
            }
            previous_end = span.end;
        }
        true
    }

    pub fn new(text: impl Into<String>, source_span: SourceSpan) -> Self {
        Self {
            text: IdentifierText::Owned(text.into().into_boxed_str()),
            source_span,
        }
    }

    pub fn generated(text: impl Into<String>) -> Self {
        Self {
            text: IdentifierText::Owned(text.into().into_boxed_str()),
            source_span: SourceSpan::default(),
        }
    }

    pub fn source_backed(source: Handle<RetainedSource>, source_span: SourceSpan) -> Self {
        Self {
            text: IdentifierText::SourceBacked { source },
            source_span,
        }
    }

    #[inline]
    pub fn as_str<'text>(&'text self, context: &'text impl SyntaxTextContext) -> &'text str {
        match &self.text {
            IdentifierText::Missing => "",
            IdentifierText::Owned(text) => text.as_ref(),
            IdentifierText::SourceBacked { source } => {
                let span = self.source_span.span;
                &context.source_text(*source)[span.start..span.end]
            }
        }
    }

    #[inline]
    pub fn source_span(&self) -> SourceSpan {
        self.source_span
    }

    /// A rewritten name can be longer than its authored spelling.
    /// Keep the suffix within the original source range.
    pub fn trailing_span(&self, byte_count: usize) -> SourceSpan {
        let mut location = self.source_span();
        if byte_count < location.span.len() {
            location.span.start = location.span.end - byte_count;
        }
        location
    }

    pub fn is_self_receiver(&self, context: &impl SyntaxTextContext) -> bool {
        language_core::is_self_receiver(self.as_str(context))
    }

    pub fn is_source_backed(&self) -> bool {
        self.source_span.span.start != self.source_span.span.end
    }

    pub fn into_string(self, context: &impl SyntaxTextContext) -> String {
        match self.text {
            IdentifierText::Missing => String::new(),
            IdentifierText::Owned(text) => text.into_string(),
            IdentifierText::SourceBacked { source } => {
                let span = self.source_span.span;
                context.source_text(source)[span.start..span.end].to_owned()
            }
        }
    }
}

impl From<&str> for Identifier {
    fn from(text: &str) -> Self {
        Self::generated(text)
    }
}

impl fmt::Debug for Identifier {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut value = formatter.debug_struct("Identifier");
        match &self.text {
            IdentifierText::Missing => {
                value.field("text", &"");
            }
            IdentifierText::Owned(text) => {
                value.field("text", text);
            }
            IdentifierText::SourceBacked { source } => {
                value.field("source", source);
            }
        }
        value.field("source_span", &self.source_span).finish()
    }
}

pub trait JoinedSyntaxPath {
    fn joined_path_in(&self, context: &impl SyntaxTextContext) -> String {
        self.joined_path_with_in(context, "::")
    }
    fn joined_path_with_in(&self, context: &impl SyntaxTextContext, separator: &str) -> String;
}
impl JoinedSyntaxPath for [Identifier] {
    fn joined_path_with_in(&self, context: &impl SyntaxTextContext, separator: &str) -> String {
        match self {
            [] => String::new(),
            [single] => single.as_str(context).to_owned(),
            _ => {
                let size = self
                    .iter()
                    .map(|name| name.as_str(context).len())
                    .sum::<usize>()
                    + separator.len().saturating_mul(self.len() - 1);
                let mut result = String::with_capacity(size);
                for (index, name) in self.iter().enumerate() {
                    if index != 0 {
                        result.push_str(separator);
                    }
                    result.push_str(name.as_str(context));
                }
                result
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Identifier, IdentifierText, JoinedSyntaxPath};
    use crate::text_owner::SyntaxTextOwner;
    use crate::{PageRelocation, SyntaxRelocate};
    use source_text::{SourceId, SourceSpan, Span};
    use std::sync::Arc;

    #[test]
    fn exact_paths_reuse_the_retained_source() {
        let mut owner = SyntaxTextOwner::default();
        let source = owner.retain(Arc::from("catalog::Batch::encode"));
        let members = [(0, 7), (9, 14), (16, 22)].map(|(start, end)| {
            Identifier::source_backed(source, SourceSpan::new(SourceId(1), Span::new(start, end)))
        });

        let single = Identifier::from_path(&owner, &members[..1]);
        assert!(matches!(single.text, IdentifierText::SourceBacked { .. }));
        assert_eq!(single.as_str(&owner), "catalog");
        assert_eq!(single.source_span(), members[0].source_span());

        let mut joined = Identifier::from_path(&owner, &members);
        assert!(matches!(joined.text, IdentifierText::SourceBacked { .. }));
        assert_eq!(joined.as_str(&owner), "catalog::Batch::encode");
        assert_eq!(joined.source_span().span, Span::new(0, 22));
        assert_eq!(joined.trailing_span("encode".len()).span, Span::new(16, 22));
        let suffix = Identifier::from_path(&owner, &members[1..]);
        assert!(std::ptr::eq(
            suffix.as_str(&owner),
            &joined.as_str(&owner)[9..]
        ));

        let empty: [Identifier; 0] = [];
        assert_eq!(empty.joined_path_with_in(&owner, "::"), "");
        assert_eq!(members[..1].joined_path_with_in(&owner, "."), "catalog");

        // A page and a retained text handle may have the same generation.
        joined.relocate(&PageRelocation {
            from_generation: source.generation(),
            generation: source.generation() + 1,
            from_source: SourceId(1),
            source: SourceId(9),
        });
        assert_eq!(
            joined.source_span(),
            SourceSpan::new(SourceId(9), Span::new(0, 22))
        );
        assert!(
            matches!(joined.text, IdentifierText::SourceBacked { source: retained } if retained == source)
        );
        assert_eq!(joined.as_str(&owner), "catalog::Batch::encode");
    }

    #[test]
    fn trailing_span_stays_within_the_authored_identifier() {
        let authored = SourceSpan::new(SourceId(1), Span::new(14, 18));
        let replacement = Identifier::new("Completed", authored);
        assert_eq!(replacement.trailing_span("Completed".len()), authored);
        assert_eq!(replacement.trailing_span(4), authored);
        assert_eq!(
            replacement.trailing_span(2),
            SourceSpan::new(SourceId(1), Span::new(16, 18))
        );
        assert_eq!(
            replacement.trailing_span(0),
            SourceSpan::new(SourceId(1), Span::new(18, 18))
        );

        let insertion = SourceSpan::new(SourceId(1), Span::new(14, 14));
        assert_eq!(
            Identifier::new("Done", insertion).trailing_span(4),
            insertion
        );
    }

    #[test]
    fn normalized_paths_keep_the_authored_span_without_borrowing_unrelated_bytes() {
        let mut owner = SyntaxTextOwner::default();
        let source = owner.retain(Arc::from("root::one..two"));
        let other = owner.retain(Arc::from("root::two"));
        let root = SourceSpan::new(SourceId(1), Span::new(0, 4));
        let leaf = SourceSpan::new(SourceId(1), Span::new(6, 9));
        let first = Identifier::source_backed(source, root);
        for member in [
            Identifier::source_backed(other, leaf),
            Identifier::new("two", leaf),
        ] {
            let joined = Identifier::from_path(&owner, &[first.clone(), member]);
            assert_eq!(joined.as_str(&owner), "root::two");
            assert_eq!(joined.source_span().span, Span::new(0, 9));
        }
        let members = [
            first,
            Identifier::source_backed(source, leaf),
            Identifier::source_backed(source, SourceSpan::new(SourceId(1), Span::new(11, 14))),
        ];
        let joined = Identifier::from_path(&owner, &members);
        assert_eq!(joined.as_str(&owner), "root::one::two");
        assert_eq!(joined.source_span().span, Span::new(0, 14));
    }
}
