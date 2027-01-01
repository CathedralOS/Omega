// Support module defining `Identifier`, source-backed path joining, and `JoinedSyntaxPath`.

use crate::text_owner::{RetainedSource, SyntaxTextContext};
use arena::Handle;
use source_text::{SourceId, SourceSpan, Span};
use std::fmt;

const MAX_INLINE_GENERATED_BYTES: usize = 22;
const MAX_INLINE_SPANNED_BYTES: usize = 10;

#[derive(Clone)]
pub struct Identifier {
    repr: IdentifierRepr,
}

#[derive(Clone)]
enum IdentifierRepr {
    /// Zero-allocation 24-byte fast path for source-backed and empty identifiers:
    /// `source_generation == 0` encodes `Missing` (`""`), while nonzero encodes
    /// `Handle::from_parts(1, source_generation)`.
    Compact {
        source_generation: u32,
        source_id: u32,
        start: u32,
        end: u32,
    },
    /// Zero-allocation 24-byte inline storage for synthesized identifiers with
    /// `SourceSpan::default()` up to 22 UTF-8 bytes (e.g. `"entry"`, `"*"`,
    /// `"__destructure"`, `"__pattern_subject#123"`).
    InlineGenerated {
        length: u8,
        bytes: [u8; MAX_INLINE_GENERATED_BYTES],
    },
    /// Zero-allocation 24-byte inline storage for short owned identifiers with an
    /// authored `u32`-representable span up to 10 UTF-8 bytes (e.g. `"self"`,
    /// `"$callable"`).
    InlineSpanned {
        length: u8,
        bytes: [u8; MAX_INLINE_SPANNED_BYTES],
        source_id: u32,
        start: u32,
        end: u32,
    },
    /// Cold shared representation for longer owned spellings or spans exceeding `u32::MAX`.
    Heap(std::sync::Arc<HeapIdentifier>),
}

#[derive(Clone)]
struct HeapIdentifier {
    text: HeapIdentifierText,
    source_span: SourceSpan,
}

#[derive(Clone)]
enum HeapIdentifierText {
    Missing,
    Owned(std::sync::Arc<str>),
    SourceBacked(Handle<RetainedSource>),
}

impl Default for Identifier {
    #[inline]
    fn default() -> Self {
        Self {
            repr: IdentifierRepr::Compact {
                source_generation: 0,
                source_id: 0,
                start: 0,
                end: 0,
            },
        }
    }
}

impl record_storage::Record for Identifier {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            match &self.repr {
                IdentifierRepr::Compact {
                    source_generation: 0,
                    ..
                } => {
                    0u8.write(output)?;
                }
                IdentifierRepr::Compact {
                    source_generation, ..
                } => {
                    2u8.write(output)?;
                    Handle::<RetainedSource>::from_parts(1, *source_generation).write(output)?;
                }
                IdentifierRepr::InlineGenerated { length, bytes } => {
                    1u8.write(output)?;
                    let text = std::str::from_utf8(&bytes[..usize::from(*length)])
                        .expect("inline identifier bytes are valid UTF-8");
                    std::borrow::Cow::Borrowed(text).write(output)?;
                }
                IdentifierRepr::InlineSpanned { length, bytes, .. } => {
                    1u8.write(output)?;
                    let text = std::str::from_utf8(&bytes[..usize::from(*length)])
                        .expect("inline identifier bytes are valid UTF-8");
                    std::borrow::Cow::Borrowed(text).write(output)?;
                }
                IdentifierRepr::Heap(heap) => match &heap.text {
                    HeapIdentifierText::Missing => {
                        0u8.write(output)?;
                    }
                    HeapIdentifierText::Owned(text) => {
                        1u8.write(output)?;
                        std::borrow::Cow::Borrowed(text.as_ref()).write(output)?;
                    }
                    HeapIdentifierText::SourceBacked(source) => {
                        2u8.write(output)?;
                        source.write(output)?;
                    }
                },
            }
            self.source_span().write(output)
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let tag = u8::read(input)?;
            match tag {
                0 => {
                    let source_span = SourceSpan::read(input)?;
                    Ok(Self::missing_with_span(source_span))
                }
                1 => {
                    let text = std::sync::Arc::<str>::from(String::read(input)?);
                    let source_span = SourceSpan::read(input)?;
                    Ok(Self::from_owned_arc(text, source_span))
                }
                2 => {
                    let source = Handle::<RetainedSource>::read(input)?;
                    let source_span = SourceSpan::read(input)?;
                    Ok(Self::source_backed(source, source_span))
                }
                _ => Err(input.error("invalid identifier text tag")),
            }
        })
    }
}

// :RetainedTextGeneration
// Retained text handles name process-wide text generations, not the
// syntax page, so only the identifier's source span moves.
impl crate::SyntaxRelocate for Identifier {
    #[inline(always)]
    fn relocate(&mut self, relocation: &crate::PageRelocation) {
        match &mut self.repr {
            IdentifierRepr::Compact { source_id, .. }
            | IdentifierRepr::InlineSpanned { source_id, .. } => {
                if *source_id as usize == relocation.from_source.0 {
                    if let Ok(next_source_id) = u32::try_from(relocation.source.0) {
                        *source_id = next_source_id;
                    } else {
                        self.relocate_overflow_to_heap(relocation.source);
                    }
                }
            }
            IdentifierRepr::InlineGenerated { length, bytes } => {
                if relocation.from_source.0 == 0 && relocation.source.0 != 0 {
                    let len = usize::from(*length);
                    if len <= MAX_INLINE_SPANNED_BYTES
                        && let Ok(next_source_id) = u32::try_from(relocation.source.0)
                    {
                        let mut spanned = [0u8; MAX_INLINE_SPANNED_BYTES];
                        spanned[..len].copy_from_slice(&bytes[..len]);
                        self.repr = IdentifierRepr::InlineSpanned {
                            length: *length,
                            bytes: spanned,
                            source_id: next_source_id,
                            start: 0,
                            end: 0,
                        };
                    } else {
                        self.relocate_overflow_to_heap(relocation.source);
                    }
                }
            }
            IdentifierRepr::Heap(heap) => {
                if heap.source_span.source_id == relocation.from_source {
                    crate::SyntaxRelocate::relocate(
                        &mut std::sync::Arc::make_mut(heap).source_span,
                        relocation,
                    );
                }
            }
        }
    }
}

impl Identifier {
    #[cold]
    #[inline(never)]
    fn relocate_overflow_to_heap(&mut self, next_source: SourceId) {
        let updated = SourceSpan::new(next_source, self.source_span().span);
        let text = match &self.repr {
            IdentifierRepr::Compact {
                source_generation: 0,
                ..
            } => HeapIdentifierText::Missing,
            IdentifierRepr::Compact {
                source_generation, ..
            } => HeapIdentifierText::SourceBacked(Handle::from_parts(1, *source_generation)),
            IdentifierRepr::InlineGenerated { length, bytes } => {
                let text = std::str::from_utf8(&bytes[..usize::from(*length)])
                    .expect("inline identifier bytes are valid UTF-8");
                HeapIdentifierText::Owned(std::sync::Arc::<str>::from(text))
            }
            IdentifierRepr::InlineSpanned { length, bytes, .. } => {
                let text = std::str::from_utf8(&bytes[..usize::from(*length)])
                    .expect("inline identifier bytes are valid UTF-8");
                HeapIdentifierText::Owned(std::sync::Arc::<str>::from(text))
            }
            IdentifierRepr::Heap(_) => unreachable!(),
        };
        self.repr = IdentifierRepr::Heap(std::sync::Arc::new(HeapIdentifier {
            text,
            source_span: updated,
        }));
    }

    #[inline]
    fn missing_with_span(source_span: SourceSpan) -> Self {
        if let (Ok(source_id), Ok(start), Ok(end)) = (
            u32::try_from(source_span.source_id.0),
            u32::try_from(source_span.span.start),
            u32::try_from(source_span.span.end),
        ) {
            Self {
                repr: IdentifierRepr::Compact {
                    source_generation: 0,
                    source_id,
                    start,
                    end,
                },
            }
        } else {
            Self::missing_heap(source_span)
        }
    }

    #[cold]
    #[inline(never)]
    fn missing_heap(source_span: SourceSpan) -> Self {
        Self {
            repr: IdentifierRepr::Heap(std::sync::Arc::new(HeapIdentifier {
                text: HeapIdentifierText::Missing,
                source_span,
            })),
        }
    }

    #[inline]
    fn from_owned_arc(text: std::sync::Arc<str>, source_span: SourceSpan) -> Self {
        let raw = text.as_bytes();
        if raw.is_empty() {
            return Self::missing_with_span(source_span);
        }
        if source_span == SourceSpan::default() && raw.len() <= MAX_INLINE_GENERATED_BYTES {
            let mut bytes = [0u8; MAX_INLINE_GENERATED_BYTES];
            bytes[..raw.len()].copy_from_slice(raw);
            return Self {
                repr: IdentifierRepr::InlineGenerated {
                    length: raw.len() as u8,
                    bytes,
                },
            };
        }
        if raw.len() <= MAX_INLINE_SPANNED_BYTES
            && let (Ok(source_id), Ok(start), Ok(end)) = (
                u32::try_from(source_span.source_id.0),
                u32::try_from(source_span.span.start),
                u32::try_from(source_span.span.end),
            )
        {
            let mut bytes = [0u8; MAX_INLINE_SPANNED_BYTES];
            bytes[..raw.len()].copy_from_slice(raw);
            return Self {
                repr: IdentifierRepr::InlineSpanned {
                    length: raw.len() as u8,
                    bytes,
                    source_id,
                    start,
                    end,
                },
            };
        }
        Self {
            repr: IdentifierRepr::Heap(std::sync::Arc::new(HeapIdentifier {
                text: HeapIdentifierText::Owned(text),
                source_span,
            })),
        }
    }

    #[inline]
    fn source_backed_handle(&self) -> Option<Handle<RetainedSource>> {
        match &self.repr {
            IdentifierRepr::Compact {
                source_generation, ..
            } if *source_generation != 0 => Some(Handle::from_parts(1, *source_generation)),
            IdentifierRepr::Compact { .. }
            | IdentifierRepr::InlineGenerated { .. }
            | IdentifierRepr::InlineSpanned { .. } => None,
            IdentifierRepr::Heap(heap) => match heap.text {
                HeapIdentifierText::SourceBacked(source) => Some(source),
                HeapIdentifierText::Missing | HeapIdentifierText::Owned(_) => None,
            },
        }
    }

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
        let mut location = first.source_span();
        debug_assert_eq!(location.source_id, last.source_span().source_id);
        location.span.end = last.source_span().span.end;

        // A path can skip trivia or type arguments. Only borrow its full span
        // when every gap is exactly the separator we would have written.
        if let Some(source) = first.source_backed_handle()
            && Self::matches_source_path(context.source_text(source), source, members)
        {
            return Self::source_backed(source, location);
        }
        Self::new(members.joined_path_in(context), location)
    }

    fn matches_source_path(text: &str, source: Handle<RetainedSource>, members: &[Self]) -> bool {
        let first_source_id = members[0].source_span().source_id;
        let mut previous_end = 0;
        for (index, member) in members.iter().enumerate() {
            let location = member.source_span();
            let span = location.span;
            let Some(handle) = member.source_backed_handle() else {
                return false;
            };
            if handle != source
                || location.source_id != first_source_id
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

    #[inline]
    pub fn new(text: impl AsRef<str>, source_span: SourceSpan) -> Self {
        Self::from_str_with_span(text.as_ref(), source_span)
    }

    #[inline]
    pub fn generated(text: impl AsRef<str>) -> Self {
        Self::from_str_generated(text.as_ref())
    }

    #[inline]
    fn from_str_generated(text: &str) -> Self {
        let raw = text.as_bytes();
        if raw.is_empty() {
            return Self::default();
        }
        if raw.len() <= MAX_INLINE_GENERATED_BYTES {
            let mut bytes = [0u8; MAX_INLINE_GENERATED_BYTES];
            bytes[..raw.len()].copy_from_slice(raw);
            return Self {
                repr: IdentifierRepr::InlineGenerated {
                    length: raw.len() as u8,
                    bytes,
                },
            };
        }
        Self::owned_heap(text, SourceSpan::default())
    }

    #[inline]
    fn from_str_with_span(text: &str, source_span: SourceSpan) -> Self {
        let raw = text.as_bytes();
        if raw.is_empty() {
            return Self::missing_with_span(source_span);
        }
        if source_span == SourceSpan::default() && raw.len() <= MAX_INLINE_GENERATED_BYTES {
            let mut bytes = [0u8; MAX_INLINE_GENERATED_BYTES];
            bytes[..raw.len()].copy_from_slice(raw);
            return Self {
                repr: IdentifierRepr::InlineGenerated {
                    length: raw.len() as u8,
                    bytes,
                },
            };
        }
        if raw.len() <= MAX_INLINE_SPANNED_BYTES
            && let (Ok(source_id), Ok(start), Ok(end)) = (
                u32::try_from(source_span.source_id.0),
                u32::try_from(source_span.span.start),
                u32::try_from(source_span.span.end),
            )
        {
            let mut bytes = [0u8; MAX_INLINE_SPANNED_BYTES];
            bytes[..raw.len()].copy_from_slice(raw);
            return Self {
                repr: IdentifierRepr::InlineSpanned {
                    length: raw.len() as u8,
                    bytes,
                    source_id,
                    start,
                    end,
                },
            };
        }
        Self::owned_heap(text, source_span)
    }

    #[cold]
    #[inline(never)]
    fn owned_heap(text: &str, source_span: SourceSpan) -> Self {
        Self {
            repr: IdentifierRepr::Heap(std::sync::Arc::new(HeapIdentifier {
                text: HeapIdentifierText::Owned(std::sync::Arc::<str>::from(text)),
                source_span,
            })),
        }
    }

    #[inline]
    pub fn source_backed(source: Handle<RetainedSource>, source_span: SourceSpan) -> Self {
        let source_id = source_span.source_id.0;
        let start = source_span.span.start;
        let end = source_span.span.end;
        if source.arena_index() == 1
            && source.generation() != 0
            && (source_id | start | end) <= u32::MAX as usize
        {
            return Self {
                repr: IdentifierRepr::Compact {
                    source_generation: source.generation(),
                    source_id: source_id as u32,
                    start: start as u32,
                    end: end as u32,
                },
            };
        }
        Self::source_backed_heap(source, source_span)
    }

    #[cold]
    #[inline(never)]
    fn source_backed_heap(source: Handle<RetainedSource>, source_span: SourceSpan) -> Self {
        Self {
            repr: IdentifierRepr::Heap(std::sync::Arc::new(HeapIdentifier {
                text: HeapIdentifierText::SourceBacked(source),
                source_span,
            })),
        }
    }

    #[inline]
    pub fn as_str<'text>(&'text self, context: &'text impl SyntaxTextContext) -> &'text str {
        match &self.repr {
            IdentifierRepr::Compact {
                source_generation: 0,
                ..
            } => "",
            IdentifierRepr::Compact {
                source_generation,
                start,
                end,
                ..
            } => {
                let source = Handle::from_parts(1, *source_generation);
                &context.source_text(source)[*start as usize..*end as usize]
            }
            IdentifierRepr::InlineGenerated { length, bytes } => {
                std::str::from_utf8(&bytes[..usize::from(*length)])
                    .expect("inline identifier bytes are valid UTF-8")
            }
            IdentifierRepr::InlineSpanned { length, bytes, .. } => {
                std::str::from_utf8(&bytes[..usize::from(*length)])
                    .expect("inline identifier bytes are valid UTF-8")
            }
            IdentifierRepr::Heap(heap) => match &heap.text {
                HeapIdentifierText::Missing => "",
                HeapIdentifierText::Owned(text) => text.as_ref(),
                HeapIdentifierText::SourceBacked(source) => {
                    let span = heap.source_span.span;
                    &context.source_text(*source)[span.start..span.end]
                }
            },
        }
    }

    #[inline]
    pub fn source_span(&self) -> SourceSpan {
        match &self.repr {
            IdentifierRepr::Compact {
                source_id,
                start,
                end,
                ..
            }
            | IdentifierRepr::InlineSpanned {
                source_id,
                start,
                end,
                ..
            } => SourceSpan::new(
                SourceId(*source_id as usize),
                Span::new(*start as usize, *end as usize),
            ),
            IdentifierRepr::InlineGenerated { .. } => SourceSpan::default(),
            IdentifierRepr::Heap(heap) => heap.source_span,
        }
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

    #[inline]
    pub fn is_source_backed(&self) -> bool {
        let span = self.source_span().span;
        span.start != span.end
    }

    pub fn into_string(self, context: &impl SyntaxTextContext) -> String {
        match self.repr {
            IdentifierRepr::Compact {
                source_generation: 0,
                ..
            } => String::new(),
            IdentifierRepr::Compact {
                source_generation,
                start,
                end,
                ..
            } => {
                let source = Handle::from_parts(1, source_generation);
                context.source_text(source)[start as usize..end as usize].to_owned()
            }
            IdentifierRepr::InlineGenerated { length, bytes } => {
                std::str::from_utf8(&bytes[..usize::from(length)])
                    .expect("inline identifier bytes are valid UTF-8")
                    .to_owned()
            }
            IdentifierRepr::InlineSpanned { length, bytes, .. } => {
                std::str::from_utf8(&bytes[..usize::from(length)])
                    .expect("inline identifier bytes are valid UTF-8")
                    .to_owned()
            }
            IdentifierRepr::Heap(heap) => match &heap.text {
                HeapIdentifierText::Missing => String::new(),
                HeapIdentifierText::Owned(text) => text.to_string(),
                HeapIdentifierText::SourceBacked(source) => {
                    let span = heap.source_span.span;
                    context.source_text(*source)[span.start..span.end].to_owned()
                }
            },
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
        match &self.repr {
            IdentifierRepr::Compact {
                source_generation: 0,
                ..
            } => {
                value.field("text", &"");
            }
            IdentifierRepr::Compact {
                source_generation, ..
            } => {
                let source = Handle::<RetainedSource>::from_parts(1, *source_generation);
                value.field("source", &source);
            }
            IdentifierRepr::InlineGenerated { length, bytes } => {
                let text = std::str::from_utf8(&bytes[..usize::from(*length)])
                    .expect("inline identifier bytes are valid UTF-8");
                value.field("text", &text);
            }
            IdentifierRepr::InlineSpanned { length, bytes, .. } => {
                let text = std::str::from_utf8(&bytes[..usize::from(*length)])
                    .expect("inline identifier bytes are valid UTF-8");
                value.field("text", &text);
            }
            IdentifierRepr::Heap(heap) => match &heap.text {
                HeapIdentifierText::Missing => {
                    value.field("text", &"");
                }
                HeapIdentifierText::Owned(text) => {
                    value.field("text", text);
                }
                HeapIdentifierText::SourceBacked(source) => {
                    value.field("source", source);
                }
            },
        }
        value.field("source_span", &self.source_span()).finish()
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
    use super::{Identifier, IdentifierRepr, JoinedSyntaxPath};
    use crate::text_owner::SyntaxTextOwner;
    use crate::{PageRelocation, SyntaxRelocate};
    use source_text::{SourceId, SourceSpan, Span};

    #[test]
    fn identifier_fits_in_24_bytes_and_inlines_common_synthesized_names() {
        assert_eq!(std::mem::size_of::<Identifier>(), 24);
        assert!(matches!(
            Identifier::generated("").repr,
            IdentifierRepr::Compact {
                source_generation: 0,
                ..
            }
        ));
        assert!(matches!(
            Identifier::generated("entry").repr,
            IdentifierRepr::InlineGenerated { length: 5, .. }
        ));
        assert!(matches!(
            Identifier::new("self", SourceSpan::new(SourceId(1), Span::new(4, 8))).repr,
            IdentifierRepr::InlineSpanned { length: 4, .. }
        ));
    }

    #[test]
    fn exact_paths_reuse_the_retained_source() {
        let mut owner = SyntaxTextOwner::default();
        let source = owner.retain(source_files::SlabStr::from("catalog::Batch::encode"));
        let members = [(0, 7), (9, 14), (16, 22)].map(|(start, end)| {
            Identifier::source_backed(source, SourceSpan::new(SourceId(1), Span::new(start, end)))
        });

        let single = Identifier::from_path(&owner, &members[..1]);
        assert_eq!(single.source_backed_handle(), Some(source));
        assert_eq!(single.as_str(&owner), "catalog");
        assert_eq!(single.source_span(), members[0].source_span());

        let mut joined = Identifier::from_path(&owner, &members);
        assert_eq!(joined.source_backed_handle(), Some(source));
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
        assert_eq!(joined.source_backed_handle(), Some(source));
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
        let source = owner.retain(source_files::SlabStr::from("root::one..two"));
        let other = owner.retain(source_files::SlabStr::from("root::two"));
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
