// Source-backed, owned, and bit-exact materialized representations of
// floating-point literal spellings with cross-owner equality and relocation.

use crate::{RetainedSource, SyntaxTextContext, SyntaxTextOwner};
use arena::Handle;
use source_text::{SourceId, SourceSpan, Span};

#[derive(Clone)]
pub struct FloatSpelling {
    repr: FloatSpellingRepr,
}

#[derive(Clone)]
enum FloatSpellingRepr {
    /// Zero-allocation 24-byte source-backed representation for ordinary float literals.
    Compact {
        source_generation: u32,
        source_id: u32,
        start: u32,
        end: u32,
    },
    /// Cold shared representation for owned/negated spellings, materialized NaN/float
    /// payloads, or spans exceeding `u32::MAX`.
    Heap(std::sync::Arc<HeapFloatSpelling>),
}

#[derive(Clone)]
struct HeapFloatSpelling {
    text: FloatSpellingText,
    source_span: SourceSpan,
}

#[derive(Clone)]
enum FloatSpellingText {
    Owned(std::sync::Arc<str>),
    SourceBacked(Handle<RetainedSource>),
    Materialized(numeric_literals::FloatLiteral),
}

impl record_storage::Record for FloatSpelling {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            match &self.repr {
                FloatSpellingRepr::Compact {
                    source_generation, ..
                } => {
                    1u8.write(output)?;
                    Handle::<RetainedSource>::from_parts(1, *source_generation).write(output)?;
                }
                FloatSpellingRepr::Heap(heap) => match &heap.text {
                    FloatSpellingText::Owned(text) => {
                        0u8.write(output)?;
                        std::borrow::Cow::Borrowed(text.as_ref()).write(output)?;
                    }
                    FloatSpellingText::SourceBacked(source) => {
                        1u8.write(output)?;
                        source.write(output)?;
                    }
                    FloatSpellingText::Materialized(value) => {
                        2u8.write(output)?;
                        value.write(output)?;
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
                    let text = std::sync::Arc::<str>::from(String::read(input)?);
                    let source_span = SourceSpan::read(input)?;
                    Ok(Self {
                        repr: FloatSpellingRepr::Heap(std::sync::Arc::new(HeapFloatSpelling {
                            text: FloatSpellingText::Owned(text),
                            source_span,
                        })),
                    })
                }
                1 => {
                    let source = Handle::<RetainedSource>::read(input)?;
                    let source_span = SourceSpan::read(input)?;
                    Ok(Self::source_backed(source, source_span))
                }
                2 => {
                    let value = numeric_literals::FloatLiteral::read(input)?;
                    let source_span = SourceSpan::read(input)?;
                    Ok(Self::materialized(value, source_span))
                }
                _ => Err(input.error("invalid float spelling tag")),
            }
        })
    }
}

// Retained text handles are page-independent; see `Identifier`.
impl crate::SyntaxRelocate for FloatSpelling {
    fn relocate(&mut self, relocation: &crate::PageRelocation) {
        match &mut self.repr {
            FloatSpellingRepr::Compact {
                source_generation,
                source_id,
                start,
                end,
            } => {
                if *source_id as usize == relocation.from_source.0 {
                    if let Ok(next_source_id) = u32::try_from(relocation.source.0) {
                        *source_id = next_source_id;
                    } else {
                        let source = Handle::from_parts(1, *source_generation);
                        let source_span = SourceSpan::new(
                            relocation.source,
                            Span::new(*start as usize, *end as usize),
                        );
                        self.repr =
                            FloatSpellingRepr::Heap(std::sync::Arc::new(HeapFloatSpelling {
                                text: FloatSpellingText::SourceBacked(source),
                                source_span,
                            }));
                    }
                }
            }
            FloatSpellingRepr::Heap(heap) => {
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

impl FloatSpelling {
    #[inline]
    fn source_span(&self) -> SourceSpan {
        match &self.repr {
            FloatSpellingRepr::Compact {
                source_id,
                start,
                end,
                ..
            } => SourceSpan::new(
                SourceId(*source_id as usize),
                Span::new(*start as usize, *end as usize),
            ),
            FloatSpellingRepr::Heap(heap) => heap.source_span,
        }
    }

    pub fn new(text: impl Into<String>, source_span: SourceSpan) -> Self {
        Self {
            repr: FloatSpellingRepr::Heap(std::sync::Arc::new(HeapFloatSpelling {
                text: FloatSpellingText::Owned(std::sync::Arc::<str>::from(text.into())),
                source_span,
            })),
        }
    }

    pub fn generated(text: impl Into<String>) -> Self {
        Self::new(text, SourceSpan::default())
    }

    pub fn materialized(value: numeric_literals::FloatLiteral, source_span: SourceSpan) -> Self {
        Self {
            repr: FloatSpellingRepr::Heap(std::sync::Arc::new(HeapFloatSpelling {
                text: FloatSpellingText::Materialized(value),
                source_span,
            })),
        }
    }

    pub fn literal(
        &self,
        context: &impl SyntaxTextContext,
    ) -> Option<numeric_literals::FloatLiteral> {
        match &self.repr {
            FloatSpellingRepr::Heap(heap) => match &heap.text {
                FloatSpellingText::Materialized(value) => Some(value.clone()),
                FloatSpellingText::Owned(_) | FloatSpellingText::SourceBacked(_) => {
                    numeric_literals::FloatLiteral::parse(self.as_str(context))
                }
            },
            FloatSpellingRepr::Compact { .. } => {
                numeric_literals::FloatLiteral::parse(self.as_str(context))
            }
        }
    }

    pub fn negated(&self, context: &impl SyntaxTextContext, source_span: SourceSpan) -> Self {
        match &self.repr {
            FloatSpellingRepr::Heap(heap) => match &heap.text {
                FloatSpellingText::Materialized(literal) => {
                    Self::materialized(literal.negated(), source_span)
                }
                FloatSpellingText::Owned(_) | FloatSpellingText::SourceBacked(_) => Self::new(
                    numeric_literals::negated_float_spelling(self.as_str(context)),
                    source_span,
                ),
            },
            FloatSpellingRepr::Compact { .. } => Self::new(
                numeric_literals::negated_float_spelling(self.as_str(context)),
                source_span,
            ),
        }
    }

    #[inline]
    pub fn source_backed(source: Handle<RetainedSource>, source_span: SourceSpan) -> Self {
        if source.arena_index() == 1
            && source.generation() != 0
            && let (Ok(source_id), Ok(start), Ok(end)) = (
                u32::try_from(source_span.source_id.0),
                u32::try_from(source_span.span.start),
                u32::try_from(source_span.span.end),
            )
        {
            return Self {
                repr: FloatSpellingRepr::Compact {
                    source_generation: source.generation(),
                    source_id,
                    start,
                    end,
                },
            };
        }
        Self {
            repr: FloatSpellingRepr::Heap(std::sync::Arc::new(HeapFloatSpelling {
                text: FloatSpellingText::SourceBacked(source),
                source_span,
            })),
        }
    }

    pub fn as_str<'text>(&'text self, context: &'text impl SyntaxTextContext) -> &'text str {
        match &self.repr {
            FloatSpellingRepr::Compact {
                source_generation,
                start,
                end,
                ..
            } => {
                let source = Handle::from_parts(1, *source_generation);
                &context.source_text(source)[*start as usize..*end as usize]
            }
            FloatSpellingRepr::Heap(heap) => match &heap.text {
                FloatSpellingText::Owned(text) => text,
                FloatSpellingText::Materialized(value) => value.text(),
                FloatSpellingText::SourceBacked(source) => {
                    let span = heap.source_span.span;
                    &context.source_text(*source)[span.start..span.end]
                }
            },
        }
    }

    fn materialized_ref(&self) -> Option<&numeric_literals::FloatLiteral> {
        match &self.repr {
            FloatSpellingRepr::Heap(heap) => match &heap.text {
                FloatSpellingText::Materialized(value) => Some(value),
                FloatSpellingText::Owned(_) | FloatSpellingText::SourceBacked(_) => None,
            },
            FloatSpellingRepr::Compact { .. } => None,
        }
    }

    fn source_backed_handle(&self) -> Option<Handle<RetainedSource>> {
        match &self.repr {
            FloatSpellingRepr::Compact {
                source_generation, ..
            } => Some(Handle::from_parts(1, *source_generation)),
            FloatSpellingRepr::Heap(heap) => match heap.text {
                FloatSpellingText::SourceBacked(source) => Some(source),
                FloatSpellingText::Owned(_) | FloatSpellingText::Materialized(_) => None,
            },
        }
    }
}

impl crate::SyntaxEquivalent for FloatSpelling {
    fn same_syntax(&self, other: &Self, left: &SyntaxTextOwner, right: &SyntaxTextOwner) -> bool {
        match (self.materialized_ref(), other.materialized_ref()) {
            (Some(left), Some(right)) => return left == right,
            (Some(_), None) | (None, Some(_)) => return false,
            (None, None) => {}
        }
        if let (Some(ls), Some(rs)) = (self.source_backed_handle(), other.source_backed_handle())
            && std::ptr::eq(left, right)
            && ls == rs
            && self.source_span().span == other.source_span().span
        {
            return true;
        }
        self.as_str(left) == other.as_str(right)
    }
}

impl std::fmt::Debug for FloatSpelling {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut value = formatter.debug_struct("FloatSpelling");
        match &self.repr {
            FloatSpellingRepr::Compact {
                source_generation, ..
            } => {
                let source = Handle::<RetainedSource>::from_parts(1, *source_generation);
                value.field("source", &source);
            }
            FloatSpellingRepr::Heap(heap) => match &heap.text {
                FloatSpellingText::Owned(text) => {
                    value.field("text", text);
                }
                FloatSpellingText::SourceBacked(source) => {
                    value.field("source", source);
                }
                FloatSpellingText::Materialized(literal) => {
                    value.field("materialized", literal);
                }
            },
        }
        value.field("source_span", &self.source_span()).finish()
    }
}

#[cfg(test)]
mod tests;
