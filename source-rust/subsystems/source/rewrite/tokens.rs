// A rewrite needs random access to adjacent code tokens, skipping trivia.
// Keep a single index into the parser's packed stream. Text and spans are
// borrowed or decoded on demand, never copied into a second token buffer.
use source_syntax::Span;
use source_syntax::tokens::{TokenKind, TokenStream};

pub(super) struct CodeTokens<'source> {
    stream: TokenStream<'source>,
    positions: Vec<u32>,
}

#[derive(Clone, Copy)]
pub(super) struct CodeToken<'source> {
    pub(super) kind: TokenKind,
    pub(super) text: &'source str,
    pub(super) span: Span,
}

impl<'source> CodeTokens<'source> {
    pub(super) fn parse(source: &'source str) -> Result<Self, String> {
        let stream = source_syntax::parse_text(source)
            .map_err(|error| format!("cannot re-parse source for rewrite planning: {error:?}"))?
            .tokens;
        let count =
            u32::try_from(stream.len()).map_err(|_| "too many tokens for rewrite planning")?;
        let mut positions = Vec::with_capacity(stream.len());
        positions.extend((0..count).filter(|&index| !stream.is_trivia(index as usize)));
        Ok(Self { stream, positions })
    }

    pub(super) fn len(&self) -> usize {
        self.positions.len()
    }

    pub(super) fn lower_bound(&self, start: usize) -> usize {
        let starts = self.stream.starts();
        self.positions
            .partition_point(|&position| (starts[position as usize] as usize) < start)
    }

    pub(super) fn at(&self, index: usize) -> CodeToken<'_> {
        let position = self.positions[index] as usize;
        CodeToken {
            kind: self.stream.kind(position),
            text: self.stream.spelling(position),
            span: self.stream.span(position),
        }
    }

    pub(super) fn get(&self, index: usize) -> Option<CodeToken<'_>> {
        (index < self.len()).then(|| self.at(index))
    }
}
