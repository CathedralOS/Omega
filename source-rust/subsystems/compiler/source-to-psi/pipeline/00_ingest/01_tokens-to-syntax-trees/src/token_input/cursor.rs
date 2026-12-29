// Copyable, trivia-skipping token cursor (`Input`) and raw token iterator over a borrowed `TokenStream`.

use crate::errors::expected as diagnostics;
use crate::errors::parse_error::ParseError;
use crate::literals::numbers::{parse_integer_literal, validate_float_literal};
use crate::token_input::delimiters::{BraceRole, closing_angle, find_top_level_punctuation};
use arena::{Handle, HandleSpan};
use language_core::ReferenceAccess;
use numeric_literals::IntegerLiteral;
use source_text::{SourceId, SourceSpan, Span};
use syntax_trees::FloatSpelling;
use syntax_trees::identifier::Identifier;
use tokens::{CompactTokenKind, KeywordKind, PunctuationKind, TokenKind, TokenStream};

pub(crate) type ParseResult<'tokens, 'source, T> = Result<(T, Input<'tokens, 'source>), ParseError>;

pub(crate) const MAX_NESTING_DEPTH: u16 = 1024;
pub(crate) const MAX_CALL_DEPTH: u16 = 64;

pub(crate) enum FieldSite {
    Literal,
    Member,
}

/// Value view of a single token at `index` in a [`TokenStream`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct TokenView {
    pub(crate) index: u32, // Raw token index into `TokenStream`, including trivia.
    pub(crate) kind: TokenKind,
    pub(crate) span: Span, // Byte range in `TokenStream::source_text()`.
}

impl TokenView {
    #[inline(always)]
    pub(crate) fn punctuation(&self) -> Option<PunctuationKind> {
        self.kind.punctuation()
    }

    #[inline(always)]
    pub(crate) fn is_trivia(&self) -> bool {
        self.kind.is_trivia()
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Input<'tokens, 'source> {
    pub(crate) source_id: SourceId,
    start: u32, // Always points at a non-trivia token, or equals `end` when empty.
    end: u32, // Exclusive upper bound in `stream`; tightened by `slice_before` to bound sub-parses without reallocating.
    stream: &'tokens TokenStream<'source>,
    structure: &'tokens tokens::TokenStructure,
    pub(crate) file: Option<&'tokens crate::FileContext<'tokens>>, // Present for full-file parses so `|alias|::` qualifiers are recorded; `None` in standalone sub-parses.
    source_owner: Handle<syntax_trees::RetainedSource>, // Retained `Arc<str>` handle so parsed identifiers and floats outlive `TokenStream`.
    depth: u16,      // Current nesting depth; capped at `MAX_NESTING_DEPTH` by `deepen`.
    call_depth: u16, // Current Rust call-stack recursion depth; capped at `MAX_CALL_DEPTH` by `deepen_call`.
    /// Set while parsing a constant initializer or a constant integer
    /// expression. Those are folded before any operand is typed, so
    /// a suffixed policy operator rejects there at its own token.
    constant_position: bool,
    /// When set, already syntax-checked files skip `{ ... }` machine and
    /// trait-default bodies while retaining all top-level declaration headers.
    skip_bodies: bool,
}

impl<'tokens, 'source> Input<'tokens, 'source> {
    #[cfg(test)]
    pub(crate) fn new(
        source_id: SourceId,
        stream: &'tokens TokenStream<'source>,
        structure: &'tokens tokens::TokenStructure,
        syntax_trees: &mut syntax_trees::SyntaxTrees,
    ) -> Self {
        Self::with_shared_source(
            source_id,
            stream,
            stream.shared_source(),
            structure,
            syntax_trees,
        )
    }

    pub(crate) fn with_shared_source(
        source_id: SourceId,
        stream: &'tokens TokenStream<'source>,
        shared_source: tokens::SlabStr,
        structure: &'tokens tokens::TokenStructure,
        syntax_trees: &mut syntax_trees::SyntaxTrees,
    ) -> Self {
        let source_owner = syntax_trees.text.retain(shared_source);
        Self::with_source_owner(source_id, stream, structure, source_owner)
    }

    pub(crate) fn with_source_owner(
        source_id: SourceId,
        stream: &'tokens TokenStream<'source>,
        structure: &'tokens tokens::TokenStructure,
        source_owner: Handle<syntax_trees::RetainedSource>,
    ) -> Self {
        let end = stream.len() as u32;
        let start = if structure.compacted() {
            0
        } else {
            skip_trivia_compact(stream.kinds_raw(), 0, end)
        };
        Self {
            source_id,
            start,
            end,
            stream,
            structure,
            file: None,
            source_owner,
            depth: 0,
            call_depth: 0,
            constant_position: false,
            skip_bodies: false,
        }
    }

    #[inline(always)]
    pub(crate) fn with_skip_bodies(mut self, skip: bool) -> Self {
        self.skip_bodies = skip;
        self
    }

    #[inline(always)]
    pub(crate) fn skip_bodies(&self) -> bool {
        self.skip_bodies
    }

    #[inline(always)]
    fn skip_trivia(&self, index: u32, end: u32) -> u32 {
        if self.structure.compacted() {
            index
        } else {
            skip_trivia_compact(self.stream.kinds_raw(), index, end)
        }
    }

    #[inline(always)]
    fn token_byte_range(&self, token_index: usize) -> (usize, usize) {
        let starts = self.stream.starts();
        (
            starts[token_index] as usize,
            self.structure.token_end(starts, token_index),
        )
    }

    #[inline(always)]
    fn token_span(&self, token_index: usize) -> Span {
        let (start, end) = self.token_byte_range(token_index);
        Span::new(start, end)
    }

    #[inline(always)]
    fn token_spelling(&self, token_index: usize) -> &'tokens str {
        let (start, end) = self.token_byte_range(token_index);
        &self.stream.source_text()[start..end]
    }

    #[inline(always)]
    pub(crate) fn is_contiguous_at(&self, offset: usize) -> bool {
        if !self.structure.compacted() {
            return true;
        }
        let token_index = self.start as usize + offset;
        if token_index + 1 >= self.end as usize {
            return false;
        }
        self.structure.token_end(self.stream.starts(), token_index)
            == self.stream.starts()[token_index + 1] as usize
    }

    #[inline(always)]
    pub(crate) fn punctuation_at_contiguous(&self, offset: usize) -> Option<PunctuationKind> {
        if offset > 0 && !self.is_contiguous_at(offset - 1) {
            return None;
        }
        self.punctuation_at_raw(offset)
    }

    #[inline(always)]
    fn token_at(&self, index: u32) -> TokenView {
        let token_index = index as usize;
        TokenView {
            index,
            kind: self.stream.kind(token_index),
            span: self.token_span(token_index),
        }
    }

    #[inline(always)]
    pub(crate) fn is_empty(&self) -> bool {
        self.start >= self.end
    }

    #[inline(always)]
    pub(crate) fn len(&self) -> usize {
        (self.end - self.start) as usize
    }

    #[inline(always)]
    pub(crate) fn structural_events(
        self,
        skip: usize,
    ) -> impl Iterator<Item = (usize, u8, bool)> + 'tokens {
        let start = self.start as usize;
        let kinds = self.stream.kinds_raw();
        self.structure
            .events(start + skip, self.end as usize)
            .map(move |(position, opens)| (position - start, kinds[position], opens))
    }

    #[inline(always)]
    pub(crate) fn compact_kinds(&self) -> &[u8] {
        &self.stream.kinds_raw()[self.start as usize..self.end as usize]
    }

    #[inline(always)]
    pub(crate) fn first_compact_kind(&self) -> Option<CompactTokenKind> {
        (self.start < self.end).then(|| self.stream.compact_kind(self.start as usize))
    }

    #[inline(always)]
    pub(crate) fn first_spelling_str(&self) -> &'tokens str {
        debug_assert!(self.start < self.end);
        self.token_spelling(self.start as usize)
    }

    #[inline(always)]
    pub(crate) fn first_spelling_bytes(&self) -> Option<&'tokens [u8]> {
        if self.start >= self.end {
            return None;
        }
        Some(self.token_spelling(self.start as usize).as_bytes())
    }

    #[inline(always)]
    pub(crate) fn first_token(&self) -> Option<TokenView> {
        if self.start < self.end {
            Some(self.token_at(self.start))
        } else {
            None
        }
    }

    #[inline(always)]
    pub(crate) fn first_source_span(&self) -> Option<SourceSpan> {
        if self.start < self.end {
            Some(SourceSpan::new(
                self.source_id,
                self.token_span(self.start as usize),
            ))
        } else {
            None
        }
    }

    #[inline(always)]
    pub(crate) fn file_qualifiers(
        &self,
    ) -> Option<&'tokens super::file_qualifiers::FileQualifiers<'tokens>> {
        self.file.map(|file| &file.qualifiers)
    }

    #[inline(always)]
    fn advanced_range(&self, start: u32, end: u32) -> Self {
        Self {
            start: self.skip_trivia(start, end),
            end,
            ..*self
        }
    }

    #[inline(always)]
    pub(crate) fn restarted_after_first(self) -> Self {
        let next = self.start.saturating_add(1).min(self.end);
        Self {
            start: self.skip_trivia(next, self.end),
            ..self
        }
    }

    #[inline(always)]
    pub(crate) fn restarted_from(self, offset: usize) -> Self {
        let next = self.start.saturating_add(offset as u32).min(self.end);
        Self {
            start: self.skip_trivia(next, self.end),
            ..self
        }
    }

    #[inline(always)]
    pub(crate) fn slice_before(self, rest: Self) -> Self {
        debug_assert_eq!(self.source_id, rest.source_id);
        debug_assert!(rest.start >= self.start && rest.start <= self.end);
        Self {
            end: rest.start,
            ..self
        }
    }

    /// Raw prefixes count trivia and end at the next token's start.
    pub(crate) fn raw_prefix_span(self, count: usize) -> SourceSpan {
        assert!(count <= self.len());
        SourceSpan::new(
            self.source_id,
            self.raw_span_before(self.start + count as u32),
        )
    }

    pub(crate) fn raw_prefix_text(self, count: usize) -> &'tokens str {
        let span = self.raw_prefix_span(count).span;
        &self.stream.source_text()[span.start..span.end]
    }

    #[inline(always)]
    pub(crate) fn after_raw_prefix(self, count: usize) -> Self {
        debug_assert!(count <= self.len());
        self.advanced_range(self.start + count as u32, self.end)
    }

    #[inline(always)]
    pub(crate) fn with_start_and_state(
        self,
        start: u32,
        depth: u16,
        constant_position: bool,
    ) -> Self {
        debug_assert!(start <= self.end);
        Self {
            start,
            depth,
            constant_position,
            ..self
        }
    }

    fn raw_span_before(self, end: u32) -> Span {
        debug_assert!(end >= self.start && end <= self.end);
        let starts = self.stream.starts();
        let byte_start = starts[self.start as usize] as usize;
        let byte_end = if self.structure.compacted() {
            if end == self.start {
                byte_start
            } else {
                self.structure.token_end(starts, end as usize - 1)
            }
        } else {
            starts[end as usize] as usize
        };
        Span::new(byte_start, byte_end)
    }

    /// Cast labels include all consumed trivia up to the next grammar token.
    pub(crate) fn cast_label_until(self, rest: Self) -> Identifier {
        debug_assert_eq!(self.source_id, rest.source_id);
        let starts = self.stream.starts();
        let byte_start = starts[self.start as usize] as usize;
        let byte_end = starts[rest.start as usize] as usize;
        self.identifier_at(SourceSpan::new(
            self.source_id,
            Span::new(byte_start, byte_end),
        ))
    }

    #[inline(always)]
    pub(crate) fn iter_tokens(&self) -> TokenIter<'tokens, 'source> {
        TokenIter {
            stream: self.stream,
            structure: self.structure,
            index: self.start,
            end: self.end,
        }
    }

    #[inline(always)]
    pub(crate) fn spelling(&self, token: TokenView) -> &'tokens str {
        &self.stream.source_text()[token.span.start..token.span.end]
    }

    // The cursor starts on a grammar token. Trivia may separate every later pair.
    #[inline]
    fn peek_semantic_index(&self, lookahead_offset: usize) -> Option<u32> {
        if self.structure.compacted() {
            let token_index = self.start.checked_add(lookahead_offset as u32)?;
            return (token_index < self.end).then_some(token_index);
        }
        let mut token_index = self.start;
        if token_index >= self.end {
            return None;
        }
        let kinds = self.stream.kinds_raw();
        for _ in 0..lookahead_offset {
            token_index = skip_trivia_compact(kinds, token_index + 1, self.end);
            if token_index >= self.end {
                return None;
            }
        }
        Some(token_index)
    }

    #[inline(always)]
    pub(crate) fn depth(&self) -> u16 {
        self.depth
    }

    #[cold]
    #[inline(never)]
    fn nesting_depth_error(&self) -> ParseError {
        self.error_here(format!(
            "expression or type nesting is too deep (exceeds the maximum of {MAX_NESTING_DEPTH} levels)"
        ))
    }

    #[inline(always)]
    pub(crate) fn deepen(self) -> Result<Self, ParseError> {
        if self.depth >= MAX_NESTING_DEPTH {
            return Err(self.nesting_depth_error());
        }
        Ok(self.with_depth(self.depth + 1))
    }

    #[inline(always)]
    pub(crate) fn with_depth(self, depth: u16) -> Self {
        Self { depth, ..self }
    }

    #[inline(always)]
    pub(crate) fn call_depth(&self) -> u16 {
        self.call_depth
    }

    #[cold]
    #[inline(never)]
    fn call_depth_error(&self) -> ParseError {
        self.error_here(format!(
            "syntax nesting is too deep (exceeds the maximum of {MAX_CALL_DEPTH} call-stack levels)"
        ))
    }

    #[inline(always)]
    pub(crate) fn deepen_call(self) -> Result<Self, ParseError> {
        if self.call_depth >= MAX_CALL_DEPTH {
            return Err(self.call_depth_error());
        }
        Ok(self.with_call_depth(self.call_depth + 1))
    }

    #[inline(always)]
    pub(crate) fn with_call_depth(self, call_depth: u16) -> Self {
        Self { call_depth, ..self }
    }

    #[inline(always)]
    pub(crate) fn constant_position(&self) -> bool {
        self.constant_position
    }

    #[inline(always)]
    pub(crate) fn with_constant_position(self, constant_position: bool) -> Self {
        Self {
            constant_position,
            ..self
        }
    }

    #[inline(always)]
    pub(crate) fn source_span(&self, token: TokenView) -> SourceSpan {
        SourceSpan::new(self.source_id, token.span)
    }

    #[inline(always)]
    pub(crate) fn current_source_span(&self) -> SourceSpan {
        self.first_source_span()
            .expect("a current source span requires one semantic token")
    }

    pub(crate) fn name_until(self, rest: Self) -> Identifier {
        self.identifier_at(self.source_span_until(rest))
    }

    pub(crate) fn identifier_at(self, location: SourceSpan) -> Identifier {
        debug_assert_eq!(location.source_id, self.source_id);
        Identifier::source_backed(self.source_owner, location)
    }

    /// A parsed path needs a normalized spelling only when trivia separates
    /// its tokens. The caller knows the byte count from consuming the members.
    pub(crate) fn path_name_until(self, rest: Self, spelling_length: usize) -> Identifier {
        let location = self.source_span_until(rest);
        if location.span.len() == spelling_length {
            return Identifier::source_backed(self.source_owner, location);
        }

        let mut spelling = String::with_capacity(spelling_length);
        for token in self.slice_before(rest).iter_tokens() {
            if !token.is_trivia() {
                spelling.push_str(self.spelling(token));
            }
        }
        debug_assert_eq!(spelling.len(), spelling_length);
        Identifier::new(spelling, location)
    }

    /// Absolute position in this token stream, including trivia.
    #[inline(always)]
    pub(crate) fn token_position(&self) -> u32 {
        self.start
    }

    #[inline(always)]
    pub(crate) fn token_source_span(&self, token_index: u32) -> SourceSpan {
        SourceSpan::new(self.source_id, self.token_span(token_index as usize))
    }

    pub(crate) fn source_span_from_token(self, start: u32) -> SourceSpan {
        Self { start, ..self }.source_span_until(self)
    }

    pub(crate) fn source_span_until(self, rest: Self) -> SourceSpan {
        debug_assert_eq!(self.source_id, rest.source_id);
        debug_assert!(
            rest.start >= self.start && rest.start <= self.end,
            "the remaining parser cursor must descend from the starting cursor"
        );
        if self.structure.compacted() {
            assert!(
                self.start < rest.start,
                "a consumed source span requires one semantic token"
            );
            let span_start = self.stream.starts()[self.start as usize] as usize;
            let span_end = self
                .structure
                .token_end(self.stream.starts(), rest.start as usize - 1);
            return SourceSpan::new(self.source_id, Span::new(span_start, span_end));
        }
        let kinds = self.stream.kinds_raw();
        let first_token = skip_trivia_compact(kinds, self.start, rest.start);
        assert!(
            first_token < rest.start,
            "a consumed source span requires one semantic token"
        );
        // `advanced_range` skips trivia eagerly, so `rest.start` sits past any
        // comments or whitespace after the last consumed token; walk back to trim them.
        let mut semantic_end = rest.start;
        while semantic_end - 1 > first_token
            && CompactTokenKind(kinds[semantic_end as usize - 1]).is_trivia()
        {
            semantic_end -= 1;
        }
        let starts = self.stream.starts();
        let span_start = starts[first_token as usize] as usize;
        let span_end = starts[semantic_end as usize] as usize;
        SourceSpan::new(self.source_id, Span::new(span_start, span_end))
    }

    /// Where a source ends. An error about a token the source never
    /// supplied points here instead of at the first byte of the file.
    pub(crate) fn end_of_source_span(&self) -> SourceSpan {
        let end = self.stream.source_text().len();
        SourceSpan::new(self.source_id, Span::new(end, end))
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn error_here(&self, message: impl Into<std::sync::Arc<str>>) -> ParseError {
        let kind = if self.is_empty() {
            crate::ParseRefusalKind::UnexpectedEnd
        } else {
            crate::ParseRefusalKind::InvalidSyntax
        };
        self.error_here_with_kind(kind, message)
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn error_here_with_kind(
        &self,
        kind: crate::ParseRefusalKind,
        message: impl Into<std::sync::Arc<str>>,
    ) -> ParseError {
        let source_span = self
            .first_source_span()
            .unwrap_or_else(|| self.end_of_source_span());
        ParseError::with_kind(kind, message, source_span)
    }

    #[inline(always)]
    pub(crate) fn expect_token(self) -> Result<(TokenView, Self), ParseError> {
        if self.start < self.end {
            let token = self.token_at(self.start);
            let rest = self.advanced_range(self.start + 1, self.end);
            Ok((token, rest))
        } else {
            Err(diagnostics::unexpected_eof(self, "token"))
        }
    }

    // Kept out-of-line so `take_keyword` and `take_punctuation` stay small on their hot paths.
    #[cold]
    #[inline(never)]
    fn expected_label(self, label: &str) -> ParseError {
        let token = self.token_at(self.start);
        diagnostics::expected(self, token, format!("`{label}`"))
    }

    #[inline(always)]
    pub(crate) fn take_keyword(
        self,
        keyword: KeywordKind,
        label: &str,
    ) -> Result<Self, ParseError> {
        if self.start >= self.end {
            return Err(diagnostics::unexpected_eof(self, "token"));
        }
        if self.stream.kinds_raw()[self.start as usize] == CompactTokenKind::encode_keyword(keyword)
        {
            Ok(self.advanced_range(self.start + 1, self.end))
        } else {
            Err(self.expected_label(label))
        }
    }

    #[inline(always)]
    pub(crate) fn take_punctuation(
        self,
        punctuation: PunctuationKind,
        label: &str,
    ) -> Result<Self, ParseError> {
        if self.start >= self.end {
            return Err(diagnostics::unexpected_eof(self, "token"));
        }
        if self.stream.kinds_raw()[self.start as usize]
            == CompactTokenKind::encode_punctuation(punctuation)
        {
            Ok(self.advanced_range(self.start + 1, self.end))
        } else {
            Err(self.expected_label(label))
        }
    }

    #[inline(always)]
    pub(crate) fn take_comma(self) -> Result<Option<Self>, ParseError> {
        if self.at_punctuation(PunctuationKind::Comma) {
            self.take_punctuation(PunctuationKind::Comma, ",").map(Some)
        } else {
            Ok(None)
        }
    }

    /// Separates consecutive match or transition arms and leaves the closing
    /// brace for the enclosing dispatch, with or without a trailing comma.
    pub(crate) fn after_dispatch_arm(self) -> Result<Self, ParseError> {
        if self.at_punctuation(PunctuationKind::RightBrace) {
            return Ok(self);
        }
        let Some(next) = self.take_comma()? else {
            return Err(self.error_here_with_kind(
                crate::ParseRefusalKind::MissingArmComma,
                "expected `,` between arms or `}` after the final arm",
            ));
        };
        if next.at_punctuation(PunctuationKind::Comma) {
            return Err(next.error_here_with_kind(
                crate::ParseRefusalKind::UnexpectedToken,
                "expected an arm or `}` after `,`",
            ));
        }
        Ok(next)
    }

    pub(crate) fn leading_paren_group_has_top_level_comma(&self) -> bool {
        crate::token_input::delimiters::leading_paren_group_has_top_level_comma(*self)
    }

    #[cold]
    #[inline(never)]
    fn expected_contextual_error(&self, name: &str) -> ParseError {
        if self.start >= self.end {
            return diagnostics::unexpected_eof(*self, "token");
        }
        let token = self.token_at(self.start);
        diagnostics::expected(*self, token, format!("`{name}`"))
    }

    #[inline]
    pub(crate) fn take_contextual(self, name: &str) -> Result<Self, ParseError> {
        if self.start < self.end {
            let token_index = self.start as usize;
            let (byte_start, byte_end) = self.token_byte_range(token_index);
            if byte_end - byte_start == name.len()
                && self
                    .stream
                    .compact_kind(token_index)
                    .is_identifier_or_keyword()
                && &self.stream.source_text()[byte_start..byte_end] == name
            {
                return Ok(self.advanced_range(self.start + 1, self.end));
            }
        }
        Err(self.expected_contextual_error(name))
    }

    #[inline(always)]
    pub(crate) fn take_identifier(self) -> Result<(Identifier, Self), ParseError> {
        if self.start >= self.end {
            return Err(diagnostics::unexpected_eof(self, "token"));
        }
        if self
            .stream
            .compact_kind(self.start as usize)
            .is_identifier_for_parser()
        {
            let span = SourceSpan::new(self.source_id, self.token_span(self.start as usize));
            let rest = self.advanced_range(self.start + 1, self.end);
            Ok((Identifier::source_backed(self.source_owner, span), rest))
        } else {
            let token = self.token_at(self.start);
            Err(diagnostics::expected(self, token, "identifier"))
        }
    }

    /// The `..` that ends a data pattern, kept as the two bytes it spans so
    /// later stages can point at it.
    pub(crate) fn take_rest_marker(self) -> Result<(Identifier, Self), ParseError> {
        if self.start >= self.end {
            return Err(diagnostics::unexpected_eof(self, "token"));
        }
        if self.stream.kinds_raw()[self.start as usize]
            == CompactTokenKind::encode_punctuation(PunctuationKind::DotDot)
        {
            let span = SourceSpan::new(self.source_id, self.token_span(self.start as usize));
            let rest = self.advanced_range(self.start + 1, self.end);
            Ok((Identifier::source_backed(self.source_owner, span), rest))
        } else {
            let token = self.token_at(self.start);
            Err(diagnostics::expected(self, token, "`..`"))
        }
    }

    pub(crate) fn take_optional_label(self) -> Result<(Option<Identifier>, Self), ParseError> {
        if let Ok((binding, after_binding)) = self.take_identifier()
            && after_binding.at_punctuation(PunctuationKind::Colon)
        {
            Ok((
                Some(binding),
                after_binding.take_punctuation(PunctuationKind::Colon, ":")?,
            ))
        } else {
            Ok((None, self))
        }
    }

    #[inline]
    pub(crate) fn take_integer_literal(self) -> Result<(IntegerLiteral, Self), ParseError> {
        self.take_parsed_integer("integer literal")
    }

    #[inline]
    fn take_parsed_integer(self, expected: &str) -> Result<(IntegerLiteral, Self), ParseError> {
        let literal = self.current_integer(expected)?;
        Ok((literal, self.advanced_range(self.start + 1, self.end)))
    }

    /// Decode without advancing when the caller already located the next token.
    #[inline]
    pub(crate) fn current_integer(self, expected: &str) -> Result<IntegerLiteral, ParseError> {
        if self.start >= self.end {
            return Err(diagnostics::unexpected_eof(self, "token"));
        }
        let Some(integer_kind) = self
            .stream
            .compact_kind(self.start as usize)
            .decode_integer_literal_kind()
        else {
            let token = self.token_at(self.start);
            return Err(diagnostics::expected(self, token, expected));
        };
        let integer_spelling = self.token_spelling(self.start as usize);
        parse_integer_literal(integer_spelling, integer_kind).map_err(|message| {
            ParseError::with_kind(
                crate::ParseRefusalKind::InvalidIntegerLiteral,
                message,
                SourceSpan::new(self.source_id, self.token_span(self.start as usize)),
            )
        })
    }

    pub(crate) fn take_integer(self) -> Result<(i64, Self), ParseError> {
        let (literal, rest) = self.take_parsed_integer("integer literal")?;
        let value = literal.value_i64().ok_or_else(|| {
            ParseError::with_kind(
                crate::ParseRefusalKind::InvalidIntegerLiteral,
                "integer literal exceeds i64; this position needs a parse-time number",
                self.current_source_span(),
            )
        })?;
        Ok((value, rest))
    }

    pub(crate) fn take_identity(self) -> Result<(u64, Self), ParseError> {
        let (literal, rest) = self.take_parsed_integer("stable identity")?;
        let value = literal.value_u64().ok_or_else(|| {
            ParseError::with_kind(
                crate::ParseRefusalKind::InvalidIntegerLiteral,
                "stable identity must be a nonnegative u64 value",
                self.current_source_span(),
            )
        })?;
        Ok((value, rest))
    }

    /// Text consumers finish before the token stream is recycled. Borrow its
    /// decoded bytes and reserve shared ownership for escaping byte literals.
    pub(crate) fn take_string(self) -> Result<(&'tokens str, Self), ParseError> {
        if self.is_empty() {
            return Err(diagnostics::unexpected_eof(self, "token"));
        }
        if let Some(bytes) = self.stream.literal_slice(self.start as usize) {
            let value = std::str::from_utf8(bytes).map_err(|_| {
                ParseError::with_kind(
                    crate::ParseRefusalKind::RawByteStringNotAllowed,
                    "raw byte string literal requires the terminal byte-sequence lowering path",
                    self.current_source_span(),
                )
            })?;
            Ok((value, self.advanced_range(self.start + 1, self.end)))
        } else {
            let token = self.token_at(self.start);
            Err(diagnostics::expected(self, token, "string literal"))
        }
    }

    pub(crate) fn take_string_bytes(self) -> Result<(source_text::SourceBytes, Self), ParseError> {
        if self.is_empty() {
            return Err(diagnostics::unexpected_eof(self, "token"));
        }
        if let Some(bytes) = self.stream.literal_bytes(self.start as usize) {
            Ok((bytes, self.advanced_range(self.start + 1, self.end)))
        } else {
            let token = self.token_at(self.start);
            Err(diagnostics::expected(self, token, "string literal"))
        }
    }

    pub(crate) fn take_float_text(self) -> Result<(FloatSpelling, Self), ParseError> {
        if self.start >= self.end {
            return Err(diagnostics::unexpected_eof(self, "token"));
        }
        if let Some(float_kind) = self
            .stream
            .compact_kind(self.start as usize)
            .decode_float_literal_kind()
        {
            let float_source_span =
                SourceSpan::new(self.source_id, self.token_span(self.start as usize));
            validate_float_literal(self.token_spelling(self.start as usize), float_kind).map_err(
                |message| {
                    ParseError::with_kind(
                        crate::ParseRefusalKind::InvalidFloatLiteral,
                        message,
                        float_source_span,
                    )
                },
            )?;
            Ok((
                FloatSpelling::source_backed(self.source_owner, float_source_span),
                self.advanced_range(self.start + 1, self.end),
            ))
        } else {
            let token = self.token_at(self.start);
            Err(diagnostics::expected(self, token, "float literal"))
        }
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn expected_one_of_here(self, expected: &[&str]) -> ParseError {
        diagnostics::expected_one_of_here(self, expected)
    }

    #[inline(always)]
    pub(crate) fn at_keyword(&self, keyword: KeywordKind) -> bool {
        self.start < self.end
            && self.stream.kinds_raw()[self.start as usize]
                == CompactTokenKind::encode_keyword(keyword)
    }

    #[inline(always)]
    pub(crate) fn at_boolean_literal(&self) -> bool {
        self.at_keyword(KeywordKind::True) || self.at_keyword(KeywordKind::False)
    }

    #[inline(always)]
    pub(crate) fn at_punctuation(&self, punctuation: PunctuationKind) -> bool {
        self.start < self.end
            && self.stream.kinds_raw()[self.start as usize]
                == CompactTokenKind::encode_punctuation(punctuation)
    }

    #[inline(always)]
    pub(crate) fn at_identifier(&self) -> bool {
        self.start < self.end
            && self.stream.kinds_raw()[self.start as usize] == CompactTokenKind::IDENTIFIER
    }

    #[inline(always)]
    pub(crate) fn at_numeric(&self) -> bool {
        self.start < self.end && self.stream.compact_kind(self.start as usize).is_numeric()
    }

    pub(crate) fn at_expression_arguments(&self) -> bool {
        if !self.at_punctuation(PunctuationKind::ColonColon) {
            return false;
        }
        let Some(next) = self.peek_semantic_index(1) else {
            return false;
        };
        self.stream.kinds_raw()[next as usize]
            == CompactTokenKind::encode_punctuation(PunctuationKind::Less)
    }

    /// The cursor after the `>` that closes the static argument list opened
    /// by the `<` here, found without parsing the list. A parser that tries
    /// a list and rewinds when no `(` or `::member` follows re-reads every
    /// nested list on each attempt, which is exponential in the nesting; a
    /// caller asks this first and parses only a list whose end has the
    /// expected follower.
    pub(crate) fn after_static_argument_list(&self) -> Option<Self> {
        let closing = closing_angle(*self, BraceRole::OperandGroup)?;
        Some(self.after_raw_prefix(closing + 1))
    }

    /// A file qualifier can only begin a name. The lexer keeps `||` and
    /// `+|` as compound tokens before the parser sees this prefix.
    pub(crate) fn at_path_head(&self) -> bool {
        self.at_name_like() || self.at_punctuation(PunctuationKind::Pipe)
    }

    pub(crate) fn take_path_head(self) -> Result<(Identifier, Self), ParseError> {
        if !self.at_punctuation(PunctuationKind::Pipe) {
            return self.take_identifier();
        }
        let (head, _, rest) = self.take_file_qualified_head()?;
        Ok((head, rest))
    }

    /// A field qualifier has one head. Only a member access can leave
    /// `::<...>` for a following call. Commit a file use after the field
    /// name succeeds, since malformed qualifiers can be speculative.
    #[inline]
    pub(crate) fn take_field_name(
        self,
        site: FieldSite,
    ) -> Result<(Option<Identifier>, Identifier, Self), ParseError> {
        const COLON_COLON: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::ColonColon);
        // Fast path for plain unqualified field/member names (`foo.bar`, `Foo { x: 1 }`).
        if self.start < self.end
            && self
                .stream
                .compact_kind(self.start as usize)
                .is_identifier_for_parser()
        {
            let span = SourceSpan::new(self.source_id, self.token_span(self.start as usize));
            let after_head = self.advanced_range(self.start + 1, self.end);
            if after_head.first_compact_kind().map(|kind| kind.0) != Some(COLON_COLON) {
                return Ok((
                    None,
                    Identifier::source_backed(self.source_owner, span),
                    after_head,
                ));
            }
        }
        self.take_field_name_slow(site)
    }

    #[cold]
    #[inline(never)]
    fn take_field_name_slow(
        self,
        site: FieldSite,
    ) -> Result<(Option<Identifier>, Identifier, Self), ParseError> {
        let invalid_head = || diagnostics::expected(self, self.token_at(self.start), "identifier");
        let (alias, declaration) = self
            .take_optional_file_qualifier()
            .map_err(|_| invalid_head())?;
        let (head, after_head) = match alias {
            Some(_) => declaration.take_identifier().map_err(|_| invalid_head())?,
            None => declaration.take_identifier()?,
        };
        let qualified = match site {
            FieldSite::Literal => after_head.at_punctuation(PunctuationKind::ColonColon),
            FieldSite::Member => after_head.at_path_member(),
        };
        if !qualified {
            if alias.is_some() {
                return Err(invalid_head());
            }
            return Ok((None, head, after_head));
        }
        let (member, rest) = after_head.take_path_separator()?.take_identifier()?;
        let qualifier = match alias {
            Some(alias) => {
                self.file_qualified_name_until(after_head, alias, head.source_span().span.len())
            }
            None => head,
        };
        Ok((Some(qualifier), member, rest))
    }

    /// Look ahead to the declaration without recording the file use or
    /// building a spelling for a qualified name containing trivia.
    pub(crate) fn after_optional_file_qualifier(self) -> Result<Self, ParseError> {
        if self.at_punctuation(PunctuationKind::Pipe) {
            Ok(self.file_qualified_declaration()?.1)
        } else {
            Ok(self)
        }
    }

    /// Count the members and return the first token after the path. The
    /// qualifier belongs to the head and is only recorded once the path is valid.
    pub(crate) fn after_static_path(self) -> Option<(usize, Self)> {
        let head = self.after_optional_file_qualifier().ok()?;
        if !head.at_name_like() {
            return None;
        }
        head.restarted_after_first().measure_path_tail().ok()
    }

    /// Start immediately after the first name. Check all separators before
    /// any append callback can publish part of a malformed path.
    fn measure_path_tail(mut self) -> ParseResult<'tokens, 'source, usize> {
        let mut member_count = 1;
        while self.at_path_member() {
            let member = self.restarted_after_first();
            let (_, rest) = member.take_identifier()?;
            member_count += 1;
            self = rest;
        }
        Ok((member_count, self))
    }

    /// Skip a closed `::<...>` without constructing its arguments.
    pub(crate) fn after_expression_arguments(self) -> Option<Self> {
        if !self.at_expression_arguments() {
            return None;
        }
        self.take_path_separator()
            .ok()?
            .after_static_argument_list()
    }

    /// Locate the end of the first `::<...>`. Direct calls belong to the postfix parser.
    pub(crate) fn after_uninvoked_application(self) -> Option<Self> {
        let (_, rest) = self.after_static_path()?;
        let after = rest.after_expression_arguments()?;
        (!after.at_punctuation(PunctuationKind::LeftParen)).then_some(after)
    }

    #[inline(always)]
    fn qualifier_tokens_contiguous(&self, start: usize) -> bool {
        if self.structure.compacted() {
            let starts = self.stream.starts();
            self.structure.token_end(starts, start) as u32 == starts[start + 1]
                && self.structure.token_end(starts, start + 1) as u32 == starts[start + 2]
                && self.structure.token_end(starts, start + 2) as u32 == starts[start + 3]
        } else {
            // Raw token streams keep trivia tokens in `kinds`, so checking
            // adjacent indices already proves no trivia sits between them.
            true
        }
    }

    /// Fast-path parser for contiguous `|alias|::decl` with no internal trivia
    /// and no following `::` / `<` / `{` / `in`. Returns `(name_identifier, rest)`
    /// after recording the file qualifier once, or `None` to fall back cleanly.
    #[inline]
    pub(crate) fn try_take_simple_file_qualified(
        self,
        allows_struct_literal: bool,
        allows_type_expression: bool,
    ) -> Option<(Identifier, Self)> {
        const PIPE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Pipe);
        const COLON_COLON: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::ColonColon);
        const LEFT_BRACE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBrace);
        const LESS: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Less);
        let kinds = self.stream.kinds_raw();
        let start = self.start as usize;
        if start + 5 > self.end as usize
            || kinds[start] != PIPE
            || !CompactTokenKind(kinds[start + 1]).is_identifier_for_parser()
            || kinds[start + 2] != PIPE
            || kinds[start + 3] != COLON_COLON
            || !CompactTokenKind(kinds[start + 4]).is_identifier_for_parser()
            || !self.qualifier_tokens_contiguous(start)
        {
            return None;
        }
        let after_declaration = self.advanced_range(self.start + 5, self.end);
        let next_code = after_declaration.first_compact_kind().map(|kind| kind.0);
        if next_code == Some(COLON_COLON)
            || (allows_struct_literal && next_code == Some(LEFT_BRACE))
            || (allows_type_expression
                && (next_code == Some(LESS)
                    || (next_code == Some(CompactTokenKind::IDENTIFIER)
                        && after_declaration.first_spelling_bytes() == Some(b"in"))))
        {
            return None;
        }
        let (alias_start, alias_end) = self.token_byte_range(start + 1);
        let (declaration_start, declaration_end) = self.token_byte_range(start + 4);
        let alias = Span::new(alias_start, alias_end);
        let name = self.file_qualified_name_until(
            after_declaration,
            alias,
            declaration_end - declaration_start,
        );
        Some((name, after_declaration))
    }

    /// Return the alias and declaration cursors for a file selector.
    #[inline]
    fn file_qualified_declaration(self) -> Result<(Self, Self), ParseError> {
        const PIPE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Pipe);
        const COLON_COLON: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::ColonColon);
        // Fast path for contiguous `|alias|::` with no internal trivia (~99.9% of uses).
        let kinds = self.stream.kinds_raw();
        let start = self.start as usize;
        if start + 4 <= self.end as usize
            && kinds[start] == PIPE
            && CompactTokenKind(kinds[start + 1]).is_identifier_for_parser()
            && kinds[start + 2] == PIPE
            && kinds[start + 3] == COLON_COLON
            && self.qualifier_tokens_contiguous(start)
        {
            let alias = Self {
                start: self.start + 1,
                ..self
            };
            let declaration = self.advanced_range(self.start + 4, self.end);
            return Ok((alias, declaration));
        }
        let alias = self.take_punctuation(PunctuationKind::Pipe, "|")?;
        let (_, rest) = alias.take_identifier()?;
        let rest = rest.take_punctuation(PunctuationKind::Pipe, "|")?;
        Ok((alias, rest.take_path_separator()?))
    }

    /// Keep the alias span until the caller has accepted the complete path.
    #[inline(always)]
    pub(crate) fn take_optional_file_qualifier(
        self,
    ) -> ParseResult<'tokens, 'source, Option<Span>> {
        if !self.at_punctuation(PunctuationKind::Pipe) {
            return Ok((None, self));
        }
        let (alias, declaration) = self.file_qualified_declaration()?;
        Ok((Some(self.token_span(alias.start as usize)), declaration))
    }

    pub(crate) fn file_qualified_name_until(
        self,
        rest: Self,
        alias: Span,
        path_length: usize,
    ) -> Identifier {
        let name = self.path_name_until(rest, "|".len() + alias.len() + "|::".len() + path_length);
        if let Some(uses) = self.file_qualifiers() {
            uses.record(name.source_span().span.start, alias);
        }
        name
    }

    /// The carrier lookup uses the full selection. A domain declared on it
    /// uses the selected member's own spelling in the declaring file.
    pub(crate) fn take_file_qualified_head(
        self,
    ) -> Result<(Identifier, Identifier, Self), ParseError> {
        let (alias_start, declaration_start) = self.file_qualified_declaration()?;
        let (declaration, rest) = declaration_start.take_identifier()?;
        let alias = self.token_span(alias_start.start as usize);
        let head =
            self.file_qualified_name_until(rest, alias, declaration.source_span().span.len());
        Ok((head, declaration, rest))
    }

    #[inline(always)]
    pub(crate) fn at_path_member(&self) -> bool {
        if !self.at_punctuation(PunctuationKind::ColonColon) {
            return false;
        }
        let Some(next) = self.peek_semantic_index(1) else {
            return true;
        };
        self.stream.kinds_raw()[next as usize]
            != CompactTokenKind::encode_punctuation(PunctuationKind::Less)
    }

    pub(crate) fn take_path_separator(self) -> Result<Self, ParseError> {
        self.take_punctuation(PunctuationKind::ColonColon, "::")
    }

    #[inline(always)]
    pub(crate) fn current_word_spelling(&self) -> Option<&str> {
        if self.start >= self.end {
            return None;
        }
        self.stream
            .compact_kind(self.start as usize)
            .is_identifier_or_keyword()
            .then(|| self.token_spelling(self.start as usize))
    }

    #[inline(always)]
    pub(crate) fn at_contextual(&self, name: &str) -> bool {
        if self.start >= self.end {
            return false;
        }
        let token_index = self.start as usize;
        if !self
            .stream
            .compact_kind(token_index)
            .is_identifier_or_keyword()
        {
            return false;
        }
        let (byte_start, byte_end) = self.token_byte_range(token_index);
        let name_bytes = name.as_bytes();
        byte_end - byte_start == name_bytes.len()
            && &self.stream.source_text().as_bytes()[byte_start..byte_end] == name_bytes
    }

    pub(crate) fn at_contract_continuation_keyword(&self) -> bool {
        matches!(
            self.current_word_spelling(),
            Some(
                "terminates"
                    | "decreases"
                    | "reaches"
                    | "effects"
                    | "invokes"
                    | "suspends"
                    | "blocks"
                    | "crashes"
                    | "boundary"
            )
        ) && !self.clause_word_is_an_operand()
    }

    /// These clause words are not reserved, so a parameter may carry
    /// one of them and appear as the subject of a proposition:
    /// `requires boundary <= 4`. No clause is followed by an infix or
    /// projection operator, so that next token tells the two apart.
    /// The one clause that is, the installation bound
    /// `reaches <= Bound`, keeps its clause reading.
    pub(crate) fn clause_word_is_an_operand(&self) -> bool {
        const AS: u8 = CompactTokenKind::encode_keyword(KeywordKind::As);
        const LESS_EQUAL: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LessEqual);
        const QUESTION: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Question);
        const CLAUSE_OPERAND_PUNCT: [bool; 256] = {
            let mut table = [false; 256];
            table[CompactTokenKind::encode_punctuation(PunctuationKind::Dot) as usize] = true;
            table[CompactTokenKind::encode_punctuation(PunctuationKind::LeftBracket) as usize] =
                true;
            table[CompactTokenKind::encode_punctuation(PunctuationKind::Comma) as usize] = true;
            table[CompactTokenKind::encode_punctuation(PunctuationKind::EqualEqual) as usize] =
                true;
            table[CompactTokenKind::encode_punctuation(PunctuationKind::ExclamationEqual)
                as usize] = true;
            table[CompactTokenKind::encode_punctuation(PunctuationKind::Less) as usize] = true;
            table[CompactTokenKind::encode_punctuation(PunctuationKind::LessEqual) as usize] = true;
            table[CompactTokenKind::encode_punctuation(PunctuationKind::Greater) as usize] = true;
            table[CompactTokenKind::encode_punctuation(PunctuationKind::GreaterEqual) as usize] =
                true;
            table[CompactTokenKind::encode_punctuation(PunctuationKind::Plus) as usize] = true;
            table[CompactTokenKind::encode_punctuation(PunctuationKind::Minus) as usize] = true;
            table[CompactTokenKind::encode_punctuation(PunctuationKind::Asterisk) as usize] = true;
            table[CompactTokenKind::encode_punctuation(PunctuationKind::Slash) as usize] = true;
            table[CompactTokenKind::encode_punctuation(PunctuationKind::Percent) as usize] = true;
            table[CompactTokenKind::encode_punctuation(PunctuationKind::AndAnd) as usize] = true;
            table[CompactTokenKind::encode_punctuation(PunctuationKind::PipePipe) as usize] = true;
            table
        };

        let Some(next_index) = self.peek_semantic_index(1) else {
            return false;
        };
        let next_code = self.stream.kinds_raw()[next_index as usize];
        if next_code == AS {
            return true;
        }
        if next_code == CompactTokenKind::IDENTIFIER {
            return self.token_spelling(next_index as usize) == "in";
        }
        if next_code == QUESTION {
            return false;
        }
        if next_code == LESS_EQUAL && self.at_contextual("reaches") {
            return false;
        }
        CLAUSE_OPERAND_PUNCT[next_code as usize]
    }

    #[inline(always)]
    pub(crate) fn take_binding_mutability(self) -> Result<(bool, Self), ParseError> {
        if self.at_contextual("mutable")
            && self.peek_semantic_index(1).is_some_and(|next_index| {
                let code = self.stream.compact_kind(next_index as usize);
                code.is_identifier_or_keyword()
                    || code.0 == CompactTokenKind::encode_punctuation(PunctuationKind::At)
            })
        {
            Ok((true, self.take_contextual("mutable")?))
        } else {
            Ok((false, self))
        }
    }

    #[inline(always)]
    pub(crate) fn take_reference_access(self) -> (ReferenceAccess, Self) {
        if self.start >= self.end {
            return (ReferenceAccess::Shared, self);
        }
        let token_index = self.start as usize;
        let (byte_start, byte_end) = self.token_byte_range(token_index);
        let len = byte_end - byte_start;
        let access = if len == 7
            && self.stream.kinds_raw()[token_index] == CompactTokenKind::IDENTIFIER
            && &self.stream.source_text()[byte_start..byte_end] == "mutable"
        {
            ReferenceAccess::Mutable
        } else if len == 5
            && self.stream.kinds_raw()[token_index] == CompactTokenKind::IDENTIFIER
            && &self.stream.source_text()[byte_start..byte_end] == "write"
        {
            ReferenceAccess::WriteOnly
        } else {
            return (ReferenceAccess::Shared, self);
        };
        (access, self.advanced_range(self.start + 1, self.end))
    }

    pub(crate) fn at_contextual_then_string(&self, name: &str) -> bool {
        self.at_identifier()
            && self.token_spelling(self.start as usize) == name
            && self.peek_semantic_index(1).is_some_and(|token_index| {
                self.stream.kinds_raw()[token_index as usize] == CompactTokenKind::STRING_LITERAL
            })
    }

    #[inline(always)]
    pub(crate) fn at_identifier_then_keyword(&self, keyword: KeywordKind) -> bool {
        self.at_identifier()
            && self.peek_semantic_index(1).is_some_and(|token_index| {
                self.stream.kinds_raw()[token_index as usize]
                    == CompactTokenKind::encode_keyword(keyword)
            })
    }

    pub(crate) fn at_identifier_then_contextual(&self, name: &str) -> bool {
        self.at_identifier()
            && self.peek_semantic_index(1).is_some_and(|token_index| {
                let semantic_index = token_index as usize;
                let (byte_start, byte_end) = self.token_byte_range(semantic_index);
                byte_end - byte_start == name.len()
                    && self
                        .stream
                        .compact_kind(semantic_index)
                        .is_identifier_or_keyword()
                    && &self.stream.source_text()[byte_start..byte_end] == name
            })
    }

    /// Whether `{` opens the retired `terminates { decreases ...; }`
    /// ranking block rather than a body: its first statement would be
    /// `decreases` or `increases` followed by a subject, which no body
    /// statement can start with.
    pub(crate) fn at_retired_ranking_block(&self) -> bool {
        if !self.at_punctuation(PunctuationKind::LeftBrace) {
            return false;
        }
        let Some(word_index) = self.peek_semantic_index(1) else {
            return false;
        };
        let is_word = self
            .stream
            .compact_kind(word_index as usize)
            .is_identifier_or_keyword();
        if !is_word
            || !matches!(
                self.token_spelling(word_index as usize),
                "decreases" | "increases"
            )
        {
            return false;
        }
        let after_word = self.skip_trivia(word_index + 1, self.end);
        after_word < self.end
            && self
                .stream
                .compact_kind(after_word as usize)
                .is_identifier_for_parser()
    }

    pub(crate) fn at_contextual_then_name(&self, name: &str) -> bool {
        self.at_contextual(name)
            && self.peek_semantic_index(1).is_some_and(|token_index| {
                self.stream
                    .compact_kind(token_index as usize)
                    .is_identifier_for_parser()
            })
    }

    #[inline(always)]
    pub(crate) fn at_name_like(&self) -> bool {
        self.start < self.end
            && self
                .stream
                .compact_kind(self.start as usize)
                .is_identifier_for_parser()
    }

    #[inline(always)]
    pub(crate) fn at_integer(&self) -> bool {
        self.start < self.end && self.stream.compact_kind(self.start as usize).is_integer()
    }

    pub(crate) fn at_same_stack_demand(&self) -> bool {
        self.at_contextual("stack")
            && self.peek_semantic_index(1).is_some_and(|token_index| {
                self.stream.compact_kind(token_index as usize).is_integer()
            })
            && self.peek_semantic_index(2).is_some_and(|token_index| {
                self.stream
                    .compact_kind(token_index as usize)
                    .is_identifier_or_keyword()
                    && self.stream.spelling(token_index as usize) == "bytes"
            })
    }

    pub(crate) fn split_at_top_level_punctuation(
        self,
        delimiter: PunctuationKind,
        message: &str,
    ) -> Result<(Self, Self), ParseError> {
        let split_index =
            find_top_level_punctuation(self, delimiter).ok_or_else(|| self.error_here(message))?;
        let split_pos = self.start + split_index as u32;
        Ok((
            self.advanced_range(self.start, split_pos),
            self.advanced_range(split_pos, self.end),
        ))
    }

    pub(crate) fn first_punctuation(&self) -> Option<PunctuationKind> {
        self.punctuation_at_raw(0)
    }

    pub(crate) fn punctuation_at_raw(&self, offset: usize) -> Option<PunctuationKind> {
        let index = self.start.checked_add(offset as u32)?;
        if index >= self.end {
            return None;
        }
        self.stream
            .compact_kind(index as usize)
            .decode_punctuation()
    }
}

pub(crate) struct TokenIter<'tokens, 'source> {
    stream: &'tokens TokenStream<'source>,
    structure: &'tokens tokens::TokenStructure,
    index: u32,
    end: u32,
}

impl Iterator for TokenIter<'_, '_> {
    type Item = TokenView;

    #[inline(always)]
    fn next(&mut self) -> Option<Self::Item> {
        if self.index < self.end {
            let token_index = self.index as usize;
            let starts = self.stream.starts();
            let span = Span::new(
                starts[token_index] as usize,
                self.structure.token_end(starts, token_index),
            );
            let token = TokenView {
                index: self.index,
                kind: self.stream.kind(token_index),
                span,
            };
            self.index += 1;
            Some(token)
        } else {
            None
        }
    }
}

#[inline(always)]
fn skip_trivia_compact(kinds: &[u8], mut index: u32, end: u32) -> u32 {
    while index < end && CompactTokenKind(kinds[index as usize]).is_trivia() {
        index += 1;
    }
    index
}

pub(crate) fn parse_path_handle_span<'tokens, 'source>(
    input: Input<'tokens, 'source>,
    mut append_member: impl FnMut(Identifier) -> Handle<Identifier>,
) -> ParseResult<'tokens, 'source, HandleSpan<Identifier>> {
    let (alias, declaration) = input.take_optional_file_qualifier()?;
    let (first, after_head) = declaration.take_identifier()?;
    let (member_count, rest) = after_head.measure_path_tail()?;
    let head = match alias {
        Some(alias) => {
            input.file_qualified_name_until(after_head, alias, first.source_span().span.len())
        }
        None => first,
    };
    let mut path = HandleSpan::empty();
    path.push_contiguous(append_member(head));
    let mut cursor = after_head;
    for _ in 1..member_count {
        let (member, next) = cursor.restarted_after_first().take_identifier()?;
        path.push_contiguous(append_member(member));
        cursor = next;
    }
    Ok((path, rest))
}

impl syntax_trees::SyntaxTextContext for Input<'_, '_> {
    fn source_text(&self, source: Handle<syntax_trees::RetainedSource>) -> &str {
        assert_eq!(
            source, self.source_owner,
            "identifier belongs to a different parser source"
        );
        self.stream.source_text()
    }
}

#[cfg(test)]
mod storage_tests;
