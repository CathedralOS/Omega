use crate::errors::expected as diagnostics;
use crate::errors::parse_error::ParseError;
use crate::literals::numbers::{parse_integer_literal, validate_float_literal};
use crate::token_input::delimiters::find_top_level_punctuation;
use arena::{Handle, HandleSpan};
use language_core::ReferenceAccess;
use numeric_literals::IntegerLiteral;
use source_text::{SourceId, SourceSpan, Span};
use std::sync::Arc;
use syntax_trees::FloatSpelling;
use syntax_trees::identifier::Identifier;
use tokens::{CompactTokenKind, KeywordKind, PunctuationKind, TokenKind, TokenStream};

pub(crate) type ParseResult<'tokens, 'source, T> = Result<(T, Input<'tokens, 'source>), ParseError>;

pub(crate) const MAX_NESTING_DEPTH: u16 = 1024;

/// Value view of a single token at `index` in a [`TokenStream`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct TokenView {
    pub(crate) index: u32,
    pub(crate) kind: TokenKind,
    pub(crate) span: Span,
}

impl TokenView {
    #[inline(always)]
    pub(crate) fn keyword(&self) -> Option<KeywordKind> {
        self.kind.keyword()
    }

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
    start: u32,
    end: u32,
    stream: &'tokens TokenStream<'source>,
    pub(crate) file: Option<&'tokens crate::FileContext<'tokens, 'source>>,
    source_owner: Handle<syntax_trees::RetainedSource>,
    depth: u16,
    /// Set while parsing a constant initializer or a constant integer
    /// expression. Those are folded before any operand is typed, so
    /// a suffixed policy operator rejects there at its own token.
    constant_position: bool,
}

impl<'tokens, 'source> Input<'tokens, 'source> {
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn new(
        source_id: SourceId,
        stream: &'tokens TokenStream<'source>,
        syntax_trees: &mut syntax_trees::SyntaxTrees,
    ) -> Self {
        Self::with_shared_source(source_id, stream, None, syntax_trees)
    }

    pub(crate) fn with_shared_source(
        source_id: SourceId,
        stream: &'tokens TokenStream<'source>,
        shared_source: Option<Arc<str>>,
        syntax_trees: &mut syntax_trees::SyntaxTrees,
    ) -> Self {
        let retained = shared_source.unwrap_or_else(|| stream.shared_source());
        let source_owner = syntax_trees.text.retain(retained);
        let end = stream.len() as u32;
        let start = skip_trivia_compact(stream.kinds_raw(), 0, end);
        Self {
            source_id,
            start,
            end,
            stream,
            file: None,
            source_owner,
            depth: 0,
            constant_position: false,
        }
    }

    #[inline(always)]
    fn token_at(&self, index: u32) -> TokenView {
        let token_index = index as usize;
        TokenView {
            index,
            kind: self.stream.kind(token_index),
            span: self.stream.span(token_index),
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
                self.stream.span(self.start as usize),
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
            start: skip_trivia_compact(self.stream.kinds_raw(), start, end),
            end,
            ..*self
        }
    }

    #[inline(always)]
    pub(crate) fn restarted_after_first(self) -> Self {
        let next = self.start.saturating_add(1).min(self.end);
        Self {
            start: skip_trivia_compact(self.stream.kinds_raw(), next, self.end),
            depth: 0,
            ..self
        }
    }

    #[inline(always)]
    pub(crate) fn restarted_from(self, offset: usize) -> Self {
        let next = self.start.saturating_add(offset as u32).min(self.end);
        Self {
            start: skip_trivia_compact(self.stream.kinds_raw(), next, self.end),
            depth: 0,
            ..self
        }
    }

    #[inline(always)]
    pub(crate) fn slice_before(self, rest: Self) -> Self {
        debug_assert!(rest.start >= self.start && rest.start <= self.end);
        Self {
            end: rest.start,
            ..self
        }
    }

    #[inline(always)]
    pub(crate) fn consumed_text_until(self, rest: Self) -> String {
        debug_assert!(rest.start >= self.start && rest.start <= self.end);
        if self.start == rest.start {
            String::new()
        } else {
            let starts = self.stream.starts();
            let byte_start = starts[self.start as usize] as usize;
            let byte_end = starts[rest.start as usize] as usize;
            self.stream.source_text()[byte_start..byte_end].to_owned()
        }
    }

    #[inline(always)]
    pub(crate) fn iter_tokens(&self) -> TokenIter<'tokens, 'source> {
        TokenIter {
            stream: self.stream,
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

    pub(crate) fn depth(&self) -> u16 {
        self.depth
    }

    pub(crate) fn deepen(self) -> Result<Self, ParseError> {
        if self.depth >= MAX_NESTING_DEPTH {
            return Err(self.error_here(format!(
                "expression or type nesting is too deep (exceeds the maximum of {MAX_NESTING_DEPTH} levels)"
            )));
        }
        Ok(Self {
            depth: self.depth + 1,
            ..self
        })
    }

    pub(crate) fn with_depth(self, depth: u16) -> Self {
        Self { depth, ..self }
    }

    pub(crate) fn constant_position(&self) -> bool {
        self.constant_position
    }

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

    pub(crate) fn current_source_span(&self) -> SourceSpan {
        self.first_source_span()
            .expect("a current source span requires one semantic token")
    }

    pub(crate) fn name_until(self, rest: Self) -> Identifier {
        Identifier::source_backed(self.source_owner, self.source_span_until(rest))
    }

    pub(crate) fn source_span_until(self, rest: Self) -> SourceSpan {
        debug_assert_eq!(self.source_id, rest.source_id);
        debug_assert!(
            rest.start >= self.start && rest.start <= self.end,
            "the remaining parser cursor must descend from the starting cursor"
        );
        let consumed_start = self.start;
        let consumed_end = rest.start;
        let kinds = self.stream.kinds_raw();
        let starts = self.stream.starts();
        let mut first_token_index = consumed_start;
        while first_token_index < consumed_end
            && CompactTokenKind(kinds[first_token_index as usize]).is_trivia()
        {
            first_token_index += 1;
        }
        assert!(
            first_token_index < consumed_end,
            "a consumed source span requires one semantic token"
        );
        let mut last_token_index = consumed_end - 1;
        while last_token_index > first_token_index
            && CompactTokenKind(kinds[last_token_index as usize]).is_trivia()
        {
            last_token_index -= 1;
        }
        let span_start = starts[first_token_index as usize] as usize;
        let span_end = starts[last_token_index as usize + 1] as usize;
        SourceSpan::new(self.source_id, Span::new(span_start, span_end))
    }

    /// Where a source ends. An error about a token the source never
    /// supplied points here instead of at the first byte of the file.
    pub(crate) fn end_of_source_span(&self) -> SourceSpan {
        let end = self.stream.source_text().len();
        SourceSpan::new(self.source_id, Span::new(end, end))
    }

    pub(crate) fn error_here(&self, message: impl Into<String>) -> ParseError {
        let kind = if self.is_empty() {
            crate::ParseRefusalKind::UnexpectedEnd
        } else {
            crate::ParseRefusalKind::InvalidSyntax
        };
        self.error_here_with_kind(kind, message)
    }

    pub(crate) fn error_here_with_kind(
        &self,
        kind: crate::ParseRefusalKind,
        message: impl Into<String>,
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
            let token = self.token_at(self.start);
            Err(diagnostics::expected(self, token, format!("`{label}`")))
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
            let token = self.token_at(self.start);
            Err(diagnostics::expected(self, token, format!("`{label}`")))
        }
    }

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
        const LEFT_PAREN: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftParen);
        const RIGHT_PAREN: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::RightParen);
        const LEFT_BRACKET: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBracket);
        const RIGHT_BRACKET: u8 =
            CompactTokenKind::encode_punctuation(PunctuationKind::RightBracket);
        const LEFT_BRACE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBrace);
        const RIGHT_BRACE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::RightBrace);
        const COMMA: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Comma);

        let mut paren_depth = 0usize;
        let mut bracket_depth = 0usize;
        let mut brace_depth = 0usize;
        for &code in &self.stream.kinds_raw()[self.start as usize..self.end as usize] {
            match code {
                LEFT_PAREN => paren_depth += 1,
                RIGHT_PAREN => {
                    paren_depth = paren_depth.saturating_sub(1);
                    if paren_depth == 0 {
                        return false;
                    }
                }
                LEFT_BRACKET => bracket_depth += 1,
                RIGHT_BRACKET => bracket_depth = bracket_depth.saturating_sub(1),
                LEFT_BRACE => brace_depth += 1,
                RIGHT_BRACE => brace_depth = brace_depth.saturating_sub(1),
                COMMA if paren_depth == 1 && bracket_depth == 0 && brace_depth == 0 => {
                    return true;
                }
                _ => {}
            }
        }
        false
    }

    pub(crate) fn take_contextual(self, name: &str) -> Result<Self, ParseError> {
        if self.start >= self.end {
            return Err(diagnostics::unexpected_eof(self, "token"));
        }
        let is_word = self
            .stream
            .compact_kind(self.start as usize)
            .is_identifier_or_keyword();
        if is_word && self.stream.spelling(self.start as usize) == name {
            Ok(self.advanced_range(self.start + 1, self.end))
        } else {
            let token = self.token_at(self.start);
            Err(diagnostics::expected(self, token, format!("`{name}`")))
        }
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
            let span = SourceSpan::new(self.source_id, self.stream.span(self.start as usize));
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
            let span = SourceSpan::new(self.source_id, self.stream.span(self.start as usize));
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

    pub(crate) fn take_integer_literal(self) -> Result<(IntegerLiteral, Self), ParseError> {
        self.take_parsed_integer("integer literal")
    }

    fn take_parsed_integer(self, expected: &str) -> Result<(IntegerLiteral, Self), ParseError> {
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
        let integer_spelling = self.stream.spelling(self.start as usize);
        let literal = parse_integer_literal(integer_spelling, integer_kind).map_err(|message| {
            ParseError::with_kind(
                crate::ParseRefusalKind::InvalidIntegerLiteral,
                message,
                SourceSpan::new(self.source_id, self.stream.span(self.start as usize)),
            )
        })?;
        Ok((literal, self.advanced_range(self.start + 1, self.end)))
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

    pub(crate) fn take_string(self) -> Result<(String, Self), ParseError> {
        if self.start >= self.end {
            return Err(diagnostics::unexpected_eof(self, "token"));
        }
        if let Some(bytes) = self.stream.literal_slice(self.start as usize) {
            let value = std::str::from_utf8(bytes).map_err(|_| {
                ParseError::with_kind(
                    crate::ParseRefusalKind::RawByteStringNotAllowed,
                    "raw byte string literal requires the terminal byte-sequence lowering path",
                    SourceSpan::new(self.source_id, self.stream.span(self.start as usize)),
                )
            })?;
            Ok((
                value.to_owned(),
                self.advanced_range(self.start + 1, self.end),
            ))
        } else {
            let token = self.token_at(self.start);
            Err(diagnostics::expected(self, token, "string literal"))
        }
    }

    pub(crate) fn take_string_bytes(self) -> Result<(source_text::SourceBytes, Self), ParseError> {
        if self.start >= self.end {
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
                SourceSpan::new(self.source_id, self.stream.span(self.start as usize));
            validate_float_literal(self.stream.spelling(self.start as usize), float_kind).map_err(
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
    pub(crate) fn at_float(&self) -> bool {
        self.start < self.end && self.stream.compact_kind(self.start as usize).is_float()
    }

    /// A right shift is two `>` with no byte between them; `> >` is not one
    /// (wiki/spec/language/expressions.md). Returns the span of the pair and
    /// the cursor after it.
    pub(crate) fn take_right_shift(self) -> Option<(SourceSpan, Self)> {
        if self.start + 1 >= self.end {
            return None;
        }
        const GREATER: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Greater);
        let first_index = self.start as usize;
        let second_index = first_index + 1;
        let kinds = self.stream.kinds_raw();
        let starts = self.stream.starts();
        if kinds[first_index] == GREATER
            && kinds[second_index] == GREATER
            && starts[first_index + 1] == starts[second_index]
        {
            let span = Span::new(
                starts[first_index] as usize,
                starts[second_index + 1] as usize,
            );
            Some((
                SourceSpan::new(self.source_id, span),
                self.advanced_range(self.start + 2, self.end),
            ))
        } else {
            None
        }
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
    ///
    /// Outside parentheses, brackets and braces, a `<` in the list only opens
    /// a nested list and a `>` only closes one: a value argument is an
    /// arithmetic chain with no comparison, and there is no `>>` token. So
    /// counting them finds the end; a block such as a `match` arm list is a
    /// group like parentheses. `None` when the list does not close before a
    /// `;` outside every group, an unmatched closer, or the end.
    pub(crate) fn after_static_argument_list(&self) -> Option<Self> {
        if !self.at_punctuation(PunctuationKind::Less) {
            return None;
        }
        const LEFT_PAREN: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftParen);
        const LEFT_BRACKET: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBracket);
        const LEFT_BRACE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBrace);
        const RIGHT_PAREN: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::RightParen);
        const RIGHT_BRACKET: u8 =
            CompactTokenKind::encode_punctuation(PunctuationKind::RightBracket);
        const RIGHT_BRACE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::RightBrace);
        const SEMICOLON: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Semicolon);
        const LESS: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Less);
        const GREATER: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Greater);

        let mut angles = 0usize;
        let mut groups = 0usize;
        for (offset, &code) in self.stream.kinds_raw()[self.start as usize..self.end as usize]
            .iter()
            .enumerate()
        {
            match code {
                LEFT_PAREN | LEFT_BRACKET | LEFT_BRACE => groups += 1,
                RIGHT_PAREN | RIGHT_BRACKET | RIGHT_BRACE => groups = groups.checked_sub(1)?,
                SEMICOLON if groups == 0 => return None,
                LESS if groups == 0 => angles += 1,
                GREATER if groups == 0 => {
                    angles -= 1;
                    if angles == 0 {
                        return Some(self.advanced_range(self.start + offset as u32 + 1, self.end));
                    }
                }
                _ => {}
            }
        }
        None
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

    /// The carrier lookup uses the full selection. A domain declared on it
    /// uses the selected member's own spelling in the declaring file.
    pub(crate) fn take_file_qualified_head(
        self,
    ) -> Result<(Identifier, Identifier, Self), ParseError> {
        let after_bar = self.take_punctuation(PunctuationKind::Pipe, "|")?;
        let (alias, rest) = after_bar.take_identifier()?;
        let rest = rest.take_punctuation(PunctuationKind::Pipe, "|")?;
        let rest = rest.take_punctuation(PunctuationKind::ColonColon, "::")?;
        let (declaration, rest) = rest.take_identifier()?;
        if let Some(uses) = self.file_qualifiers() {
            uses.record(
                self.source_span_until(rest).span.start,
                after_bar.stream.spelling(after_bar.start as usize),
            );
        }
        let name = format!("|{}|::{}", alias.as_str(&self), declaration.as_str(&self));
        Ok((
            Identifier::new(name, self.source_span_until(rest)),
            declaration,
            rest,
        ))
    }

    pub(crate) fn at_path_member(&self) -> bool {
        self.at_punctuation(PunctuationKind::ColonColon) && !self.at_expression_arguments()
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
            .then(|| self.stream.spelling(self.start as usize))
    }

    #[inline(always)]
    pub(crate) fn at_contextual(&self, name: &str) -> bool {
        self.current_word_spelling() == Some(name)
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
        let Some(next_index) = self.peek_semantic_index(1) else {
            return false;
        };
        let next_kind = self.stream.kind(next_index as usize);
        if next_kind == TokenKind::Keyword(KeywordKind::As)
            || (next_kind == TokenKind::Identifier
                && self.stream.spelling(next_index as usize) == "in")
        {
            return true;
        }
        let TokenKind::Punctuation(punctuation) = next_kind else {
            return false;
        };
        if punctuation == PunctuationKind::Question {
            return false;
        }
        if punctuation == PunctuationKind::LessEqual && self.at_contextual("reaches") {
            return false;
        }
        matches!(
            punctuation,
            PunctuationKind::Dot
                | PunctuationKind::LeftBracket
                | PunctuationKind::Comma
                | PunctuationKind::EqualEqual
                | PunctuationKind::ExclamationEqual
                | PunctuationKind::Less
                | PunctuationKind::LessEqual
                | PunctuationKind::Greater
                | PunctuationKind::GreaterEqual
                | PunctuationKind::Plus
                | PunctuationKind::Minus
                | PunctuationKind::Asterisk
                | PunctuationKind::Slash
                | PunctuationKind::Percent
                | PunctuationKind::AndAnd
                | PunctuationKind::PipePipe
        )
    }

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

    pub(crate) fn take_reference_access(self) -> Result<(ReferenceAccess, Self), ParseError> {
        if self.at_contextual("mutable") {
            Ok((ReferenceAccess::Mutable, self.take_contextual("mutable")?))
        } else if self.at_contextual("write") {
            Ok((ReferenceAccess::WriteOnly, self.take_contextual("write")?))
        } else {
            Ok((ReferenceAccess::Shared, self))
        }
    }

    pub(crate) fn at_contextual_then_string(&self, name: &str) -> bool {
        self.at_identifier()
            && self.stream.spelling(self.start as usize) == name
            && self.peek_semantic_index(1).is_some_and(|token_index| {
                self.stream.kinds_raw()[token_index as usize] == CompactTokenKind::STRING_LITERAL
            })
    }

    pub(crate) fn at_identifier_then_contextual(&self, name: &str) -> bool {
        self.at_identifier()
            && self.peek_semantic_index(1).is_some_and(|token_index| {
                self.stream
                    .compact_kind(token_index as usize)
                    .is_identifier_or_keyword()
                    && self.stream.spelling(token_index as usize) == name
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
                self.stream.spelling(word_index as usize),
                "decreases" | "increases"
            )
        {
            return false;
        }
        let after_word = skip_trivia_compact(self.stream.kinds_raw(), word_index + 1, self.end);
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

    pub(crate) fn find_top_level_punctuation_raw(
        &self,
        delimiter: PunctuationKind,
    ) -> Option<usize> {
        let target = CompactTokenKind::encode_punctuation(delimiter);
        const LEFT_PAREN: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftParen);
        const RIGHT_PAREN: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::RightParen);
        const LEFT_BRACKET: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBracket);
        const RIGHT_BRACKET: u8 =
            CompactTokenKind::encode_punctuation(PunctuationKind::RightBracket);
        const LEFT_BRACE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBrace);
        const RIGHT_BRACE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::RightBrace);

        let mut paren_depth = 0usize;
        let mut bracket_depth = 0usize;
        let mut brace_depth = 0usize;
        for (index, &code) in self.stream.kinds_raw()[self.start as usize..self.end as usize]
            .iter()
            .enumerate()
        {
            if code == target && (paren_depth | bracket_depth | brace_depth) == 0 {
                return Some(index);
            }
            match code {
                LEFT_PAREN => paren_depth += 1,
                RIGHT_PAREN => paren_depth = paren_depth.saturating_sub(1),
                LEFT_BRACKET => bracket_depth += 1,
                RIGHT_BRACKET => bracket_depth = bracket_depth.saturating_sub(1),
                LEFT_BRACE => brace_depth += 1,
                RIGHT_BRACE => brace_depth = brace_depth.saturating_sub(1),
                _ => {}
            }
        }
        None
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
    index: u32,
    end: u32,
}

impl Iterator for TokenIter<'_, '_> {
    type Item = TokenView;

    #[inline(always)]
    fn next(&mut self) -> Option<Self::Item> {
        if self.index < self.end {
            let token_index = self.index as usize;
            let token = TokenView {
                index: self.index,
                kind: self.stream.kind(token_index),
                span: self.stream.span(token_index),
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
    let (first, mut rest) = input.take_path_head()?;
    let mut path = arena::HandleSpan::empty();
    path.push_contiguous(append_member(first));

    while rest.at_path_member() {
        rest = rest.take_path_separator()?;
        let (member, next) = rest.take_identifier()?;
        path.push_contiguous(append_member(member));
        rest = next;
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
