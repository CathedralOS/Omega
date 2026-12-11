use crate::errors::expected as diagnostics;
use crate::errors::parse_error::ParseError;
use crate::literals::numbers::{parse_integer_literal, validate_float_literal};
use crate::token_input::compact::{
    KIND_IDENTIFIER, KIND_STRING_LITERAL, decode_float_literal_kind, decode_integer_literal_kind,
    decode_punctuation, decode_token_kind, encode_keyword_code, encode_punctuation_code,
    is_float_code, is_identifier_for_parser_code, is_identifier_or_keyword_code, is_integer_code,
    is_trivia_code,
};
use crate::token_input::delimiters::find_top_level_punctuation;
use arena::{Handle, HandleSpan};
use language_core::ReferenceAccess;
use numeric_literals::IntegerLiteral;
use source_text::{SourceId, SourceSpan, Span};
use std::sync::Arc;
use syntax_trees::FloatSpelling;
use syntax_trees::identifier::Identifier;
use tokens::{KeywordKind, PunctuationKind, Token, TokenKind, TokenStream};

pub(crate) type ParseResult<'tokens, 'source, T> = Result<(T, Input<'tokens, 'source>), ParseError>;

pub(crate) const MAX_NESTING_DEPTH: u16 = 1024;

/// Zero-copy view of a 5-byte/token Structure-of-Arrays token stream
/// (`kinds: &[u8]`, `starts: &[u32]` with sentinel `source.len() as u32`).
#[derive(Clone, Copy)]
pub struct CompactTokenInput<'a> {
    pub(crate) source: &'a str,
    pub(crate) kinds: &'a [u8],
    pub(crate) starts: &'a [u32],
    pub(crate) literal_bytes: &'a dyn Fn(usize) -> Option<&'a [u8]>,
}

impl<'a> CompactTokenInput<'a> {
    pub fn new(
        source: &'a str,
        kinds: &'a [u8],
        starts: &'a [u32],
        literal_bytes: &'a dyn Fn(usize) -> Option<&'a [u8]>,
    ) -> Self {
        assert_eq!(
            starts.len(),
            kinds.len() + 1,
            "compact token starts must have len == kinds.len() + 1"
        );
        Self {
            source,
            kinds,
            starts,
            literal_bytes,
        }
    }

    #[inline(always)]
    pub fn source_text(&self) -> &'a str {
        self.source
    }
}

#[derive(Clone, Copy)]
pub(crate) enum TokenSource<'tokens, 'source> {
    Compact(&'tokens CompactTokenInput<'source>),
    Legacy(&'tokens TokenStream<'source>),
}

impl<'tokens, 'source> TokenSource<'tokens, 'source> {
    #[inline(always)]
    fn source_text(self) -> &'tokens str {
        match self {
            Self::Compact(compact) => compact.source,
            Self::Legacy(stream) => stream.source_text(),
        }
    }

    #[inline(always)]
    fn len(self) -> u32 {
        match self {
            Self::Compact(compact) => compact.kinds.len() as u32,
            Self::Legacy(stream) => stream.as_slice().len() as u32,
        }
    }

    #[inline(always)]
    fn kind_at(self, index: u32) -> TokenKind {
        match self {
            Self::Compact(compact) => decode_token_kind(compact.kinds[index as usize]),
            Self::Legacy(stream) => stream.as_slice()[index as usize].kind,
        }
    }

    #[inline(always)]
    fn span_at(self, index: u32) -> Span {
        match self {
            Self::Compact(compact) => {
                let token_index = index as usize;
                Span::new(
                    compact.starts[token_index] as usize,
                    compact.starts[token_index + 1] as usize,
                )
            }
            Self::Legacy(stream) => stream.as_slice()[index as usize].span,
        }
    }

    #[inline(always)]
    fn spelling_at(self, index: u32) -> &'tokens str {
        let span = self.span_at(index);
        &self.source_text()[span.start..span.end]
    }

    #[inline(always)]
    fn token_at(self, index: u32) -> TokenView {
        TokenView {
            index,
            kind: self.kind_at(index),
            span: self.span_at(index),
        }
    }

    #[inline(always)]
    fn literal_bytes_at(self, index: u32) -> Option<source_text::SourceBytes> {
        match self {
            Self::Compact(compact) => {
                (compact.literal_bytes)(index as usize).map(source_text::SourceBytes::from)
            }
            Self::Legacy(stream) => stream.literal_bytes(&stream.as_slice()[index as usize]),
        }
    }

    #[inline(always)]
    fn literal_slice_at(self, index: u32) -> Option<&'tokens [u8]> {
        match self {
            Self::Compact(compact) => (compact.literal_bytes)(index as usize),
            Self::Legacy(stream) => stream.literal_slice(&stream.as_slice()[index as usize]),
        }
    }
}

/// Value view of a single token at `index` in either a compact SoA stream or a legacy `TokenStream`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct TokenView {
    pub(crate) index: u32,
    pub(crate) kind: TokenKind,
    pub(crate) span: Span,
}

impl TokenView {
    #[inline(always)]
    pub(crate) fn keyword(&self) -> Option<KeywordKind> {
        match self.kind {
            TokenKind::Keyword(keyword) => Some(keyword),
            _ => None,
        }
    }

    #[inline(always)]
    pub(crate) fn punctuation(&self) -> Option<PunctuationKind> {
        match self.kind {
            TokenKind::Punctuation(punctuation) => Some(punctuation),
            _ => None,
        }
    }

    #[inline(always)]
    pub(crate) fn is_trivia(&self) -> bool {
        matches!(self.kind, TokenKind::Whitespace | TokenKind::Comment(_))
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Input<'tokens, 'source> {
    pub(crate) source_id: SourceId,
    start: u32,
    end: u32,
    stream: TokenSource<'tokens, 'source>,
    pub(crate) file: Option<&'tokens crate::FileContext<'tokens, 'source>>,
    source_owner: Handle<syntax_trees::RetainedSource>,
    depth: u16,
    /// Set while parsing a constant initializer or a constant integer
    /// expression. Those are folded before any operand is typed, so
    /// a suffixed policy operator rejects there at its own token.
    constant_position: bool,
}

impl<'tokens, 'source> Input<'tokens, 'source> {
    pub(crate) fn new(
        source_id: SourceId,
        stream: &'tokens TokenStream<'source>,
        syntax_trees: &mut syntax_trees::SyntaxTrees,
    ) -> Self {
        let source_owner = syntax_trees.text.retain(stream.shared_source());
        let token_source = TokenSource::Legacy(stream);
        let end = token_source.len();
        let start = skip_trivia(token_source, 0, end);
        Self {
            source_id,
            start,
            end,
            stream: token_source,
            file: None,
            source_owner,
            depth: 0,
            constant_position: false,
        }
    }

    pub(crate) fn new_compact(
        source_id: SourceId,
        compact: &'tokens CompactTokenInput<'source>,
        shared_source: Option<Arc<str>>,
        syntax_trees: &mut syntax_trees::SyntaxTrees,
    ) -> Self {
        let retained = shared_source.unwrap_or_else(|| Arc::from(compact.source));
        let source_owner = syntax_trees.text.retain(retained);
        let token_source = TokenSource::Compact(compact);
        let end = token_source.len();
        let start = skip_trivia_compact(compact.kinds, 0, end);
        Self {
            source_id,
            start,
            end,
            stream: token_source,
            file: None,
            source_owner,
            depth: 0,
            constant_position: false,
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
            Some(self.stream.token_at(self.start))
        } else {
            None
        }
    }

    #[inline(always)]
    pub(crate) fn first_source_span(&self) -> Option<SourceSpan> {
        if self.start < self.end {
            Some(SourceSpan::new(
                self.source_id,
                self.stream.span_at(self.start),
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
            start: skip_trivia(self.stream, start, end),
            end,
            ..*self
        }
    }

    #[inline(always)]
    pub(crate) fn restarted_after_first(self) -> Self {
        let next = self.start.saturating_add(1).min(self.end);
        Self {
            start: skip_trivia(self.stream, next, self.end),
            depth: 0,
            ..self
        }
    }

    #[inline(always)]
    pub(crate) fn restarted_from(self, offset: usize) -> Self {
        let next = self.start.saturating_add(offset as u32).min(self.end);
        Self {
            start: skip_trivia(self.stream, next, self.end),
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
        match self.stream {
            TokenSource::Compact(compact) => {
                if self.start == rest.start {
                    String::new()
                } else {
                    let byte_start = compact.starts[self.start as usize] as usize;
                    let byte_end = compact.starts[rest.start as usize] as usize;
                    compact.source[byte_start..byte_end].to_owned()
                }
            }
            TokenSource::Legacy(stream) => stream.as_slice()
                [self.start as usize..rest.start as usize]
                .iter()
                .map(|token| stream.spelling(token))
                .collect(),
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
        match self.stream {
            TokenSource::Compact(compact) => {
                let kinds = compact.kinds;
                for _ in 0..lookahead_offset {
                    token_index = skip_trivia_compact(kinds, token_index + 1, self.end);
                    if token_index >= self.end {
                        return None;
                    }
                }
                Some(token_index)
            }
            TokenSource::Legacy(stream) => {
                let tokens = stream.as_slice();
                for _ in 0..lookahead_offset {
                    token_index = skip_trivia_legacy(tokens, token_index + 1, self.end);
                    if token_index >= self.end {
                        return None;
                    }
                }
                Some(token_index)
            }
        }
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
        match self.stream {
            TokenSource::Compact(compact) => {
                let kinds = compact.kinds;
                let mut first_token_index = consumed_start;
                while first_token_index < consumed_end
                    && is_trivia_code(kinds[first_token_index as usize])
                {
                    first_token_index += 1;
                }
                assert!(
                    first_token_index < consumed_end,
                    "a consumed source span requires one semantic token"
                );
                let mut last_token_index = consumed_end - 1;
                while last_token_index > first_token_index
                    && is_trivia_code(kinds[last_token_index as usize])
                {
                    last_token_index -= 1;
                }
                let span_start = compact.starts[first_token_index as usize] as usize;
                let span_end = compact.starts[last_token_index as usize + 1] as usize;
                SourceSpan::new(self.source_id, Span::new(span_start, span_end))
            }
            TokenSource::Legacy(stream) => {
                let consumed = &stream.as_slice()[consumed_start as usize..consumed_end as usize];
                let first_token = match consumed.first() {
                    Some(token) if !token.is_trivia() => token,
                    _ => consumed
                        .iter()
                        .find(|token| !token.is_trivia())
                        .expect("a consumed source span requires one semantic token"),
                };
                let last_token = if consumed.len() == 1 {
                    first_token
                } else {
                    consumed
                        .iter()
                        .rev()
                        .find(|token| !token.is_trivia())
                        .expect("a consumed source span requires one semantic token")
                };
                SourceSpan::new(
                    self.source_id,
                    Span::new(first_token.span.start, last_token.span.end),
                )
            }
        }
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
            let token = self.stream.token_at(self.start);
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
        let matched = match self.stream {
            TokenSource::Compact(compact) => {
                compact.kinds[self.start as usize] == encode_keyword_code(keyword)
            }
            TokenSource::Legacy(stream) => {
                stream.as_slice()[self.start as usize].keyword() == Some(keyword)
            }
        };
        if matched {
            Ok(self.advanced_range(self.start + 1, self.end))
        } else {
            let token = self.stream.token_at(self.start);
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
        let matched = match self.stream {
            TokenSource::Compact(compact) => {
                compact.kinds[self.start as usize] == encode_punctuation_code(punctuation)
            }
            TokenSource::Legacy(stream) => {
                stream.as_slice()[self.start as usize].punctuation() == Some(punctuation)
            }
        };
        if matched {
            Ok(self.advanced_range(self.start + 1, self.end))
        } else {
            let token = self.stream.token_at(self.start);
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
        let mut paren_depth = 0usize;
        let mut bracket_depth = 0usize;
        let mut brace_depth = 0usize;
        match self.stream {
            TokenSource::Compact(compact) => {
                const LEFT_PAREN: u8 = encode_punctuation_code(PunctuationKind::LeftParen);
                const RIGHT_PAREN: u8 = encode_punctuation_code(PunctuationKind::RightParen);
                const LEFT_BRACKET: u8 = encode_punctuation_code(PunctuationKind::LeftBracket);
                const RIGHT_BRACKET: u8 = encode_punctuation_code(PunctuationKind::RightBracket);
                const LEFT_BRACE: u8 = encode_punctuation_code(PunctuationKind::LeftBrace);
                const RIGHT_BRACE: u8 = encode_punctuation_code(PunctuationKind::RightBrace);
                const COMMA: u8 = encode_punctuation_code(PunctuationKind::Comma);
                for &code in &compact.kinds[self.start as usize..self.end as usize] {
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
            }
            TokenSource::Legacy(stream) => {
                for token in &stream.as_slice()[self.start as usize..self.end as usize] {
                    match token.punctuation() {
                        Some(PunctuationKind::LeftParen) => paren_depth += 1,
                        Some(PunctuationKind::RightParen) => {
                            paren_depth = paren_depth.saturating_sub(1);
                            if paren_depth == 0 {
                                return false;
                            }
                        }
                        Some(PunctuationKind::LeftBracket) => bracket_depth += 1,
                        Some(PunctuationKind::RightBracket) => {
                            bracket_depth = bracket_depth.saturating_sub(1)
                        }
                        Some(PunctuationKind::LeftBrace) => brace_depth += 1,
                        Some(PunctuationKind::RightBrace) => {
                            brace_depth = brace_depth.saturating_sub(1)
                        }
                        Some(PunctuationKind::Comma)
                            if paren_depth == 1 && bracket_depth == 0 && brace_depth == 0 =>
                        {
                            return true;
                        }
                        _ => {}
                    }
                }
            }
        }
        false
    }

    pub(crate) fn take_contextual(self, name: &str) -> Result<Self, ParseError> {
        if self.start >= self.end {
            return Err(diagnostics::unexpected_eof(self, "token"));
        }
        let is_word = match self.stream {
            TokenSource::Compact(compact) => {
                is_identifier_or_keyword_code(compact.kinds[self.start as usize])
            }
            TokenSource::Legacy(stream) => matches!(
                stream.as_slice()[self.start as usize].kind,
                TokenKind::Identifier | TokenKind::Keyword(_)
            ),
        };
        if is_word && self.stream.spelling_at(self.start) == name {
            Ok(self.advanced_range(self.start + 1, self.end))
        } else {
            let token = self.stream.token_at(self.start);
            Err(diagnostics::expected(self, token, format!("`{name}`")))
        }
    }

    #[inline(always)]
    pub(crate) fn take_identifier(self) -> Result<(Identifier, Self), ParseError> {
        if self.start >= self.end {
            return Err(diagnostics::unexpected_eof(self, "token"));
        }
        let is_ident = match self.stream {
            TokenSource::Compact(compact) => {
                is_identifier_for_parser_code(compact.kinds[self.start as usize])
            }
            TokenSource::Legacy(stream) => {
                is_identifier_token_kind(stream.as_slice()[self.start as usize].kind)
            }
        };
        if is_ident {
            let span = SourceSpan::new(self.source_id, self.stream.span_at(self.start));
            let rest = self.advanced_range(self.start + 1, self.end);
            Ok((Identifier::source_backed(self.source_owner, span), rest))
        } else {
            let token = self.stream.token_at(self.start);
            Err(diagnostics::expected(self, token, "identifier"))
        }
    }

    /// The `..` that ends a data pattern, kept as the two bytes it spans so
    /// later stages can point at it.
    pub(crate) fn take_rest_marker(self) -> Result<(Identifier, Self), ParseError> {
        if self.start >= self.end {
            return Err(diagnostics::unexpected_eof(self, "token"));
        }
        let matched = match self.stream {
            TokenSource::Compact(compact) => {
                compact.kinds[self.start as usize]
                    == encode_punctuation_code(PunctuationKind::DotDot)
            }
            TokenSource::Legacy(stream) => {
                stream.as_slice()[self.start as usize].punctuation()
                    == Some(PunctuationKind::DotDot)
            }
        };
        if matched {
            let span = SourceSpan::new(self.source_id, self.stream.span_at(self.start));
            let rest = self.advanced_range(self.start + 1, self.end);
            Ok((Identifier::source_backed(self.source_owner, span), rest))
        } else {
            let token = self.stream.token_at(self.start);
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
        let integer_kind = match self.stream {
            TokenSource::Compact(compact) => {
                decode_integer_literal_kind(compact.kinds[self.start as usize])
            }
            TokenSource::Legacy(stream) => {
                stream.as_slice()[self.start as usize].integer_literal_kind()
            }
        };
        let Some(integer_kind) = integer_kind else {
            let token = self.stream.token_at(self.start);
            return Err(diagnostics::expected(self, token, expected));
        };
        let integer_spelling = self.stream.spelling_at(self.start);
        let literal = parse_integer_literal(integer_spelling, integer_kind).map_err(|message| {
            ParseError::with_kind(
                crate::ParseRefusalKind::InvalidIntegerLiteral,
                message,
                SourceSpan::new(self.source_id, self.stream.span_at(self.start)),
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
        if let Some(bytes) = self.stream.literal_slice_at(self.start) {
            let value = std::str::from_utf8(bytes).map_err(|_| {
                ParseError::with_kind(
                    crate::ParseRefusalKind::RawByteStringNotAllowed,
                    "raw byte string literal requires the terminal byte-sequence lowering path",
                    SourceSpan::new(self.source_id, self.stream.span_at(self.start)),
                )
            })?;
            Ok((
                value.to_owned(),
                self.advanced_range(self.start + 1, self.end),
            ))
        } else {
            let token = self.stream.token_at(self.start);
            Err(diagnostics::expected(self, token, "string literal"))
        }
    }

    pub(crate) fn take_string_bytes(self) -> Result<(source_text::SourceBytes, Self), ParseError> {
        if self.start >= self.end {
            return Err(diagnostics::unexpected_eof(self, "token"));
        }
        if let Some(bytes) = self.stream.literal_bytes_at(self.start) {
            Ok((bytes, self.advanced_range(self.start + 1, self.end)))
        } else {
            let token = self.stream.token_at(self.start);
            Err(diagnostics::expected(self, token, "string literal"))
        }
    }

    pub(crate) fn take_float_text(self) -> Result<(FloatSpelling, Self), ParseError> {
        if self.start >= self.end {
            return Err(diagnostics::unexpected_eof(self, "token"));
        }
        let float_kind = match self.stream {
            TokenSource::Compact(compact) => {
                decode_float_literal_kind(compact.kinds[self.start as usize])
            }
            TokenSource::Legacy(stream) => {
                stream.as_slice()[self.start as usize].float_literal_kind()
            }
        };
        if let Some(float_kind) = float_kind {
            let float_source_span =
                SourceSpan::new(self.source_id, self.stream.span_at(self.start));
            validate_float_literal(self.stream.spelling_at(self.start), float_kind).map_err(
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
            let token = self.stream.token_at(self.start);
            Err(diagnostics::expected(self, token, "float literal"))
        }
    }

    pub(crate) fn expected_one_of_here(self, expected: &[&str]) -> ParseError {
        diagnostics::expected_one_of_here(self, expected)
    }

    #[inline(always)]
    pub(crate) fn at_keyword(&self, keyword: KeywordKind) -> bool {
        if self.start >= self.end {
            return false;
        }
        match self.stream {
            TokenSource::Compact(compact) => {
                compact.kinds[self.start as usize] == encode_keyword_code(keyword)
            }
            TokenSource::Legacy(stream) => {
                stream.as_slice()[self.start as usize].keyword() == Some(keyword)
            }
        }
    }

    #[inline(always)]
    pub(crate) fn at_punctuation(&self, punctuation: PunctuationKind) -> bool {
        if self.start >= self.end {
            return false;
        }
        match self.stream {
            TokenSource::Compact(compact) => {
                compact.kinds[self.start as usize] == encode_punctuation_code(punctuation)
            }
            TokenSource::Legacy(stream) => {
                stream.as_slice()[self.start as usize].punctuation() == Some(punctuation)
            }
        }
    }

    #[inline(always)]
    pub(crate) fn at_identifier(&self) -> bool {
        if self.start >= self.end {
            return false;
        }
        match self.stream {
            TokenSource::Compact(compact) => compact.kinds[self.start as usize] == KIND_IDENTIFIER,
            TokenSource::Legacy(stream) => {
                stream.as_slice()[self.start as usize].kind == TokenKind::Identifier
            }
        }
    }

    #[inline(always)]
    pub(crate) fn at_string_literal(&self) -> bool {
        if self.start >= self.end {
            return false;
        }
        match self.stream {
            TokenSource::Compact(compact) => {
                compact.kinds[self.start as usize] == KIND_STRING_LITERAL
            }
            TokenSource::Legacy(stream) => {
                stream.as_slice()[self.start as usize].kind == TokenKind::StringLiteral
            }
        }
    }

    #[inline(always)]
    pub(crate) fn at_float(&self) -> bool {
        if self.start >= self.end {
            return false;
        }
        match self.stream {
            TokenSource::Compact(compact) => is_float_code(compact.kinds[self.start as usize]),
            TokenSource::Legacy(stream) => stream.as_slice()[self.start as usize]
                .float_literal_kind()
                .is_some(),
        }
    }

    /// A right shift is two `>` with no byte between them; `> >` is not one
    /// (wiki/spec/language/expressions.md). Returns the span of the pair and
    /// the cursor after it.
    pub(crate) fn take_right_shift(self) -> Option<(SourceSpan, Self)> {
        if self.start + 1 >= self.end {
            return None;
        }
        let first_idx = self.start;
        let second_idx = self.start + 1;
        match self.stream {
            TokenSource::Compact(compact) => {
                const GT: u8 = encode_punctuation_code(PunctuationKind::Greater);
                if compact.kinds[first_idx as usize] == GT
                    && compact.kinds[second_idx as usize] == GT
                    && compact.starts[first_idx as usize + 1] == compact.starts[second_idx as usize]
                {
                    let span = Span::new(
                        compact.starts[first_idx as usize] as usize,
                        compact.starts[second_idx as usize + 1] as usize,
                    );
                    Some((
                        SourceSpan::new(self.source_id, span),
                        self.advanced_range(second_idx + 1, self.end),
                    ))
                } else {
                    None
                }
            }
            TokenSource::Legacy(stream) => {
                let tokens = stream.as_slice();
                let first = &tokens[first_idx as usize];
                let second = &tokens[second_idx as usize];
                let touching = first.punctuation() == Some(PunctuationKind::Greater)
                    && second.punctuation() == Some(PunctuationKind::Greater)
                    && first.span.end == second.span.start;
                touching.then(|| {
                    (
                        SourceSpan::new(
                            self.source_id,
                            Span::new(first.span.start, second.span.end),
                        ),
                        self.advanced_range(second_idx + 1, self.end),
                    )
                })
            }
        }
    }

    pub(crate) fn at_expression_arguments(&self) -> bool {
        if !self.at_punctuation(PunctuationKind::ColonColon) {
            return false;
        }
        let Some(next) = self.peek_semantic_index(1) else {
            return false;
        };
        match self.stream {
            TokenSource::Compact(compact) => {
                compact.kinds[next as usize] == encode_punctuation_code(PunctuationKind::Less)
            }
            TokenSource::Legacy(stream) => {
                stream.as_slice()[next as usize].punctuation() == Some(PunctuationKind::Less)
            }
        }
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
        let mut angles = 0usize;
        let mut groups = 0usize;
        match self.stream {
            TokenSource::Compact(compact) => {
                const LP: u8 = encode_punctuation_code(PunctuationKind::LeftParen);
                const LB: u8 = encode_punctuation_code(PunctuationKind::LeftBracket);
                const LBR: u8 = encode_punctuation_code(PunctuationKind::LeftBrace);
                const RP: u8 = encode_punctuation_code(PunctuationKind::RightParen);
                const RB: u8 = encode_punctuation_code(PunctuationKind::RightBracket);
                const RBR: u8 = encode_punctuation_code(PunctuationKind::RightBrace);
                const SEMI: u8 = encode_punctuation_code(PunctuationKind::Semicolon);
                const LT: u8 = encode_punctuation_code(PunctuationKind::Less);
                const GT: u8 = encode_punctuation_code(PunctuationKind::Greater);
                for (offset, &code) in compact.kinds[self.start as usize..self.end as usize]
                    .iter()
                    .enumerate()
                {
                    match code {
                        LP | LB | LBR => groups += 1,
                        RP | RB | RBR => groups = groups.checked_sub(1)?,
                        SEMI if groups == 0 => return None,
                        LT if groups == 0 => angles += 1,
                        GT if groups == 0 => {
                            angles -= 1;
                            if angles == 0 {
                                return Some(
                                    self.advanced_range(self.start + offset as u32 + 1, self.end),
                                );
                            }
                        }
                        _ => {}
                    }
                }
            }
            TokenSource::Legacy(stream) => {
                for (offset, token) in stream.as_slice()[self.start as usize..self.end as usize]
                    .iter()
                    .enumerate()
                {
                    let Some(punctuation) = token.punctuation() else {
                        continue;
                    };
                    match punctuation {
                        PunctuationKind::LeftParen
                        | PunctuationKind::LeftBracket
                        | PunctuationKind::LeftBrace => groups += 1,
                        PunctuationKind::RightParen
                        | PunctuationKind::RightBracket
                        | PunctuationKind::RightBrace => groups = groups.checked_sub(1)?,
                        PunctuationKind::Semicolon if groups == 0 => return None,
                        PunctuationKind::Less if groups == 0 => angles += 1,
                        PunctuationKind::Greater if groups == 0 => {
                            angles -= 1;
                            if angles == 0 {
                                return Some(
                                    self.advanced_range(self.start + offset as u32 + 1, self.end),
                                );
                            }
                        }
                        _ => {}
                    }
                }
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
                after_bar.stream.spelling_at(after_bar.start),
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
    pub(crate) fn at_contextual(&self, name: &str) -> bool {
        if self.start >= self.end {
            return false;
        }
        let is_word = match self.stream {
            TokenSource::Compact(compact) => {
                is_identifier_or_keyword_code(compact.kinds[self.start as usize])
            }
            TokenSource::Legacy(stream) => matches!(
                stream.as_slice()[self.start as usize].kind,
                TokenKind::Identifier | TokenKind::Keyword(_)
            ),
        };
        is_word && self.stream.spelling_at(self.start) == name
    }

    pub(crate) fn at_contract_continuation_keyword(&self) -> bool {
        if self.start >= self.end {
            return false;
        }
        let is_word = match self.stream {
            TokenSource::Compact(compact) => {
                is_identifier_or_keyword_code(compact.kinds[self.start as usize])
            }
            TokenSource::Legacy(stream) => matches!(
                stream.as_slice()[self.start as usize].kind,
                TokenKind::Identifier | TokenKind::Keyword(_)
            ),
        };
        is_word
            && matches!(
                self.stream.spelling_at(self.start),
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
            && !self.clause_word_is_an_operand()
    }

    /// These clause words are not reserved, so a parameter may carry
    /// one of them and appear as the subject of a proposition:
    /// `requires boundary <= 4`. No clause is followed by an infix or
    /// projection operator, so that next token tells the two apart.
    /// The one clause that is, the installation bound
    /// `reaches <= Bound`, keeps its clause reading.
    pub(crate) fn clause_word_is_an_operand(&self) -> bool {
        let Some(next_idx) = self.peek_semantic_index(1) else {
            return false;
        };
        let next_kind = self.stream.kind_at(next_idx);
        if next_kind == TokenKind::Keyword(KeywordKind::As)
            || (next_kind == TokenKind::Identifier && self.stream.spelling_at(next_idx) == "in")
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
            && self
                .peek_semantic_index(1)
                .is_some_and(|next_idx| match self.stream {
                    TokenSource::Compact(compact) => {
                        let code = compact.kinds[next_idx as usize];
                        is_identifier_or_keyword_code(code)
                            || code == encode_punctuation_code(PunctuationKind::At)
                    }
                    TokenSource::Legacy(stream) => {
                        let token = &stream.as_slice()[next_idx as usize];
                        matches!(token.kind, TokenKind::Identifier | TokenKind::Keyword(_))
                            || token.punctuation() == Some(PunctuationKind::At)
                    }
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
            && self.stream.spelling_at(self.start) == name
            && self
                .peek_semantic_index(1)
                .is_some_and(|token_index| match self.stream {
                    TokenSource::Compact(compact) => {
                        compact.kinds[token_index as usize] == KIND_STRING_LITERAL
                    }
                    TokenSource::Legacy(stream) => {
                        stream.as_slice()[token_index as usize].is_string_literal()
                    }
                })
    }

    pub(crate) fn at_identifier_then_contextual(&self, name: &str) -> bool {
        self.at_identifier()
            && self.peek_semantic_index(1).is_some_and(|token_index| {
                let is_word = match self.stream {
                    TokenSource::Compact(compact) => {
                        is_identifier_or_keyword_code(compact.kinds[token_index as usize])
                    }
                    TokenSource::Legacy(stream) => matches!(
                        stream.as_slice()[token_index as usize].kind,
                        TokenKind::Identifier | TokenKind::Keyword(_)
                    ),
                };
                is_word && self.stream.spelling_at(token_index) == name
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
        let Some(word_idx) = self.peek_semantic_index(1) else {
            return false;
        };
        let is_word = match self.stream {
            TokenSource::Compact(compact) => {
                is_identifier_or_keyword_code(compact.kinds[word_idx as usize])
            }
            TokenSource::Legacy(stream) => matches!(
                stream.as_slice()[word_idx as usize].kind,
                TokenKind::Identifier | TokenKind::Keyword(_)
            ),
        };
        if !is_word || !matches!(self.stream.spelling_at(word_idx), "decreases" | "increases") {
            return false;
        }
        let after_word = skip_trivia(self.stream, word_idx + 1, self.end);
        if after_word >= self.end {
            return false;
        }
        match self.stream {
            TokenSource::Compact(compact) => {
                is_identifier_for_parser_code(compact.kinds[after_word as usize])
            }
            TokenSource::Legacy(stream) => {
                is_identifier_token_kind(stream.as_slice()[after_word as usize].kind)
            }
        }
    }

    pub(crate) fn at_contextual_then_name(&self, name: &str) -> bool {
        self.at_contextual(name)
            && self
                .peek_semantic_index(1)
                .is_some_and(|token_index| match self.stream {
                    TokenSource::Compact(compact) => {
                        is_identifier_for_parser_code(compact.kinds[token_index as usize])
                    }
                    TokenSource::Legacy(stream) => {
                        is_identifier_token_kind(stream.as_slice()[token_index as usize].kind)
                    }
                })
    }

    #[inline(always)]
    pub(crate) fn at_name_like(&self) -> bool {
        if self.start >= self.end {
            return false;
        }
        match self.stream {
            TokenSource::Compact(compact) => {
                is_identifier_for_parser_code(compact.kinds[self.start as usize])
            }
            TokenSource::Legacy(stream) => {
                is_identifier_token_kind(stream.as_slice()[self.start as usize].kind)
            }
        }
    }

    #[inline(always)]
    pub(crate) fn at_integer(&self) -> bool {
        if self.start >= self.end {
            return false;
        }
        match self.stream {
            TokenSource::Compact(compact) => is_integer_code(compact.kinds[self.start as usize]),
            TokenSource::Legacy(stream) => stream.as_slice()[self.start as usize]
                .integer_literal_kind()
                .is_some(),
        }
    }

    pub(crate) fn at_same_stack_demand(&self) -> bool {
        self.at_contextual("stack")
            && self
                .peek_semantic_index(1)
                .is_some_and(|token_index| match self.stream {
                    TokenSource::Compact(compact) => {
                        is_integer_code(compact.kinds[token_index as usize])
                    }
                    TokenSource::Legacy(stream) => stream.as_slice()[token_index as usize]
                        .integer_literal_kind()
                        .is_some(),
                })
            && self.peek_semantic_index(2).is_some_and(|token_index| {
                let is_word = match self.stream {
                    TokenSource::Compact(compact) => {
                        is_identifier_or_keyword_code(compact.kinds[token_index as usize])
                    }
                    TokenSource::Legacy(stream) => matches!(
                        stream.as_slice()[token_index as usize].kind,
                        TokenKind::Identifier | TokenKind::Keyword(_)
                    ),
                };
                is_word && self.stream.spelling_at(token_index) == "bytes"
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
        let mut paren_depth = 0usize;
        let mut bracket_depth = 0usize;
        let mut brace_depth = 0usize;
        match self.stream {
            TokenSource::Compact(compact) => {
                let target = encode_punctuation_code(delimiter);
                const LP: u8 = encode_punctuation_code(PunctuationKind::LeftParen);
                const RP: u8 = encode_punctuation_code(PunctuationKind::RightParen);
                const LB: u8 = encode_punctuation_code(PunctuationKind::LeftBracket);
                const RB: u8 = encode_punctuation_code(PunctuationKind::RightBracket);
                const LBR: u8 = encode_punctuation_code(PunctuationKind::LeftBrace);
                const RBR: u8 = encode_punctuation_code(PunctuationKind::RightBrace);
                for (index, &code) in compact.kinds[self.start as usize..self.end as usize]
                    .iter()
                    .enumerate()
                {
                    if code == target && (paren_depth | bracket_depth | brace_depth) == 0 {
                        return Some(index);
                    }
                    match code {
                        LP => paren_depth += 1,
                        RP => paren_depth = paren_depth.saturating_sub(1),
                        LB => bracket_depth += 1,
                        RB => bracket_depth = bracket_depth.saturating_sub(1),
                        LBR => brace_depth += 1,
                        RBR => brace_depth = brace_depth.saturating_sub(1),
                        _ => {}
                    }
                }
            }
            TokenSource::Legacy(stream) => {
                for (index, token) in stream.as_slice()[self.start as usize..self.end as usize]
                    .iter()
                    .enumerate()
                {
                    let Some(punctuation) = token.punctuation() else {
                        continue;
                    };
                    if punctuation == delimiter && (paren_depth | bracket_depth | brace_depth) == 0
                    {
                        return Some(index);
                    }
                    match punctuation {
                        PunctuationKind::LeftParen => paren_depth += 1,
                        PunctuationKind::RightParen => paren_depth = paren_depth.saturating_sub(1),
                        PunctuationKind::LeftBracket => bracket_depth += 1,
                        PunctuationKind::RightBracket => {
                            bracket_depth = bracket_depth.saturating_sub(1);
                        }
                        PunctuationKind::LeftBrace => brace_depth += 1,
                        PunctuationKind::RightBrace => brace_depth = brace_depth.saturating_sub(1),
                        _ => {}
                    }
                }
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
        match self.stream {
            TokenSource::Compact(compact) => decode_punctuation(compact.kinds[index as usize]),
            TokenSource::Legacy(stream) => stream.as_slice()[index as usize].punctuation(),
        }
    }
}

pub(crate) struct TokenIter<'tokens, 'source> {
    stream: TokenSource<'tokens, 'source>,
    index: u32,
    end: u32,
}

impl Iterator for TokenIter<'_, '_> {
    type Item = TokenView;

    #[inline(always)]
    fn next(&mut self) -> Option<Self::Item> {
        if self.index < self.end {
            let token = self.stream.token_at(self.index);
            self.index += 1;
            Some(token)
        } else {
            None
        }
    }
}

#[inline(always)]
pub(crate) fn is_identifier_token_kind(kind: TokenKind) -> bool {
    match kind {
        TokenKind::Identifier => true,
        TokenKind::Keyword(keyword) => keyword != KeywordKind::SelfValue,
        _ => false,
    }
}

#[inline(always)]
fn skip_trivia_compact(kinds: &[u8], mut index: u32, end: u32) -> u32 {
    while index < end && is_trivia_code(kinds[index as usize]) {
        index += 1;
    }
    index
}

#[inline(always)]
fn skip_trivia_legacy(tokens: &[Token], mut index: u32, end: u32) -> u32 {
    while index < end && tokens[index as usize].is_trivia() {
        index += 1;
    }
    index
}

#[inline(always)]
fn skip_trivia(stream: TokenSource<'_, '_>, index: u32, end: u32) -> u32 {
    match stream {
        TokenSource::Compact(compact) => skip_trivia_compact(compact.kinds, index, end),
        TokenSource::Legacy(legacy) => skip_trivia_legacy(legacy.as_slice(), index, end),
    }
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

#[cfg(test)]
mod compact_codec_tests {
    use crate::token_input::compact;
    use tokens::{
        CommentKind, FloatLiteralKind, IntegerLiteralKind, KeywordKind, NumericBase,
        NumericLiteralKind, PunctuationKind, TokenKind,
    };

    #[test]
    fn parser_compact_codec_matches_source_lexer_exhaustively() {
        let mut all = vec![
            TokenKind::Identifier,
            TokenKind::StringLiteral,
            TokenKind::Whitespace,
            TokenKind::Comment(CommentKind::Line),
            TokenKind::Comment(CommentKind::Block),
        ];
        for keyword in [
            KeywordKind::As,
            KeywordKind::CallingConvention,
            KeywordKind::Capability,
            KeywordKind::Contains,
            KeywordKind::Data,
            KeywordKind::Else,
            KeywordKind::False,
            KeywordKind::Foreign,
            KeywordKind::Host,
            KeywordKind::If,
            KeywordKind::Let,
            KeywordKind::Library,
            KeywordKind::Loop,
            KeywordKind::Machine,
            KeywordKind::Match,
            KeywordKind::Owns,
            KeywordKind::Platform,
            KeywordKind::Public,
            KeywordKind::Return,
            KeywordKind::SelfValue,
            KeywordKind::State,
            KeywordKind::Struct,
            KeywordKind::Target,
            KeywordKind::Transition,
            KeywordKind::True,
            KeywordKind::Use,
            KeywordKind::When,
            KeywordKind::While,
        ] {
            all.push(TokenKind::Keyword(keyword));
        }
        for punctuation in [
            PunctuationKind::PlusWrapping,
            PunctuationKind::PlusSaturating,
            PunctuationKind::PlusTrapping,
            PunctuationKind::PlusEqual,
            PunctuationKind::Plus,
            PunctuationKind::MinusWrapping,
            PunctuationKind::MinusSaturating,
            PunctuationKind::MinusTrapping,
            PunctuationKind::Arrow,
            PunctuationKind::MinusEqual,
            PunctuationKind::Minus,
            PunctuationKind::AsteriskWrapping,
            PunctuationKind::AsteriskSaturating,
            PunctuationKind::AsteriskTrapping,
            PunctuationKind::AsteriskEqual,
            PunctuationKind::Asterisk,
            PunctuationKind::SlashWrapping,
            PunctuationKind::SlashSaturating,
            PunctuationKind::SlashTrapping,
            PunctuationKind::SlashEqual,
            PunctuationKind::Slash,
            PunctuationKind::PercentWrapping,
            PunctuationKind::PercentSaturating,
            PunctuationKind::PercentTrapping,
            PunctuationKind::PercentEqual,
            PunctuationKind::Percent,
            PunctuationKind::LessLessWrapping,
            PunctuationKind::LessLessSaturating,
            PunctuationKind::LessLessTrapping,
            PunctuationKind::LessLess,
            PunctuationKind::LessEqual,
            PunctuationKind::Less,
            PunctuationKind::ColonColon,
            PunctuationKind::Colon,
            PunctuationKind::DotDotEqual,
            PunctuationKind::DotDot,
            PunctuationKind::Dot,
            PunctuationKind::EqualEqual,
            PunctuationKind::Equal,
            PunctuationKind::ExclamationEqual,
            PunctuationKind::Exclamation,
            PunctuationKind::GreaterEqual,
            PunctuationKind::Greater,
            PunctuationKind::Backslash,
            PunctuationKind::Dollar,
            PunctuationKind::At,
            PunctuationKind::AndAnd,
            PunctuationKind::Ampersand,
            PunctuationKind::PipePipe,
            PunctuationKind::Pipe,
            PunctuationKind::Apostrophe,
            PunctuationKind::Caret,
            PunctuationKind::Comma,
            PunctuationKind::Hash,
            PunctuationKind::LeftBrace,
            PunctuationKind::LeftBracket,
            PunctuationKind::LeftParen,
            PunctuationKind::RightBrace,
            PunctuationKind::RightBracket,
            PunctuationKind::RightParen,
            PunctuationKind::Semicolon,
            PunctuationKind::Question,
            PunctuationKind::Tilde,
        ] {
            all.push(TokenKind::Punctuation(punctuation));
        }
        for base in [
            NumericBase::Binary,
            NumericBase::Octal,
            NumericBase::Decimal,
            NumericBase::Hexadecimal,
        ] {
            for empty_digits in [false, true] {
                for has_suffix in [false, true] {
                    all.push(TokenKind::NumericLiteral(NumericLiteralKind::Integer(
                        IntegerLiteralKind {
                            base,
                            empty_digits,
                            has_suffix,
                        },
                    )));
                }
            }
        }
        for has_exponent in [false, true] {
            for empty_exponent in [false, true] {
                for has_suffix in [false, true] {
                    all.push(TokenKind::NumericLiteral(NumericLiteralKind::Float(
                        FloatLiteralKind {
                            has_exponent,
                            empty_exponent,
                            has_suffix,
                        },
                    )));
                }
            }
        }

        for kind in all {
            let lexer_code = source_lexer::CompactTokenKind::from_token_kind(kind).0;
            assert_eq!(compact::decode_token_kind(lexer_code), kind);
            assert_eq!(
                compact::is_trivia_code(lexer_code),
                matches!(kind, TokenKind::Whitespace | TokenKind::Comment(_))
            );
            if let TokenKind::Keyword(keyword) = kind {
                assert_eq!(compact::encode_keyword_code(keyword), lexer_code);
            }
            if let TokenKind::Punctuation(punctuation) = kind {
                assert_eq!(compact::encode_punctuation_code(punctuation), lexer_code);
                assert_eq!(compact::decode_punctuation(lexer_code), Some(punctuation));
            }
            if let TokenKind::NumericLiteral(NumericLiteralKind::Integer(int)) = kind {
                assert!(compact::is_integer_code(lexer_code));
                assert_eq!(compact::decode_integer_literal_kind(lexer_code), Some(int));
            }
            if let TokenKind::NumericLiteral(NumericLiteralKind::Float(flt)) = kind {
                assert!(compact::is_float_code(lexer_code));
                assert_eq!(compact::decode_float_literal_kind(lexer_code), Some(flt));
            }
        }
    }
}
