// Comment, line, indent, and inline token emission helpers for the source formatter.

use super::super::stream::Comment;
use super::Printer;
use source_syntax::tokens::{KeywordKind, PunctuationKind, TokenKind};

impl<'a> Printer<'a> {
    #[inline]
    pub(super) fn generic_bracket_partner(&self, token_index: usize) -> u32 {
        self.matching_generic_bracket_indexes
            .get(token_index)
            .copied()
            .unwrap_or(0)
    }

    pub(super) fn output_byte_column(&self) -> usize {
        self.output.len() - self.output_line_start_byte_offset
    }

    // Trim trailing spaces and tabs before pushing `\n` so blank lines and
    // flushed comments never leave trailing whitespace.
    pub(super) fn push_newline(&mut self) {
        let trimmed_len = self.output.trim_end_matches([' ', '\t']).len();
        self.output.truncate(trimmed_len);
        self.output.push('\n');
        self.output_line_start_byte_offset = self.output.len();
    }

    pub(super) fn line_has_only_indent(&self) -> bool {
        self.output.as_bytes()[self.output_line_start_byte_offset..]
            .iter()
            .all(|&byte| byte == b' ')
    }

    pub(super) fn push_indent(&mut self, mut indent: usize) {
        const SPACES: &str = "                                                                ";
        while indent >= SPACES.len() {
            self.output.push_str(SPACES);
            indent -= SPACES.len();
        }
        if indent > 0 {
            self.output.push_str(&SPACES[..indent]);
        }
    }

    pub(super) fn start_line(&mut self, indent: usize) {
        if !self.output.is_empty() && !self.output.ends_with('\n') {
            self.push_newline();
        }
        self.push_indent(indent);
    }

    pub(super) fn ensure_blank_line(&mut self) {
        if self.output.is_empty() || self.rules.max_blank_lines == 0 {
            return;
        }
        if !self.output.ends_with('\n') {
            self.push_newline();
        }
        if !self.output.ends_with("\n\n") {
            self.output.push('\n');
            self.output_line_start_byte_offset = self.output.len();
        }
    }

    pub(super) fn emit_leading_comments_and_blank_lines(
        &mut self,
        token_index: usize,
        indent: usize,
        allow_leading_blank_line: bool,
    ) {
        let token = &self.tokens[token_index];
        let leading_comments = self.formatter_tokens.leading_comments(token_index);
        if !leading_comments.is_empty() {
            for (comment_index, comment) in leading_comments.iter().enumerate() {
                if (comment_index > 0 || allow_leading_blank_line) && comment.blank_line_before {
                    self.ensure_blank_line();
                }
                self.start_line(indent);
                self.output.push_str(comment.text);
                self.push_newline();
            }
            if token.blank_line_before() {
                self.ensure_blank_line();
            }
        } else if allow_leading_blank_line && token.blank_line_before() {
            self.ensure_blank_line();
        }
    }

    pub(super) fn emit_inline_comments_before(&mut self, token_index: usize) {
        let inline_comments = self.formatter_tokens.inline_comments_before(token_index);
        if inline_comments.is_empty() {
            return;
        }
        // When a code token begins a fresh line (for example the first statement
        // after `{` in `machine f() {/* c */ x = 1;}`), promote its same-line
        // block comments onto their own indented lines immediately so pass 1
        // matches pass 2's leading-comment layout.
        if self.line_has_only_indent() {
            let line_indent = self.output_byte_column();
            for comment in inline_comments {
                self.output.push_str(comment.text);
                self.push_newline();
                self.push_indent(line_indent);
            }
            return;
        }
        for comment in inline_comments {
            if !self.output.is_empty() && !self.output.ends_with([' ', '\n', '(', '[']) {
                self.output.push(' ');
            }
            self.output.push_str(comment.text);
            self.output.push(' ');
        }
    }

    /// Emit leading and inline comments attached to a multiline closing delimiter
    /// at `inner_indent`, then emit the closing delimiter itself at `outer_indent`.
    pub(super) fn emit_closing_delimiter(
        &mut self,
        close_token_index: usize,
        inner_indent: usize,
        outer_indent: usize,
    ) {
        self.emit_leading_comments_and_blank_lines(close_token_index, inner_indent, false);
        for comment in self
            .formatter_tokens
            .inline_comments_before(close_token_index)
        {
            self.start_line(inner_indent);
            self.output.push_str(comment.text);
            self.push_newline();
        }
        self.start_line(outer_indent);
        self.output.push_str(self.tokens[close_token_index].text);
    }

    pub(super) fn emit_trailing_comment(&mut self, token_index: usize) {
        if let Some(comment) = self.formatter_tokens.trailing_comment(token_index) {
            self.output.push(' ');
            self.output.push_str(comment.text);
        }
    }

    pub(super) fn emit_end_of_file_comments(&mut self, end_of_file_comments: &[Comment<'a>]) {
        for comment in end_of_file_comments {
            if comment.blank_line_before {
                self.ensure_blank_line();
            } else if !self.output.is_empty() && !self.output.ends_with('\n') {
                self.push_newline();
            }
            self.output.push_str(comment.text);
            self.push_newline();
        }
    }

    /// Emit a single code token's raw text plus any inline comments before it.
    pub(super) fn emit_token_text(&mut self, token_index: usize) {
        self.emit_inline_comments_before(token_index);
        self.output.push_str(self.tokens[token_index].text);
    }

    /// Emit any trailing comment on `previous_token_index`, any leading comments on `token_index`,
    /// or the appropriate inline spacing between them. Never drops a comment.
    pub(super) fn emit_token_gap(
        &mut self,
        previous_token_index: Option<usize>,
        token_index: usize,
        indent: usize,
        is_first_token_in_span: bool,
    ) {
        let mut comments_require_line_break = false;
        if let Some(previous_comment_token_index) = previous_token_index
            && self.tokens[previous_comment_token_index].has_trailing_comment()
        {
            self.emit_trailing_comment(previous_comment_token_index);
            comments_require_line_break = true;
        }
        if !is_first_token_in_span && self.tokens[token_index].has_leading_comments() {
            self.emit_leading_comments_and_blank_lines(token_index, indent, false);
            comments_require_line_break = true;
        }
        if comments_require_line_break {
            self.start_line(indent);
        } else if let Some(previous_spacing_token_index) = previous_token_index
            && self.needs_space_between_tokens(previous_spacing_token_index, token_index)
        {
            self.output.push(' ');
        }
    }

    /// Emit a token inside a single-line span, flushing any trailing or leading
    /// comments safely onto their own line so no comment is ever lost.
    pub(super) fn emit_token_in_expression(
        &mut self,
        token_index: usize,
        previous_token_index: Option<usize>,
        indent: usize,
        is_first_expression_token: bool,
    ) {
        self.emit_token_gap(
            previous_token_index,
            token_index,
            indent,
            is_first_expression_token,
        );
        self.emit_token_text(token_index);
    }

    pub(super) fn format_inline_tokens(
        &mut self,
        start_token_index: usize,
        end_token_index: usize,
        indent: usize,
    ) {
        let mut previous_token_index: Option<usize> = None;
        for token_index in start_token_index..end_token_index {
            self.emit_token_in_expression(
                token_index,
                previous_token_index,
                indent,
                token_index == start_token_index,
            );
            previous_token_index = Some(token_index);
        }
    }

    // --- Spacing rules ------------------------------------------------------

    pub(super) fn needs_space_between_tokens(
        &self,
        previous_token_index: usize,
        current_token_index: usize,
    ) -> bool {
        let previous_token = &self.tokens[previous_token_index];
        let current_token = &self.tokens[current_token_index];

        // Preserve touching `>>` (and touching `>>%`, `>>|`, `>>!`, `>>=`) so
        // Omega's right-shift join rule is never broken.
        if current_token.touches_previous_token()
            && previous_token.kind == TokenKind::Punctuation(PunctuationKind::Greater)
            && matches!(
                current_token.kind,
                TokenKind::Punctuation(
                    PunctuationKind::Greater
                        | PunctuationKind::Equal
                        | PunctuationKind::Percent
                        | PunctuationKind::Pipe
                        | PunctuationKind::Exclamation
                )
            )
            && self.generic_bracket_partner(previous_token_index) == 0
        {
            return false;
        }

        // Never glue two punctuation tokens that did not originally touch if
        // their concatenation forms a longer lexeme or comment opener (e.g.
        // `-` + `|` -> `-|`, `+` + `|` -> `+|`, `/` + `*` -> `/*`), which would
        // re-lex differently and trip `verify.rs`.
        if !current_token.touches_previous_token()
            && punctuation_tokens_would_join(previous_token.kind, current_token.kind)
        {
            return true;
        }

        // Preserve module-qualified paths `|alias|::Item`.
        if previous_token.is_module_alias_part() && current_token.is_module_alias_part() {
            return false;
        }
        if previous_token.is_module_alias_part()
            && current_token.kind == TokenKind::Punctuation(PunctuationKind::ColonColon)
        {
            return false;
        }

        // Generic `<` and `>` glue tightly to their owner and contents.
        if self.generic_bracket_partner(previous_token_index) != 0
            && previous_token.kind == TokenKind::Punctuation(PunctuationKind::Less)
        {
            return false;
        }
        if self.generic_bracket_partner(current_token_index) != 0 {
            if current_token.kind == TokenKind::Punctuation(PunctuationKind::Less) {
                return false;
            }
            if current_token.kind == TokenKind::Punctuation(PunctuationKind::Greater) {
                return false;
            }
        }
        if self.generic_bracket_partner(previous_token_index) != 0
            && previous_token.kind == TokenKind::Punctuation(PunctuationKind::Greater)
            && matches!(
                current_token.kind,
                TokenKind::Punctuation(
                    PunctuationKind::LeftParen
                        | PunctuationKind::ColonColon
                        | PunctuationKind::Dot
                        | PunctuationKind::Comma
                        | PunctuationKind::Semicolon
                        | PunctuationKind::RightParen
                        | PunctuationKind::RightBracket
                        | PunctuationKind::Greater
                )
            )
        {
            return false;
        }

        // `{ .. }` pattern wildcard keeps spaces around `..`.
        if (previous_token.kind == TokenKind::Punctuation(PunctuationKind::LeftBrace)
            && current_token.kind == TokenKind::Punctuation(PunctuationKind::DotDot))
            || (previous_token.kind == TokenKind::Punctuation(PunctuationKind::DotDot)
                && current_token.kind == TokenKind::Punctuation(PunctuationKind::RightBrace))
        {
            return true;
        }

        // Never space after opening delimiters or before closing delimiters / punctuation.
        if matches!(
            previous_token.kind,
            TokenKind::Punctuation(
                PunctuationKind::LeftParen
                    | PunctuationKind::LeftBracket
                    | PunctuationKind::Dot
                    | PunctuationKind::DotDot
                    | PunctuationKind::DotDotEqual
                    | PunctuationKind::ColonColon
                    | PunctuationKind::At
                    | PunctuationKind::Dollar
                    | PunctuationKind::Apostrophe
                    | PunctuationKind::Tilde
                    | PunctuationKind::Exclamation
            )
        ) {
            return false;
        }
        if matches!(
            current_token.kind,
            TokenKind::Punctuation(
                PunctuationKind::RightParen
                    | PunctuationKind::RightBracket
                    | PunctuationKind::Comma
                    | PunctuationKind::Semicolon
                    | PunctuationKind::Colon
                    | PunctuationKind::ColonColon
                    | PunctuationKind::Dot
                    | PunctuationKind::DotDot
                    | PunctuationKind::DotDotEqual
                    | PunctuationKind::Question
            )
        ) {
            return false;
        }

        // Unary `-` (no space after `-` when unary, except `as - Domain`).
        if previous_token.kind == TokenKind::Punctuation(PunctuationKind::Minus)
            && self.is_unary_minus(previous_token_index)
        {
            return false;
        }

        // Call `f(...)`, index `a[i]`, or machine type `machine(...)`.
        if current_token.kind == TokenKind::Punctuation(PunctuationKind::LeftParen) {
            let attaches_without_space = match previous_token.kind {
                TokenKind::Identifier => !is_keyword_like_space_before_paren(previous_token.text),
                TokenKind::Keyword(KeywordKind::Machine) => true,
                TokenKind::Punctuation(
                    PunctuationKind::RightParen
                    | PunctuationKind::RightBracket
                    | PunctuationKind::Greater,
                ) => true,
                TokenKind::NumericLiteral(_)
                | TokenKind::StringLiteral
                | TokenKind::Keyword(_)
                | TokenKind::Punctuation(_)
                | TokenKind::Whitespace
                | TokenKind::Comment(_) => false,
            };
            if attaches_without_space {
                return false;
            }
        }
        if current_token.kind == TokenKind::Punctuation(PunctuationKind::LeftBracket) {
            let attaches_without_space = match previous_token.kind {
                TokenKind::Identifier
                | TokenKind::Keyword(
                    KeywordKind::Data | KeywordKind::State | KeywordKind::Struct,
                ) => {
                    // `data Foo [copy]`, `@'backing [Element]`, and keyword-like
                    // prefixes (`mutable [T]`) keep a space before `[`; `arr[i]` does not.
                    let previous_is_lifetime = previous_token_index > 0
                        && self.tokens[previous_token_index - 1].kind
                            == TokenKind::Punctuation(PunctuationKind::Apostrophe);
                    !(previous_is_lifetime
                        || self.is_attribute_bracket(current_token_index)
                        || is_keyword_like_space_before_bracket(previous_token.text))
                }
                TokenKind::Punctuation(
                    PunctuationKind::RightParen | PunctuationKind::RightBracket,
                ) => true,
                TokenKind::NumericLiteral(_)
                | TokenKind::StringLiteral
                | TokenKind::Keyword(_)
                | TokenKind::Punctuation(_)
                | TokenKind::Whitespace
                | TokenKind::Comment(_) => false,
            };
            if attaches_without_space {
                return false;
            }
        }

        true
    }

    pub(super) fn is_unary_minus(&self, minus_token_index: usize) -> bool {
        if minus_token_index == 0 {
            return true;
        }
        let preceding_token = &self.tokens[minus_token_index - 1];
        // `expr as - Domain` keeps a space around `-`.
        if preceding_token.kind == TokenKind::Keyword(KeywordKind::As) {
            return false;
        }
        match preceding_token.kind {
            TokenKind::Punctuation(preceding_punctuation) => !matches!(
                preceding_punctuation,
                PunctuationKind::RightParen
                    | PunctuationKind::RightBracket
                    | PunctuationKind::RightBrace
                    | PunctuationKind::Greater
            ),
            TokenKind::Keyword(preceding_keyword) => !matches!(
                preceding_keyword,
                KeywordKind::True | KeywordKind::False | KeywordKind::SelfValue
            ),
            TokenKind::Identifier => matches!(
                preceding_token.text,
                "requires" | "ensures" | "in" | "by" | "move" | "invoke" | "old"
            ),
            TokenKind::NumericLiteral(_) | TokenKind::StringLiteral => false,
            TokenKind::Whitespace | TokenKind::Comment(_) => true,
        }
    }

    pub(super) fn is_attribute_bracket(&self, open_bracket_index: usize) -> bool {
        // `[copy]`, `[linear]`, `[erased]`, `[relevant]`, or comma-separated
        // combinations such as `[linear, erased]` after a declaration name/param.
        let mut cursor = open_bracket_index + 1;
        while cursor < self.tokens.len() {
            let token = &self.tokens[cursor];
            if token.kind == TokenKind::Identifier
                && matches!(token.text, "copy" | "linear" | "erased" | "relevant")
            {
                cursor += 1;
                if cursor < self.tokens.len()
                    && self.tokens[cursor].kind == TokenKind::Punctuation(PunctuationKind::Comma)
                {
                    cursor += 1;
                    continue;
                }
                return cursor < self.tokens.len()
                    && self.tokens[cursor].kind
                        == TokenKind::Punctuation(PunctuationKind::RightBracket);
            }
            break;
        }
        false
    }
}

#[inline]
fn punctuation_tokens_would_join(
    previous_token_kind: TokenKind,
    current_token_kind: TokenKind,
) -> bool {
    let (TokenKind::Punctuation(previous_punctuation), TokenKind::Punctuation(current_punctuation)) =
        (previous_token_kind, current_token_kind)
    else {
        return false;
    };
    let current_punctuation_first_byte = current_punctuation.lexeme().as_bytes()[0];
    match previous_punctuation {
        PunctuationKind::Plus | PunctuationKind::Asterisk | PunctuationKind::Percent => {
            matches!(current_punctuation_first_byte, b'%' | b'|' | b'!' | b'=')
        }
        PunctuationKind::Minus => matches!(
            current_punctuation_first_byte,
            b'%' | b'|' | b'!' | b'>' | b'='
        ),
        PunctuationKind::Slash => {
            matches!(
                current_punctuation_first_byte,
                b'%' | b'|' | b'!' | b'=' | b'/' | b'*'
            )
        }
        PunctuationKind::Less => matches!(current_punctuation_first_byte, b'<' | b'='),
        PunctuationKind::LessLess => matches!(current_punctuation_first_byte, b'%' | b'|' | b'!'),
        PunctuationKind::Colon => current_punctuation_first_byte == b':',
        PunctuationKind::Dot => current_punctuation_first_byte == b'.',
        PunctuationKind::DotDot
        | PunctuationKind::Equal
        | PunctuationKind::Exclamation
        | PunctuationKind::Greater => current_punctuation_first_byte == b'=',
        PunctuationKind::Ampersand => current_punctuation_first_byte == b'&',
        PunctuationKind::Pipe => current_punctuation_first_byte == b'|',
        PunctuationKind::PlusWrapping
        | PunctuationKind::PlusSaturating
        | PunctuationKind::PlusTrapping
        | PunctuationKind::PlusEqual
        | PunctuationKind::MinusWrapping
        | PunctuationKind::MinusSaturating
        | PunctuationKind::MinusTrapping
        | PunctuationKind::Arrow
        | PunctuationKind::MinusEqual
        | PunctuationKind::AsteriskWrapping
        | PunctuationKind::AsteriskSaturating
        | PunctuationKind::AsteriskTrapping
        | PunctuationKind::AsteriskEqual
        | PunctuationKind::SlashWrapping
        | PunctuationKind::SlashSaturating
        | PunctuationKind::SlashTrapping
        | PunctuationKind::SlashEqual
        | PunctuationKind::PercentWrapping
        | PunctuationKind::PercentSaturating
        | PunctuationKind::PercentTrapping
        | PunctuationKind::PercentEqual
        | PunctuationKind::LessLessWrapping
        | PunctuationKind::LessLessSaturating
        | PunctuationKind::LessLessTrapping
        | PunctuationKind::LessEqual
        | PunctuationKind::ColonColon
        | PunctuationKind::DotDotEqual
        | PunctuationKind::EqualEqual
        | PunctuationKind::ExclamationEqual
        | PunctuationKind::GreaterEqual
        | PunctuationKind::Backslash
        | PunctuationKind::Dollar
        | PunctuationKind::At
        | PunctuationKind::AndAnd
        | PunctuationKind::PipePipe
        | PunctuationKind::Apostrophe
        | PunctuationKind::Caret
        | PunctuationKind::Comma
        | PunctuationKind::Hash
        | PunctuationKind::LeftBrace
        | PunctuationKind::LeftBracket
        | PunctuationKind::LeftParen
        | PunctuationKind::RightBrace
        | PunctuationKind::RightBracket
        | PunctuationKind::RightParen
        | PunctuationKind::Semicolon
        | PunctuationKind::Question
        | PunctuationKind::Tilde => false,
    }
}

fn is_keyword_like_space_before_paren(text: &str) -> bool {
    matches!(
        text,
        "requires"
            | "ensures"
            | "reaches"
            | "invokes"
            | "in"
            | "by"
            | "move"
            | "invoke"
            | "mutable"
            | "const"
            | "blocks"
            | "suspends"
            | "crashes"
            | "return"
    )
}

fn is_keyword_like_space_before_bracket(text: &str) -> bool {
    matches!(
        text,
        "mutable"
            | "write"
            | "requires"
            | "ensures"
            | "reaches"
            | "in"
            | "by"
            | "move"
            | "const"
            | "return"
    )
}
