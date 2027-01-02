// Packs a parser token stream into flat code-token and comment tables with anchored trivia and blank-line metadata.

use source_syntax::tokens::{CommentKind, TokenKind, TokenStream};

pub(crate) const FLAG_TOUCHES_PREVIOUS_TOKEN: u8 = 1 << 0;
pub(crate) const FLAG_BLANK_BEFORE: u8 = 1 << 1;
pub(crate) const FLAG_MODULE_ALIAS_PART: u8 = 1 << 2;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Comment<'a> {
    pub kind: CommentKind,
    pub text: &'a str, // Raw slice into the original source, including `//` or `/* */`.
    pub blank_line_before: bool, // True when at least one blank line preceded this standalone comment.
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct CodeToken<'a> {
    pub kind: TokenKind,
    pub text: &'a str, // Raw slice into the original source.
    pub flags: u8, // Bitmask of `FLAG_TOUCHES_PREVIOUS_TOKEN`, `FLAG_BLANK_BEFORE`, `FLAG_MODULE_ALIAS_PART`.
    // Contiguous slice in `FormatterTokenStream::comments` for standalone comments on earlier lines.
    pub leading_comment_start_index: u32,
    pub leading_comment_count: u32,
    // Contiguous slice in `FormatterTokenStream::comments` for same-line block comments before this token.
    pub inline_comment_start_index: u32,
    pub inline_comment_count: u32,
    pub one_based_trailing_comment_index: u32, // 1-based index into `comments` for a same-line `//` comment (`0` = none).
}

impl<'a> CodeToken<'a> {
    #[inline]
    pub(crate) fn touches_previous_token(&self) -> bool {
        (self.flags & FLAG_TOUCHES_PREVIOUS_TOKEN) != 0
    }

    #[inline]
    pub(crate) fn blank_line_before(&self) -> bool {
        (self.flags & FLAG_BLANK_BEFORE) != 0
    }

    #[inline]
    pub(crate) fn is_module_alias_part(&self) -> bool {
        (self.flags & FLAG_MODULE_ALIAS_PART) != 0
    }

    #[inline]
    pub(crate) fn has_leading_comments(&self) -> bool {
        self.leading_comment_count != 0
    }

    #[inline]
    pub(crate) fn has_inline_comments(&self) -> bool {
        self.inline_comment_count != 0
    }

    #[inline]
    pub(crate) fn has_trailing_comment(&self) -> bool {
        self.one_based_trailing_comment_index != 0
    }
}

#[derive(Debug, Clone)]
pub(crate) struct FormatterTokenStream<'a> {
    pub code_tokens: Vec<CodeToken<'a>>,
    pub comments: Vec<Comment<'a>>, // Flat arena preserving exact source order for post-format verification.
    // Comments appearing after the last code token (flushed at end of file).
    pub end_of_file_leading_comment_start_index: u32,
    pub end_of_file_leading_comment_count: u32,
    pub end_of_file_inline_comment_start_index: u32,
    pub end_of_file_inline_comment_count: u32,
    pub source_byte_length: usize, // Seeds the printer's initial `String` capacity.
}

impl<'a> FormatterTokenStream<'a> {
    #[inline]
    pub(crate) fn leading_comments(&self, token_index: usize) -> &[Comment<'a>] {
        let token = &self.code_tokens[token_index];
        let first_comment_index = token.leading_comment_start_index as usize;
        &self.comments
            [first_comment_index..first_comment_index + token.leading_comment_count as usize]
    }

    #[inline]
    pub(crate) fn inline_comments_before(&self, token_index: usize) -> &[Comment<'a>] {
        let token = &self.code_tokens[token_index];
        let first_comment_index = token.inline_comment_start_index as usize;
        &self.comments
            [first_comment_index..first_comment_index + token.inline_comment_count as usize]
    }

    #[inline]
    pub(crate) fn trailing_comment(&self, token_index: usize) -> Option<Comment<'a>> {
        let one_based_comment_index =
            self.code_tokens[token_index].one_based_trailing_comment_index;
        if one_based_comment_index == 0 {
            None
        } else {
            Some(self.comments[(one_based_comment_index - 1) as usize])
        }
    }

    #[inline]
    pub(crate) fn end_of_file_leading_comments(&self) -> &[Comment<'a>] {
        let first_comment_index = self.end_of_file_leading_comment_start_index as usize;
        &self.comments[first_comment_index
            ..first_comment_index + self.end_of_file_leading_comment_count as usize]
    }

    #[inline]
    pub(crate) fn end_of_file_inline_comments(&self) -> &[Comment<'a>] {
        let first_comment_index = self.end_of_file_inline_comment_start_index as usize;
        &self.comments[first_comment_index
            ..first_comment_index + self.end_of_file_inline_comment_count as usize]
    }

    pub(crate) fn from_source_tokens(source: &'a str, stream: &TokenStream<'a>) -> Self {
        let mut code_tokens: Vec<CodeToken<'a>> = Vec::with_capacity(stream.len() / 2 + 1);
        let mut comments: Vec<Comment<'a>> = Vec::new();
        let mut first_pending_leading_comment_index: u32 = 0;
        let mut pending_leading_comment_count: u32 = 0;
        let mut first_pending_inline_comment_index: u32 = 0;
        let mut pending_inline_comment_count: u32 = 0;
        let mut newlines_since_previous_code_token: usize = 0;
        let mut newlines_since_last_trivia: usize = 0;
        let mut has_trivia_since_previous_code_token = false;

        for source_token in stream.iter() {
            let token_text = &source[source_token.span.start..source_token.span.end];
            match source_token.kind {
                TokenKind::Whitespace => {
                    let newline_count = token_text.bytes().filter(|&byte| byte == b'\n').count();
                    newlines_since_previous_code_token += newline_count;
                    newlines_since_last_trivia += newline_count;
                    has_trivia_since_previous_code_token = true;
                }
                TokenKind::Comment(comment_kind) => {
                    has_trivia_since_previous_code_token = true;
                    // The lexer stops a `//` comment before `\n`, leaving any
                    // trailing spaces, tabs, or CRLF `\r` attached to the comment
                    // slice. Strip trailing horizontal whitespace so CRLF inputs
                    // and trailing spaces in line comments normalize cleanly and
                    // agree with `push_newline` during verification.
                    let comment_text = if comment_kind == CommentKind::Line {
                        token_text.trim_end_matches([' ', '\t', '\r'])
                    } else {
                        token_text
                    };
                    // Attach as trailing comment to the previous code token only if it
                    // sits on the same line with no pending inline or leading comments
                    // ahead of it; otherwise a preceding `/* ... */` would be reordered
                    // after this `//` comment when printed.
                    if newlines_since_previous_code_token == 0
                        && pending_inline_comment_count == 0
                        && pending_leading_comment_count == 0
                        && let Some(previous_token) = code_tokens.last_mut()
                        && previous_token.one_based_trailing_comment_index == 0
                        && comment_kind == CommentKind::Line
                    {
                        let trailing_comment_table_index = comments.len() as u32;
                        comments.push(Comment {
                            kind: comment_kind,
                            text: comment_text,
                            blank_line_before: false,
                        });
                        previous_token.one_based_trailing_comment_index =
                            trailing_comment_table_index + 1;
                        newlines_since_last_trivia = 0;
                        continue;
                    }
                    // Only same-line block comments with no pending leading comments stay
                    // inline. Line comments must always end with a newline, and any comment
                    // arriving after a newline promotes pending inline comments into the
                    // leading slice so the printer emits every comment in exact source order.
                    if newlines_since_previous_code_token == 0
                        && pending_leading_comment_count == 0
                        && !code_tokens.is_empty()
                        && comment_kind == CommentKind::Block
                    {
                        if pending_inline_comment_count == 0 {
                            first_pending_inline_comment_index = comments.len() as u32;
                        }
                        comments.push(Comment {
                            kind: comment_kind,
                            text: comment_text,
                            blank_line_before: false,
                        });
                        pending_inline_comment_count += 1;
                    } else {
                        if pending_inline_comment_count > 0 {
                            first_pending_leading_comment_index =
                                first_pending_inline_comment_index;
                            pending_leading_comment_count = pending_inline_comment_count;
                            first_pending_inline_comment_index = 0;
                            pending_inline_comment_count = 0;
                        } else if pending_leading_comment_count == 0 {
                            first_pending_leading_comment_index = comments.len() as u32;
                        }
                        let has_blank_line_before_comment =
                            !code_tokens.is_empty() && newlines_since_last_trivia >= 2;
                        comments.push(Comment {
                            kind: comment_kind,
                            text: comment_text,
                            blank_line_before: has_blank_line_before_comment,
                        });
                        pending_leading_comment_count += 1;
                    }
                    newlines_since_last_trivia = 0;
                }
                code_token_kind @ TokenKind::Identifier
                | code_token_kind @ TokenKind::NumericLiteral(_)
                | code_token_kind @ TokenKind::StringLiteral
                | code_token_kind @ TokenKind::Keyword(_)
                | code_token_kind @ TokenKind::Punctuation(_) => {
                    let touches_previous_token =
                        !code_tokens.is_empty() && !has_trivia_since_previous_code_token;
                    let blank_line_before = if pending_leading_comment_count == 0 {
                        !code_tokens.is_empty() && newlines_since_previous_code_token >= 2
                    } else {
                        newlines_since_last_trivia >= 2
                    };
                    let mut code_token_flags = 0u8;
                    if touches_previous_token {
                        code_token_flags |= FLAG_TOUCHES_PREVIOUS_TOKEN;
                    }
                    if blank_line_before {
                        code_token_flags |= FLAG_BLANK_BEFORE;
                    }
                    let pushed_index = code_tokens.len();
                    code_tokens.push(CodeToken {
                        kind: code_token_kind,
                        text: token_text,
                        flags: code_token_flags,
                        leading_comment_start_index: first_pending_leading_comment_index,
                        leading_comment_count: pending_leading_comment_count,
                        inline_comment_start_index: first_pending_inline_comment_index,
                        inline_comment_count: pending_inline_comment_count,
                        one_based_trailing_comment_index: 0,
                    });
                    // Tag the `|alias|` tokens retroactively when `::` arrives so the spacing
                    // pass keeps `|alias|::Item` glued together without treating `|` as bitwise-OR.
                    if code_token_kind
                        == TokenKind::Punctuation(
                            source_syntax::tokens::PunctuationKind::ColonColon,
                        )
                        && pushed_index >= 3
                        && code_tokens[pushed_index - 3].kind
                            == TokenKind::Punctuation(source_syntax::tokens::PunctuationKind::Pipe)
                        && code_tokens[pushed_index - 2].kind == TokenKind::Identifier
                        && code_tokens[pushed_index - 1].kind
                            == TokenKind::Punctuation(source_syntax::tokens::PunctuationKind::Pipe)
                    {
                        code_tokens[pushed_index - 3].flags |= FLAG_MODULE_ALIAS_PART;
                        code_tokens[pushed_index - 2].flags |= FLAG_MODULE_ALIAS_PART;
                        code_tokens[pushed_index - 1].flags |= FLAG_MODULE_ALIAS_PART;
                    }
                    first_pending_leading_comment_index = 0;
                    pending_leading_comment_count = 0;
                    first_pending_inline_comment_index = 0;
                    pending_inline_comment_count = 0;
                    newlines_since_previous_code_token = 0;
                    newlines_since_last_trivia = 0;
                    has_trivia_since_previous_code_token = false;
                }
            }
        }

        Self {
            code_tokens,
            comments,
            end_of_file_leading_comment_start_index: first_pending_leading_comment_index,
            end_of_file_leading_comment_count: pending_leading_comment_count,
            end_of_file_inline_comment_start_index: first_pending_inline_comment_index,
            end_of_file_inline_comment_count: pending_inline_comment_count,
            source_byte_length: source.len(),
        }
    }
}
