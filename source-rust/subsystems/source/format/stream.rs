//! Lossless code-token stream with anchored comments and blank-line metadata.

use source_syntax::Span;
use source_syntax::tokens::{CommentKind, TokenKind, TokenStream};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Comment<'a> {
    pub kind: CommentKind,
    pub text: &'a str,
    pub blank_line_before: bool,
}

#[derive(Debug, Clone)]
pub(crate) struct CodeToken<'a> {
    pub kind: TokenKind,
    pub text: &'a str,
    pub span: Span,
    /// True when this code token immediately followed the previous code token
    /// in the original source with zero whitespace or comments in between.
    pub touched_prev: bool,
    /// True when at least one blank line (`>= 2` newlines) separated the
    /// previous non-trivia token (or preceding leading comment) from this token.
    pub blank_line_before: bool,
    /// Standalone comments appearing on lines before this code token.
    pub leading_comments: Vec<Comment<'a>>,
    /// Block comments appearing on the same line immediately before this token.
    pub inline_comments_before: Vec<Comment<'a>>,
    /// A trailing comment appearing on the same line after this token.
    pub trailing_comment: Option<Comment<'a>>,
}

#[derive(Debug, Clone)]
pub(crate) struct TokenModel<'a> {
    pub tokens: Vec<CodeToken<'a>>,
    pub eof_comments: Vec<Comment<'a>>,
}

impl<'a> TokenModel<'a> {
    pub(crate) fn from_stream(source: &'a str, stream: &TokenStream<'a>) -> Self {
        let mut tokens: Vec<CodeToken<'a>> = Vec::new();
        let mut pending_leading: Vec<Comment<'a>> = Vec::new();
        let mut pending_inline: Vec<Comment<'a>> = Vec::new();
        let mut newlines_since_prev_code: usize = 0;
        let mut newlines_since_last_trivia: usize = 0;
        let mut saw_any_trivia_since_prev_code = false;

        for raw in stream.iter() {
            let text = &source[raw.span.start..raw.span.end];
            match raw.kind {
                TokenKind::Whitespace => {
                    let nl = text.bytes().filter(|&b| b == b'\n').count();
                    newlines_since_prev_code += nl;
                    newlines_since_last_trivia += nl;
                    saw_any_trivia_since_prev_code = true;
                }
                TokenKind::Comment(kind) => {
                    saw_any_trivia_since_prev_code = true;
                    // Attach as trailing comment to the previous code token if it
                    // sits on the same line and the previous token does not yet
                    // have a trailing comment (for line comments or trailing block
                    // comments before a line break).
                    if newlines_since_prev_code == 0
                        && let Some(prev) = tokens.last_mut()
                        && prev.trailing_comment.is_none()
                        && kind == CommentKind::Line
                    {
                        prev.trailing_comment = Some(Comment {
                            kind,
                            text,
                            blank_line_before: false,
                        });
                        newlines_since_last_trivia = 0;
                        continue;
                    }
                    if newlines_since_prev_code == 0 && !tokens.is_empty() {
                        pending_inline.push(Comment {
                            kind,
                            text,
                            blank_line_before: false,
                        });
                    } else {
                        let blank_before = !tokens.is_empty() && newlines_since_last_trivia >= 2;
                        pending_leading.push(Comment {
                            kind,
                            text,
                            blank_line_before: blank_before,
                        });
                    }
                    newlines_since_last_trivia = 0;
                }
                other => {
                    let touched_prev = !tokens.is_empty() && !saw_any_trivia_since_prev_code;
                    let blank_line_before = if pending_leading.is_empty() {
                        !tokens.is_empty() && newlines_since_prev_code >= 2
                    } else {
                        newlines_since_last_trivia >= 2
                    };
                    tokens.push(CodeToken {
                        kind: other,
                        text,
                        span: raw.span,
                        touched_prev,
                        blank_line_before,
                        leading_comments: std::mem::take(&mut pending_leading),
                        inline_comments_before: std::mem::take(&mut pending_inline),
                        trailing_comment: None,
                    });
                    newlines_since_prev_code = 0;
                    newlines_since_last_trivia = 0;
                    saw_any_trivia_since_prev_code = false;
                }
            }
        }

        // Flush any remaining inline/leading comments at EOF.
        let mut eof_comments = pending_leading;
        eof_comments.extend(pending_inline);
        Self {
            tokens,
            eof_comments,
        }
    }
}
