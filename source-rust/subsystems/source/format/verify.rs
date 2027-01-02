// Post-format verification gate that re-parses formatted output and checks that every comment and code token survived verbatim.

use source_syntax::tokens::{KeywordKind, PunctuationKind, TokenKind};

use super::stream::{CodeToken, FormatterTokenStream};

pub(crate) fn verify_tokens_and_comments_preserved(
    original: &FormatterTokenStream<'_>,
    formatted_source: &str,
) -> Result<(), String> {
    let reparsed_source = source_syntax::parse_text(formatted_source).map_err(|error| {
        format!("internal formatter error: formatted output failed to re-parse: {error:?}")
    })?;

    // We stream once over the re-parsed token stream and match directly against the
    // already-split `original.comments` and `original.code_tokens` slices, avoiding a
    // second split or intermediate `Vec`s. Only trailing commas before closing delimiters
    // and redundant default `as <stem>` import aliases may be skipped in `original_code`.
    let original_comments = &original.comments;
    let original_code = &original.code_tokens;
    let formatted_stream = &reparsed_source.tokens;

    let mut comment_index = 0usize;
    let mut code_index = 0usize;
    let mut formatted_code_ordinal = 0usize;

    for (formatted_index, formatted_token) in formatted_stream.iter().enumerate() {
        match formatted_token.kind {
            TokenKind::Whitespace => {}
            TokenKind::Comment(comment_kind) => {
                let formatted_text =
                    &formatted_source[formatted_token.span.start..formatted_token.span.end];
                let matches_original = original_comments
                    .get(comment_index)
                    .is_some_and(|orig| orig.kind == comment_kind && orig.text == formatted_text);
                if !matches_original {
                    let formatted_comment_total = comment_index
                        + 1
                        + formatted_stream
                            .iter_range(formatted_index + 1..formatted_stream.len())
                            .filter(|token| matches!(token.kind, TokenKind::Comment(_)))
                            .count();
                    return Err(format!(
                        "internal formatter error: comment mismatch (original {}, formatted {formatted_comment_total})",
                        original_comments.len()
                    ));
                }
                comment_index += 1;
            }
            formatted_kind @ TokenKind::Identifier
            | formatted_kind @ TokenKind::NumericLiteral(_)
            | formatted_kind @ TokenKind::StringLiteral
            | formatted_kind @ TokenKind::Keyword(_)
            | formatted_kind @ TokenKind::Punctuation(_) => {
                let formatted_text =
                    &formatted_source[formatted_token.span.start..formatted_token.span.end];
                loop {
                    let Some(original_token) = original_code.get(code_index) else {
                        let formatted_code_total = formatted_code_ordinal
                            + 1
                            + formatted_stream
                                .iter_range(formatted_index + 1..formatted_stream.len())
                                .filter(|token| is_code_token_kind(token.kind))
                                .count();
                        return Err(format!(
                            "internal formatter error: token count mismatch (consumed {code_index}/{} original, {formatted_code_ordinal}/{formatted_code_total} formatted)",
                            original_code.len()
                        ));
                    };
                    if original_token.kind == formatted_kind
                        && original_token.text == formatted_text
                    {
                        code_index += 1;
                        formatted_code_ordinal += 1;
                        break;
                    } else if is_trailing_comma(original_code, code_index) {
                        // Permitted removal of a trailing comma under TrailingComma::Never.
                        code_index += 1;
                    } else if let Some(after_alias) =
                        index_after_redundant_import_alias(original_code, code_index)
                    {
                        // Permitted removal of a redundant default `as <stem>` import alias
                        // under RedundantImportAlias::Strip.
                        code_index = after_alias;
                    } else {
                        return Err(format!(
                            "internal formatter error: token stream diverged at original token {code_index} (`{}`) vs formatted token {formatted_code_ordinal} (`{formatted_text}`)",
                            original_token.text
                        ));
                    }
                }
            }
        }
    }

    if comment_index != original_comments.len() {
        return Err(format!(
            "internal formatter error: comment mismatch (original {}, formatted {comment_index})",
            original_comments.len()
        ));
    }
    while code_index < original_code.len() && is_trailing_comma(original_code, code_index) {
        code_index += 1;
    }
    if code_index != original_code.len() {
        return Err(format!(
            "internal formatter error: token count mismatch (consumed {code_index}/{} original, {formatted_code_ordinal}/{formatted_code_ordinal} formatted)",
            original_code.len()
        ));
    }
    Ok(())
}

#[inline]
fn is_code_token_kind(kind: TokenKind) -> bool {
    !matches!(kind, TokenKind::Whitespace | TokenKind::Comment(_))
}

#[inline]
fn is_trailing_comma(tokens: &[CodeToken<'_>], comma_index: usize) -> bool {
    if tokens[comma_index].kind != TokenKind::Punctuation(PunctuationKind::Comma) {
        return false;
    }
    let Some(next) = tokens.get(comma_index + 1) else {
        return false;
    };
    match next.kind {
        TokenKind::Punctuation(PunctuationKind::RightBracket | PunctuationKind::RightBrace) => true,
        TokenKind::Punctuation(PunctuationKind::RightParen) => {
            !is_singleton_bare_parenthesized_comma(tokens, comma_index)
        }
        TokenKind::Identifier
        | TokenKind::NumericLiteral(_)
        | TokenKind::StringLiteral
        | TokenKind::Keyword(_)
        | TokenKind::Punctuation(_)
        | TokenKind::Whitespace
        | TokenKind::Comment(_) => false,
    }
}

fn is_singleton_bare_parenthesized_comma(tokens: &[CodeToken<'_>], comma_index: usize) -> bool {
    let mut scan_index = comma_index;
    let mut parenthesis_depth = 0usize;
    let mut bracket_depth = 0usize;
    let mut brace_depth = 0usize;
    while scan_index > 0 {
        scan_index -= 1;
        match tokens[scan_index].kind {
            TokenKind::Punctuation(PunctuationKind::RightParen) => parenthesis_depth += 1,
            TokenKind::Punctuation(PunctuationKind::LeftParen) => {
                if parenthesis_depth == 0 && bracket_depth == 0 && brace_depth == 0 {
                    let preceded_by_callee_or_header = scan_index > 0
                        && matches!(
                            tokens[scan_index - 1].kind,
                            TokenKind::Identifier
                                | TokenKind::Keyword(KeywordKind::Machine)
                                | TokenKind::Punctuation(
                                    PunctuationKind::RightParen
                                        | PunctuationKind::RightBracket
                                        | PunctuationKind::Greater
                                )
                        );
                    return !preceded_by_callee_or_header;
                }
                parenthesis_depth = parenthesis_depth.saturating_sub(1);
            }
            TokenKind::Punctuation(PunctuationKind::RightBracket) => bracket_depth += 1,
            TokenKind::Punctuation(PunctuationKind::LeftBracket) => {
                bracket_depth = bracket_depth.saturating_sub(1);
            }
            TokenKind::Punctuation(PunctuationKind::RightBrace) => brace_depth += 1,
            TokenKind::Punctuation(PunctuationKind::LeftBrace) => {
                brace_depth = brace_depth.saturating_sub(1);
            }
            TokenKind::Punctuation(PunctuationKind::Comma)
                if parenthesis_depth == 0 && bracket_depth == 0 && brace_depth == 0 =>
            {
                return false;
            }
            TokenKind::Identifier
            | TokenKind::NumericLiteral(_)
            | TokenKind::StringLiteral
            | TokenKind::Keyword(_)
            | TokenKind::Punctuation(_)
            | TokenKind::Whitespace
            | TokenKind::Comment(_) => {}
        }
    }
    false
}

// @Volatile: must stay in sync with `printer::find_redundant_import_alias_keyword`.
// If `as_keyword_index` starts a redundant default `as <stem>` inside
// `use .../<stem>.omg as <stem>;`, returns the index of the `;` token.
fn index_after_redundant_import_alias(
    tokens: &[CodeToken<'_>],
    as_keyword_index: usize,
) -> Option<usize> {
    if as_keyword_index < 4 || as_keyword_index + 2 >= tokens.len() {
        return None;
    }
    if tokens[as_keyword_index].kind != TokenKind::Keyword(KeywordKind::As)
        || tokens[as_keyword_index + 1].kind != TokenKind::Identifier
        || tokens[as_keyword_index + 2].kind != TokenKind::Punctuation(PunctuationKind::Semicolon)
    {
        return None;
    }
    let alias_text = tokens[as_keyword_index + 1].text;
    if tokens[as_keyword_index - 1].kind != TokenKind::Identifier
        || tokens[as_keyword_index - 1].text != "omg"
        || tokens[as_keyword_index - 2].kind != TokenKind::Punctuation(PunctuationKind::Dot)
        || tokens[as_keyword_index - 3].kind != TokenKind::Identifier
        || tokens[as_keyword_index - 3].text != alias_text
    {
        return None;
    }
    let before_filename_index = as_keyword_index - 4;
    if !matches!(
        tokens[before_filename_index].kind,
        TokenKind::Keyword(KeywordKind::Use) | TokenKind::Punctuation(PunctuationKind::Slash)
    ) {
        return None;
    }

    // Verify we are inside a `use ...;` import statement rather than an
    // expression cast whose tokens happen to look like `/foo.omg as foo;`.
    let mut import_prefix_index = before_filename_index;
    loop {
        match tokens[import_prefix_index].kind {
            TokenKind::Keyword(KeywordKind::Use) => {
                let has_statement_boundary = import_prefix_index == 0
                    || matches!(
                        tokens[import_prefix_index - 1].kind,
                        TokenKind::Punctuation(
                            PunctuationKind::Semicolon
                                | PunctuationKind::LeftBrace
                                | PunctuationKind::RightBrace
                        )
                    );
                return has_statement_boundary.then_some(as_keyword_index + 2);
            }
            TokenKind::Punctuation(PunctuationKind::Semicolon) => return None,
            TokenKind::Identifier
            | TokenKind::NumericLiteral(_)
            | TokenKind::StringLiteral
            | TokenKind::Keyword(_)
            | TokenKind::Punctuation(_)
            | TokenKind::Whitespace
            | TokenKind::Comment(_) => {
                if import_prefix_index == 0 {
                    return None;
                }
                import_prefix_index -= 1;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::verify_tokens_and_comments_preserved;
    use crate::format::stream::FormatterTokenStream;

    fn verify_pair(original: &str, formatted: &str) -> Result<(), String> {
        let parsed = source_syntax::parse_text(original).expect("original parses");
        let stream = FormatterTokenStream::from_source_tokens(original, &parsed.tokens);
        verify_tokens_and_comments_preserved(&stream, formatted)
    }

    #[test]
    fn single_pass_verify_handles_trailing_comma_alias_and_rejects_mismatches() {
        assert!(
            verify_pair(
                "use a/foo.omg as foo;\ndata Point { x: u64; }\nmachine f() -> Point { Point { x: 1, } }\n",
                "use a/foo.omg;\ndata Point {\n    x: u64;\n}\nmachine f() -> Point {\n    Point { x: 1 }\n}\n"
            )
            .is_ok()
        );

        let comment_err = verify_pair(
            "// keep\nmachine f() -> u64 { 1 }\n",
            "machine f() -> u64 { 1 }\n",
        )
        .unwrap_err();
        assert!(comment_err.contains("comment mismatch (original 1, formatted 0)"));

        let tok_err =
            verify_pair("machine f() -> u64 { 1 }\n", "machine f() -> u64 { 2 }\n").unwrap_err();
        assert!(tok_err.contains("token stream diverged"));

        let singleton_pattern_err = verify_pair(
            "machine f(p: P) ensures match p { (x,) -> x } { }\n",
            "machine f(p: P) ensures match p { (x) -> x } { }\n",
        )
        .unwrap_err();
        assert!(singleton_pattern_err.contains("token stream diverged"));
    }
}
