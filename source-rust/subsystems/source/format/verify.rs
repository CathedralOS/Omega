//! Post-format soundness verification gate.
//!
//! Every formatted buffer is re-lexed and re-parsed before leaving `format_text`.
//! We verify that:
//! 1. The formatted output parses cleanly under the compiler's real parser.
//! 2. Every comment token (`//` and `/* */`) is preserved verbatim in exact order.
//! 3. Every non-trivia code token is preserved verbatim in exact order, allowing
//!    only:
//!    - trailing commas removed immediately before a closing `)`, `]`, or `}`, and
//!    - redundant default `as <stem>` import aliases removed from
//!      `use .../<stem>.omg as <stem>;` (or `use <stem>.omg as <stem>;`).

use source_syntax::tokens::{KeywordKind, PunctuationKind, Token, TokenKind, TokenStream};

pub(crate) fn verify_tokens_and_comments_preserved(
    original_source: &str,
    original_tokens: &TokenStream<'_>,
    formatted_source: &str,
) -> Result<(), String> {
    let reparsed_source = source_syntax::parse_text(formatted_source).map_err(|error| {
        format!("internal formatter error: formatted output failed to re-parse: {error:?}")
    })?;

    // 1. Verify exact comment preservation in order without intermediate Vecs.
    let mut original_comment_iter = original_tokens
        .iter()
        .filter(|comment_token| matches!(comment_token.kind, TokenKind::Comment(_)))
        .map(|comment_token| {
            (
                comment_token.kind,
                &original_source[comment_token.span.start..comment_token.span.end],
            )
        });
    let mut formatted_comment_iter = reparsed_source
        .tokens
        .iter()
        .filter(|comment_token| matches!(comment_token.kind, TokenKind::Comment(_)))
        .map(|comment_token| {
            (
                comment_token.kind,
                &formatted_source[comment_token.span.start..comment_token.span.end],
            )
        });
    let mut original_comments_consumed = 0usize;
    let mut formatted_comments_consumed = 0usize;
    loop {
        match (original_comment_iter.next(), formatted_comment_iter.next()) {
            (Some(original_comment), Some(formatted_comment)) => {
                original_comments_consumed += 1;
                formatted_comments_consumed += 1;
                if original_comment != formatted_comment {
                    let original_comment_total =
                        original_comments_consumed + original_comment_iter.count();
                    let formatted_comment_total =
                        formatted_comments_consumed + formatted_comment_iter.count();
                    return Err(format!(
                        "internal formatter error: comment mismatch (original {original_comment_total}, formatted {formatted_comment_total})"
                    ));
                }
            }
            (None, None) => break,
            (original_comment, formatted_comment) => {
                let original_comment_total = original_comments_consumed
                    + usize::from(original_comment.is_some())
                    + original_comment_iter.count();
                let formatted_comment_total = formatted_comments_consumed
                    + usize::from(formatted_comment.is_some())
                    + formatted_comment_iter.count();
                return Err(format!(
                    "internal formatter error: comment mismatch (original {original_comment_total}, formatted {formatted_comment_total})"
                ));
            }
        }
    }

    // 2. Verify code token preservation without allocating token Vecs, allowing only:
    //    - stripped trailing commas immediately before `)`, `]`, or `}`, and
    //    - stripped redundant default `as <stem>` import aliases inside `use ...;`.
    let original_stream: &[Token] = original_tokens;
    let formatted_stream: &[Token] = &reparsed_source.tokens;
    let mut next_original_code_token_index = next_code_token_index(original_stream, 0);
    let mut next_formatted_code_token_index = next_code_token_index(formatted_stream, 0);
    let mut original_code_token_ordinal = 0usize;
    let mut formatted_code_token_ordinal = 0usize;

    while let (Some(original_token_index), Some(formatted_token_index)) = (
        next_original_code_token_index,
        next_formatted_code_token_index,
    ) {
        let original_token = &original_stream[original_token_index];
        let formatted_token = &formatted_stream[formatted_token_index];
        let original_token_text =
            &original_source[original_token.span.start..original_token.span.end];
        let formatted_token_text =
            &formatted_source[formatted_token.span.start..formatted_token.span.end];
        if original_token.kind == formatted_token.kind
            && original_token_text == formatted_token_text
        {
            next_original_code_token_index =
                next_code_token_index(original_stream, original_token_index + 1);
            next_formatted_code_token_index =
                next_code_token_index(formatted_stream, formatted_token_index + 1);
            original_code_token_ordinal += 1;
            formatted_code_token_ordinal += 1;
        } else if is_trailing_comma(original_stream, original_token_index) {
            // Permitted removal of a trailing comma under TrailingComma::Never.
            next_original_code_token_index =
                next_code_token_index(original_stream, original_token_index + 1);
            original_code_token_ordinal += 1;
        } else if let Some(next_code_token_after_alias) = index_after_redundant_import_alias(
            original_source,
            original_stream,
            original_token_index,
        ) {
            // Permitted removal of a redundant default `as <stem>` import alias
            // under RedundantImportAlias::Strip.
            next_original_code_token_index = next_code_token_after_alias;
            original_code_token_ordinal += 2;
        } else {
            return Err(format!(
                "internal formatter error: token stream diverged at original token {original_code_token_ordinal} (`{original_token_text}`) vs formatted token {formatted_code_token_ordinal} (`{formatted_token_text}`)"
            ));
        }
    }
    while let Some(original_token_index) = next_original_code_token_index
        && is_trailing_comma(original_stream, original_token_index)
    {
        next_original_code_token_index =
            next_code_token_index(original_stream, original_token_index + 1);
        original_code_token_ordinal += 1;
    }
    if next_original_code_token_index.is_some() || next_formatted_code_token_index.is_some() {
        let original_code_total = original_code_token_ordinal
            + count_remaining_code_tokens(original_stream, next_original_code_token_index);
        let formatted_code_total = formatted_code_token_ordinal
            + count_remaining_code_tokens(formatted_stream, next_formatted_code_token_index);
        return Err(format!(
            "internal formatter error: token count mismatch (consumed {original_code_token_ordinal}/{original_code_total} original, {formatted_code_token_ordinal}/{formatted_code_total} formatted)"
        ));
    }
    Ok(())
}

#[inline]
fn is_code_token_kind(kind: TokenKind) -> bool {
    !matches!(kind, TokenKind::Whitespace | TokenKind::Comment(_))
}

#[inline]
fn next_code_token_index(tokens: &[Token], mut candidate_token_index: usize) -> Option<usize> {
    while candidate_token_index < tokens.len() {
        if is_code_token_kind(tokens[candidate_token_index].kind) {
            return Some(candidate_token_index);
        }
        candidate_token_index += 1;
    }
    None
}

#[inline]
fn previous_code_token_index(tokens: &[Token], mut before_token_index: usize) -> Option<usize> {
    while before_token_index > 0 {
        before_token_index -= 1;
        if is_code_token_kind(tokens[before_token_index].kind) {
            return Some(before_token_index);
        }
    }
    None
}

fn count_remaining_code_tokens(
    tokens: &[Token],
    mut next_code_token_index_to_count: Option<usize>,
) -> usize {
    let mut remaining_code_token_count = 0usize;
    while let Some(token_index) = next_code_token_index_to_count {
        remaining_code_token_count += 1;
        next_code_token_index_to_count = next_code_token_index(tokens, token_index + 1);
    }
    remaining_code_token_count
}

#[inline]
fn is_trailing_comma(tokens: &[Token], comma_index: usize) -> bool {
    if tokens[comma_index].kind != TokenKind::Punctuation(PunctuationKind::Comma) {
        return false;
    }
    next_code_token_index(tokens, comma_index + 1).is_some_and(|following_token_index| {
        matches!(
            tokens[following_token_index].kind,
            TokenKind::Punctuation(
                PunctuationKind::RightParen
                    | PunctuationKind::RightBracket
                    | PunctuationKind::RightBrace
            )
        )
    })
}

/// If `as_keyword_index` starts a redundant default `as <stem>` inside `use .../<stem>.omg as <stem>;`,
/// returns the next code token index after `<stem>` (i.e., the `;` token).
fn index_after_redundant_import_alias(
    source: &str,
    tokens: &[Token],
    as_keyword_index: usize,
) -> Option<Option<usize>> {
    if tokens[as_keyword_index].kind != TokenKind::Keyword(KeywordKind::As) {
        return None;
    }
    let alias_identifier_index = next_code_token_index(tokens, as_keyword_index + 1)?;
    if tokens[alias_identifier_index].kind != TokenKind::Identifier {
        return None;
    }
    let alias_text =
        &source[tokens[alias_identifier_index].span.start..tokens[alias_identifier_index].span.end];

    let import_semicolon_index = next_code_token_index(tokens, alias_identifier_index + 1)?;
    if tokens[import_semicolon_index].kind != TokenKind::Punctuation(PunctuationKind::Semicolon) {
        return None;
    }

    let file_extension_index = previous_code_token_index(tokens, as_keyword_index)?;
    if tokens[file_extension_index].kind != TokenKind::Identifier
        || &source[tokens[file_extension_index].span.start..tokens[file_extension_index].span.end]
            != "omg"
    {
        return None;
    }
    let extension_dot_index = previous_code_token_index(tokens, file_extension_index)?;
    if tokens[extension_dot_index].kind != TokenKind::Punctuation(PunctuationKind::Dot) {
        return None;
    }
    let filename_stem_index = previous_code_token_index(tokens, extension_dot_index)?;
    if tokens[filename_stem_index].kind != TokenKind::Identifier
        || &source[tokens[filename_stem_index].span.start..tokens[filename_stem_index].span.end]
            != alias_text
    {
        return None;
    }
    let before_filename_index = previous_code_token_index(tokens, filename_stem_index)?;
    if !matches!(
        tokens[before_filename_index].kind,
        TokenKind::Keyword(KeywordKind::Use) | TokenKind::Punctuation(PunctuationKind::Slash)
    ) {
        return None;
    }

    // Verify we are inside a `use ...;` import statement rather than an
    // expression cast whose tokens happen to look like `/foo.omg as foo;`.
    let mut import_prefix_token_index = before_filename_index;
    loop {
        if tokens[import_prefix_token_index].kind == TokenKind::Keyword(KeywordKind::Use) {
            let has_statement_boundary =
                match previous_code_token_index(tokens, import_prefix_token_index) {
                    None => true,
                    Some(before_use_keyword_index) => matches!(
                        tokens[before_use_keyword_index].kind,
                        TokenKind::Punctuation(
                            PunctuationKind::Semicolon
                                | PunctuationKind::LeftBrace
                                | PunctuationKind::RightBrace
                        )
                    ),
                };
            return has_statement_boundary.then_some(Some(import_semicolon_index));
        }
        if tokens[import_prefix_token_index].kind
            == TokenKind::Punctuation(PunctuationKind::Semicolon)
        {
            return None;
        }
        import_prefix_token_index = previous_code_token_index(tokens, import_prefix_token_index)?;
    }
}
