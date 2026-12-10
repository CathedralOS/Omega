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

pub(crate) fn verify_preserved(
    original_source: &str,
    original_tokens: &TokenStream<'_>,
    formatted: &str,
) -> Result<(), String> {
    let reparsed = source_syntax::parse_text(formatted).map_err(|error| {
        format!("internal formatter error: formatted output failed to re-parse: {error:?}")
    })?;

    // 1. Verify exact comment preservation in order without intermediate Vecs.
    let mut orig_comments = original_tokens
        .iter()
        .filter(|t| matches!(t.kind, TokenKind::Comment(_)))
        .map(|t| (t.kind, &original_source[t.span.start..t.span.end]));
    let mut new_comments = reparsed
        .tokens
        .iter()
        .filter(|t| matches!(t.kind, TokenKind::Comment(_)))
        .map(|t| (t.kind, &formatted[t.span.start..t.span.end]));
    let mut orig_comment_count = 0usize;
    let mut new_comment_count = 0usize;
    loop {
        match (orig_comments.next(), new_comments.next()) {
            (Some(a), Some(b)) => {
                orig_comment_count += 1;
                new_comment_count += 1;
                if a != b {
                    let orig_total = orig_comment_count + orig_comments.count();
                    let new_total = new_comment_count + new_comments.count();
                    return Err(format!(
                        "internal formatter error: comment mismatch (original {orig_total}, formatted {new_total})"
                    ));
                }
            }
            (None, None) => break,
            (a, b) => {
                let orig_total =
                    orig_comment_count + usize::from(a.is_some()) + orig_comments.count();
                let new_total = new_comment_count + usize::from(b.is_some()) + new_comments.count();
                return Err(format!(
                    "internal formatter error: comment mismatch (original {orig_total}, formatted {new_total})"
                ));
            }
        }
    }

    // 2. Verify code token preservation without allocating token Vecs, allowing only:
    //    - stripped trailing commas immediately before `)`, `]`, or `}`, and
    //    - stripped redundant default `as <stem>` import aliases inside `use ...;`.
    let orig_slice: &[Token] = original_tokens;
    let new_slice: &[Token] = &reparsed.tokens;
    let mut i = next_code(orig_slice, 0);
    let mut j = next_code(new_slice, 0);
    let mut orig_code_idx = 0usize;
    let mut new_code_idx = 0usize;

    while let (Some(oi), Some(nj)) = (i, j) {
        let orig_tok = &orig_slice[oi];
        let new_tok = &new_slice[nj];
        let orig_text = &original_source[orig_tok.span.start..orig_tok.span.end];
        let new_text = &formatted[new_tok.span.start..new_tok.span.end];
        if orig_tok.kind == new_tok.kind && orig_text == new_text {
            i = next_code(orig_slice, oi + 1);
            j = next_code(new_slice, nj + 1);
            orig_code_idx += 1;
            new_code_idx += 1;
        } else if is_trailing_comma(orig_slice, oi) {
            // Permitted removal of a trailing comma under TrailingComma::Never.
            i = next_code(orig_slice, oi + 1);
            orig_code_idx += 1;
        } else if let Some(after_alias) = is_redundant_import_alias(original_source, orig_slice, oi)
        {
            // Permitted removal of a redundant default `as <stem>` import alias
            // under RedundantImportAlias::Strip.
            i = after_alias;
            orig_code_idx += 2;
        } else {
            return Err(format!(
                "internal formatter error: token stream diverged at original token {orig_code_idx} (`{orig_text}`) vs formatted token {new_code_idx} (`{new_text}`)"
            ));
        }
    }
    while let Some(oi) = i
        && is_trailing_comma(orig_slice, oi)
    {
        i = next_code(orig_slice, oi + 1);
        orig_code_idx += 1;
    }
    if i.is_some() || j.is_some() {
        let orig_total = orig_code_idx + count_remaining_code(orig_slice, i);
        let new_total = new_code_idx + count_remaining_code(new_slice, j);
        return Err(format!(
            "internal formatter error: token count mismatch (consumed {orig_code_idx}/{orig_total} original, {new_code_idx}/{new_total} formatted)"
        ));
    }
    Ok(())
}

#[inline]
fn is_code_kind(kind: TokenKind) -> bool {
    !matches!(kind, TokenKind::Whitespace | TokenKind::Comment(_))
}

#[inline]
fn next_code(tokens: &[Token], mut idx: usize) -> Option<usize> {
    while idx < tokens.len() {
        if is_code_kind(tokens[idx].kind) {
            return Some(idx);
        }
        idx += 1;
    }
    None
}

#[inline]
fn prev_code(tokens: &[Token], mut idx: usize) -> Option<usize> {
    while idx > 0 {
        idx -= 1;
        if is_code_kind(tokens[idx].kind) {
            return Some(idx);
        }
    }
    None
}

fn count_remaining_code(tokens: &[Token], mut cur: Option<usize>) -> usize {
    let mut count = 0usize;
    while let Some(idx) = cur {
        count += 1;
        cur = next_code(tokens, idx + 1);
    }
    count
}

#[inline]
fn is_trailing_comma(tokens: &[Token], comma_idx: usize) -> bool {
    if tokens[comma_idx].kind != TokenKind::Punctuation(PunctuationKind::Comma) {
        return false;
    }
    next_code(tokens, comma_idx + 1).is_some_and(|next| {
        matches!(
            tokens[next].kind,
            TokenKind::Punctuation(
                PunctuationKind::RightParen
                    | PunctuationKind::RightBracket
                    | PunctuationKind::RightBrace
            )
        )
    })
}

/// If `as_idx` starts a redundant default `as <stem>` inside `use .../<stem>.omg as <stem>;`,
/// returns the next code token index after `<stem>` (i.e., the `;` token).
fn is_redundant_import_alias(
    source: &str,
    tokens: &[Token],
    as_idx: usize,
) -> Option<Option<usize>> {
    if tokens[as_idx].kind != TokenKind::Keyword(KeywordKind::As) {
        return None;
    }
    let alias_idx = next_code(tokens, as_idx + 1)?;
    if tokens[alias_idx].kind != TokenKind::Identifier {
        return None;
    }
    let alias = &source[tokens[alias_idx].span.start..tokens[alias_idx].span.end];

    let semi_idx = next_code(tokens, alias_idx + 1)?;
    if tokens[semi_idx].kind != TokenKind::Punctuation(PunctuationKind::Semicolon) {
        return None;
    }

    let omg_idx = prev_code(tokens, as_idx)?;
    if tokens[omg_idx].kind != TokenKind::Identifier
        || &source[tokens[omg_idx].span.start..tokens[omg_idx].span.end] != "omg"
    {
        return None;
    }
    let dot_idx = prev_code(tokens, omg_idx)?;
    if tokens[dot_idx].kind != TokenKind::Punctuation(PunctuationKind::Dot) {
        return None;
    }
    let stem_idx = prev_code(tokens, dot_idx)?;
    if tokens[stem_idx].kind != TokenKind::Identifier
        || &source[tokens[stem_idx].span.start..tokens[stem_idx].span.end] != alias
    {
        return None;
    }
    let before_stem = prev_code(tokens, stem_idx)?;
    if !matches!(
        tokens[before_stem].kind,
        TokenKind::Keyword(KeywordKind::Use) | TokenKind::Punctuation(PunctuationKind::Slash)
    ) {
        return None;
    }

    // Verify we are inside a `use ...;` import statement rather than an
    // expression cast whose tokens happen to look like `/foo.omg as foo;`.
    let mut k = before_stem;
    loop {
        if tokens[k].kind == TokenKind::Keyword(KeywordKind::Use) {
            let valid_start = match prev_code(tokens, k) {
                None => true,
                Some(prev) => matches!(
                    tokens[prev].kind,
                    TokenKind::Punctuation(
                        PunctuationKind::Semicolon
                            | PunctuationKind::LeftBrace
                            | PunctuationKind::RightBrace
                    )
                ),
            };
            return valid_start.then_some(Some(semi_idx));
        }
        if tokens[k].kind == TokenKind::Punctuation(PunctuationKind::Semicolon) {
            return None;
        }
        k = prev_code(tokens, k)?;
    }
}
