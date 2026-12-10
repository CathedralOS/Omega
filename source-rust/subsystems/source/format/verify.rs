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

use source_syntax::tokens::{KeywordKind, PunctuationKind, TokenKind, TokenStream};

pub(crate) fn verify_preserved(
    original_source: &str,
    original_tokens: &TokenStream<'_>,
    formatted: &str,
) -> Result<(), String> {
    let reparsed = source_syntax::parse_text(formatted).map_err(|error| {
        format!("internal formatter error: formatted output failed to re-parse: {error:?}")
    })?;

    // 1. Verify exact comment preservation in order.
    let orig_comments: Vec<(TokenKind, &str)> = original_tokens
        .iter()
        .filter(|t| matches!(t.kind, TokenKind::Comment(_)))
        .map(|t| (t.kind, &original_source[t.span.start..t.span.end]))
        .collect();
    let new_comments: Vec<(TokenKind, &str)> = reparsed
        .tokens
        .iter()
        .filter(|t| matches!(t.kind, TokenKind::Comment(_)))
        .map(|t| (t.kind, &formatted[t.span.start..t.span.end]))
        .collect();
    if orig_comments != new_comments {
        return Err(format!(
            "internal formatter error: comment mismatch (original {}, formatted {})",
            orig_comments.len(),
            new_comments.len()
        ));
    }

    // 2. Verify code token preservation, allowing only stripped trailing commas
    //    immediately preceding a closing delimiter `)`, `]`, or `}`.
    let orig_code: Vec<(TokenKind, &str)> = original_tokens
        .iter()
        .filter(|t| !matches!(t.kind, TokenKind::Whitespace | TokenKind::Comment(_)))
        .map(|t| (t.kind, &original_source[t.span.start..t.span.end]))
        .collect();
    let new_code: Vec<(TokenKind, &str)> = reparsed
        .tokens
        .iter()
        .filter(|t| !matches!(t.kind, TokenKind::Whitespace | TokenKind::Comment(_)))
        .map(|t| (t.kind, &formatted[t.span.start..t.span.end]))
        .collect();

    let mut i = 0usize;
    let mut j = 0usize;
    while i < orig_code.len() && j < new_code.len() {
        if orig_code[i] == new_code[j] {
            i += 1;
            j += 1;
        } else if orig_code[i].1 == ","
            && orig_code
                .get(i + 1)
                .is_some_and(|next| matches!(next.1, ")" | "]" | "}"))
        {
            // Permitted removal of a trailing comma under TrailingComma::Never.
            i += 1;
        } else if is_redundant_import_alias(&orig_code, i) {
            // Permitted removal of a redundant default `as <stem>` import alias
            // under RedundantImportAlias::Strip.
            i += 2;
        } else {
            return Err(format!(
                "internal formatter error: token stream diverged at original token {i} (`{}`) vs formatted token {j} (`{}`)",
                orig_code[i].1, new_code[j].1
            ));
        }
    }
    while i < orig_code.len()
        && orig_code[i].1 == ","
        && orig_code
            .get(i + 1)
            .is_some_and(|next| matches!(next.1, ")" | "]" | "}"))
    {
        i += 1;
    }
    if i != orig_code.len() || j != new_code.len() {
        return Err(format!(
            "internal formatter error: token count mismatch (consumed {i}/{} original, {j}/{} formatted)",
            orig_code.len(),
            new_code.len()
        ));
    }
    Ok(())
}

fn is_redundant_import_alias(code: &[(TokenKind, &str)], as_idx: usize) -> bool {
    if as_idx < 4 || code[as_idx].0 != TokenKind::Keyword(KeywordKind::As) {
        return false;
    }
    let Some(&(TokenKind::Identifier, alias)) = code.get(as_idx + 1) else {
        return false;
    };
    if !matches!(
        code.get(as_idx + 2),
        Some(&(TokenKind::Punctuation(PunctuationKind::Semicolon), ";"))
    ) {
        return false;
    }
    if code[as_idx - 1] != (TokenKind::Identifier, "omg")
        || code[as_idx - 2] != (TokenKind::Punctuation(PunctuationKind::Dot), ".")
    {
        return false;
    }
    let (TokenKind::Identifier, stem) = code[as_idx - 3] else {
        return false;
    };
    if stem != alias
        || !matches!(
            code[as_idx - 4].0,
            TokenKind::Keyword(KeywordKind::Use) | TokenKind::Punctuation(PunctuationKind::Slash)
        )
    {
        return false;
    }
    // Verify we are inside a `use ...;` import statement rather than an
    // expression cast whose tokens happen to look like `/foo.omg as foo;`.
    let mut k = as_idx - 4;
    loop {
        if code[k].0 == TokenKind::Keyword(KeywordKind::Use) {
            return k == 0
                || matches!(
                    code[k - 1].0,
                    TokenKind::Punctuation(
                        PunctuationKind::Semicolon
                            | PunctuationKind::LeftBrace
                            | PunctuationKind::RightBrace
                    )
                );
        }
        if k == 0 || code[k].0 == TokenKind::Punctuation(PunctuationKind::Semicolon) {
            return false;
        }
        k -= 1;
    }
}
