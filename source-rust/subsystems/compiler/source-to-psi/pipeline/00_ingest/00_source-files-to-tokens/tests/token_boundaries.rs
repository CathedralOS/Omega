// Integration tests for identifier stops across block lengths, longest-match punctuation,
// touching `>` tokens for right shifts, keyword prefixes/suffixes, and UTF-8 comment spans.

use crate::frontend_fixture::Lexer;
use tokens::TokenKind;

#[test]
fn identifiers_stop_at_each_byte_in_a_block_and_at_eof() {
    for len in 1..=49 {
        let name: String = "aZ_09".chars().cycle().take(len).collect();
        for tail in ["", ")", ")another_identifier_after_the_delimiter"] {
            let source = format!("{name}{tail}");
            let tokens = Lexer::new(&source).tokenize().unwrap();
            assert_eq!(tokens.kind(0), TokenKind::Identifier);
            assert_eq!(tokens.spelling(0), name);
        }

        let source = format!("{name}é_another_identifier");
        let error = Lexer::new(&source).tokenize().unwrap_err();
        assert_eq!(&source[error.span.start..error.span.end], "é");
    }
}

#[test]
fn punctuation_keeps_longest_matches_and_adjacent_tokens_separate() {
    let source = "+%+=+ <<!<<<= ..=.. >>=> ::->";
    let tokens = Lexer::new(source).tokenize().unwrap();
    let spellings: Vec<_> = tokens
        .iter()
        .enumerate()
        .filter(|(_, token)| !token.is_trivia())
        .map(|(token_index, token)| {
            assert!(matches!(token.kind, TokenKind::Punctuation(_)));
            tokens.spelling(token_index)
        })
        .collect();
    assert_eq!(
        spellings,
        [
            "+%", "+=", "+", "<<!", "<<", "<=", "..=", "..", ">", ">=", ">", "::", "->"
        ]
    );
}

/// There is no `>>` token (wiki/spec/language/expressions.md): a right shift
/// reaches the parser as two `>` whose spans touch, and `> >` as two that do
/// not, so the parser can tell a shift from two closing angle brackets.
#[test]
fn a_right_shift_is_two_greater_tokens_whose_spans_touch() {
    for (source, touching) in [("a >> b", true), ("a > > b", false)] {
        let tokens = Lexer::new(source).tokenize().unwrap();
        let greaters: Vec<_> = tokens
            .iter()
            .enumerate()
            .filter(|&(token_index, token)| {
                !token.is_trivia() && tokens.spelling(token_index) != "a"
            })
            .take(2)
            .collect();
        let [(first_index, first), (second_index, second)] = greaters[..] else {
            panic!("{source}: two tokens after `a`");
        };
        for (token_index, token) in [(first_index, first), (second_index, second)] {
            assert_eq!(
                token.kind,
                TokenKind::Punctuation(tokens::PunctuationKind::Greater),
                "{source}"
            );
            assert_eq!(tokens.spelling(token_index), ">", "{source}");
        }
        assert_eq!(first.span.end == second.span.start, touching, "{source}");
    }
}

#[test]
fn keyword_prefixes_and_suffixes_remain_identifiers() {
    let tokens = Lexer::new("letter machine2 _if If calling_convention_extra")
        .tokenize()
        .unwrap();
    assert!(
        tokens
            .iter()
            .filter(|token| !token.is_trivia())
            .all(|token| token.kind == TokenKind::Identifier)
    );
}

#[test]
fn comment_scans_preserve_absolute_utf8_spans_and_nested_delimiters() {
    let source = "\"é\" /* 😀 /* inner */ tail **/ // café\nname";
    let tokens = Lexer::new(source).tokenize().unwrap();
    let mut end = 0;
    for token in tokens.iter() {
        assert_eq!(token.span.start, end);
        assert!(source.is_char_boundary(token.span.end));
        end = token.span.end;
    }
    assert_eq!(end, source.len());
    let name = tokens.token(tokens.len() - 1);
    assert_eq!(&source[name.span.start..name.span.end], "name");

    let invalid = "\"é\" /* 😀 /* inner */";
    let error = Lexer::new(invalid).tokenize().unwrap_err();
    assert_eq!(
        error.kind,
        diagnostics::LexRefusalKind::UnterminatedBlockComment
    );
    assert_eq!(
        &invalid[error.span.start..error.span.end],
        "/* 😀 /* inner */"
    );
}

use source_lexer as lexing;

#[path = "../../../../../../../../tests/support/lexing.rs"]
mod frontend_fixture;
