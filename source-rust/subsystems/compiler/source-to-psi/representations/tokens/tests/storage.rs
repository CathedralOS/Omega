// Integration tests verifying `TokenStream` scratch recycling, escaped `SourceBytes`
// isolation, retained `Arc<str>` ownership, packed literal boundary rollback, and equality.

use std::sync::Arc;
use tokens::*;

#[test]
#[should_panic(expected = "invalid compact token code")]
fn unused_raw_codes_cannot_become_whitespace() {
    let mut stream = TokenStream::with_capacity("word", 1);
    stream.push_raw(u8::MAX, 0);
}

#[test]
#[should_panic(expected = "quoted literals require decoded bytes")]
fn raw_append_cannot_create_a_literal_without_a_payload() {
    let mut stream = TokenStream::with_capacity("\"\"", 1);
    stream.push_raw(CompactTokenKind::STRING_LITERAL, 0);
}

#[test]
fn checked_lookup_rejects_unused_codes_from_bulk_writers() {
    let mut stream = TokenStream::with_capacity("word", 1);
    stream.extend_raw_with(|kinds, starts| {
        kinds.push(u8::MAX);
        starts.push(0);
    });
    stream.finish();
    assert_eq!(stream.get(0), None);
}

#[test]
fn token_spans_become_visible_together_at_finish() {
    let mut scratch = TokenScratch::default();
    let mut stream = TokenStream::with_scratch("name\"\"", 2, &mut scratch);
    stream.push_kind(TokenKind::Identifier, 0);
    stream.push_decoded(4, |_| {});
    assert_eq!(stream.get(1), None);
    assert_eq!(stream.get(0), None);
    assert_eq!(stream.span(1), Span::default());
    assert_eq!(stream.spelling(0), "");
    assert_eq!(stream.iter().len(), 0);
    assert_eq!(stream.iter_range(0..1).len(), 0);
    assert_eq!(stream.literal_slice(1), Some(&[][..]));

    stream.finish();
    stream.finish();
    assert_eq!(stream.starts(), &[0, 4, 6]);
    assert_eq!(stream.get(0).unwrap().span, Span::new(0, 4));
    assert_eq!(stream.get(1).unwrap().span, Span::new(4, 6));
    assert_eq!(stream.spelling(1), "\"\"");
    assert_eq!(stream.span(usize::MAX), Span::default());
    assert_eq!(stream.iter().len(), 2);

    stream.recycle(&mut scratch);
    let mut reused = TokenStream::with_scratch("word", 1, &mut scratch);
    reused.push_kind(TokenKind::Identifier, 0);
    assert_eq!(reused.get(0), None);
    reused.finish();
    assert_eq!(reused.starts(), &[0, 4]);
    assert_eq!(reused.literal_slice(1), None);
}

#[test]
fn finishing_an_empty_stream_twice_preserves_the_single_sentinel() {
    let mut stream = TokenStream::default();
    stream.finish();
    assert_eq!(stream.starts(), &[0]);
}

#[test]
#[should_panic(expected = "unpaired token columns")]
fn bulk_extension_cannot_publish_a_spurious_sentinel() {
    let mut stream = TokenStream::with_capacity("word", 1);
    stream.extend_raw_with(|_, starts| starts.push(4));
}

#[test]
#[should_panic(expected = "finished token stream")]
fn finished_stream_rejects_raw_tokens() {
    TokenStream::default().push_kind(TokenKind::Identifier, 0);
}

#[test]
#[should_panic(expected = "finished token stream")]
fn finished_stream_rejects_literal_decoding_before_calling_the_decoder() {
    TokenStream::default().push_decoded(0, |_| panic!("decoder called"));
}

#[test]
#[should_panic(expected = "finished token stream")]
fn finished_stream_rejects_bulk_extension_before_lending_the_columns() {
    TokenStream::default().extend_raw_with(|_, _| panic!("columns borrowed"));
}

#[test]
fn recycled_records_do_not_overwrite_escaped_literals() {
    let mut scratch = TokenScratch::default();
    let mut first = TokenStream::with_scratch("\"first\"", 16, &mut scratch);
    first.push_decoded(0, |bytes| bytes.extend_from_slice(b"first"));
    first.finish();
    let literal = first.literal_bytes(0).unwrap();
    let records = first.kinds_ptr();
    first.recycle(&mut scratch);
    let mut second = TokenStream::with_scratch("\"second\"", 8, &mut scratch);
    assert!(second.is_empty());
    assert_eq!(second.kinds_ptr(), records);
    second.push_decoded(0, |bytes| bytes.extend_from_slice(b"second"));
    second.finish();
    assert_eq!(second.literal_bytes(0).unwrap().as_ref(), b"second");
    assert_eq!(literal.as_ref(), b"first");
    second.recycle(&mut scratch);
    drop(scratch);
    assert_eq!(literal.as_ref(), b"first");
}

#[test]
fn retained_literals_share_storage_and_survive_token_mutation() {
    let mut stream = TokenStream::with_capacity("", 4);
    stream.push_decoded(0, |bytes| bytes.extend_from_slice(&[0, 255]));
    stream.push_decoded(0, |_| {});
    let first = stream.literal_bytes(0).unwrap();
    let empty = stream.literal_bytes(1).unwrap();
    assert_eq!(first.as_ptr(), stream.literal_bytes(0).unwrap().as_ptr());
    let original = first.as_ptr();
    stream.push_decoded(0, |bytes| bytes.extend_from_slice(b"more"));
    stream.finish();
    assert_eq!(first.as_ptr(), original);
    assert_eq!(first.as_ref(), &[0, 255]);
    drop(stream);
    assert_eq!(first.as_ref(), &[0, 255]);
    assert!(empty.is_empty());
}

#[test]
fn retained_stream_moves_records_and_owns_one_source_reference() {
    let source: Arc<str> = Arc::from("alpha beta");
    let mut stream = TokenStream::with_capacity(&source, 3);
    stream.push_kind(TokenKind::Identifier, 0);
    stream.push_kind(TokenKind::Whitespace, 5);
    stream.push_kind(TokenKind::Identifier, 6);
    stream.finish();
    let records = stream.kinds_ptr();
    let retained = stream.retain_source(source.clone());
    assert_eq!(retained.kinds_ptr(), records);
    assert_eq!(Arc::strong_count(&source), 2);
    let cloned = retained.clone();
    assert_eq!(Arc::strong_count(&source), 3);
    drop(source);
    drop(retained);
    assert_eq!(cloned.spelling(0), "alpha");
    assert_eq!(cloned.spelling(1), " ");
    assert_eq!(cloned.spelling(2), "beta");
}

#[test]
fn packed_literal_ends_preserve_boundaries_across_failed_decodes() {
    assert_eq!(size_of::<DecodedLiteralEntry>(), 8);
    let mut stream = TokenStream::with_capacity("\"a\" \"b\"", 3);
    stream.push_decoded(0, |bytes| bytes.push(b'a'));
    stream.push_kind(TokenKind::Whitespace, 3);
    let failed = stream.try_push_decoded(4, |bytes| {
        bytes.push(b'x');
        Err(())
    });
    assert_eq!(failed, Err(()));
    stream.push_decoded(4, |bytes| bytes.push(b'b'));
    stream.finish();
    assert_eq!(stream.literal_slice(0), Some(&b"a"[..]));
    assert_eq!(stream.literal_slice(1), None);
    assert_eq!(stream.literal_bytes(2).unwrap().as_ref(), b"b");

    // Identical token columns and concatenated bytes, different boundaries.
    let mut other = TokenStream::with_capacity(stream.source_text(), 3);
    other.push_decoded(0, |_| {});
    other.push_kind(TokenKind::Whitespace, 3);
    other.push_decoded(4, |bytes| bytes.extend_from_slice(b"ab"));
    other.finish();
    assert_ne!(stream, other);

    let mut scratch = TokenScratch::default();
    other.recycle(&mut scratch);
    let mut reused = TokenStream::with_scratch("", 0, &mut scratch);
    reused.finish();
    assert_eq!(reused, TokenStream::default());
}

#[test]
fn decoded_ranges_survive_growth_clone_and_empty_payloads() {
    let mut stream = TokenStream::with_capacity("", 100);
    for count in 0..100 {
        stream.push_decoded(0, |bytes| {
            bytes.extend(std::iter::repeat_n(255, count));
        });
    }
    stream.finish();
    let cloned = stream.clone();
    assert_eq!(cloned, stream);
    drop(stream);
    for count in 0..cloned.len() {
        assert_eq!(
            cloned.literal_bytes(count).unwrap().as_ref(),
            vec![255; count]
        );
    }
    assert!(cloned.literal_bytes(0).unwrap().is_empty());
    assert_eq!(cloned.literal_bytes(1).unwrap().as_ref(), &[255]);
}

#[test]
#[should_panic(expected = "retained source must be the exact text")]
fn cannot_retain_an_unrelated_equal_length_source() {
    let stream = TokenStream::with_capacity("alpha", 0);
    let _ = stream.retain_source(Arc::from("other"));
}

#[test]
fn stream_equality_observes_spelling_and_spans_not_source_ownership() {
    let source: Arc<str> = Arc::from("alpha");
    let mut borrowed = TokenStream::with_capacity(&source, 1);
    borrowed.push_kind(TokenKind::Identifier, 0);
    borrowed.finish();
    let retained = borrowed.clone().retain_source(source.clone());
    assert_eq!(borrowed, retained);
    let mut other = TokenStream::with_capacity("bravo", 1);
    other.push_kind(TokenKind::Identifier, 0);
    other.finish();
    assert_ne!(borrowed, other);
    assert!(borrowed.literal_bytes(0).is_none());
}

#[test]
fn compact_stream_iter_and_literal_bytes_handle_empty_and_oob() {
    let empty = TokenStream::default();
    assert!(empty.is_empty());
    assert_eq!(empty.starts(), &[0]);
    assert_eq!(empty.iter().len(), 0);
    assert_eq!(empty.literal_slice(0), None);
    assert_eq!(empty.literal_bytes(0), None);

    let mut scratch = TokenScratch::default();
    let source = "let s = \"hi\";";
    let mut stream = TokenStream::with_scratch(source, 8, &mut scratch);
    stream.push_kind(TokenKind::Keyword(KeywordKind::Let), 0);
    stream.push_kind(TokenKind::Whitespace, 3);
    stream
        .try_push_decoded(8, |decoded_bytes| {
            decoded_bytes.extend_from_slice(b"hi");
            Ok::<Span, ()>(Span::new(8, 12))
        })
        .unwrap();
    stream.push_kind(TokenKind::Punctuation(PunctuationKind::Semicolon), 12);
    stream.finish();

    let collected: Vec<Token> = stream.iter().collect();
    assert_eq!(collected.len(), 4);
    assert_eq!(
        collected[0],
        Token {
            kind: TokenKind::Keyword(KeywordKind::Let),
            span: Span::new(0, 3),
        }
    );
    assert_eq!(
        collected[2],
        Token {
            kind: TokenKind::StringLiteral,
            span: Span::new(8, 12),
        }
    );
    assert_eq!(
        collected[3],
        Token {
            kind: TokenKind::Punctuation(PunctuationKind::Semicolon),
            span: Span::new(12, 13),
        }
    );
    assert_eq!(stream.literal_slice(2), Some(&b"hi"[..]));
    assert_eq!(stream.literal_slice(0), None);
    assert_eq!(stream.literal_slice(99), None);
    assert_eq!(stream.literal_bytes(99), None);
}
