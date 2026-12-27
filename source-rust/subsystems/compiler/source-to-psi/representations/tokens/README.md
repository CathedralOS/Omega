# Tokens

Start at [token_stream.rs](token_stream.rs), the crate root. `TokenStream` stores the
5-byte/token Structure-of-Arrays representation (`1B` compact kind tag + `4B` byte start
offset with trailing `source.len()` sentinel), source backing, and shared decoded literal
bytes. `TokenScratch`, beside it, provides optional buffer reuse for stream builders.

| Follow the field or type | Definition |
| --- | --- |
| `TokenStream` / `TokenScratch` | [token_stream.rs](token_stream.rs): 5-byte/token SoA storage, source retention, and decoded literal lookup |
| `TokenStructure` | [structural.rs](structural.rs): SIMD-indexed 2-bit/token delimiter and separator bitmasks plus exact `u32` token ends for compacted streams |
| `CompactTokenKind` | [lexemes/compact.rs](lexemes/compact.rs): lossless 1-byte kind codec (`0..120`) and parser predicates |
| `Token` | [lexemes/token.rs](lexemes/token.rs): zero-storage `Copy` value view (`kind`, `span`) produced on demand |
| `TokenKind` | [lexemes/kinds.rs](lexemes/kinds.rs): lexical categories, numeric spelling metadata, and classification helpers |
| `KeywordKind` | [lexemes/keywords.rs](lexemes/keywords.rs): keyword vocabulary and classification |
| `PunctuationKind` | [lexemes/punctuation.rs](lexemes/punctuation.rs): punctuation vocabulary and longest-match lookup |
| `spelling`, `literal_bytes`, `literal_slice` | [token_stream.rs](token_stream.rs) returns the original UTF-8 spelling for every token. Quoted literals also expose their decoded bytes. |

The [lexer](../../pipeline/00_ingest/00_source-files-to-tokens/src/lexer.rs) produces these
streams; the [parser](../../pipeline/00_ingest/01_tokens-to-syntax-trees/src/parser.rs) consumes
them directly without an adapter wrapper. Each file gets its text from its token stream.
Decoded strings share stream-owned byte buffers via `Arc<Vec<u8>>`. Buffer recycling,
retained-source identity and logical equality stay with the stream whose storage they describe.

[tests/storage.rs](tests/storage.rs) checks storage, buffer recycling, and source retention;
unit tests in [lexemes/compact.rs](lexemes/compact.rs) and
[lexemes/punctuation.rs](lexemes/punctuation.rs) check compact encoding and matching rules.
