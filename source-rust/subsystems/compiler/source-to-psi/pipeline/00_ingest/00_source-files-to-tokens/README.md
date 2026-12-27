# Lexical scanning

Start at [src/lexer.rs](src/lexer.rs). It turns admitted UTF-8 source into ordered
5-byte/token SoA [`tokens::TokenStream`](../../../representations/tokens/token_stream.rs)
values. Both the [streaming parser](../../../driver/parse_source_batch/parse_source_batch.rs)
and source-editing callers call `lex_unit_reusing` and recycle `tokens::TokenScratch`
buffers between files.

Run the scanner and batch tests with `mbx test --locked -p source-lexer`.
Inside `src/lexer.rs`, the SIMD two-stage scanner and scalar tail write compact token
kinds and start offsets directly into the reusable stream. Its offsets refer to the
original UTF-8 file.

Follow the two substantial spelling domains under `literals/`:

- [numbers.rs](src/literals/numbers.rs) recognizes radix, fractional, exponent and suffix boundaries.
- [quoted_bytes.rs](src/literals/quoted_bytes.rs) validates quoting and escapes, then decodes bytes.

[Token vocabulary](../../../representations/tokens/lexemes/kinds.rs)
owns the shared keyword and punctuation definitions. Ordinary tokens borrow the
source; quoted literals use the token stream's byte buffer. Whitespace and
comments retain exact spans, including LF after a line comment.

The batch driver passes the lexer's [structural index](../../../representations/tokens/structural.rs)
to the parser. During non-trivia compaction, Stage 00 records each significant
token's exact exclusive byte end directly from the 64-byte start bitmasks so
the parser recovers spans in one load even across long strings or comments.
After lexical fixups, SIMD classifies each group of 64 significant tokens into
structural event and opener bitmasks. A delimiter inside a string cannot
contribute a bit. The worker clears and recycles the columns when it returns
the token stream.

Behavior tests live under `tests/`. They check exact source coverage, token
boundaries, accepted and refused spellings, decoded bytes, and batch order.
The source-loading test lives with the source-compilation coordinator. The
[shared lexer fixture](../../../../../../../tests/support/lexing.rs)
calls the ordinary batch lexer on retained text.

## Benchmark scanning through its consumer

[benchmarks/lexer_timing.rs](benchmarks/lexer_timing.rs) is a custom benchmark
program. Run it with the repository's host budget, from the checkout root,
passing an absolute source path:

```text
mbx bench -p source-compiler --features test-support --bench lexing_lexer_timing -- lex 100 <absolute-source-path>
mbx bench -p source-compiler --features test-support --bench lexing_lexer_timing -- parse 100 <absolute-source-path>
```

Cargo runs benchmarks from the package directory; absolute paths avoid changing
the meaning of an input path. Additional source paths join the input batch. `lex` measures loaded-source
batch construction and tokenization; `parse` also constructs and drops syntax
trees. File reads and the complete token fingerprint are outside the timed loop.
One persistent invocation worker supplies the compiler's large parsing stack;
worker creation is outside timing.
Each result reports bytes processed, elapsed time, and a checksum containing the
fingerprint and consumed token/root counts.

For paired comparisons, build without running with
`mbx bench -p source-compiler --features test-support --bench lexing_lexer_timing --no-run`. Retain the
executable at the printed path and compare it with [tools/bench](../../../../../../../tools/bench/README.md)
(`runtime/v1`).
Published per-host benchmark baselines live in [wiki/benchmarks](../../../../../../../wiki/benchmarks/README.md).
