// Timing harness for `lex_unit_reusing` and optional Stage 01 parsing under a single-worker
// budget, hashing every token kind, span, and decoded literal outside the timed loop.

use source_text::SourceId;
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use std::hint::black_box;
use std::path::Path;
use std::sync::Arc;
use std::time::Instant;
use syntax_trees::SyntaxTrees;
use tokens::TokenScratch;

// Shared with the Omega runtime kernel. Mix the full compact representation
// outside timing, including the terminal offset and decoded string payloads.
fn mix(state: u64, value: u64) -> u64 {
    let product = (state ^ value).wrapping_mul(11_400_714_819_323_198_485);
    product ^ (product >> 27)
}

fn table_fingerprint(mut state: u64, stream: &tokens::TokenStream<'_>) -> u64 {
    state = mix(state, stream.len() as u64);
    for (&kind, &start) in stream.kinds_raw().iter().zip(stream.starts()) {
        state = mix(state, (u64::from(start) << 8) | u64::from(kind));
    }
    state = mix(state, u64::from(stream.starts()[stream.len()]));
    for index in 0..stream.len() {
        if let Some(bytes) = stream.literal_slice(index) {
            state = mix(state, index as u64);
            state = mix(state, bytes.len() as u64);
            for &byte in bytes {
                state = mix(state, u64::from(byte));
            }
        }
    }
    state
}

fn main() -> Result<(), String> {
    let budget =
        worker_budget::ExecutionBudget::with_workers(1).map_err(|error| error.to_string())?;
    budget.run(measure)
}

fn measure() -> Result<(), String> {
    // Cargo supplies this marker even when the benchmark uses its own harness.
    let arguments: Vec<_> = std::env::args()
        .skip(1)
        .filter(|argument| argument != "--bench")
        .collect();
    if arguments.len() < 3 {
        return Err("usage: lexer_timing <lex|table|parse> <repeats> <source>...".into());
    }
    let table = arguments[0] == "table";
    let parse = match arguments[0].as_str() {
        "lex" | "table" => false,
        "parse" => true,
        _ => return Err("mode must be lex, table or parse".into()),
    };
    let repeats: u64 = arguments[1]
        .parse()
        .map_err(|error| format!("repeats: {error}"))?;
    if repeats == 0 {
        return Err("repeats must be positive".into());
    }
    let sources: Vec<Arc<str>> = arguments[2..]
        .iter()
        .map(|path| {
            std::fs::read_to_string(Path::new(path))
                .map(Arc::from)
                .map_err(|error| format!("read {path}: {error}"))
        })
        .collect::<Result<_, _>>()?;
    let bytes: u64 = sources.iter().map(|source| source.len() as u64).sum();
    let work_units = bytes.checked_mul(repeats).ok_or("work size overflow")?;
    if work_units == 0 {
        return Err("sources must contain at least one byte".into());
    }

    // Hash every token's kind, range and decoded bytes outside the timed loop.
    // Candidate runs must preserve this complete observation, not only token counts.
    let mut fingerprint = DefaultHasher::new();
    let mut table_hash = 14_695_981_039_346_656_037;
    let mut scratch = TokenScratch::default();
    for (source_index, source) in sources.iter().enumerate() {
        source.hash(&mut fingerprint);
        let tokens = source_compiler::test_support::lexing::lex_unit_reusing(source, &mut scratch)
            .map_err(|error| format!("{}: {}", arguments[source_index + 2], error.message))?;
        if table {
            table_hash = table_fingerprint(table_hash, &tokens);
            tokens.recycle(&mut scratch);
            continue;
        }
        tokens.len().hash(&mut fingerprint);
        for (token_index, token) in tokens.iter().enumerate() {
            format!("{:?}", token.kind).hash(&mut fingerprint);
            token.span.start.hash(&mut fingerprint);
            token.span.end.hash(&mut fingerprint);
            if let Some(bytes) = tokens.literal_slice(token_index) {
                bytes.hash(&mut fingerprint);
            } else {
                tokens
                    .spelling(token_index)
                    .as_bytes()
                    .hash(&mut fingerprint);
            }
        }
        tokens.recycle(&mut scratch);
    }

    let mut checksum = 0u64;
    let start = Instant::now();
    for _ in 0..black_box(repeats) {
        for source in &sources {
            let tokens = source_compiler::test_support::lexing::lex_unit_reusing(
                black_box(source.as_ref()),
                &mut scratch,
            )
            .map_err(|error| error.message.to_string())?;
            checksum = checksum.wrapping_add(black_box(tokens.len()) as u64);
            black_box(tokens.kinds_raw());
            black_box(tokens.starts());
            if parse {
                let mut syntax = SyntaxTrees::new(SourceId(1));
                let parsed = source_compiler::test_support::parsing::parse_with_shared_source(
                    &mut syntax,
                    SourceId(1),
                    source.clone(),
                    &tokens,
                )
                .map_err(|error| error.message.to_string())?;
                checksum = checksum.wrapping_add(black_box(parsed.items.len()) as u64);
                black_box(&syntax);
            }
            tokens.recycle(&mut scratch);
        }
    }
    let elapsed = start.elapsed().as_nanos();
    println!(
        "{{\"schema\":\"omega-timed-work/1\",\"elapsed_ns\":{elapsed},\"work_units\":{work_units},\"checksum\":\"{}:{checksum}\"}}",
        if table {
            table_hash
        } else {
            fingerprint.finish()
        }
    );
    Ok(())
}
