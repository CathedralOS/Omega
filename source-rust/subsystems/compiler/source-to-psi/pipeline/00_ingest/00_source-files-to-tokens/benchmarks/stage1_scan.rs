// Timing harness for Stage-1-only `BitmaskTokenIndex` construction; walks the index after
// timing to compare non-trivia token counts with the Omega implementation.
use std::{env, fs, hint::black_box, time::Instant};

use source_lexer::{BitmaskTokenScratch, index_unit_bitmask_reusing};
use tokens::TokenKind;

fn main() {
    let input = fs::read_to_string(env::args_os().nth(1).expect("expected input file")).unwrap();
    let mut scratch = BitmaskTokenScratch::default();
    // Warm the scratch allocation on a 1-byte-shorter prefix so the timed run measures
    // scanning rather than initial buffer growth.
    let prefix = input
        .strip_suffix('\n')
        .expect("expected newline-terminated input");
    let warm = index_unit_bitmask_reusing(black_box(prefix), &mut scratch).unwrap();
    black_box(warm.starts_masks());
    warm.recycle(&mut scratch);
    let start = Instant::now();
    let index = index_unit_bitmask_reusing(black_box(&input), &mut scratch).unwrap();
    black_box(index.starts_masks());
    let elapsed = start.elapsed();
    let count = index
        .cursor()
        .filter(|(kind, _)| !matches!(kind, TokenKind::Whitespace | TokenKind::Comment(_)))
        .count();
    println!(
        "RESULT kernel=rust_stage1 iters=1 work_units={} work_kind=bytes checksum={count}",
        input.len()
    );
    println!("TIMING elapsed_ns={}", elapsed.as_nanos());
}
