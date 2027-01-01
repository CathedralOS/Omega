// Timing harness for Stage-1-only `NonTriviaBitmaskIndex` construction; reports
// exact non-trivia token counts for comparison with the Omega implementation.
use std::{env, fs, hint::black_box, time::Instant};

use source_lexer::{NonTriviaBitmaskScratch, index_unit_non_trivia_bitmask_reusing};

fn main() {
    let input = fs::read_to_string(env::args_os().nth(1).expect("expected input file")).unwrap();
    let mut scratch = NonTriviaBitmaskScratch::default();
    // Warm the scratch allocation on a 1-byte-shorter prefix so the timed run measures
    // scanning rather than initial buffer growth.
    let prefix = input
        .strip_suffix('\n')
        .expect("expected newline-terminated input");
    let warm = index_unit_non_trivia_bitmask_reusing(black_box(prefix), &mut scratch).unwrap();
    black_box((warm.starts_masks(), warm.non_trivia_masks()));
    warm.recycle(&mut scratch);
    let start = Instant::now();
    let index = index_unit_non_trivia_bitmask_reusing(black_box(&input), &mut scratch).unwrap();
    black_box((index.starts_masks(), index.non_trivia_masks()));
    let elapsed = start.elapsed();
    let count = index.non_trivia_len();
    println!(
        "RESULT kernel=rust_stage1 iters=1 work_units={} work_kind=bytes checksum={count}",
        input.len()
    );
    println!("TIMING elapsed_ns={}", elapsed.as_nanos());
}
