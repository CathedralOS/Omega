// Time only construction of the production bitmask index. Walk it after timing
// to compare counts with Omega, whose count excludes whitespace and comments.
use std::{env, fs, hint::black_box, time::Instant};

use source_lexer::{BitmaskTokenScratch, index_unit_bitmask_reusing};
use tokens::TokenKind;

fn main() {
    let input = fs::read_to_string(env::args_os().nth(1).expect("expected input file")).unwrap();
    let mut scratch = BitmaskTokenScratch::default();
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
