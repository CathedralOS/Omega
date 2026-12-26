//! A reduced allocator call must prove each merge obligation across two moves
//! and two calls, even when the caller has no concrete addresses or lengths.

use super::program;

const SLAB_MERGE: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../tests/fixtures/contracts/pass/slab_merge/main.omg"
));

#[test]
fn retiring_adjacent_chunks_preserves_their_total_length() {
    program::assert_silent_return(SLAB_MERGE);
}

fn expect_missing_fact(omitted: &str, fact: &str) {
    let source = SLAB_MERGE.replacen(omitted, "", 1);
    assert_ne!(source, SLAB_MERGE, "missing fixture clause {omitted}");
    let (output, report) = program::invoke(&source, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.lines().any(|line| {
            line.contains("cannot prove requires contract for call merge_extents from combine")
                && line.contains(fact)
        }),
        "{report}"
    );
}

#[test]
fn merging_requires_the_pair_total_to_bound_the_sum() {
    expect_missing_fact(
        "embed(self.left.byte_length) + embed(self.right.byte_length) == embed(self.byte_length), ",
        "embed(first.length) + embed(second.length) <= 18446744073709551615",
    );
}

#[test]
fn merging_requires_adjacent_nonempty_chunks() {
    expect_missing_fact(
        ", embed(self.right.base) == embed(self.left.base) + embed(self.left.byte_length)",
        "embed(second.base) == embed(first.base) + embed(first.length)",
    );
}

#[test]
fn merging_requires_retirement_to_preserve_the_base() {
    expect_missing_fact(
        "result.base == chunk.base, ",
        "embed(second.base) == embed(first.base) + embed(first.length)",
    );
}

#[test]
fn merging_requires_retirement_to_preserve_the_length() {
    expect_missing_fact(
        ", result.length == chunk.byte_length",
        "embed(first.length) + embed(second.length) <= 18446744073709551615",
    );
}

const ADJACENCY: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../tests/fixtures/contracts/pass/slab_merge/adjacency.omg"
));

#[test]
fn moving_an_extent_preserves_its_adjacency_to_the_next_extent() {
    program::assert_silent_return(ADJACENCY);

    let direct = ADJACENCY
        .replace("let first: Extent = move left;", "")
        .replace("move first, move right", "move left, move right");
    assert_ne!(direct, ADJACENCY);
    program::assert_silent_return(&direct);
}

#[test]
fn adjacency_is_directional_after_a_move() {
    let reversed = ADJACENCY.replace("move first, move right", "move right, move first");
    let (output, report) = program::invoke(&reversed, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.lines().any(|line| {
            line.contains(
                "cannot prove requires contract for call release_adjacent from release_pair",
            ) && line.contains("embed(first.base) == embed(right.base) + embed(right.length)")
        }),
        "{report}"
    );
}
