//! A dispatch arm may be a block: `0 -> { let port: u32 = 1; port }` runs
//! its statements in the arm's own scope and gives the arm the block's final
//! value, in a `match` and in a `transition`. The parser used to refuse the
//! `{` ("expected expression"), because no expression could hold statements.
//!
//! `wiki/spec/language/patterns.md`: "a comma separates each arm from the
//! next, including after a block-valued arm"; `expressions.md`: "A block
//! introduces local scope and cleanup edges, not a new machine declaration";
//! `state_contracts.md`: "Disjoint arms or blocks may reuse names."
//!
//! The program puts block arms where an arm value goes: a machine's result,
//! a `let` initializer, a call argument, a nested block, a borrowed local
//! whose loan ends before a later write, a destructured case, a record built
//! inside the block, and a terminal call in a `transition`. It crashes unless
//! every one returns its expected value. Each twin changes one thing and is
//! refused where the change is: a block local named after its block, a block
//! value of another type than its sibling arms, and a write while a block
//! local's loan is still live. The stage handoffs are tested at
//! `pipeline/03_symbol-resolved-trees-to-typed-trees/tests/block_values.rs`,
//! `pipeline/05_prepared-typed-trees-to-lowered-program/tests/values/block_values.rs`
//! and `pipeline/06_lowered-program-to-checked-program/tests/ownership/block_values.rs`.

use super::{program, support};

use program::invoke;

fn fixture(tier: &str, case: &str) -> String {
    let path = support::repository_root()
        .join("source-rust/application/tests/fixtures/patterns")
        .join(tier)
        .join(case)
        .join("main.omg");
    std::fs::read_to_string(path).unwrap()
}

/// The twin `case` is the run program with `from` replaced by `to`, and
/// `--check` refuses it with each `expected` line: the diagnostic, then
/// where it points.
fn refused(case: &str, from: &str, to: &str, expected: &[&str]) {
    let run = fixture("run", "block_arms");
    assert_eq!(
        run.matches(from).count(),
        1,
        "{case}: the change has one site"
    );
    assert_eq!(run.replace(from, to), fixture("fail", case), "{case}");
    let (output, report) = invoke(&fixture("fail", case), &["--check"]);
    assert!(!output.status.success(), "{report}");
    for expected in expected {
        assert!(report.contains(expected), "{case}: {report}");
    }
}

#[test]
fn block_arms_run_natively_and_in_psi() {
    program::assert_silent_return(&fixture("run", "block_arms"));
}

#[test]
fn a_block_local_is_not_visible_after_its_block() {
    refused(
        "block_local_after_block",
        "inner + 1 }, _ -> 3 };\n    port\n",
        "inner + 1 }, _ -> 3 };\n    inner\n",
        &[
            "this expression has no visible value declaration in its source scope",
            "main.omg:18:5",
        ],
    );
}

#[test]
fn a_block_value_must_have_the_type_of_its_sibling_arms() {
    refused(
        "block_tail_type",
        "{ let port: u32 = 1; port }, _ -> 2, }",
        "{ let port: u32 = 1; true }, _ -> 2, }",
        &[
            "this value has scalar carrier `bool` but the match's common result type requires `u32`",
            "main.omg:9:44",
        ],
    );
}

#[test]
fn a_write_while_a_block_locals_loan_is_live_is_refused() {
    refused(
        "block_loan_write",
        "{ let view: @Counter = @counter; read(view) }, _ -> 0 };\n    counter.value = 9;\n",
        "{ let view: @Counter = @counter; counter.value = 9; read(view) }, _ -> 0 };\n",
        &[
            "storage is changed while a conflicting reference remains live (conflicting loans)",
            "main.omg:34:80",
        ],
    );
}

#[test]
fn selected_block_writes_survive_the_join() {
    let source = fixture("run", "block_assignment");
    program::assert_silent_return(&source);

    let immutable = source.replacen("mutable other:", "let other:", 1);
    let (output, report) = invoke(&immutable, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("writing to an immutable owned binding requires `mutable`")
            && report.contains("main.omg:7:35"),
        "{report}"
    );
}

#[test]
fn a_read_after_distinct_bounded_writes_preserves_their_common_range() {
    let source = fixture("run", "block_storage_bounds");
    program::assert_silent_return(&source);
    for (old, new, at) in [
        (
            "total: u32 = 4;",
            "total: u32 = 4294967295;",
            "main.omg:6:11",
        ),
        (
            "    total + 1",
            "    total = 4294967295; total + 1",
            "main.omg:6:31",
        ),
        (
            "stock.value = 7;",
            "stock.value = 4294967295;",
            "main.omg:12:7",
        ),
        ("count = 8;", "count = 4294967295;", "main.omg:33:11"),
        (
            "cell.value = 5;",
            "cell.value = 4294967295;",
            "main.omg:45:7",
        ),
        ("stored = 10;", "stored = 4294967295;", "main.omg:73:28"),
    ] {
        assert_eq!(source.matches(old).count(), 1, "{old}");
        let (output, report) = invoke(&source.replace(old, new), &["--check"]);
        assert!(!output.status.success(), "{report}");
        assert!(
            report.contains("may overflow `u32`") && report.contains(at),
            "{report}"
        );
    }

    let moved = source.replace("}, copied)", "}, ticket.slot)");
    let (output, report) = invoke(&moved, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("owned storage is used after its value was transferred or consumed")
            && report.contains("main.omg:24:15"),
        "{report}"
    );
}

#[test]
fn block_arm_crash_and_transition_run_natively_and_in_psi() {
    let source = fixture("run", "block_crash_transition");
    program::assert_silent_return(&source);

    // Negative twin 1: uncovered `crash Trap;` in a block-valued arm.
    let uncovered = source.replacen("crashes? Trap code == 0", "", 1);
    let (output, report) = invoke(&uncovered, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("uncovered Trap crash"),
        "uncovered block-arm crash must be refused: {report}"
    );

    // Negative twin 2: mismatched crash guard on a block-valued arm.
    let wrong_guard = source.replacen("crashes? Trap code == 0", "crashes? Trap code == 1", 1);
    let (output, report) = invoke(&wrong_guard, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("uncovered Trap crash"),
        "mismatched crash guard on block-arm crash must be refused: {report}"
    );

    // Negative twin 3: `transition` inside a block-valued arm returning the wrong type.
    let wrong_type = source.replacen("0 -> 41,", "0 -> true,", 1);
    let (output, report) = invoke(&wrong_type, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("bool") && report.contains("u32"),
        "wrong transition return type in block arm must be refused: {report}"
    );

    // Negative twin 4: trailing expression after `crash Trap;` inside a block-valued arm.
    let trailing = source.replacen("crash Trap; }", "crash Trap; 5 }", 1);
    let (output, report) = invoke(&trailing, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("statement after an unconditional arm"),
        "trailing expression after crash in block arm must be refused: {report}"
    );

    // Negative twin 5: `asm` remains refused inside a block-valued arm.
    let with_asm = source.replacen(
        "let made: Counter = Counter { value: 3 }; crash Trap;",
        "asm { nop; }; crash Trap;",
        1,
    );
    let (output, report) = invoke(&with_asm, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("a block value holds"),
        "asm inside block arm must still be refused: {report}"
    );
}

#[test]
fn outer_mutable_scalar_and_record_block_writes_survive_join_and_refuse_immutable() {
    let source = r#"
data Pair [copy] {
    left: u64;
    right: u64;
}

data Summary [copy] {
    count: u64;
    pair: Pair;
    bounded_next: u64;
}

machine update_outer(first: bool, second: bool) -> Summary {
    mutable count: u64 = 0;
    mutable pair: Pair = Pair { left: 1, right: 2 };
    match first {
        true -> {
            count = count + 1;
            pair = Pair { left: 7, right: 8 };
        },
        false -> {}
    };
    let bounded_next: u64 = count + 1;
    match second {
        true -> {
            let step: u64 = 2;
            match first {
                true -> {
                    count = bounded_next + step;
                },
                false -> {
                    count = bounded_next + 4;
                }
            };
        },
        false -> {}
    };
    Summary { count: count, pair: pair, bounded_next: bounded_next }
}

machine write_through_ref(slot: @mutable u64, backup: @mutable u64) {
    $slot = 9;
    let _ignore: u64 = $backup;
}

machine main() crashes? Trap {
    mutable cell: u64 = 0;
    mutable other: u64 = 1;
    write_through_ref(@mutable cell, @mutable other);
    let tt: Summary = update_outer(true, true);
    let tf: Summary = update_outer(true, false);
    let ft: Summary = update_outer(false, true);
    let ff: Summary = update_outer(false, false);
    let ok: bool = tt.count == 4 && tt.bounded_next == 2 && tt.pair.left == 7 && tt.pair.right == 8
        && tf.count == 1 && tf.bounded_next == 2 && tf.pair.left == 7 && tf.pair.right == 8
        && ft.count == 5 && ft.bounded_next == 1 && ft.pair.left == 1 && ft.pair.right == 2
        && ff.count == 0 && ff.bounded_next == 1 && ff.pair.left == 1 && ff.pair.right == 2
        && cell == 9;
    transition ok {
        true -> done(),
        false -> failed(),
    }
    machine done() {}
    machine failed() crashes Trap { crash Trap; }
}
"#;
    program::assert_silent_return(source);

    // Negative twin 1: assigning to an immutable `let` binding inside a match block fails closed.
    let immutable_scalar = source.replacen("mutable count: u64 = 0;", "let count: u64 = 0;", 1);
    let (output, report) = invoke(&immutable_scalar, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("writing to an immutable owned binding requires `mutable`"),
        "immutable scalar write in match block must be refused: {report}"
    );

    // Negative twin 2: assigning to a borrowed reference binding without `$` fails closed.
    let bare_ref_write = source.replacen("$slot = 9;", "slot = backup;", 1);
    let (output, report) = invoke(&bare_ref_write, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("this reference binding is immutable"),
        "bare reference binding assignment without `$` must be refused: {report}"
    );
}
