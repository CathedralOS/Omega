// Local match blocks preserve bounded writes, scoped locals and loans across joins. Terminal transitions delegate branch-local work to successors.

use super::program::{self, invoke, project};

fn pattern_fixture(tier: &str, case_name: &str) -> String {
    let path = project::fixture_directory(&format!("patterns/{tier}/{case_name}/main.omg"));
    std::fs::read_to_string(path).unwrap()
}

fn assert_check_refused(source: &str, expected_fragments: &[&str], context: &str) {
    let (output, report) = invoke(source, &["--check"]);
    assert!(!output.status.success(), "{context}: {report}");
    for fragment in expected_fragments {
        assert!(
            report.contains(fragment),
            "{context}: missing `{fragment}`:\n{report}"
        );
    }
}

/// The twin `case_name` is the run program with `before` replaced by `after`, and
/// `--check` refuses it with each `expected` line: the diagnostic, then where it points.
fn assert_fixture_twin_refused(case_name: &str, before: &str, after: &str, expected: &[&str]) {
    let positive_source = pattern_fixture("run", "block_arms");
    assert_eq!(
        positive_source.matches(before).count(),
        1,
        "{case_name}: the change has one site"
    );
    let negative_source = pattern_fixture("fail", case_name);
    assert_eq!(
        positive_source.replace(before, after),
        negative_source,
        "{case_name}"
    );
    assert_check_refused(&negative_source, expected, case_name);
}

// Regression guard: the parser used to refuse `{` as "expected expression" in arm
// position (`patterns.md`, `expressions.md`, `state_contracts.md`).
#[test]
fn block_arms_run_natively_and_in_psi() {
    program::assert_silent_return(&pattern_fixture("run", "block_arms"));
}

#[test]
fn a_block_local_is_not_visible_after_its_block() {
    assert_fixture_twin_refused(
        "block_local_after_block",
        "inner + 1 }, _ -> 3 };\n    port\n",
        "inner + 1 }, _ -> 3 };\n    inner\n",
        &[
            "this expression has no visible value declaration in its source scope",
            "main.omg:23:5",
        ],
    );
}

#[test]
fn a_block_value_must_have_the_type_of_its_sibling_arms() {
    assert_fixture_twin_refused(
        "block_tail_type",
        "{ let port: u32 = 1; port }, _ -> 2, }",
        "{ let port: u32 = 1; true }, _ -> 2, }",
        &[
            "this value has scalar carrier `bool` but the match's common result type requires `u32`",
            "main.omg:9:62",
        ],
    );
}

#[test]
fn a_write_while_a_block_locals_loan_is_live_is_refused() {
    assert_fixture_twin_refused(
        "block_loan_write",
        "{ let view: @Counter = @counter; read(view) }, _ -> 0 };\n    counter.value = 9;\n",
        "{ let view: @Counter = @counter; counter.value = 9; read(view) }, _ -> 0 };\n",
        &[
            "storage is changed while a conflicting reference remains live (conflicting loans)",
            "main.omg:40:80",
        ],
    );
}

#[test]
fn selected_block_writes_survive_the_join() {
    let source = pattern_fixture("run", "block_assignment");
    program::assert_silent_return(&source);
    assert_check_refused(
        &source.replacen("mutable other:", "let other:", 1),
        &[
            "writing to an immutable owned binding requires `mutable`",
            "main.omg:7:35",
        ],
        "immutable block write",
    );
}

#[test]
fn a_read_after_distinct_bounded_writes_preserves_their_common_range() {
    let source = pattern_fixture("run", "block_storage_bounds");
    program::assert_silent_return(&source);
    for (before, after, location) in [
        (
            "total: u32 = 4;",
            "total: u32 = 4294967295;",
            "main.omg:9:11",
        ),
        (
            "    total + 1",
            "    total = 4294967295; total + 1",
            "main.omg:9:31",
        ),
        (
            "stock.value = 7;",
            "stock.value = 4294967295;",
            "main.omg:15:7",
        ),
        ("count = 8;", "count = 4294967295;", "main.omg:36:11"),
        (
            "cell.value = 5;",
            "cell.value = 4294967295;",
            "main.omg:48:7",
        ),
        ("stored = 10;", "stored = 4294967295;", "main.omg:76:28"),
    ] {
        assert_eq!(source.matches(before).count(), 1, "{before}");
        assert_check_refused(
            &source.replace(before, after),
            &["may overflow `u32`", location],
            before,
        );
    }
    assert_check_refused(
        &source.replace("}, copied)", "}, ticket.slot)"),
        &[
            "owned storage is used after its value was transferred or consumed",
            "main.omg:27:15",
        ],
        "moved ticket slot",
    );
}

#[test]
fn block_arm_crash_and_transition_run_natively_and_in_psi() {
    let source = pattern_fixture("run", "block_crash_transition");
    program::assert_silent_return(&source);
    for (case_label, before, after, expected_fragments) in [
        // Negative twin 1: uncovered `crash Trap;` in a block-valued arm.
        (
            "uncovered crash",
            "crashes? Trap code == 0",
            "",
            &["uncovered Trap crash"][..],
        ),
        // Negative twin 2: mismatched crash guard on a block-valued arm.
        (
            "mismatched guard",
            "crashes? Trap code == 0",
            "crashes? Trap code == 1",
            &["uncovered Trap crash"][..],
        ),
        // Negative twin 3: the selected successor returns the wrong type.
        (
            "wrong return type",
            "0 -> 41,",
            "0 -> true,",
            &["bool", "u32"][..],
        ),
        // Negative twin 4: trailing expression after `crash Trap;` inside a block-valued arm.
        (
            "trailing expression",
            "crash Trap; }",
            "crash Trap; 5 }",
            &["statement after an unconditional arm"][..],
        ),
        // Negative twin 5: `asm` remains refused inside a block-valued arm.
        (
            "asm in block arm",
            "let made: Counter = Counter { value: 3 }; crash Trap;",
            "asm { nop; }; crash Trap;",
            &["a block value holds"][..],
        ),
    ] {
        assert_check_refused(
            &source.replacen(before, after, 1),
            expected_fragments,
            case_label,
        );
    }
}

#[test]
fn outer_mutable_scalar_and_record_block_writes_survive_join_and_refuse_immutable() {
    let source = r#"
data Pair [copy] { left: u64; right: u64; }
data Summary [copy] { count: u64; pair: Pair; bounded_next: u64; }

machine update_outer(first: bool8, second: bool8) -> Summary {
    mutable count: u64 = 0;
    mutable pair: Pair = Pair { left: 1, right: 2 };
    match first {
        true -> { count = count + 1; pair = Pair { left: 7, right: 8 }; },
        false -> {}
    };
    let bounded_next: u64 = count + 1;
    match second {
        true -> {
            let step: u64 = 2;
            match first {
                true -> { count = bounded_next + step; },
                false -> { count = bounded_next + 4; }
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
    let ok: bool8 = tt.count == 4 && tt.bounded_next == 2 && tt.pair.left == 7 && tt.pair.right == 8
        && tf.count == 1 && tf.bounded_next == 2 && tf.pair.left == 7 && tf.pair.right == 8
        && ft.count == 5 && ft.bounded_next == 1 && ft.pair.left == 1 && ft.pair.right == 2
        && ff.count == 0 && ff.bounded_next == 1 && ff.pair.left == 1 && ff.pair.right == 2
        && cell == 9;
    transition ok { true -> done(), false -> failed() }
    machine done() {}
    machine failed() crashes Trap { crash Trap; }
}
"#;
    program::assert_silent_return(source);
    assert_check_refused(
        &source.replacen("mutable count: u64 = 0;", "let count: u64 = 0;", 1),
        &["writing to an immutable owned binding requires `mutable`"],
        "immutable scalar write in match block",
    );
    assert_check_refused(
        &source.replacen("$slot = 9;", "slot = backup;", 1),
        &["this reference binding is immutable"],
        "bare reference binding assignment without `$`",
    );
}

#[test]
fn forwarding_a_local_owned_result_preserves_the_chosen_payload() {
    program::assert_silent_return(
        r#"
data Buffer [linear] { length: u64; }
data Outcome { case Ok(buffer: Buffer); case Failed(buffer: Buffer); }

machine append(source: Buffer, valid: bool8) -> Outcome {
    mutable buffer: Buffer = move source;
    let result: Outcome = match valid {
        true -> { buffer.length = 1; Outcome::Ok { buffer: move buffer } },
        false -> Outcome::Failed { buffer: move buffer }
    };
    result
}

machine inspect(valid: bool8) -> u64 {
    let result: Outcome = append(Buffer { length: 7 }, valid);
    let count: u64 = match move result {
        Outcome::Ok { buffer } -> { let { length } = move buffer; match valid { true -> length, false -> 0 } },
        Outcome::Failed { buffer } -> { let { length } = move buffer; match valid { true -> 0, false -> length } }
    };
    count
}

machine main() crashes? Trap {
    let valid: bool8 = inspect(true) == 1 && inspect(false) == 7;
    transition valid { true -> {}, false -> { crash Trap; } }
}
"#,
    );
}
