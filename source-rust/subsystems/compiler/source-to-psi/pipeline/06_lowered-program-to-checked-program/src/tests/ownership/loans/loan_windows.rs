//! A call that writes a field through a `@mutable` loan changes the record that
//! holds the field, so it opens an invariant window on that record as a
//! field store does (dependent_values.md, "Invariant windows"). `bump` knows
//! only a `u32`; nothing in it keeps `Span`'s `low <= high`. The checker
//! used to owe nothing for such a call, so `width(s)` after `bump(@mutable
//! s.low)` was accepted and `s.high - s.low` underflowed at run time.

use crate::tests::stored_references::run;

/// `entry` lends `s.<lent>` to `bump`, which stores 99 there, runs
/// `restore`, then passes `s` whole to `width`. The entry traps unless
/// `width` returned 4.
fn span(lent: &str, restore: &str) -> String {
    format!(
        r#"
data Span requires self.low <= self.high {{ low: u32; high: u32; spare: u32; }}
machine bump(value: @mutable u32) {{ value = 99; }}
machine width(s: Span) -> u32 {{ s.high - s.low }}
machine entry() crashes? Trap {{
    let mutable s: Span = Span {{ low: 1, high: 5, spare: 0 }};
    bump(@mutable s.{lent});
    {restore}
    transition width(s) == 4 {{ true -> ok(), false -> bad() }}
    machine ok() {{ }}
    machine bad() crashes Trap {{ crash Trap; }}
}}
"#
    )
}

const COMPLETE: Result<terminal_interpreter::TerminalExecutionStatus, String> =
    Ok(terminal_interpreter::TerminalExecutionStatus::Complete(
        terminal_interpreter::TerminalExecutionResult::Unit,
    ));

#[test]
fn a_store_after_the_call_restores_the_window_the_loan_opened() {
    assert_eq!(run(&span("low", "s.low = 1;")), COMPLETE);
}

#[test]
fn a_record_passed_on_while_its_lent_field_breaks_the_domain_is_refused() {
    let refused = run(&span("low", "")).unwrap_err();
    assert!(
        refused.contains("DataDomain") && refused.contains("clause: 0"),
        "{refused}"
    );
}

#[test]
fn lending_a_field_the_domain_does_not_read_keeps_it() {
    assert_eq!(run(&span("spare", "")), COMPLETE);
}

#[test]
fn disjoint_mutable_windows_accept_nonoverlapping_and_refuse_overlapping() {
    let program = |split: u64| {
        format!(
            r#"
machine exercise(items: @mutable [i32]) -> bool
requires items.length == 4
{{
    let split: u64 = {split};
    let a: @mutable [i32] = @mutable items[0..2];
    let b: @mutable [i32] = @mutable items[split..4];
    a[0] = 11;
    b[1] = 41;
    a[0] == 11 && b[1] == 41
}}
machine entry() crashes? Trap {{
    let mutable entries: [i32; 4] = [10, 20, 30, 40];
    let written: bool = exercise(@mutable entries[..]);
    transition written && entries[0] == 11 && entries[1] == 20
        && entries[2] == 30 && entries[3] == 41 {{ true -> done(), false -> wrong() }}
    machine done() {{}}
    machine wrong() crashes Trap {{ crash Trap; }}
}}
"#
        )
    };
    assert_eq!(run(&program(2)), COMPLETE);
    let refused = run(&program(1)).unwrap_err();
    assert!(refused.contains("TwiceExclusive"), "{refused}");

    let literal_reborrow = r#"
data Holder { entries: [i32; 4]; }
machine exercise(holder: @mutable Holder) crashes? Trap {
    holder.entries = [10, 20, 30, 40];
    let items: @mutable [i32] = @mutable holder.entries[..];
    let a: @mutable [i32] = @mutable items[0..2];
    let b: @mutable [i32] = @mutable items[2..4];
    a[0] = 11;
    b[1] = 41;
    transition a.length == 2 && b.length == 2 && holder.entries[0] == 11 && holder.entries[3] == 41 {
        true -> ok(),
        _ -> bad()
    }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
machine entry() crashes? Trap {
    let mutable holder: Holder;
    exercise(@mutable holder);
}
"#;
    assert_eq!(run(literal_reborrow), COMPLETE);
}
