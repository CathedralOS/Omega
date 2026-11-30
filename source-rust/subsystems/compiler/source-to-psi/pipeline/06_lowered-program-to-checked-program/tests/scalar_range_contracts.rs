//! Focused positive and negative twin tests for canonical scalar range
//! contracts (`wiki/spec/language/domains.md#declaration-and-membership`) and
//! proof-gated scalar representation views (`wiki/spec/layouts/recasts.md`).

#[path = "support/source_handoff.rs"]
mod program;

use program::{Program, Verdict};

fn assert_rejected(source: &str, label: &str) {
    let verdict = Program::of(source).judged(|_| {});
    let Verdict::Rejected(_) = verdict else {
        panic!("expected rejection for {label}, got {verdict:?}");
    };
}

#[test]
fn proof_gated_boolean_view_positive_and_negative_twins() {
    // Positive: Byte's default domain proves 0 <= value <= 1 and read_flag's
    // requires proves byte.value == 1, discharging maybe_clear's crash guard.
    let positive = r#"
machine maybe_clear(value: bool) -> bool
crashes Trap value == false
{
    transition value == false { true -> bad(), false -> (value) }
    machine bad() -> bool { crash Trap; }
}
public data Byte requires value >= 0 && value <= 1 { value: u8; }
public machine read_flag(byte: @Byte) -> bool
requires byte.value == 1
{
    let view: @bool = @byte.value as @bool;
    let observed: bool = $view;
    maybe_clear(observed)
}
machine main() crashes Trap {
    let byte: Byte = Byte { value: 1 };
    let observed: bool = read_flag(@byte);
    transition observed == true { true -> done(), false -> bad() }
    machine done() {} machine bad() { crash Trap; }
}
"#;
    Program::of(positive).judged(|_| {}).accepted();

    // Negative twin 1: Byte's default domain still proves 0 <= value <= 1 for
    // the @bool view, but without byte.value == 1 the call to maybe_clear must
    // be rejected.
    let missing_entry_fact = r#"
machine maybe_clear(value: bool) -> bool
crashes Trap value == false
{
    transition value == false { true -> bad(), false -> (value) }
    machine bad() -> bool { crash Trap; }
}
public data Byte requires value >= 0 && value <= 1 { value: u8; }
public machine read_flag(byte: @Byte) -> bool
{
    let view: @bool = @byte.value as @bool;
    let observed: bool = $view;
    maybe_clear(observed)
}
"#;
    let verdict = Program::of(missing_entry_fact).judged(|_| {});
    let Verdict::Rejected(rejection) = verdict else {
        panic!("expected rejection for missing entry fact, got {verdict:?}");
    };
    assert!(
        rejection
            .unproved
            .iter()
            .any(|item| item.contains("CrashCoverage")),
        "expected CrashCoverage refusal, got {rejection:?}"
    );

    // Negative twin 2: an unconstrained u8 cannot be viewed as @bool because
    // 0 <= value <= 1 is not proved.
    let unproved_boolean_view = r#"
public data RawByte { value: u8; }
public machine read_raw(byte: @RawByte) -> bool
{
    let view: @bool = @byte.value as @bool;
    $view
}
"#;
    let verdict = Program::of(unproved_boolean_view).judged(|_| {});
    let Verdict::Rejected(rejection) = verdict else {
        panic!("expected rejection for unproved @u8 as @bool view, got {verdict:?}");
    };
    assert!(
        rejection.unproved.iter().any(|item| item.contains("Loan")),
        "expected Loan refusal for unproved boolean view, got {rejection:?}"
    );
}

#[test]
fn field_and_case_bounds_at_construction() {
    let positive_field = r#"
data Percent requires value >= 0 && value <= 100 { value: u8; }
machine make_percent(v: u8) -> Percent
requires v <= 100
{ Percent { value: v } }
"#;
    Program::of(positive_field).judged(|_| {}).accepted();

    let negative_field = r#"
data Percent requires value >= 0 && value <= 100 { value: u8; }
machine make_percent(v: u8) -> Percent
{ Percent { value: v } }
"#;
    assert_rejected(negative_field, "unproved field bound at construction");

    let positive_case = r#"
data Span
requires (self in Span::Empty) || ((self in Span::Range) && self.lo <= self.hi && self.hi <= 8)
{
    case Empty;
    case Range(lo: u64, hi: u64);
}
machine make_span(lo: u64, hi: u64) -> Span
requires lo <= hi && hi <= 8
{ Span::Range { lo: lo, hi: hi } }
"#;
    Program::of(positive_case).judged(|_| {}).accepted();

    let negative_case = r#"
data Span
requires (self in Span::Empty) || ((self in Span::Range) && self.lo <= self.hi && self.hi <= 8)
{
    case Empty;
    case Range(lo: u64, hi: u64);
}
machine make_span(lo: u64, hi: u64) -> Span
requires lo <= hi
{ Span::Range { lo: lo, hi: hi } }
"#;
    assert_rejected(negative_case, "unproved case bound at construction");
}

#[test]
fn field_bounds_on_writes_and_loan_return() {
    let positive_write = r#"
data Meter requires level <= 10 { level: u64; }
machine set_level(meter: @mutable Meter, next: u64)
requires next <= 10
{ meter.level = next; }
"#;
    Program::of(positive_write).judged(|_| {}).accepted();

    let negative_write = r#"
data Meter requires level <= 10 { level: u64; }
machine set_level(meter: @mutable Meter, next: u64)
{ meter.level = next; }
"#;
    assert_rejected(negative_write, "unproved field bound on write");

    let positive_loan_return = r#"
data Meter requires level <= 10 { level: u64; }
machine clamp_ref(slot: @mutable u64)
ensures $slot <= 10
{ $slot = 7; }
machine update(meter: @mutable Meter) -> u64
ensures result <= 10
{
    clamp_ref(@mutable meter.level);
    meter.level
}
"#;
    Program::of(positive_loan_return).judged(|_| {}).accepted();

    let negative_loan_return = r#"
data Meter requires level <= 10 { level: u64; }
machine bump_ref(slot: @mutable u64)
{ $slot = 11; }
machine update(meter: @mutable Meter) -> u64
{
    bump_ref(@mutable meter.level);
    meter.level
}
"#;
    assert_rejected(negative_loan_return, "unproved field bound on loan return");
}

#[test]
fn bounds_after_array_updates() {
    let positive_array_update = r#"
data Row [copy]
requires self.values[0] <= 16 && self.values[1] <= 16
{ values: [u64; 2]; }
machine set_first(row: @mutable Row, next: u64) -> u64
requires next <= 16
ensures result <= 16
{
    row.values[0] = next;
    row.values[0]
}
"#;
    Program::of(positive_array_update).judged(|_| {}).accepted();

    let negative_array_update = r#"
data Row [copy]
requires self.values[0] <= 16 && self.values[1] <= 16
{ values: [u64; 2]; }
machine set_first(row: @mutable Row, next: u64) -> u64
{
    row.values[0] = next;
    row.values[0]
}
"#;
    assert_rejected(negative_array_update, "unproved bound after array update");
}

#[test]
fn descriptor_range_exclusive_loan_over_sum_payload_array() {
    let positive = r#"
data Slot { case Absent; case Present(value: [i64; 4]); }
machine choose(counter: @mutable u64) -> bool
requires $counter == 0
{
    $counter = 1;
    true
}
machine main() crashes Trap {
    let mutable chosen: Slot = Slot::Present { value: [17, 0, 5, 6] };
    let mutable other: Slot = Slot::Present { value: [0, 0, 8, 9] };
    let mutable visits: u64 = 0;
    let selected: @mutable [i64] = match choose(@mutable visits) {
        true -> @mutable chosen.value[0..2],
        false -> @mutable other.value[2..4]
    };
    selected[0] = 41;
    let observed: i64 = selected[0];
    transition observed == 41 && visits == 1 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() { crash Trap; }
}
"#;
    Program::of(positive).judged(|_| {}).accepted();

    let negative = r#"
data Slot { case Absent; case Present(value: [i64; 4]); }
machine choose(counter: @mutable u64) -> bool
requires $counter == 0
{
    $counter = 1;
    true
}
machine main() crashes Trap {
    let mutable chosen: Slot = Slot::Present { value: [17, 0, 5, 6] };
    let mutable other: Slot = Slot::Present { value: [0, 0, 8, 9] };
    let mutable visits: u64 = 0;
    let selected: @mutable [i64] = match choose(@mutable visits) {
        true -> @mutable chosen.value[0..2],
        false -> @mutable other.value[2..4]
    };
    chosen = Slot::Present { value: [7, 0, 7, 0] };
    selected[0] = 41;
    let observed: i64 = selected[0];
    transition observed == 41 && visits == 1 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() { crash Trap; }
}
"#;
    assert_rejected(negative, "use of sum while mutable range loan is live");
}

#[test]
fn runtime_indexed_fixed_array_default_domain_twins() {
    let positive = r#"
public data Tallies [copy]
requires self.values[0] >= 0 && self.values[0] <= 16,
    self.values[1] >= 0 && self.values[1] <= 16,
    self.values[2] >= 0 && self.values[2] <= 16,
    self.values[3] >= 0 && self.values[3] <= 16
{ values: [i32; 4]; }

public machine observe(tallies: @Tallies, index: u64) -> i32
requires index < 4
ensures result >= 0 && result <= 16
{ tallies.values[index] }
"#;
    Program::of(positive).judged(|_| {}).accepted();

    let negative = r#"
public data Tallies [copy]
requires self.values[0] >= 0 && self.values[0] <= 16,
    self.values[1] >= 0 && self.values[1] <= 16,
    self.values[2] >= 0,
    self.values[3] >= 0 && self.values[3] <= 16
{ values: [i32; 4]; }

public machine observe(tallies: @Tallies, index: u64) -> i32
requires index < 4
ensures result >= 0 && result <= 16
{ tallies.values[index] }
"#;
    assert_rejected(
        negative,
        "runtime-indexed read when element 2 omits upper bound",
    );
}

#[test]
fn default_domain_sum_payload_write_and_call_result_twins() {
    let positive_call_result = r#"
data Interval [copy]
    requires (self in Interval::Empty)
       || ((self in Interval::Range) && self.lo <= self.hi && self.hi <= 4)
{
    case Empty;
    case Range(lo: u64, hi: u64);
}
machine consume(span: Interval) -> u64 {
    match span {
        Interval::Range { hi, .. } -> 4 - hi,
        Interval::Empty -> 0
    }
}
machine supply() -> Interval { Interval::Range { lo: 1, hi: 2 } }
machine main() crashes Trap {
    let mutable span: Interval = supply();
    span.hi = 3;
    let empty: Interval = Interval::Empty;
    transition consume(span) == 1 && consume(empty) == 0 {
        true -> done(),
        _ -> bad()
    }
    machine done() {}
    machine bad() { crash Trap; }
}
"#;
    Program::of(positive_call_result)
        .judged(|elab| {
            elab.local_results = elab.module.machines.iter().map(|m| m.id).collect();
        })
        .accepted();

    let negative_call_result = positive_call_result.replace("span.hi = 3;", "span.hi = 9;");
    let verdict = Program::of(&negative_call_result).judged(|elab| {
        elab.local_results = elab.module.machines.iter().map(|m| m.id).collect();
    });
    let Verdict::Rejected(rejection) = verdict else {
        panic!(
            "expected rejection for sum payload write violating default domain, got {verdict:?}"
        );
    };
    assert!(
        rejection
            .unproved
            .iter()
            .any(|item| item.contains("DataDomain")),
        "expected DataDomain refusal, got {rejection:?}"
    );
    assert!(
        rejection.unestablished.is_empty(),
        "expected selected case to be proved from local call summary, got {rejection:?}"
    );
}
