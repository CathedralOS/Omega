//! Focused positive and negative twin tests for canonical scalar range
//! contracts (`wiki/spec/language/domains.md#declaration-and-membership`) and
//! proof-gated scalar representation views (`wiki/spec/layouts/recasts.md`).

#[path = "../support/source_handoff.rs"]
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
crashes? Trap value == false
{
    transition value == false { true -> bad(), false -> (value) }
    machine bad() -> bool crashes Trap { crash Trap; }
}
public data Byte requires value >= 0 && value <= 1 { value: u8; }
public machine read_flag(byte: @Byte) -> bool
requires byte.value == 1
{
    let view: @bool = @byte.value as @bool;
    let observed: bool = $view;
    maybe_clear(observed)
}
machine main() crashes? Trap {
    let byte: Byte = Byte { value: 1 };
    let observed: bool = read_flag(@byte);
    transition observed == true { true -> done(), false -> bad() }
    machine done() {} machine bad() crashes Trap { crash Trap; }
}
"#;
    Program::of(positive).judged(|_| {}).accepted();

    // Negative twin 1: Byte's default domain still proves 0 <= value <= 1 for
    // the @bool view, but without byte.value == 1 the call to maybe_clear must
    // be rejected.
    let missing_entry_fact = r#"
machine maybe_clear(value: bool) -> bool
crashes? Trap value == false
{
    transition value == false { true -> bad(), false -> (value) }
    machine bad() -> bool crashes Trap { crash Trap; }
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
machine main() crashes? Trap {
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
    machine wrong() crashes Trap { crash Trap; }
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
machine main() crashes? Trap {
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
    machine wrong() crashes Trap { crash Trap; }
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
machine main() crashes? Trap {
    let mutable span: Interval = supply();
    span.hi = 3;
    let empty: Interval = Interval::Empty;
    transition consume(span) == 1 && consume(empty) == 0 {
        true -> done(),
        _ -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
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

#[test]
fn exclusive_scalar_and_boolean_representation_view_twins() {
    // Positive 1: mutable proof-gated `@mutable bool` view over a `u8` field
    // bounded to `{0, 1}` by its enclosing data `requires`, written directly
    // and mutated through a helper while preserving the default domain.
    let positive_mutable_bool = r#"
data Main
requires
    byte >= 0 && byte <= 1
{
    flag: bool;
    byte: u8;
}

machine flip(alias: @mutable bool) {
    $alias = !$alias;
}

machine mutate(main: @mutable Main) -> u8
ensures result <= 1
{
    let byte_alias: @mutable bool = @mutable main.byte as @mutable bool;
    $byte_alias = false;
    let after_clear: u8 = main.byte;
    flip(@mutable main.byte as @mutable bool);
    let after_flip: u8 = main.byte;
    after_clear + after_flip - after_clear
}

machine main() crashes? Trap {
    let mutable state: Main = Main { flag: true, byte: 1 };
    let byte_alias: @mutable bool = @mutable state.byte as @mutable bool;
    $byte_alias = false;
    transition state.byte == 0 {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    Program::of(positive_mutable_bool).judged(|_| {}).accepted();

    // Positive 2: total-to-total exclusive scalar recast (`@mutable u64 as @mutable i64`).
    let positive_total_scalar = r#"
machine clear_signed(bits: @mutable u64) {
    let signed: @mutable i64 = bits as @mutable i64;
    $signed = 0i64;
}
machine main() {
    let mutable bits: u64 = 7u64;
    clear_signed(@mutable bits);
}
"#;
    Program::of(positive_total_scalar).judged(|_| {}).accepted();

    // Negative twin 1: unproved `@mutable u8 as @mutable bool` rejects.
    let unproved_mutable_bool = r#"
data RawByte { value: u8; }
machine set_raw(raw: @mutable RawByte) {
    let alias: @mutable bool = @mutable raw.value as @mutable bool;
    $alias = false;
}
"#;
    assert_rejected(
        unproved_mutable_bool,
        "unproved @mutable u8 as @mutable bool view",
    );

    // Negative twin 2: `@mutable bool as @mutable u8` refuses because writing
    // arbitrary u8 bits cannot preserve bool validity.
    let unsafe_bool_as_byte = r#"
machine corrupt_flag(flag: @mutable bool) {
    let raw: @mutable u8 = flag as @mutable u8;
    $raw = 2u8;
}
"#;
    let verdict = Program::of(unsafe_bool_as_byte).judged(|_| {});
    let Verdict::Unserved(refusal) = verdict else {
        panic!(
            "expected Unserved refusal for writable @mutable bool as @mutable u8, got {verdict:?}"
        );
    };
    assert!(
        refusal
            .detail
            .contains("writable reference view cannot preserve the source's validity"),
        "expected writable source validity refusal, got {refusal:?}"
    );

    // Negative twin 3: writing `false` through `@mutable bool` violates a
    // stricter enclosing default domain (`byte == 1`).
    let violates_stricter_domain_write = r#"
data AlwaysOne requires byte == 1 { byte: u8; }
machine clear_one(owner: @mutable AlwaysOne) {
    let alias: @mutable bool = @mutable owner.byte as @mutable bool;
    $alias = false;
}
"#;
    assert_rejected(
        violates_stricter_domain_write,
        "mutable bool write violating stricter data domain",
    );

    // Negative twin 4: mutating through a helper without `ensures $alias == true`
    // violates a stricter enclosing default domain (`byte == 1`).
    let violates_stricter_domain_call = r#"
data AlwaysOne requires byte == 1 { byte: u8; }
machine flip(alias: @mutable bool) { $alias = !$alias; }
machine flip_one(owner: @mutable AlwaysOne) {
    flip(@mutable owner.byte as @mutable bool);
}
"#;
    assert_rejected(
        violates_stricter_domain_call,
        "mutable bool helper call violating stricter data domain",
    );

    // Negative twin 5: passing an unproved `@mutable u8 as @mutable bool`
    // directly to a helper call rejects because `0 <= value <= 1` is not proved.
    let unproved_mutable_bool_call = r#"
data RawByte { value: u8; }
machine flip(alias: @mutable bool) { $alias = !$alias; }
machine flip_raw(raw: @mutable RawByte) {
    flip(@mutable raw.value as @mutable bool);
}
"#;
    assert_rejected(
        unproved_mutable_bool_call,
        "unproved @mutable u8 as @mutable bool helper call",
    );
}

#[test]
fn scalar_field_loans_across_case_fields_nested_records_calls_and_joins() {
    // 1. Case-field scalar loan across a helper call: valid write preserves
    //    the guarded case bound; invalid write is rejected on loan return.
    let positive_case_loan = r#"
data Span
requires (self in Span::Empty) || ((self in Span::Range) && self.lo <= self.hi && self.hi <= 8)
{
    case Empty;
    case Range(lo: u64, hi: u64);
}
machine set_six(slot: @mutable u64)
ensures $slot == 6
{ $slot = 6; }
machine bump_hi() -> u64
ensures result <= 8
{
    let mutable span: Span = Span::Range { lo: 2, hi: 4 };
    set_six(@mutable span.hi);
    span.hi
}
"#;
    Program::of(positive_case_loan).judged(|_| {}).accepted();

    let negative_case_loan = r#"
data Span
requires (self in Span::Empty) || ((self in Span::Range) && self.lo <= self.hi && self.hi <= 8)
{
    case Empty;
    case Range(lo: u64, hi: u64);
}
machine set_nine(slot: @mutable u64)
ensures $slot == 9
{ $slot = 9; }
machine bump_hi() -> u64
{
    let mutable span: Span = Span::Range { lo: 2, hi: 4 };
    set_nine(@mutable span.hi);
    span.hi
}
"#;
    assert_rejected(
        negative_case_loan,
        "case-field scalar loan violating case upper bound on return",
    );

    // 2. Nested-record scalar-field loan through a mutable reference and call.
    let positive_nested_loan = r#"
data Inner requires level <= 10 { level: u64; }
data Outer { inner: Inner; }
machine set_five(slot: @mutable u64)
ensures $slot <= 10
{ $slot = 5; }
machine update_outer(outer: @mutable Outer) -> u64
ensures result <= 10
{
    set_five(@mutable outer.inner.level);
    outer.inner.level
}
"#;
    Program::of(positive_nested_loan).judged(|_| {}).accepted();

    let negative_nested_loan = r#"
data Inner requires level <= 10 { level: u64; }
data Outer { inner: Inner; }
machine set_twelve(slot: @mutable u64)
ensures $slot == 12
{ $slot = 12; }
machine update_outer(outer: @mutable Outer) -> u64
{
    set_twelve(@mutable outer.inner.level);
    outer.inner.level
}
"#;
    assert_rejected(
        negative_nested_loan,
        "nested-record scalar-field loan violating inner domain on return",
    );

    // 3. Joined scalar-field loan across a match join: valid write preserves
    //    both enclosing Meter domains; invalid write is rejected.
    let positive_joined_loan = r#"
data Meter requires level <= 10 { level: u64; }
machine update_either(flag: bool, left: @mutable Meter, right: @mutable Meter) -> u64
ensures result <= 10
{
    let chosen: @mutable u64 = match flag {
        true -> @mutable left.level,
        false -> @mutable right.level
    };
    $chosen = 4;
    $chosen
}
"#;
    Program::of(positive_joined_loan).judged(|_| {}).accepted();

    let negative_joined_loan = r#"
data Meter requires level <= 10 { level: u64; }
machine update_either(flag: bool, left: @mutable Meter, right: @mutable Meter) -> u64
{
    let chosen: @mutable u64 = match flag {
        true -> @mutable left.level,
        false -> @mutable right.level
    };
    $chosen = 11;
    $chosen
}
"#;
    assert_rejected(
        negative_joined_loan,
        "joined scalar-field loan violating enclosing Meter domain on return",
    );
}
