//! Maximum-pain pattern-matching, exhaustiveness, guard, and affine-move torture suite.
//!
//! Every positive case verifies:
//! - Psi interpretation (`omega run`) returns cleanly,
//! - Native compilation with `--every-validator` (`omega build --every-validator`) passes every
//!   applicable stage validator and executes cleanly, and
//! - Native stdout/stderr/termination agree identically with Psi.
//!
//! Every negative twin verifies:
//! - `omega --check` rejects the program cleanly with exit code 1,
//! - zero ICEs/panics/backtraces occur, and
//! - the diagnostic matches the violated pattern, exhaustiveness, or ownership rule.

#[allow(dead_code)]
#[path = "../../support/observations.rs"]
mod observations;

use observations::project;
use std::process::Command;

fn assert_native_matches_psi_with_every_validator(case: &str, source: &str) {
    let psi_scratch = project::stage(case, &[("main.omg", source)]);
    let (psi_output, psi_report) = observations::run(&psi_scratch, &["run"], &["main.omg"]);
    assert!(
        psi_output.status.success(),
        "{case}: Psi run failed:\n{psi_report}"
    );
    let psi_stdout = psi_output.stdout;
    let psi_stderr = psi_output.stderr;
    assert!(
        psi_stdout.is_empty() && psi_stderr.is_empty(),
        "{case}: unexpected Psi output:\n{psi_report}"
    );

    let native_scratch = project::stage(case, &[("main.omg", source)]);
    let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
    command
        .args(["build", "--every-validator", "main.omg"])
        .current_dir(native_scratch.path());
    let built = project::build_and_run_command(&mut command);
    assert!(
        built.compiler.status.success(),
        "{case}: native build --every-validator failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&built.compiler.stdout),
        String::from_utf8_lossy(&built.compiler.stderr),
    );
    let native = built
        .execution
        .expect("built executable must run after successful build");
    assert!(
        native.status.success(),
        "{case}: native execution failed with status {:?}:\nstdout: {}\nstderr: {}",
        native.status,
        String::from_utf8_lossy(&native.stdout),
        String::from_utf8_lossy(&native.stderr),
    );
    assert_eq!(
        native.stdout, psi_stdout,
        "{case}: native stdout differed from Psi stdout"
    );
    assert_eq!(
        native.stderr, psi_stderr,
        "{case}: native stderr differed from Psi stderr"
    );
}

fn assert_soundly_rejected_no_ice(case: &str, source: &str, expected_any: &[&str]) {
    let scratch = project::stage(case, &[("main.omg", source)]);
    let (output, report) = observations::run(&scratch, &["--check"], &["main.omg"]);
    assert!(
        !output.status.success(),
        "{case}: expected rejection, but `--check` succeeded:\n{report}"
    );
    assert_eq!(
        output.status.code(),
        Some(1),
        "{case}: expected clean exit code 1 (not crash/panic), got {:?}:\n{report}",
        output.status.code()
    );
    for forbidden in [
        "panicked at",
        "internal compiler error",
        "ICE",
        "thread '",
        "stack backtrace",
        "side-table lowering refused",
        "ForeignIdentity",
    ] {
        assert!(
            !report.contains(forbidden),
            "{case}: compiler ICE/panic detected (`{forbidden}`):\n{report}"
        );
    }
    assert!(
        !report.contains("Psi exit"),
        "{case}: refused program must not execute:\n{report}"
    );
    assert!(
        expected_any.iter().any(|needle| report.contains(needle)),
        "{case}: expected one of {expected_any:?} in diagnostic:\n{report}"
    );
}

#[test]
fn scalar_binding_precedes_later_literal_and_wildcard() {
    const SOURCE: &str = r#"
machine choose(value: u8) -> u8 {
    transition value {
        0 -> 5,
        captured -> captured,
        1 -> 9,
        _ -> 0,
    }
}

machine main() crashes? Trap {
    match choose(0) == 5 && choose(1) == 1 && choose(71) == 71 {
        true -> {},
        false -> { crash Trap; },
    };
}
"#;
    assert_native_matches_psi_with_every_validator("first-scalar-binding", SOURCE);
}

#[test]
fn positive_deep_nested_sum_record_sum_four_levels() {
    const SOURCE: &str = r#"
data LeafTag [copy] {
    case Zero;
    case Scalar(val: u64);
    case Pair(lo: u32, hi: u32);
}

data LeafRecord [copy] {
    weight: u16;
    active: bool8;
    tag: LeafTag;
}

data MidSum [copy] {
    case Empty;
    case Direct(code: u32);
    case Leaf(record: LeafRecord);
}

data OuterRecord [copy] {
    channel: u8;
    seq: u32;
    body: MidSum;
}

data Envelope [copy] {
    case Ping(nonce: u64);
    case Packet(outer: OuterRecord);
    case Shutdown;
}

machine score_leaf_tag(tag: LeafTag, weight: u16, active: bool8) -> u64 {
    transition (active, tag) {
        (false, _) -> 1u64,
        (true, LeafTag::Zero) -> 3u64,
        (true, LeafTag::Scalar { val }) if val > 100u64 -> val +% 10u64,
        (true, LeafTag::Scalar { val }) -> val +% 2u64,
        (true, LeafTag::Pair { lo, hi }) if lo == hi -> 77u64,
        (true, LeafTag::Pair { lo, hi }) -> (lo as u64) *% 5u64 +% (hi as u64) +% (weight as u64),
    }
}

machine score_envelope(envelope: Envelope) -> u64 {
    transition envelope {
        Envelope::Shutdown -> done(9u64),
        Envelope::Ping { nonce } if nonce == 0u64 -> done(11u64),
        Envelope::Ping { nonce } -> done(nonce *% 3u64),
        Envelope::Packet { outer } -> inspect_outer(outer),
    }
    machine inspect_outer(outer: OuterRecord) -> u64 {
        let OuterRecord { channel, seq, body } = outer;
        let base: u64 = (channel as u64) *% 100u64 +% (seq as u64);
        let outcome: u64 = match body {
            MidSum::Empty -> base +% 1u64,
            MidSum::Direct { code } if code == 42u32 -> base +% 420u64,
            MidSum::Direct { code } -> base +% (code as u64),
            MidSum::Leaf { record } -> {
                let LeafRecord { weight, active, tag } = record;
                base +% score_leaf_tag(tag, weight, active)
            },
        };
        outcome
    }
    machine done(result: u64) -> u64 { result }
}

machine main() crashes? Trap {
    let e0: Envelope = Envelope::Shutdown;
    let e1: Envelope = Envelope::Ping { nonce: 0u64 };
    let e2: Envelope = Envelope::Ping { nonce: 7u64 };
    let e3: Envelope = Envelope::Packet {
        outer: OuterRecord { channel: 1u8, seq: 2u32, body: MidSum::Empty },
    };
    let e4: Envelope = Envelope::Packet {
        outer: OuterRecord { channel: 2u8, seq: 3u32, body: MidSum::Direct { code: 42u32 } },
    };
    let e5: Envelope = Envelope::Packet {
        outer: OuterRecord { channel: 2u8, seq: 4u32, body: MidSum::Direct { code: 5u32 } },
    };
    let e6: Envelope = Envelope::Packet {
        outer: OuterRecord {
            channel: 3u8,
            seq: 1u32,
            body: MidSum::Leaf {
                record: LeafRecord { weight: 4u16, active: false, tag: LeafTag::Scalar { val: 999u64 } },
            },
        },
    };
    let e7: Envelope = Envelope::Packet {
        outer: OuterRecord {
            channel: 3u8,
            seq: 2u32,
            body: MidSum::Leaf {
                record: LeafRecord { weight: 4u16, active: true, tag: LeafTag::Zero },
            },
        },
    };
    let e8: Envelope = Envelope::Packet {
        outer: OuterRecord {
            channel: 3u8,
            seq: 3u32,
            body: MidSum::Leaf {
                record: LeafRecord { weight: 4u16, active: true, tag: LeafTag::Scalar { val: 150u64 } },
            },
        },
    };
    let e9: Envelope = Envelope::Packet {
        outer: OuterRecord {
            channel: 3u8,
            seq: 4u32,
            body: MidSum::Leaf {
                record: LeafRecord { weight: 4u16, active: true, tag: LeafTag::Scalar { val: 50u64 } },
            },
        },
    };
    let e10: Envelope = Envelope::Packet {
        outer: OuterRecord {
            channel: 3u8,
            seq: 5u32,
            body: MidSum::Leaf {
                record: LeafRecord { weight: 4u16, active: true, tag: LeafTag::Pair { lo: 6u32, hi: 6u32 } },
            },
        },
    };
    let e11: Envelope = Envelope::Packet {
        outer: OuterRecord {
            channel: 3u8,
            seq: 6u32,
            body: MidSum::Leaf {
                record: LeafRecord { weight: 4u16, active: true, tag: LeafTag::Pair { lo: 3u32, hi: 8u32 } },
            },
        },
    };

    let ok: bool8 =
        score_envelope(e0) == 9u64
        && score_envelope(e1) == 11u64
        && score_envelope(e2) == 21u64
        && score_envelope(e3) == 103u64
        && score_envelope(e4) == 623u64
        && score_envelope(e5) == 209u64
        && score_envelope(e6) == 302u64
        && score_envelope(e7) == 305u64
        && score_envelope(e8) == 463u64
        && score_envelope(e9) == 356u64
        && score_envelope(e10) == 382u64
        && score_envelope(e11) == 333u64;

    transition ok {
        true -> {},
        false -> { crash Trap; },
    }
}
"#;
    assert_native_matches_psi_with_every_validator("deep-nested-four-levels", SOURCE);
}

#[test]
fn positive_multi_field_record_patterns_all_forms() {
    const SOURCE: &str = r#"
data Kind [copy] {
    case Alpha;
    case Beta(n: u32);
}

data Frame [copy] {
    a: u8;
    b: u16;
    c: u32;
    d: u64;
    flag: bool8;
    kind: Kind;
}

machine classify_named(frame: @Frame) -> u64 {
    let outcome: u64 = match frame {
        Frame { a: 0u8, b: 0u16, .. } -> 10u64,
        Frame { a: 1u8, b as beta, c as _, d, flag: true, kind as _ } if beta > 5u16 -> d +% (beta as u64),
        Frame { a: 1u8, b as beta, .. } -> (beta as u64) *% 2u64,
        Frame { a, b, c, d, flag, kind } -> {
            let k: u64 = match kind {
                Kind::Alpha -> 1u64,
                Kind::Beta { n } -> n as u64,
            };
            let f: u64 = match flag { true -> 100u64, false -> 0u64 };
            (a as u64) +% (b as u64) +% (c as u64) +% d +% f +% k
        },
    };
    outcome
}

machine route_positional(frame: Frame) -> u64 {
    transition frame {
        (first, ..) if first == 9u8 -> hit(900u64),
        (_, second, ..) if second == 8u16 -> hit(800u64),
        (_, _, c, ..) if c == 7u32 -> hit(700u64),
        _ -> hit(0u64),
    }
    machine hit(value: u64) -> u64 { value }
}

machine classify_positional(frame: Frame) -> u64 {
    let (first, second, ..) = frame;
    let (_, _, third, fourth, fifth, sixth) = frame;
    let extra: u64 = route_positional(frame);
    let tail: u64 = match sixth {
        Kind::Alpha -> 1u64,
        Kind::Beta { n } -> n as u64,
    };
    let bonus: u64 = match fifth { true -> 50u64, false -> 0u64 };
    (first as u64) +% (second as u64) +% (third as u64) +% fourth +% bonus +% tail +% extra
}

machine main() crashes? Trap {
    let f0: Frame = Frame { a: 0u8, b: 0u16, c: 99u32, d: 99u64, flag: false, kind: Kind::Alpha };
    let f1: Frame = Frame { a: 1u8, b: 8u16, c: 3u32, d: 40u64, flag: true, kind: Kind::Beta { n: 5u32 } };
    let f2: Frame = Frame { a: 1u8, b: 3u16, c: 3u32, d: 40u64, flag: true, kind: Kind::Alpha };
    let f3: Frame = Frame { a: 2u8, b: 4u16, c: 7u32, d: 10u64, flag: false, kind: Kind::Beta { n: 6u32 } };
    let f4: Frame = Frame { a: 9u8, b: 1u16, c: 2u32, d: 3u64, flag: true, kind: Kind::Alpha };

    let ok: bool8 =
        classify_named(@f0) == 10u64
        && classify_named(@f1) == 48u64
        && classify_named(@f2) == 6u64
        && classify_named(@f3) == 29u64
        && classify_named(@f4) == 116u64
        && classify_positional(f1) == 907u64
        && classify_positional(f3) == 729u64
        && classify_positional(f4) == 966u64;

    transition ok {
        true -> {},
        false -> { crash Trap; },
    }
}
"#;
    assert_native_matches_psi_with_every_validator("multi-field-record-patterns", SOURCE);
}

#[test]
fn positive_wildcard_literal_guard_ordering_and_fallthrough() {
    const SOURCE: &str = r#"
data Event [copy] {
    case Click(x: u32, y: u32);
    case Key(code: u32, mods: u8);
    case Resize(w: u32, h: u32);
    case Close;
}

machine bump(counter: @mutable u32, pass: bool8) -> bool8 {
    $counter = $counter +% 1u32;
    pass
}

machine dispatch_event(event: @Event, checks: @mutable u32) -> u32 {
    let outcome: u32 = match event {
        Event::Close -> 1u32,
        Event::Key { code, mods } if code == 13u32 && bump(checks, mods == 1u8) -> 100u32,
        Event::Key { code, mods as _ } if bump(checks, code < 32u32) -> 200u32 +% code,
        Event::Key { code, mods } -> 300u32 +% code +% (mods as u32),
        Event::Click { x, y } if bump(checks, x == y) -> 400u32 +% x,
        Event::Click { x, y } -> 500u32 +% x +% y,
        Event::Resize { w, h } if w == 0u32 || h == 0u32 -> 600u32,
        _ -> 700u32,
    };
    outcome
}

machine bool_tuple_matrix(a: bool8, b: bool8, tag: u8) -> u32 {
    transition (a, b, tag) {
        (true, true, 0u8) -> 1u32,
        (true, true, _) -> 2u32,
        (true, false, x) if x > 10u8 -> 3u32,
        (true, false, _) -> 4u32,
        (false, true, _) -> 5u32,
        (false, false, _) -> 6u32,
    }
}

machine complementary_no_wildcard(left: u64, right: u64) -> u64 {
    transition {
        left == right -> 11u64,
        left != right -> 22u64,
    }
}

machine main() crashes? Trap {
    mutable checks: u32 = 0u32;
    let ev_close: Event = Event::Close;
    let ev_key_enter_mod: Event = Event::Key { code: 13u32, mods: 1u8 };
    let ev_key_enter_nomod: Event = Event::Key { code: 13u32, mods: 0u8 };
    let ev_key_plain: Event = Event::Key { code: 65u32, mods: 2u8 };
    let ev_click_diag: Event = Event::Click { x: 4u32, y: 4u32 };
    let ev_click_off: Event = Event::Click { x: 4u32, y: 9u32 };
    let ev_resize_zero: Event = Event::Resize { w: 0u32, h: 10u32 };
    let ev_resize_ok: Event = Event::Resize { w: 8u32, h: 6u32 };

    let r0: u32 = dispatch_event(@ev_close, @mutable checks);
    let c0: u32 = checks;
    let r1: u32 = dispatch_event(@ev_key_enter_mod, @mutable checks);
    let c1: u32 = checks;
    let r2: u32 = dispatch_event(@ev_key_enter_nomod, @mutable checks);
    let c2: u32 = checks;
    let r3: u32 = dispatch_event(@ev_key_plain, @mutable checks);
    let c3: u32 = checks;
    let r4: u32 = dispatch_event(@ev_click_diag, @mutable checks);
    let r5: u32 = dispatch_event(@ev_click_off, @mutable checks);
    let r6: u32 = dispatch_event(@ev_resize_zero, @mutable checks);
    let r7: u32 = dispatch_event(@ev_resize_ok, @mutable checks);

    let ok: bool8 =
        r0 == 1u32 && c0 == 0u32
        && r1 == 100u32 && c1 == 1u32
        && r2 == 213u32 && c2 == 3u32
        && r3 == 367u32 && c3 == 4u32
        && r4 == 404u32
        && r5 == 513u32
        && r6 == 600u32
        && r7 == 700u32
        && bool_tuple_matrix(true, true, 0u8) == 1u32
        && bool_tuple_matrix(true, true, 9u8) == 2u32
        && bool_tuple_matrix(true, false, 11u8) == 3u32
        && bool_tuple_matrix(true, false, 2u8) == 4u32
        && bool_tuple_matrix(false, true, 0u8) == 5u32
        && bool_tuple_matrix(false, false, 0u8) == 6u32
        && complementary_no_wildcard(5u64, 5u64) == 11u64
        && complementary_no_wildcard(5u64, 6u64) == 22u64;

    transition ok {
        true -> {},
        false -> { crash Trap; },
    }
}
"#;
    assert_native_matches_psi_with_every_validator("wildcard-literal-guard-ordering", SOURCE);
}

#[test]
fn positive_subjectless_transition_and_match_with_affine_moves() {
    const SOURCE: &str = r#"
data Ticket {
    code: u64;
    tier: u8;
}

data Verdict {
    accepted: bool8;
    score: u64;
}

machine consume_ticket(ticket: Ticket, multiplier: u64) -> Verdict {
    Verdict { accepted: true, score: ticket.code *% multiplier +% (ticket.tier as u64) }
}

machine route_subjectless(ready: bool8, limit: u64, ticket: Ticket) -> Verdict {
    transition {
        ready && ticket.code >= limit -> fast_path(ticket),
        ready -> standard_path(ticket),
        ticket.tier == 0u8 -> rejected_path(ticket),
        _ -> deferred_path(ticket),
    }
    machine fast_path(t: Ticket) -> Verdict { consume_ticket(t, 10u64) }
    machine standard_path(t: Ticket) -> Verdict { consume_ticket(t, 3u64) }
    machine rejected_path(t: Ticket) -> Verdict {
        let score: u64 = match {
            t.code == 0u64 -> 0u64,
            t.code > 5u64 -> 5u64,
            _ -> t.code,
        };
        Verdict { accepted: false, score: score }
    }
    machine deferred_path(t: Ticket) -> Verdict { consume_ticket(t, 1u64) }
}

machine route_complementary_subjectless(a: u64, b: u64) -> u64 {
    transition {
        a == b -> same(a),
        a != b -> diff(a, b),
    }
    machine same(v: u64) -> u64 { v *% 2u64 }
    machine diff(x: u64, y: u64) -> u64 { x +% y }
}

machine main() crashes? Trap {
    let v0: Verdict = route_subjectless(true, 10u64, Ticket { code: 12u64, tier: 2u8 });
    let v1: Verdict = route_subjectless(true, 10u64, Ticket { code: 4u64, tier: 1u8 });
    let v2: Verdict = route_subjectless(false, 10u64, Ticket { code: 9u64, tier: 0u8 });
    let v3: Verdict = route_subjectless(false, 10u64, Ticket { code: 7u64, tier: 3u8 });

    let ok: bool8 =
        v0.accepted && v0.score == 122u64
        && v1.accepted && v1.score == 13u64
        && !v2.accepted && v2.score == 5u64
        && v3.accepted && v3.score == 10u64
        && route_complementary_subjectless(6u64, 6u64) == 12u64
        && route_complementary_subjectless(6u64, 9u64) == 15u64;

    transition ok {
        true -> {},
        false -> { crash Trap; },
    }
}
"#;
    assert_native_matches_psi_with_every_validator("subjectless-transition-affine", SOURCE);
}

#[test]
fn positive_match_returning_aggregates_and_views() {
    const SOURCE: &str = r#"
data Item {
    id: u64;
    weight: u32;
}

data Wrapper {
    case Left(item: Item);
    case Right(tag: u32, item: Item);
}

data BufferHolder<'a> {
    case Primary(bytes: @'a[u8]);
    case Fallback(tag: u8, bytes: @'a[u8]);
}

machine build_aggregate(selector: u8, seed: u64) -> Wrapper {
    let outcome: Wrapper = match selector {
        0u8 -> Wrapper::Left { item: Item { id: seed, weight: 1u32 } },
        1u8 -> Wrapper::Right { tag: 9u32, item: Item { id: seed +% 10u64, weight: 2u32 } },
        _ -> match seed > 5u64 {
            true -> Wrapper::Left { item: Item { id: seed *% 2u64, weight: 3u32 } },
            false -> Wrapper::Right { tag: 4u32, item: Item { id: 99u64, weight: 4u32 } },
        },
    };
    outcome
}

machine select_item_view<'a>(flag: bool8, first: @'a Item, second: @'a Item) -> @'a Item {
    transition flag {
        true -> first,
        false -> second,
    }
}

machine select_nested_view<'a>(wrapper: @'a Wrapper) -> @'a Item {
    transition wrapper {
        Wrapper::Left { item } -> item,
        Wrapper::Right { tag as _, item } -> item,
    }
}

machine select_slice_view<'a>(holder: @'a BufferHolder<'a>, prefer_fallback: bool8) -> @'a[u8] {
    transition holder {
        BufferHolder::Primary { bytes } -> bytes,
        BufferHolder::Fallback { tag, bytes } if prefer_fallback && tag > 0u8 -> bytes,
        BufferHolder::Fallback { tag as _, bytes } -> bytes,
    }
}

machine main() crashes? Trap {
    let w0: Wrapper = build_aggregate(0u8, 5u64);
    let w1: Wrapper = build_aggregate(1u8, 5u64);
    let w2: Wrapper = build_aggregate(2u8, 8u64);
    let w3: Wrapper = build_aggregate(2u8, 2u64);

    let v0: @Item = select_nested_view(@w0);
    let v1: @Item = select_nested_view(@w1);
    let v2: @Item = select_nested_view(@w2);
    let v3: @Item = select_nested_view(@w3);
    let picked: @Item = select_item_view(false, v0, v1);

    let h0: BufferHolder = BufferHolder::Primary { bytes: "alpha" };
    let h1: BufferHolder = BufferHolder::Fallback { tag: 2u8, bytes: "omega-bytes" };
    let s0: @[u8] = select_slice_view(@h0, false);
    let s1: @[u8] = select_slice_view(@h1, true);

    let ok: bool8 =
        v0.id == 5u64 && v0.weight == 1u32
        && v1.id == 15u64 && v1.weight == 2u32
        && v2.id == 16u64 && v2.weight == 3u32
        && v3.id == 99u64 && v3.weight == 4u32
        && picked.id == 15u64
        && s0.length == 5u64
        && s1.length == 11u64;

    transition ok {
        true -> {},
        false -> { crash Trap; },
    }
}
"#;
    assert_native_matches_psi_with_every_validator("match-returning-aggregates-views", SOURCE);
}

#[test]
fn positive_affine_payload_moves_across_arms_and_nested_sums() {
    const SOURCE: &str = r#"
data Token {
    id: u64;
    weight: u32;
}

data Boxed {
    primary: Token;
    secondary: Token;
}

data Job {
    case Single(token: Token);
    case Pair(first: Token, second: Token);
    case Nested(boxed: Boxed);
    case Empty;
}

data Envelope {
    case Direct(priority: u8, job: Job);
    case Idle;
}

machine consume_token(token: Token) -> u64 {
    token.id *% 10u64 +% (token.weight as u64)
}

machine swap_boxed(boxed: Boxed) -> Boxed {
    let Boxed { primary, secondary } = boxed;
    Boxed { primary: secondary, secondary: primary }
}

machine process_job(job: Job, keep_first: bool8) -> Token {
    let outcome: Token = match job {
        Job::Single { token } -> token,
        Job::Pair { first, second as _ } if keep_first -> first,
        Job::Pair { first as _, second } -> second,
        Job::Nested { boxed } -> {
            let swapped: Boxed = swap_boxed(boxed);
            let Boxed { primary, secondary as _ } = swapped;
            primary
        },
        Job::Empty -> Token { id: 0u64, weight: 0u32 },
    };
    outcome
}

machine process_envelope(envelope: Envelope) -> u64 {
    let outcome: u64 = match envelope {
        Envelope::Idle -> finish(1u64),
        Envelope::Direct { priority, job } if priority >= 5u8 -> {
            let chosen: Token = process_job(job, true);
            finish(consume_token(chosen) +% (priority as u64))
        },
        Envelope::Direct { priority, job } -> {
            let chosen: Token = process_job(job, false);
            finish(consume_token(chosen) +% (priority as u64))
        },
    };
    outcome
    machine finish(v: u64) -> u64 { v }
}

machine main() crashes? Trap {
    let r0: u64 = process_envelope(Envelope::Idle);
    let r1: u64 = process_envelope(Envelope::Direct {
        priority: 7u8,
        job: Job::Single { token: Token { id: 3u64, weight: 4u32 } },
    });
    let r2: u64 = process_envelope(Envelope::Direct {
        priority: 6u8,
        job: Job::Pair {
            first: Token { id: 5u64, weight: 1u32 },
            second: Token { id: 9u64, weight: 2u32 },
        },
    });
    let r3: u64 = process_envelope(Envelope::Direct {
        priority: 2u8,
        job: Job::Pair {
            first: Token { id: 5u64, weight: 1u32 },
            second: Token { id: 9u64, weight: 2u32 },
        },
    });
    let r4: u64 = process_envelope(Envelope::Direct {
        priority: 8u8,
        job: Job::Nested {
            boxed: Boxed {
                primary: Token { id: 1u64, weight: 1u32 },
                secondary: Token { id: 4u64, weight: 3u32 },
            },
        },
    });
    let r5: u64 = process_envelope(Envelope::Direct {
        priority: 1u8,
        job: Job::Empty,
    });

    let ok: bool8 =
        r0 == 1u64
        && r1 == 41u64
        && r2 == 57u64
        && r3 == 94u64
        && r4 == 51u64
        && r5 == 1u64;

    transition ok {
        true -> {},
        false -> { crash Trap; },
    }
}
"#;
    assert_native_matches_psi_with_every_validator("affine-payload-moves-across-arms", SOURCE);
}

#[test]
fn positive_borrowed_tuple_field_dispatch_and_computed_subject_once() {
    const SOURCE: &str = r#"
data Payload {
    value: u64;
}

data Op {
    case Read(payload: Payload);
    case Write(slot: u32, payload: Payload);
    case Reset;
}

data Command {
    id: u64;
    op: Op;
}

machine inspect_borrowed(cmd: @Command) -> u64 {
    transition (cmd.id, cmd.op) {
        (0u64, _) -> 1u64,
        (_, Op::Reset) -> 2u64,
        (id, Op::Read { payload }) -> id +% payload.value,
        (id, Op::Write { slot, payload }) if slot > 10u32 -> id +% payload.value +% (slot as u64),
        (_, Op::Write { slot, payload }) -> payload.value *% (slot as u64),
    }
}

machine make_command(evals: @mutable u32, mode: u8) -> Command {
    $evals = $evals +% 1u32;
    transition mode {
        0u8 -> Command { id: 10u64, op: Op::Read { payload: Payload { value: 7u64 } } },
        1u8 -> Command { id: 20u64, op: Op::Write { slot: 12u32, payload: Payload { value: 3u64 } } },
        _ -> Command { id: 30u64, op: Op::Reset },
    }
}

machine main() crashes? Trap {
    let c0: Command = Command { id: 0u64, op: Op::Read { payload: Payload { value: 99u64 } } };
    let c1: Command = Command { id: 10u64, op: Op::Read { payload: Payload { value: 7u64 } } };
    let c2: Command = Command { id: 20u64, op: Op::Write { slot: 12u32, payload: Payload { value: 3u64 } } };
    let c3: Command = Command { id: 20u64, op: Op::Write { slot: 4u32, payload: Payload { value: 5u64 } } };
    let c4: Command = Command { id: 30u64, op: Op::Reset };

    mutable evals: u32 = 0u32;
    let once_val: u64 = match make_command(@mutable evals, 1u8) {
        Command { id: 99u64, .. } -> 0u64,
        Command { id, op } -> match op {
            Op::Write { slot, payload } -> id +% (slot as u64) +% payload.value,
            Op::Read { payload } -> payload.value,
            Op::Reset -> 1u64,
        },
    };

    let ok: bool8 =
        inspect_borrowed(@c0) == 1u64
        && inspect_borrowed(@c1) == 17u64
        && inspect_borrowed(@c2) == 35u64
        && inspect_borrowed(@c3) == 20u64
        && inspect_borrowed(@c4) == 2u64
        && once_val == 35u64
        && evals == 1u32;

    transition ok {
        true -> {},
        false -> { crash Trap; },
    }
}
"#;
    assert_native_matches_psi_with_every_validator("borrowed-tuple-and-computed-once", SOURCE);
}

#[test]
fn negative_missing_variant_match_and_transition() {
    const MATCH_MISSING: &str = r#"
data Tri [copy] {
    case A;
    case B(v: u64);
    case C;
}
machine pick(t: Tri) -> u64 {
    transition t {
        Tri::A -> 1u64,
        Tri::B { v } -> v,
    }
}
machine main() { let _: u64 = pick(Tri::A); }
"#;
    assert_soundly_rejected_no_ice(
        "neg-missing-variant-match",
        MATCH_MISSING,
        &["not exhaustive", "cannot prove", "missing", "uncovered"],
    );

    const TRANSITION_MISSING: &str = r#"
data Tri [copy] {
    case A;
    case B(v: u64);
    case C;
}
machine pick(t: Tri) -> u64 {
    transition t {
        Tri::A -> done(1u64),
        Tri::C -> done(3u64),
    }
    machine done(v: u64) -> u64 { v }
}
machine main() { let _: u64 = pick(Tri::A); }
"#;
    assert_soundly_rejected_no_ice(
        "neg-missing-variant-transition",
        TRANSITION_MISSING,
        &["not exhaustive", "cannot prove", "missing", "uncovered"],
    );

    const MATRIX_MISSING: &str = r#"
data Bit [copy] {
    case Zero;
    case One;
}
machine pair(a: Bit, b: Bit) -> u64 {
    transition (a, b) {
        (Bit::Zero, Bit::Zero) -> done(0u64),
        (Bit::Zero, Bit::One) -> done(1u64),
        (Bit::One, Bit::One) -> done(3u64),
    }
    machine done(v: u64) -> u64 { v }
}
machine main() { let _: u64 = pair(Bit::Zero, Bit::Zero); }
"#;
    assert_soundly_rejected_no_ice(
        "neg-missing-variant-tuple-matrix",
        MATRIX_MISSING,
        &["not exhaustive", "cannot prove", "missing", "uncovered"],
    );
}

#[test]
fn negative_missing_guard_fallback_all_forms() {
    const SUM_GUARD_NO_FALLBACK: &str = r#"
data Reply [copy] {
    case Busy;
    case Ready(code: u8);
}
machine pick(reply: Reply) -> u8 {
    transition reply {
        Reply::Ready { code } if code == 7u8 -> 3u8,
        Reply::Busy -> 0u8,
    }
}
machine main() { let _: u8 = pick(Reply::Busy); }
"#;
    assert_soundly_rejected_no_ice(
        "neg-missing-guard-fallback-sum",
        SUM_GUARD_NO_FALLBACK,
        &["cannot prove", "not exhaustive", "guard", "arrival"],
    );

    const RECORD_GUARD_NO_FALLBACK: &str = r#"
data Header [copy] { ok: u8; version: u8; }
machine pick(h: Header) -> u8 {
    transition h {
        Header { ok: 0u8, version } -> version,
        Header { ok as _, version } if version == 3u8 -> 19u8,
    }
}
machine main() { let _: u8 = pick(Header { ok: 0u8, version: 1u8 }); }
"#;
    assert_soundly_rejected_no_ice(
        "neg-missing-guard-fallback-record",
        RECORD_GUARD_NO_FALLBACK,
        &["cannot prove", "not exhaustive", "guard", "arrival"],
    );

    const SUBJECTLESS_TRANSITION_GAP: &str = r#"
machine route(x: u64) -> u64 {
    transition {
        x > 10u64 -> hit(1u64),
        x < 5u64 -> hit(2u64),
    }
    machine hit(v: u64) -> u64 { v }
}
machine main() { let _: u64 = route(7u64); }
"#;
    assert_soundly_rejected_no_ice(
        "neg-missing-guard-fallback-subjectless-transition",
        SUBJECTLESS_TRANSITION_GAP,
        &["cannot prove", "not exhaustive", "guard", "arrival"],
    );

    const SUBJECTLESS_MATCH_GAP: &str = r#"
machine pick(a: u64, b: u64) -> u64 {
    transition {
        a > b -> a,
        a < b -> b,
    }
}
machine main() { let _: u64 = pick(1u64, 1u64); }
"#;
    assert_soundly_rejected_no_ice(
        "neg-missing-guard-fallback-subjectless-match",
        SUBJECTLESS_MATCH_GAP,
        &["cannot prove", "not exhaustive", "guard", "arrival"],
    );
}

#[test]
fn negative_double_move_affine_payload_and_borrowed_move() {
    const DOUBLE_MOVE_IN_ARM: &str = r#"
data Token { id: u64; }
data Job { case One(token: Token); case Empty; }
machine consume(token: Token) -> u64 { token.id }
machine bad(job: Job) -> u64 {
    let outcome: u64 = match job {
        Job::One { token } -> {
            let a: u64 = consume(token);
            let b: u64 = consume(token);
            a + b
        },
        Job::Empty -> 0u64,
    };
    outcome
}
machine main() { let _: u64 = bad(Job::Empty); }
"#;
    assert_soundly_rejected_no_ice(
        "neg-double-move-in-arm",
        DOUBLE_MOVE_IN_ARM,
        &["transferred", "consumed", "moved", "owned storage"],
    );

    const MOVE_IN_ARM_AND_AFTER: &str = r#"
data Token { id: u64; }
machine consume(token: Token) -> u64 { token.id }
machine bad(flag: bool8, token: Token) -> u64 {
    let first: u64 = match flag {
        true -> consume(token),
        false -> 0u64,
    };
    first + consume(token)
}
machine main() { let _: u64 = bad(true, Token { id: 1u64 }); }
"#;
    assert_soundly_rejected_no_ice(
        "neg-move-in-arm-and-after",
        MOVE_IN_ARM_AND_AFTER,
        &["transferred", "consumed", "moved", "owned storage"],
    );

    const MOVE_IN_GUARD_AND_BODY: &str = r#"
data Token { id: u64; }
data Job { case One(token: Token); case Empty; }
machine consume_bool(token: Token) -> bool8 { token.id > 0u64 }
machine consume(token: Token) -> u64 { token.id }
machine bad(job: Job) -> u64 {
    let outcome: u64 = match job {
        Job::One { token } if consume_bool(token) -> consume(token),
        _ -> 0u64,
    };
    outcome
}
machine main() { let _: u64 = bad(Job::Empty); }
"#;
    assert_soundly_rejected_no_ice(
        "neg-move-in-guard-and-body",
        MOVE_IN_GUARD_AND_BODY,
        &[
            "transferred",
            "consumed",
            "moved",
            "owned storage",
            "guard",
            "cannot",
        ],
    );

    const MOVE_FROM_BORROWED_SUBJECT: &str = r#"
data Token { id: u64; }
data Boxed { token: Token; }
machine consume(token: Token) -> u64 { token.id }
machine bad(boxed: @Boxed) -> u64 {
    let Boxed { token } = boxed;
    consume(token)
}
machine main() {
    let b: Boxed = Boxed { token: Token { id: 1u64 } };
    let _: u64 = bad(@b);
}
"#;
    assert_soundly_rejected_no_ice(
        "neg-move-from-borrowed-subject",
        MOVE_FROM_BORROWED_SUBJECT,
        &["borrow", "copy", "move", "owned", "cannot"],
    );
}

#[test]
fn negative_conflicting_pattern_bindings_and_incomplete_record() {
    const DUPLICATE_TUPLE_BINDING: &str = r#"
data Pair [copy] { left: u64; right: u64; }
machine bad(p: Pair) -> u64 {
    match p {
        (dup, dup) -> dup,
    }
}
machine main() { let _: u64 = bad(Pair { left: 1u64, right: 2u64 }); }
"#;
    assert_soundly_rejected_no_ice(
        "neg-duplicate-tuple-binding",
        DUPLICATE_TUPLE_BINDING,
        &[
            "duplicate",
            "already",
            "shadow",
            "redeclar",
            "bound",
            "conflict",
        ],
    );

    const DUPLICATE_RECORD_ALIAS: &str = r#"
data Pair [copy] { left: u64; right: u64; }
machine bad(p: Pair) -> u64 {
    match p {
        Pair { left as dup, right as dup } -> dup,
    }
}
machine main() { let _: u64 = bad(Pair { left: 1u64, right: 2u64 }); }
"#;
    assert_soundly_rejected_no_ice(
        "neg-duplicate-record-alias",
        DUPLICATE_RECORD_ALIAS,
        &[
            "duplicate",
            "already",
            "shadow",
            "redeclar",
            "bound",
            "conflict",
        ],
    );

    const DUPLICATE_RECORD_FIELD: &str = r#"
data Pair [copy] { left: u64; right: u64; }
machine bad(p: Pair) -> u64 {
    match p {
        Pair { left, left } -> left,
    }
}
machine main() { let _: u64 = bad(Pair { left: 1u64, right: 2u64 }); }
"#;
    assert_soundly_rejected_no_ice(
        "neg-duplicate-record-field",
        DUPLICATE_RECORD_FIELD,
        &["duplicate", "already", "repeated", "field", "conflict"],
    );

    const BARE_BINDING_SHADOWS_PARAM: &str = r#"
machine bad(received: u64, target: u64) -> u64 {
    transition received {
        target -> target,
    }
}
machine main() { let _: u64 = bad(1u64, 2u64); }
"#;
    assert_soundly_rejected_no_ice(
        "neg-bare-binding-shadows-param",
        BARE_BINDING_SHADOWS_PARAM,
        &[
            "already",
            "shadow",
            "redeclar",
            "duplicate",
            "conflict",
            "exists",
        ],
    );

    const INCOMPLETE_RECORD_WITHOUT_REST: &str = r#"
data Triple [copy] { a: u64; b: u64; c: u64; }
machine bad(t: Triple) -> u64 {
    transition t {
        Triple { a, b } -> a +% b,
    }
}
machine main() { let _: u64 = bad(Triple { a: 1u64, b: 2u64, c: 3u64 }); }
"#;
    assert_soundly_rejected_no_ice(
        "neg-incomplete-record-without-rest",
        INCOMPLETE_RECORD_WITHOUT_REST,
        &["omits field", "missing", "incomplete", "rest", ".."],
    );

    const INCOMPLETE_CASE_WITHOUT_REST: &str = r#"
data PairSum [copy] {
    case Both(left: u64, right: u64);
    case Empty;
}
machine bad(s: PairSum) -> u64 {
    transition s {
        PairSum::Both { left } -> left,
        PairSum::Empty -> 0u64,
    }
}
machine main() { let _: u64 = bad(PairSum::Empty); }
"#;
    assert_soundly_rejected_no_ice(
        "neg-incomplete-case-without-rest",
        INCOMPLETE_CASE_WITHOUT_REST,
        &["omits payload field", "missing", "incomplete", "rest", ".."],
    );

    const REFUTABLE_LET_SUM: &str = r#"
data OptionU64 [copy] {
    case Some(v: u64);
    case None;
}
machine bad(opt: OptionU64) -> u64 {
    let OptionU64::Some { v } = opt;
    v
}
machine main() { let _: u64 = bad(OptionU64::None); }
"#;
    assert_soundly_rejected_no_ice(
        "neg-refutable-let-sum",
        REFUTABLE_LET_SUM,
        &[
            "live facts",
            "irrefutable",
            "cannot prove",
            "unknown type name",
        ],
    );
}
