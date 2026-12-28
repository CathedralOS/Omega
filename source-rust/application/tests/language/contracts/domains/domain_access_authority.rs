// Verifies end-to-end carrier-exact domain membership, fixed byte-array domains,
// `IssuedBy` requirement establishment, predicate preservation, and invariant repair.

#[path = "../../../support/project.rs"]
mod project;

use std::process::Output;

fn check_source(source: &str) -> (Output, String) {
    let scratch = project::stage("domain-access-authority-check", &[("main.omg", source)]);
    let output = project::omega(scratch.path(), &["--check", "main.omg"]);
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    (output, report)
}

fn assert_source_silent_return(source: &str) {
    let scratch = project::stage("domain-access-authority-run", &[("main.omg", source)]);
    let interpreted = project::omega(scratch.path(), &["run", "main.omg"]);
    assert!(
        interpreted.status.success(),
        "Psi run failed: {interpreted:?}"
    );
    assert!(
        interpreted.stdout.is_empty() && interpreted.stderr.is_empty(),
        "unexpected Psi output: {interpreted:?}"
    );
    let built = project::build_and_run(scratch.path(), &["main.omg"]);
    assert_eq!(
        built.status.code(),
        Some(0),
        "native execution failed: {built:?}"
    );
    assert_eq!(interpreted.stdout, built.stdout);
    assert_eq!(interpreted.stderr, built.stderr);
}

#[test]
fn carrier_exact_membership_for_record_generic_and_indexed_carriers() {
    let positive = r#"
data A [copy] { x: u32; }
public data B [copy] { x: u32; }
data Box<T> [copy] { value: T; }

domain A::Positive requires self.x > 0u32;
domain<const N: u32> u32::AtMost<N> requires self <= N;
domain<const N: u32> A::Cap<N> requires self.x <= N;
domain<T> Box<T>::Tagged<T>;

machine check_record(a: A) -> u32
requires a in A::Positive
{
    a.x - 1u32
}

machine check_compound_exec(a: A) -> bool8 {
    (a in A::Positive) || a.x == 0u32
}

machine check_indexed_scalar(v: u32) -> u32
requires v in AtMost::<10u32>
{
    10u32 - v
}

machine check_indexed_record(a: A) -> u32
requires a in A::Cap::<10u32>
{
    10u32 - a.x
}

machine check_generic_record(b: Box<u16> in Tagged<u16>) -> u16 {
    b.value
}

machine main() crashes? Trap {
    let a: A = A { x: 4u32 };
    let r1: u32 = check_record(a);
    let r2: bool8 = check_compound_exec(a);
    let r3: u32 = check_indexed_scalar(7u32);
    let r4: u32 = check_indexed_record(a);
    let boxed: Box<u16> in Tagged<u16> = Box::<u16> { value: 9u16 } as +Tagged<u16>;
    let r5: u16 = check_generic_record(boxed);
    let ok_exec: bool8 = (a in A::Positive) && (7u32 in AtMost::<10u32>) && (a in A::Cap::<10u32>);
    transition ok_exec && r1 == 3u32 && r2 && r3 == 3u32 && r4 == 6u32 && r5 == 9u16 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_source_silent_return(positive);

    // Negative twins: mismatched carriers must produce a definite rejection (never `not supported yet`).
    let negatives = [
        (
            "record_contract_wrong_carrier",
            r#"
data A [copy] { x: u32; }
public data B [copy] { x: u32; }
domain A::Positive requires self.x > 0u32;
machine bad(b: B) -> u32 requires b in A::Positive { b.x }
machine main() { let _x: u32 = bad(B { x: 1u32 }); }
"#,
        ),
        (
            "record_compound_clause_wrong_carrier",
            r#"
data A [copy] { x: u32; }
public data B [copy] { x: u32; }
domain A::Positive requires self.x > 0u32;
machine bad(b: B) -> u32 requires (b in A::Positive) || true { b.x }
machine main() { let _x: u32 = bad(B { x: 1u32 }); }
"#,
        ),
        (
            "record_exec_test_wrong_carrier",
            r#"
data A [copy] { x: u32; }
public data B [copy] { x: u32; }
domain A::Positive requires self.x > 0u32;
machine bad(b: B) -> bool8 { b in A::Positive }
machine main() { let _x: bool8 = bad(B { x: 1u32 }); }
"#,
        ),
        (
            "record_type_annotation_wrong_carrier",
            r#"
data A [copy] { x: u32; }
public data B [copy] { x: u32; }
domain A::Positive requires self.x > 0u32;
machine bad(b: B in A::Positive) -> u32 { b.x }
machine main() {}
"#,
        ),
        (
            "indexed_scalar_wrong_carrier",
            r#"
domain<const N: u32> u32::AtMost<N> requires self <= N;
machine bad(v: u8) -> bool8 { v in AtMost::<10u32> }
machine main() { let _x: bool8 = bad(7u8); }
"#,
        ),
        (
            "indexed_record_wrong_carrier",
            r#"
data A [copy] { x: u32; }
public data B [copy] { x: u32; }
domain<const N: u32> A::Cap<N> requires self.x <= N;
machine bad(b: B) -> bool8 { b in A::Cap::<10u32> }
machine main() { let _x: bool8 = bad(B { x: 4u32 }); }
"#,
        ),
        (
            "generic_record_wrong_carrier_arg",
            r#"
data Box<T> [copy] { value: T; }
domain Box<u16>::OnlyU16;
machine bad(b: Box<u8> in OnlyU16) -> u8 { b.value }
machine main() {}
"#,
        ),
    ];

    for (label, source) in negatives {
        let (command_output, report) = check_source(source);
        assert!(
            !command_output.status.success(),
            "{label} must be rejected:\n{report}"
        );
        assert!(
            !report.contains("not supported yet"),
            "{label} must be a definite rejection, not unserved:\n{report}"
        );
    }
}

#[test]
fn fixed_byte_array_domain_qualification_and_removal_agree_on_psi_and_native() {
    let positive = r#"
use {omega}/language/core/collections/byte_observation.omg as byte_observation;

domain [u8; 4]::Ascii requires |byte_observation|::ascii_only(@self[..]);

machine first_byte(tag: [u8; 4] in Ascii) -> u8 {
    (tag as -Ascii)[0]
}

machine main() crashes? Trap {
    let raw: [u8; 4] = [65u8, 66u8, 67u8, 68u8];
    let qualified: [u8; 4] in Ascii = raw as +Ascii;
    let len: u64 = qualified.length;
    let first: u8 = first_byte(qualified);
    transition len == 4u64 && first == 65u8 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_source_silent_return(positive);

    let invalid = positive.replace("[65u8, 66u8, 67u8, 68u8]", "[65u8, 255u8, 67u8, 68u8]");
    let (command_output, report) = check_source(&invalid);
    assert!(
        !command_output.status.success(),
        "non-ASCII [u8; 4] as +Ascii must reject:\n{report}"
    );

    let overwritten = positive
        .replace("let raw:", "mutable raw:")
        .replace("let qualified:", "raw[1] = 255u8;\n    let qualified:");
    let (output, report) = check_source(&overwritten);
    assert!(
        !output.status.success()
            && (report.contains("byte-domain qualifications") || report.contains("ascii_only")),
        "the original literal cannot prove ASCII after a write:\n{report}"
    );
}

#[test]
fn qualified_field_preserves_ascii_when_adding_utf8_to_a_local() {
    let source = r#"
use {omega}/language/core/collections/byte_observation.omg as bytes;
domain [u8; 4]::Ascii requires |bytes|::ascii_only(@self[..]);
domain [u8; 4]::Utf8 requires |bytes|::valid_utf8(@self[..]);
data Header [copy] { label: [u8; 4] in Ascii; }
machine consume(header: Header) -> u8 {
    let text: [u8; 4] in Ascii & Utf8 = header.label as = Ascii + Utf8;
    (text as - Ascii - Utf8)[0]
}
machine main() crashes? Trap {
    let header: Header = Header { label: "ABCD" as + Ascii };
    let first: u8 = consume(header);
    transition first == 65u8 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_source_silent_return(source);
}

#[test]
fn selected_requirement_issuance_and_record_case_casts_agree_on_psi_and_native() {
    let positive = r#"
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;

data Ticket [copy] { number: u32; }
domain Ticket::Req access |layout|::IssuedBy<|reflect|::callable(Grants::grant)>;

trait Grants {
    machine grant(n: u32) -> Ticket in Req reaches none;
}

LocalGrants satisfies Grants {
    machine grant(n: u32) -> Ticket in Req {
        (Ticket { number: n }) as +Req
    }
}

data Outcome [copy] {
    case Ready(ticket: Ticket in Req);
    case Empty;
}
domain Outcome::HasTicket requires self in Outcome::Ready;

machine issue_via<const G: Grants>(n: u32) -> Ticket in Req {
    G::grant(n)
}

machine read_verified(o: Outcome in Outcome::HasTicket) -> u32 {
    transition o {
        Outcome::Ready { ticket } -> ticket.number,
        Outcome::Empty -> 0u32,
    }
}

machine main() crashes? Trap {
    let t: Ticket in Req = issue_via::<LocalGrants>(42u32);
    let o: Outcome in Outcome::HasTicket = Outcome::Ready { ticket: t } as +Outcome::HasTicket;
    let n: u32 = read_verified(o);
    transition n == 42u32 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_source_silent_return(positive);

    // Negative twin 1: forging `as +Req` outside `Grants::grant` rejects.
    let rogue_issuer = positive.replace(
        "let t: Ticket in Req = issue_via::<LocalGrants>(42u32);",
        "let t: Ticket in Req = (Ticket { number: 42u32 }) as +Req;",
    );
    let (command_output, report) = check_source(&rogue_issuer);
    assert!(
        !command_output.status.success()
            && report.contains("not one of the domain's establishment routes"),
        "rogue issuer must reject:\n{report}"
    );

    // Negative twin 2: casting `Outcome::Empty` as `+Outcome::HasTicket` rejects.
    let bad_case_cast = positive.replace(
        "Outcome::Ready { ticket: t } as +Outcome::HasTicket",
        "Outcome::Empty as +Outcome::HasTicket",
    );
    let (command_output, report) = check_source(&bad_case_cast);
    assert!(
        !command_output.status.success(),
        "invalid case cast as +Outcome::HasTicket must reject:\n{report}"
    );
}

#[test]
fn carrier_predicates_preserved_across_all_bullet_2_places_and_bullet_3_families() {
    let positive = r#"
data Strict [copy]
requires embed(self.left) <= embed(self.right)
{
    left: u32;
    right: u32;
}

data Pair [copy] { left: u32; right: u32; }
domain Pair::LeftPos requires self.left > 0u32 && self.left <= 1000u32;
domain Pair::RightPos requires self.right > 0u32 && self.right <= 1000u32;
domain Pair::LeftPos::Bounded requires self.left <= 100u32;
domain Pair::BothPos = Pair::LeftPos & Pair::RightPos;

data Wrap [copy] {
    case One(p: Pair in BothPos);
    case None;
}

// Bullet 3: incoming parameter default domain (owned, shared borrow, mutable borrow)
machine strict_diff(s: Strict) -> u32 { s.right - s.left }
machine strict_diff_ref(s: @Strict) -> u32 { s.right - s.left }
machine strict_diff_mut(s: @mutable Strict) -> u32 { s.right - s.left }

// Bullet 2.1: borrowed formal (shared + mutable)
machine read_borrowed_formal(p: @Pair in BothPos) -> u32 {
    (p.left - 1u32) + (p.right - 1u32)
}
machine read_mut_borrowed_formal(p: @mutable Pair in LeftPos::Bounded) -> u32 {
    (100u32 - p.left) + (p.left - 1u32)
}

// Bullet 2.2: case payload
machine read_case_payload(w: Wrap) -> u32 {
    transition w {
        Wrap::One { p } -> (p.left - 1u32) + (p.right - 1u32),
        Wrap::None -> 0u32,
    }
}

// Bullet 2.3: array element
machine read_array_elem(items: [Pair in BothPos; 2], idx: u64) -> u32
requires idx < 2u64
{
    items[idx].left - 1u32
}

// Bullet 2.4: exclusive reference formation
machine via_exclusive_ref(p: Pair in LeftPos::Bounded) -> u32 {
    mutable held: Pair in LeftPos::Bounded = p;
    let r: @mutable Pair in LeftPos::Bounded = @mutable held;
    (100u32 - r.left) + (r.left - 1u32)
}

// Bullet 2.5: cast lent directly to a formal
machine lend_direct_cast() -> u32 {
    let p: Pair = Pair { left: 5u32, right: 6u32 };
    read_borrowed_formal(@p as +BothPos)
}

machine main() crashes? Trap {
    mutable s: Strict = Strict { left: 3u32, right: 10u32 };
    let d1: u32 = strict_diff(s);
    let d2: u32 = strict_diff_ref(@s);
    let d3: u32 = strict_diff_mut(@mutable s);

    let p_both: Pair in BothPos = Pair { left: 4u32, right: 5u32 } as +BothPos;
    mutable p_child: Pair in LeftPos::Bounded = Pair { left: 10u32, right: 2u32 } as +LeftPos::Bounded;
    let b1: u32 = read_borrowed_formal(@p_both);
    let b2: u32 = read_mut_borrowed_formal(@mutable p_child);
    let b3: u32 = read_case_payload(Wrap::One { p: p_both });
    let arr: [Pair in BothPos; 2] = [p_both, p_both];
    let b4: u32 = read_array_elem(arr, 1u64);
    let b5: u32 = via_exclusive_ref(p_child);
    let b6: u32 = lend_direct_cast();

    transition d1 == 7u32 && d2 == 7u32 && d3 == 7u32
        && b1 == 7u32 && b2 == 99u32 && b3 == 7u32
        && b4 == 3u32 && b5 == 99u32 && b6 == 9u32
    {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_source_silent_return(positive);

    // Negative twin 1: broken Strict construction must reject.
    let bad_strict = positive.replace(
        "Strict { left: 3u32, right: 10u32 }",
        "Strict { left: 10u32, right: 3u32 }",
    );
    let (command_output, report) = check_source(&bad_strict);
    assert!(
        !command_output.status.success(),
        "broken default-domain construction must reject:\n{report}"
    );

    // Negative twin 2: cast lent directly to a formal with false predicate must reject.
    let bad_direct_cast = positive.replace(
        "Pair { left: 5u32, right: 6u32 }",
        "Pair { left: 0u32, right: 6u32 }",
    );
    let (command_output, report) = check_source(&bad_direct_cast);
    assert!(
        !command_output.status.success(),
        "direct cast with false BothPos predicate must reject:\n{report}"
    );

    // Negative twin 3: child domain cast violating parent predicate must reject.
    let bad_child = positive.replace(
        "Pair { left: 10u32, right: 2u32 } as +LeftPos::Bounded",
        "Pair { left: 0u32, right: 2u32 } as +LeftPos::Bounded",
    );
    let (command_output, report) = check_source(&bad_child);
    assert!(
        !command_output.status.success(),
        "child domain cast violating parent LeftPos must reject:\n{report}"
    );
}

#[test]
fn repair_composition_for_qualified_and_unqualified_owners_agrees_on_psi_and_native() {
    let positive = r#"
data Pair [copy] { left: u32; right: u32; }
domain Pair::Balanced requires embed(self.left) <= embed(self.right) + 1 && embed(self.right) <= embed(self.left) + 1;

machine break_step(p: @mutable Pair)
requires p.left <= 100u32
ensures p.left == old(p.left) + 10u32
{
    p.left = p.left + 10u32;
}

machine repair_step(p: @mutable Pair)
requires p.left <= 110u32
ensures p in Balanced && p.left == old(p.left) && p.right == old(p.left) + 1u32
{
    p.right = p.left + 1u32;
}

machine repair_qualified(p: @mutable Pair in Balanced) -> u32
requires p.left <= 50u32
ensures p.right == old(p.left) + 11u32
{
    break_step(p as -Balanced);
    repair_step(p as -Balanced);
    p.right
}

machine repair_unqualified(p: @mutable Pair) -> u32
requires p in Balanced && p.left <= 50u32
ensures p in Balanced && p.right == old(p.left) + 11u32
{
    break_step(p);
    repair_step(p);
    p.right
}

machine main() crashes? Trap {
    mutable q: Pair in Balanced = Pair { left: 5u32, right: 5u32 } as +Balanced;
    mutable u: Pair = Pair { left: 5u32, right: 5u32 };
    let r1: u32 = repair_qualified(@mutable q);
    let r2: u32 = repair_unqualified(@mutable u);
    transition r1 == 16u32 && r2 == 16u32 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_source_silent_return(positive);

    let missing_repair = positive.replace("repair_step(p as -Balanced);\n", "");
    let (command_output, report) = check_source(&missing_repair);
    assert!(
        !command_output.status.success(),
        "unrepaired qualified owner must reject:\n{report}"
    );
}
