//! Integer carrier-family constraints: width-indexed domain families,
//! carrier-generic domains, ordinary value calls over integer carrier queries,
//! generic definitions checked once per admitted carrier family, and unbounded
//! `i` / `u` carriers (`wiki/spec/language/numeric_values.md#integer-carrier-families`).

use super::program;

#[test]
fn machine_type_equations_preserve_integer_width_and_sign() {
    let declaration = r"
machine same<T, Other>() -> u64
requires T == Other
ensures result == 11u64
{ 11u64 }
";
    let accepted = format!(
        "{declaration}
machine wide() -> u64 ensures result == 11u64 {{ same::<i257>() }}
machine narrow() -> u64 ensures result == 11u64 {{ same::<u13, u13>() }}"
    );
    let (out, report) = program::invoke(&accepted, &["--check"]);
    assert!(out.status.success(), "{report}");

    for other in ["i13", "u14"] {
        let rejected = format!(
            "{declaration}
machine bad() -> u64 {{ same::<u13, {other}>() }}"
        );
        let (out, report) = program::invoke(&rejected, &["--check"]);
        assert!(!out.status.success(), "{report}");
        assert!(
            report.contains("requires equation on `T` does not hold"),
            "{report}"
        );
    }
}

#[test]
fn closed_width_equations_publish_the_canonical_integer_type() {
    let source = r"
const WIDTH: u64 = 13u64;
machine width<T, const W: u64>() -> u64
requires T == u::<W> || T == i::<W>
ensures result == W { W }

machine explicit() -> u64 ensures result == 13u64 { width::<u<13>>() }
machine selected() -> u64 ensures result == 13u64 { width::<u<WIDTH>>() }
machine signed() -> u64 ensures result == 257u64 { width::<i257>() }
machine main() crashes? Trap {
    transition explicit() == 13u64 && selected() == 13u64 && signed() == 257u64 {
        true -> passed(), false -> failed()
    }
    machine passed() {}
    machine failed() crashes Trap { crash Trap; }
}
";
    program::assert_silent_return(source);

    // One concrete caller cannot prove the generic guarantee for every admitted width.
    let bad = r"
machine width<T, const W: u64>() -> u64
requires T == u::<W> || T == i::<W>
ensures result == 13u64 { W }
machine selected() -> u64 { width::<u13>() }
";
    let (out, report) = program::invoke(bad, &["--check"]);
    assert!(!out.status.success(), "{report}");
    assert!(report.contains("cannot prove ensures contract"), "{report}");
}

#[test]
fn disjoint_declared_constructors_infer_their_index_in_its_declaring_scope() {
    let declaration = r"
data First<const N: u64> { value: u8; }
data Second<const N: u64> { value: u8; }
machine size<T, const N: u64>() -> u64
requires T == First::<N> || T == Second::<N>
ensures result == N { N }";

    let accepted = format!(
        "{declaration}
machine left() -> u64 ensures result == 9u64 {{ size::<First<9>>() }}
machine right() -> u64 ensures result == 6u64 {{ size::<Second<6>>() }}"
    );
    let (out, report) = program::invoke(&accepted, &["--check"]);
    assert!(out.status.success(), "{report}");

    for (arguments, diagnostic) in [
        (
            "Second<6>, 5",
            "binds `N` to 6 but its explicit argument is 5",
        ),
        ("bool", "type predicate does not hold"),
    ] {
        let rejected = format!("{declaration}\nmachine bad() -> u64 {{ size::<{arguments}>() }}");
        let (out, report) = program::invoke(&rejected, &["--check"]);
        assert!(!out.status.success(), "{report}");
        assert!(report.contains(diagnostic), "{report}");
    }
}

#[test]
fn width_indexed_domain_family_runs_and_enforces_width_per_use() {
    program::assert_silent_return(
        r"
domain<const N: u64> u<N>::Tag requires N > 3u64;

machine keep(x: u13 in Tag) -> u13 in Tag { x }

machine main() crashes? Trap {
    let v: u13 in Tag = 5u13 as +Tag;
    let out: u13 in Tag = keep(v);
    match (out as -Tag) == 5u13 {
        true -> {},
        false -> { crash Trap; },
    }
}",
    );

    // Narrower width `u2` fails `N > 3`.
    let (out, report) = program::invoke(
        r"
domain<const N: u64> u<N>::Tag requires N > 3u64;

machine main() {
    let v: u2 in Tag = 1u2 as +Tag;
    let _: u2 = v as -Tag;
}",
        &["--check"],
    );
    assert!(!out.status.success(), "{report}");
    assert!(report.contains("2 > 3"), "{report}");

    // Two uses of the same width-indexed domain family each owe the predicate at
    // their own width: `u13` passes `N > 7` while `u7` fails `7 > 7`.
    let (out, report) = program::invoke(
        r"
domain<const N: u64> u<N>::Tag requires N > 7u64;

machine wide(x: u13 in Tag) -> u13 in Tag { x }
machine narrow(y: u7) -> u7 in Tag { y as +Tag }",
        &["--check"],
    );
    assert!(!out.status.success(), "{report}");
    assert!(report.contains("7 > 7"), "{report}");

    // Wrong integer signedness (`i13` on a `u<N>` domain) is rejected cleanly.
    let (out, report) = program::invoke(
        r"
domain<const N: u64> u<N>::Tag requires N > 3u64;

machine bad(x: i13 in Tag) -> i13 in Tag { x }",
        &["--check"],
    );
    assert!(!out.status.success(), "{report}");
    assert!(
        report.contains("domain `Tag` does not apply to type `i13`"),
        "{report}"
    );
}

#[test]
fn width_indexed_domain_keeps_explicit_index_separate_from_carrier_width() {
    program::assert_silent_return(
        r"
domain<const N: u64, const Limit: u64> u<N>::Bound<Limit> requires N > Limit;

machine keep(x: u13 in Bound<4u64>) -> u13 in Bound<4u64> { x }

machine main() crashes? Trap {
    let v: u13 in Bound<4u64> = 5u13 as +Bound<4u64>;
    let out: u13 in Bound<4u64> = keep(v);
    match (out as -Bound<4u64>) == 5u13 {
        true -> {},
        false -> { crash Trap; },
    }
}",
    );

    // `u13 in Bound<13>` must prove `13 > 13` and fail, showing `Limit` stays
    // distinct from the carrier width `N`.
    let (out, report) = program::invoke(
        r"
domain<const N: u64, const Limit: u64> u<N>::Bound<Limit> requires N > Limit;

machine main() {
    let v: u13 in Bound<13u64> = 5u13 as +Bound<13u64>;
    let _: u13 = v as -Bound<13u64>;
}",
        &["--check"],
    );
    assert!(!out.status.success(), "{report}");
    assert!(report.contains("13 > 13"), "{report}");
}

#[test]
fn width_indexed_domain_works_inside_width_generic_machines() {
    program::assert_silent_return(
        r"
domain<const N: u64> u<N>::Tag requires N > 3u64;

machine wrap<const W: u64>(x: u<W>) -> u<W> in Tag requires W > 3u64 {
    x as +Tag
}

machine keep<const W: u64>(x: u<W> in Tag) -> u<W> in Tag requires W > 0u64 {
    x
}

machine main() crashes? Trap {
    let v: u13 in Tag = wrap::<13u64>(5u13);
    let out: u13 in Tag = keep::<13u64>(v);
    match (out as -Tag) == 5u13 {
        true -> {},
        false -> { crash Trap; },
    }
}",
    );

    // Without `W > 3u64`, establishing `Tag` inside `wrap<W>` must fail.
    let (out, report) = program::invoke(
        r"
domain<const N: u64> u<N>::Tag requires N > 3u64;

machine wrap<const W: u64>(x: u<W>) -> u<W> in Tag requires W > 0u64 {
    x as +Tag
}",
        &["--check"],
    );
    assert!(!out.status.success(), "{report}");
    assert!(report.contains("W > 3"), "{report}");
}

#[test]
fn carrier_generic_domain_admits_integers_and_checks_eligibility_before_value_predicate() {
    program::assert_silent_return(
        r"
use {omega}/language/core/integer/integer.omg;

domain<T> T::NonZero requires |integer|::is_integer::<T>() && self != 0;

machine keep_u32(x: u32 in NonZero) -> u32 in NonZero { x }
machine keep_i13(x: i13 in NonZero) -> i13 in NonZero { x }
machine keep_u(x: u in NonZero) -> u in NonZero { x }
machine keep_i(x: i in NonZero) -> i in NonZero { x }

machine id<T>(x: T in NonZero) -> T in NonZero
requires |integer|::is_integer::<T>() {
    x
}

machine main() crashes? Trap {
    let a: u32 in NonZero = 5u32 as +NonZero;
    let b: i13 in NonZero = (-3i13) as +NonZero;
    let ra: u32 in NonZero = id::<u32>(keep_u32(a));
    let rb: i13 in NonZero = id::<i13>(keep_i13(b));
    match (ra as -NonZero) == 5u32 && (rb as -NonZero) == -3i13 {
        true -> {},
        false -> { crash Trap; },
    }
}",
    );

    // Value predicate still fails on an eligible carrier when `self == 0`.
    let (out, report) = program::invoke(
        r"
use {omega}/language/core/integer/integer.omg;

domain<T> T::NonZero requires |integer|::is_integer::<T>() && self != 0;

machine main() {
    let v: u32 in NonZero = 0u32 as +NonZero;
    let _: u32 = v as -NonZero;
}",
        &["--check"],
    );
    assert!(!out.status.success(), "{report}");
    assert!(
        report.contains("cannot prove the value of this cast is in the domain it adds"),
        "{report}"
    );

    // Ineligible carriers (`bool`, `f64`, signed for an unsigned-only domain)
    // reject as invalid carrier applications, not as empty domains — regardless
    // of conjunct order.
    for (source, expected) in [
        (
            r"
use {omega}/language/core/integer/integer.omg;
domain<T> T::NonZero requires |integer|::is_integer::<T>() && self != 0;
machine bad(x: bool in NonZero) -> bool in NonZero { x }",
            "an ineligible carrier application is rejected, not an empty domain",
        ),
        (
            r"
use {omega}/language/core/integer/integer.omg;
domain<T> T::NonZero requires self != 0 && |integer|::is_integer::<T>();
machine bad(x: bool in NonZero) -> bool in NonZero { x }",
            "an ineligible carrier application is rejected, not an empty domain",
        ),
        (
            r"
use {omega}/language/core/integer/integer.omg;
domain<T> T::NonZero requires |integer|::is_integer::<T>() && self != 0;
machine bad(x: f64 in NonZero) -> f64 in NonZero { x }",
            "an ineligible carrier application is rejected, not an empty domain",
        ),
        (
            r"
use {omega}/language/core/integer/integer.omg;
domain<T> T::UnsignedNonZero requires |integer|::is_unsigned_integer::<T>() && self != 0;
machine bad(x: i32 in UnsignedNonZero) -> i32 in UnsignedNonZero { x }",
            "an ineligible carrier application is rejected, not an empty domain",
        ),
        (
            r"
use {omega}/language/core/integer/integer.omg;
domain<T> T::NonZero requires |integer|::is_integer::<T>() && self != 0;
machine bad<T>(x: T in NonZero) -> T { x as -NonZero }",
            "does not establish admission requirement",
        ),
    ] {
        let (out, report) = program::invoke(source, &["--check"]);
        assert!(!out.status.success(), "{report}");
        assert!(report.contains(expected), "{report}");
    }
}

#[test]
fn carrier_generic_domain_checks_definition_across_admitted_families() {
    // `self >= 1` fits every unsigned integer carrier including `u1` ({0, 1}).
    program::assert_silent_return(
        r"
use {omega}/language/core/integer/integer.omg;

domain<T> T::AtLeastOne requires |integer|::is_unsigned_integer::<T>() && self >= 1;

machine keep(x: u1 in AtLeastOne) -> u1 in AtLeastOne { x }

machine main() crashes? Trap {
    let v: u1 in AtLeastOne = 1u1 as +AtLeastOne;
    let out: u1 in AtLeastOne = keep(v);
    match (out as -AtLeastOne) == 1u1 {
        true -> {},
        false -> { crash Trap; },
    }
}",
    );

    // An empty domain over an admitted carrier family is still valid.
    let (out, report) = program::invoke(
        r"
use {omega}/language/core/integer/integer.omg;

domain<T> T::EmptyInt requires |integer|::is_integer::<T>() && self != self;

machine keep(x: u32 in EmptyInt) -> u32 in EmptyInt { x }",
        &["--check"],
    );
    assert!(out.status.success(), "{report}");

    // `self >= 1` fails for `i1` ({-1, 0}), so a signed carrier-generic domain
    // writing `1` must reject at its declaration even when only used at `i32`.
    let (out, report) = program::invoke(
        r"
use {omega}/language/core/integer/integer.omg;

domain<T> T::SignedOne requires |integer|::is_signed_integer::<T>() && self >= 1;

machine keep(x: i32 in SignedOne) -> i32 in SignedOne { x }",
        &["--check"],
    );
    assert!(!out.status.success(), "{report}");
    assert!(report.contains("not provably representable"), "{report}");

    // A non-carrier-family predicate does not unlock arithmetic over `T`.
    let (out, report) = program::invoke(
        r"
machine fake_int<T>() -> bool { true }
domain<T> T::Bad requires fake_int::<T>() && self != 0;
machine keep(x: u32 in Bad) -> u32 in Bad { x }",
        &["--check"],
    );
    assert!(!out.status.success(), "{report}");
}

#[test]
fn ordinary_value_calls_and_generic_carrier_family_definitions() {
    program::assert_silent_return(
        r"
use {omega}/language/core/integer/integer.omg;

machine is_negative<T>(x: T) -> bool
requires |integer|::is_signed_integer::<T>() {
    x < 0
}

machine is_nonzero<T>(x: T) -> bool
requires |integer|::is_integer::<T>() {
    x != 0
}

machine main() crashes? Trap {
    let ok: bool =
        |integer|::is_integer::<u8>()
        && !|integer|::is_signed_integer::<u8>()
        && |integer|::is_unsigned_integer::<u8>()
        && |integer|::is_fixed_width_integer::<u8>()
        && |integer|::is_integer::<i13>()
        && |integer|::is_signed_integer::<i13>()
        && !|integer|::is_unsigned_integer::<i13>()
        && |integer|::is_fixed_width_integer::<i13>()
        && |integer|::is_integer::<i>()
        && |integer|::is_signed_integer::<i>()
        && !|integer|::is_fixed_width_integer::<i>()
        && |integer|::is_integer::<u>()
        && |integer|::is_unsigned_integer::<u>()
        && !|integer|::is_fixed_width_integer::<u>()
        && !|integer|::is_integer::<bool>()
        && !|integer|::is_integer::<f64>()
        && is_negative::<i8>(-1i8)
        && !is_negative::<i13>(0i13)
        && is_nonzero::<u13>(5u13)
        && !is_nonzero::<u8>(0u8);
    match ok {
        true -> {},
        false -> { crash Trap; },
    }
}",
    );

    // Unchecked arithmetic in a carrier-family generic definition must fail
    // once at the definition (overflow and `1` not fitting `i1`).
    let (out, report) = program::invoke(
        r"
use {omega}/language/core/integer/integer.omg;

machine bad_add<T>(x: T) -> T requires |integer|::is_integer::<T>() {
    x + 1
}",
        &["--check"],
    );
    assert!(!out.status.success(), "{report}");
    assert!(report.contains("may overflow"), "{report}");

    // Unbounded `i` and `u` form in source and support comparisons and domains.
    let (out, report) = program::invoke(
        r"
domain u::Pos requires self != 0;

machine nonzero_u(x: u) -> bool { x != 0 }
machine nonzero_i(x: i) -> bool { x != 0 }
machine lt_i(x: i) -> bool { x < 0 }
machine pos_u(x: u) -> u in Pos requires x != 0 { x as +Pos }",
        &["--check"],
    );
    assert!(out.status.success(), "{report}");
}

#[test]
fn const_expressions_closed_by_machine_specialization_settle_widths_extents_and_record_fields() {
    // Positive cases: `bits::<T>()` closed by specialization in an integer
    // width (`u<bits::<T>()>`), a fixed array extent (`[u8; bits::<T>()]`),
    // and a generic record field (`data Box<T> { value: u<bits::<T>()>; }`).
    program::assert_silent_return(
        r"
machine bits<T>() -> u64 ensures result == 13u64 { 13u64 }

machine direct(x: u<bits::<bool>()>) -> u<bits::<bool>()> { x }
machine keep<T>(x: u<bits::<T>()>) -> u<bits::<T>()> { x }
machine first_byte<T>(bytes: [u8; bits::<T>()]) -> u8 { bytes[0u64] }

data Box<T> {
    value: u<bits::<T>()>;
}

data Arr<T> {
    bytes: [u8; bits::<T>()];
}

machine unbox<T>(boxed: Box<T>) -> u<bits::<T>()> { boxed.value }
machine head_arr<T>(wrapped: Arr<T>) -> u8 { wrapped.bytes[0u64] }

machine main() crashes? Trap {
    let a: u13 = direct(5u13);
    let b: u13 = keep::<bool>(5u13);
    let arr: [u8; 13] = [7u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8];
    let c: u8 = first_byte::<bool>(arr);
    let boxed: Box<bool> = Box::<bool> { value: 9u13 };
    let d: u13 = unbox::<bool>(boxed);
    let wrapped: Arr<bool> = Arr::<bool> { bytes: arr };
    let e: u8 = head_arr::<bool>(wrapped);
    match a == 5u13 && b == 5u13 && c == 7u8 && d == 9u13 && e == 7u8 {
        true -> {},
        false -> { crash Trap; },
    }
}",
    );

    // Negative twin 1: noninteger width (`bool`) in specialized width, extent,
    // and generic record field.
    for case in [
        r"
machine flag<T>() -> bool { true }
machine keep<T>(x: u<flag::<T>()>) -> u<flag::<T>()> { x }
machine main() { let _: u13 = keep::<bool>(5u13); }",
        r"
machine flag<T>() -> bool { true }
machine first_byte<T>(bytes: [u8; flag::<T>()]) -> u8 { bytes[0u64] }
machine main() { let arr: [u8; 1] = [7u8]; let _: u8 = first_byte::<bool>(arr); }",
        r"
machine flag<T>() -> bool { true }
data Box<T> { value: u<flag::<T>()>; }
machine main() { let _: Box<bool> = Box::<bool> { value: 1u1 }; }",
    ] {
        let (out, report) = program::invoke(case, &["--check"]);
        assert!(
            !out.status.success(),
            "expected noninteger refusal: {case}\n{report}"
        );
        assert!(
            !report.contains("not supported yet"),
            "noninteger width/extent must reject cleanly, not as unsupported:\n{report}"
        );
    }

    // Negative twin 2: zero width (`0u64`) in specialized width and generic record field,
    // plus an unproved open width without a positivity postcondition.
    for case in [
        r"
machine zero<T>() -> u64 ensures result == 0u64 { 0u64 }
machine keep<T>(x: u<zero::<T>()>) -> u<zero::<T>()> { x }
machine main() { let _: u1 = keep::<bool>(0u1); }",
        r"
machine zero<T>() -> u64 ensures result == 0u64 { 0u64 }
data Box<T> { value: u<zero::<T>()>; }
machine main() { let _: Box<bool> = Box::<bool> { value: 0u1 }; }",
    ] {
        let (out, report) = program::invoke(case, &["--check"]);
        assert!(
            !out.status.success(),
            "expected zero-width refusal: {case}\n{report}"
        );
        assert!(
            report.contains("positive u64"),
            "expected positive-width diagnostic, got:\n{report}"
        );
    }
    let (out, report) = program::invoke(
        r"
machine unproved<T>() -> u64 { 13u64 }
machine keep<T>(x: u<unproved::<T>()>) -> u<unproved::<T>()> { x }
machine main() { let _: u13 = keep::<bool>(5u13); }",
        &["--check"],
    );
    assert!(
        !out.status.success(),
        "expected unproved-width positivity refusal:\n{report}"
    );
    assert!(
        report.contains("is positive"),
        "expected width positivity refusal, got:\n{report}"
    );

    // Negative twin 3: mismatched concrete carrier for specialized width, extent,
    // and generic record field.
    for case in [
        r"
machine bits<T>() -> u64 ensures result == 13u64 { 13u64 }
machine keep<T>(x: u<bits::<T>()>) -> u<bits::<T>()> { x }
machine main() { let _: u12 = keep::<bool>(5u12); }",
        r"
machine bits<T>() -> u64 ensures result == 13u64 { 13u64 }
machine first_byte<T>(bytes: [u8; bits::<T>()]) -> u8 { bytes[0u64] }
machine main() { let arr: [u8; 12] = [7u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8]; let _: u8 = first_byte::<bool>(arr); }",
        r"
machine bits<T>() -> u64 ensures result == 13u64 { 13u64 }
data Box<T> { value: u<bits::<T>()>; }
machine main() { let _: Box<bool> = Box::<bool> { value: 5u12 }; }",
    ] {
        let (out, report) = program::invoke(case, &["--check"]);
        assert!(
            !out.status.success(),
            "expected mismatched carrier refusal: {case}\n{report}"
        );
        assert!(
            !report.contains("not supported yet"),
            "mismatched concrete carrier must reject cleanly, not as unsupported:\n{report}"
        );
    }
}
