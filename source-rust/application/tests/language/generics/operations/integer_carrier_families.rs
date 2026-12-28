// We verify integer carrier-family constraints, width-indexed and carrier-generic domains,
// fixed-width queries, and unbounded `i`/`u` carrier formation
// (`wiki/spec/language/numeric_values.md#integer-carrier-families`).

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
    let (command_output, report) = program::invoke(&accepted, &["--check"]);
    assert!(command_output.status.success(), "{report}");

    for other in ["i13", "u14"] {
        let rejected = format!(
            "{declaration}
machine bad() -> u64 {{ same::<u13, {other}>() }}"
        );
        let (command_output, report) = program::invoke(&rejected, &["--check"]);
        assert!(!command_output.status.success(), "{report}");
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
    match explicit() == 13u64 && selected() == 13u64 && signed() == 257u64 {
        true -> passed(), false -> failed()
    };
    machine passed() {}
    machine failed() crashes Trap { crash Trap; }
}
";
    program::assert_silent_return(source);

    // One concrete caller cannot prove the generic guarantee for every admitted width.
    let invalid_source = r"
machine width<T, const W: u64>() -> u64
requires T == u::<W> || T == i::<W>
ensures result == 13u64 { W }
machine selected() -> u64 { width::<u13>() }
";
    let (command_output, report) = program::invoke(invalid_source, &["--check"]);
    assert!(!command_output.status.success(), "{report}");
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
    let (command_output, report) = program::invoke(&accepted, &["--check"]);
    assert!(command_output.status.success(), "{report}");

    for (arguments, diagnostic) in [
        (
            "Second<6>, 5",
            "binds `N` to 6 but its explicit argument is 5",
        ),
        ("bool8", "type predicate does not hold"),
    ] {
        let rejected = format!("{declaration}\nmachine bad() -> u64 {{ size::<{arguments}>() }}");
        let (command_output, report) = program::invoke(&rejected, &["--check"]);
        assert!(!command_output.status.success(), "{report}");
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
    transition (out as -Tag) == 5u13 {
        true -> {},
        false -> { crash Trap; },
    }
}",
    );

    // Narrower width `u2` fails `N > 3`.
    let (command_output, report) = program::invoke(
        r"
domain<const N: u64> u<N>::Tag requires N > 3u64;

machine main() {
    let v: u2 in Tag = 1u2 as +Tag;
    let _: u2 = v as -Tag;
}",
        &["--check"],
    );
    assert!(!command_output.status.success(), "{report}");
    assert!(report.contains("2 > 3"), "{report}");

    // Two uses of the same width-indexed domain family each owe the predicate at
    // their own width: `u13` passes `N > 7` while `u7` fails `7 > 7`.
    let (command_output, report) = program::invoke(
        r"
domain<const N: u64> u<N>::Tag requires N > 7u64;

machine wide(x: u13 in Tag) -> u13 in Tag { x }
machine narrow(y: u7) -> u7 in Tag { y as +Tag }",
        &["--check"],
    );
    assert!(!command_output.status.success(), "{report}");
    assert!(report.contains("7 > 7"), "{report}");

    // Wrong integer signedness (`i13` on a `u<N>` domain) is rejected cleanly.
    let (command_output, report) = program::invoke(
        r"
domain<const N: u64> u<N>::Tag requires N > 3u64;

machine bad(x: i13 in Tag) -> i13 in Tag { x }",
        &["--check"],
    );
    assert!(!command_output.status.success(), "{report}");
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
    transition (out as -Bound<4u64>) == 5u13 {
        true -> {},
        false -> { crash Trap; },
    }
}",
    );

    // `u13 in Bound<13>` must prove `13 > 13` and fail, showing `Limit` stays
    // distinct from the carrier width `N`.
    let (command_output, report) = program::invoke(
        r"
domain<const N: u64, const Limit: u64> u<N>::Bound<Limit> requires N > Limit;

machine main() {
    let v: u13 in Bound<13u64> = 5u13 as +Bound<13u64>;
    let _: u13 = v as -Bound<13u64>;
}",
        &["--check"],
    );
    assert!(!command_output.status.success(), "{report}");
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
    transition (out as -Tag) == 5u13 {
        true -> {},
        false -> { crash Trap; },
    }
}",
    );

    // Without `W > 3u64`, establishing `Tag` inside `wrap<W>` must fail.
    let (command_output, report) = program::invoke(
        r"
domain<const N: u64> u<N>::Tag requires N > 3u64;

machine wrap<const W: u64>(x: u<W>) -> u<W> in Tag requires W > 0u64 {
    x as +Tag
}",
        &["--check"],
    );
    assert!(!command_output.status.success(), "{report}");
    assert!(report.contains("W > 3"), "{report}");
}

#[test]
fn carrier_generic_domain_admits_integers_and_checks_eligibility_before_value_predicate() {
    program::assert_silent_return(
        r"
use {omega}/language/core/numeric/integer.omg;

domain<T> T::NonZero requires |integer|::is_integer::<T>() && self != 0;

machine keep_u32(x: u32 in NonZero) -> u32 in NonZero { x }
machine keep_i13(x: i13 in NonZero) -> i13 in NonZero { x }
public machine keep_u(x: u in NonZero) -> u in NonZero { x }
public machine keep_i(x: i in NonZero) -> i in NonZero { x }

machine id<T>(x: T in NonZero) -> T in NonZero
requires |integer|::is_integer::<T>() {
    x
}

machine main() crashes? Trap {
    let a: u32 in NonZero = 5u32 as +NonZero;
    let b: i13 in NonZero = (-3i13) as +NonZero;
    let ra: u32 in NonZero = id::<u32>(keep_u32(a));
    let rb: i13 in NonZero = id::<i13>(keep_i13(b));
    transition (ra as -NonZero) == 5u32 && (rb as -NonZero) == -3i13 {
        true -> {},
        false -> { crash Trap; },
    }
}",
    );

    // Value predicate still fails on an eligible carrier when `self == 0`.
    let (command_output, report) = program::invoke(
        r"
use {omega}/language/core/numeric/integer.omg;

domain<T> T::NonZero requires |integer|::is_integer::<T>() && self != 0;

machine main() {
    let v: u32 in NonZero = 0u32 as +NonZero;
    let _: u32 = v as -NonZero;
}",
        &["--check"],
    );
    assert!(!command_output.status.success(), "{report}");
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
use {omega}/language/core/numeric/integer.omg;
domain<T> T::NonZero requires |integer|::is_integer::<T>() && self != 0;
machine bad(x: bool8 in NonZero) -> bool8 in NonZero { x }",
            "an ineligible carrier application is rejected, not an empty domain",
        ),
        (
            r"
use {omega}/language/core/numeric/integer.omg;
domain<T> T::NonZero requires self != 0 && |integer|::is_integer::<T>();
machine bad(x: bool8 in NonZero) -> bool8 in NonZero { x }",
            "an ineligible carrier application is rejected, not an empty domain",
        ),
        (
            r"
use {omega}/language/core/numeric/integer.omg;
domain<T> T::NonZero requires |integer|::is_integer::<T>() && self != 0;
machine bad(x: f64 in NonZero) -> f64 in NonZero { x }",
            "an ineligible carrier application is rejected, not an empty domain",
        ),
        (
            r"
use {omega}/language/core/numeric/integer.omg;
domain<T> T::UnsignedNonZero requires |integer|::is_unsigned_integer::<T>() && self != 0;
machine bad(x: i32 in UnsignedNonZero) -> i32 in UnsignedNonZero { x }",
            "an ineligible carrier application is rejected, not an empty domain",
        ),
        (
            r"
use {omega}/language/core/numeric/integer.omg;
domain<T> T::NonZero requires |integer|::is_integer::<T>() && self != 0;
machine bad<T>(x: T in NonZero) -> T { x as -NonZero }",
            "does not establish admission requirement",
        ),
    ] {
        let (command_output, report) = program::invoke(source, &["--check"]);
        assert!(!command_output.status.success(), "{report}");
        assert!(report.contains(expected), "{report}");
    }
}

#[test]
fn carrier_generic_domain_checks_definition_across_admitted_families() {
    // `self >= 1` fits every unsigned integer carrier including `u1` ({0, 1}).
    program::assert_silent_return(
        r"
use {omega}/language/core/numeric/integer.omg;

domain<T> T::AtLeastOne requires |integer|::is_unsigned_integer::<T>() && self >= 1;

machine keep(x: u1 in AtLeastOne) -> u1 in AtLeastOne { x }

machine main() crashes? Trap {
    let v: u1 in AtLeastOne = 1u1 as +AtLeastOne;
    let out: u1 in AtLeastOne = keep(v);
    transition (out as -AtLeastOne) == 1u1 {
        true -> {},
        false -> { crash Trap; },
    }
}",
    );

    // An empty domain over an admitted carrier family is still valid.
    let (command_output, report) = program::invoke(
        r"
use {omega}/language/core/numeric/integer.omg;

domain<T> T::EmptyInt requires |integer|::is_integer::<T>() && self != self;

machine keep(x: u32 in EmptyInt) -> u32 in EmptyInt { x }",
        &["--check"],
    );
    assert!(command_output.status.success(), "{report}");

    // `self >= 1` fails for `i1` ({-1, 0}), so a signed carrier-generic domain
    // writing `1` must reject at its declaration even when only used at `i32`.
    let (command_output, report) = program::invoke(
        r"
use {omega}/language/core/numeric/integer.omg;

domain<T> T::SignedOne requires |integer|::is_signed_integer::<T>() && self >= 1;

machine keep(x: i32 in SignedOne) -> i32 in SignedOne { x }",
        &["--check"],
    );
    assert!(!command_output.status.success(), "{report}");
    assert!(report.contains("not provably representable"), "{report}");

    // A non-carrier-family predicate does not unlock arithmetic over `T`.
    let (command_output, report) = program::invoke(
        r"
machine fake_int<T>() -> bool8 { true }
domain<T> T::Bad requires fake_int::<T>() && self != 0;
machine keep(x: u32 in Bad) -> u32 in Bad { x }",
        &["--check"],
    );
    assert!(!command_output.status.success(), "{report}");
}

#[test]
fn ordinary_value_calls_and_generic_carrier_family_definitions() {
    program::assert_silent_return(
        r"
use {omega}/language/core/numeric/integer.omg;

machine is_negative<T>(x: T) -> bool8
requires |integer|::is_signed_integer::<T>() {
    x < 0
}

machine is_nonzero<T>(x: T) -> bool8
requires |integer|::is_integer::<T>() {
    x != 0
}

machine main() crashes? Trap {
    let ok: bool8 =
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
        && !|integer|::is_integer::<bool8>()
        && !|integer|::is_integer::<f64>()
        && is_negative::<i8>(-1i8)
        && !is_negative::<i13>(0i13)
        && is_nonzero::<u13>(5u13)
        && !is_nonzero::<u8>(0u8);
    transition ok {
        true -> {},
        false -> { crash Trap; },
    }
}",
    );

    // Unchecked arithmetic in a carrier-family generic definition must fail
    // once at the definition (overflow and `1` not fitting `i1`).
    let (command_output, report) = program::invoke(
        r"
use {omega}/language/core/numeric/integer.omg;

machine bad_add<T>(x: T) -> T requires |integer|::is_integer::<T>() {
    x + 1
}",
        &["--check"],
    );
    assert!(!command_output.status.success(), "{report}");
    assert!(report.contains("may overflow"), "{report}");

    // Unbounded `i` and `u` form in source and support comparisons and domains.
    let (command_output, report) = program::invoke(
        r"
domain u::Pos requires self != 0;

machine nonzero_u(x: u) -> bool8 { x != 0 }
machine nonzero_i(x: i) -> bool8 { x != 0 }
machine lt_i(x: i) -> bool8 { x < 0 }
machine pos_u(x: u) -> u in Pos requires x != 0 { x as +Pos }",
        &["--check"],
    );
    assert!(command_output.status.success(), "{report}");
}

#[test]
fn const_expressions_closed_by_machine_specialization_settle_widths_extents_and_record_fields() {
    fn assert_refusal(source: &str, fragments: &[&str]) {
        let (command_output, report) = program::invoke(source, &["--check"]);
        assert_eq!(command_output.status.code(), Some(1), "{source}\n{report}");
        let stderr = String::from_utf8_lossy(&command_output.stderr);
        let first = stderr
            .lines()
            .find_map(|line| line.trim_start().strip_prefix("error: "));
        assert!(
            first.is_some_and(|reason| fragments.iter().all(|fragment| reason.contains(*fragment))),
            "expected {fragments:?} in the first error for {source}\n{report}"
        );
    }

    // Positive cases: `bits::<T>()` closed by specialization in an integer
    // width (`u<bits::<T>()>`), a fixed array extent (`[u8; bits::<T>()]`),
    // and a generic record field (`data Box<T> { value: u<bits::<T>()>; }`).
    program::assert_silent_return(
        r"
machine bits<T>() -> u64 ensures result == 13u64 { 13u64 }

machine direct(x: u<bits::<bool8>()>) -> u<bits::<bool8>()> { x }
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
    let b: u13 = keep::<bool8>(5u13);
    let arr: [u8; 13] = [7u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8];
    let c: u8 = first_byte::<bool8>(arr);
    let boxed: Box<bool8> = Box::<bool8> { value: 9u13 };
    let d: u13 = unbox::<bool8>(boxed);
    let wrapped: Arr<bool8> = Arr::<bool8> { bytes: arr };
    let e: u8 = head_arr::<bool8>(wrapped);
    transition a == 5u13 && b == 5u13 && c == 7u8 && d == 9u13 && e == 7u8 {
        true -> {},
        false -> { crash Trap; },
    }
}",
    );

    // Negative twin 1: noninteger width (`bool`) in specialized width, extent,
    // and generic record field.
    for case in [
        r"
machine flag<T>() -> bool8 { true }
machine keep<T>(x: u<flag::<T>()>) -> u<flag::<T>()> { x }
machine main() { let _: u13 = keep::<bool8>(5u13); }",
        r"
machine flag<T>() -> bool8 { true }
data Box<T> { value: u<flag::<T>()>; }
machine main() { let _: Box<bool8> = Box::<bool8> { value: 1u1 }; }",
    ] {
        assert_refusal(
            case,
            &["const argument for `width` of `u`", "`bool8`", "`u64`"],
        );
    }

    assert_refusal(
        r"
machine flag<T>() -> bool8 { true }
machine first_byte<T>(bytes: [u8; flag::<T>()]) -> u8 { bytes[0u64] }
machine main() { let arr: [u8; 1] = [7u8]; let _: u8 = first_byte::<bool8>(arr); }",
        &["a fixed-array extent requires an integer, found `bool8`"],
    );

    // Negative twin 2: zero width (`0u64`) in specialized width and generic record field,
    // plus an unproved open width without a positivity postcondition.
    for case in [
        r"
machine zero<T>() -> u64 ensures result == 0u64 { 0u64 }
machine keep<T>(x: u<zero::<T>()>) -> u<zero::<T>()> { x }
machine main() { let _: u1 = keep::<bool8>(0u1); }",
        r"
machine zero<T>() -> u64 ensures result == 0u64 { 0u64 }
data Box<T> { value: u<zero::<T>()>; }
machine main() { let _: Box<bool8> = Box::<bool8> { value: 0u1 }; }",
    ] {
        assert_refusal(case, &["positive u64"]);
    }
    assert_refusal(
        r"
machine unproved<T>() -> u64 { 13u64 }
machine keep<T>(x: u<unproved::<T>()>) -> u<unproved::<T>()> { x }
machine main() { let _: u13 = keep::<bool8>(5u13); }",
        &["is positive"],
    );

    // Negative twin 3: mismatched concrete carrier for specialized width, extent,
    // and generic record field.
    let scalar_mismatch = &["scalar carrier `u12` but its context requires `u13`"];
    assert_refusal(
        r"
machine bits<T>() -> u64 ensures result == 13u64 { 13u64 }
machine keep<T>(x: u<bits::<T>()>) -> u<bits::<T>()> { x }
machine main() { let _: u13 = keep::<bool8>(5u12); }",
        scalar_mismatch,
    );
    assert_refusal(
        r"
machine bits<T>() -> u64 ensures result == 13u64 { 13u64 }
machine first_byte<T>(bytes: [u8; bits::<T>()]) -> u8 { bytes[0u64] }
machine main() { let arr: [u8; 12] = [7u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8]; let _: u8 = first_byte::<bool8>(arr); }",
        &["expects an array with 13 elements but the supplied array has 12"],
    );
    assert_refusal(
        r"
machine bits<T>() -> u64 ensures result == 13u64 { 13u64 }
data Box<T> { value: u<bits::<T>()>; }
machine main() { let _: Box<bool8> = Box::<bool8> { value: 5u12 }; }",
        scalar_mismatch,
    );
}

#[test]
fn core_fixed_width_queries_cover_every_positive_width_aliases_open_callers_and_reject_invalid() {
    // Positive: standard (`u8`, `i8`, `u32`), 1-bit (`u1`, `i1`), non-power-of-two
    // (`u13`, `i13`), wide (`i257`, `u257`), transparent aliases, open callers
    // constrained to `u8 || i8`, and parameterized `u<N>`.
    program::assert_silent_return(
        r"
use {omega}/language/core/numeric/integer.omg;

data Word13 = u13;
data WideSigned = i257;

machine byte_width<T>() -> u64
requires T == u8 || T == i8
ensures result == 8u64
{
    |integer|::width_bits::<T>()
}

machine word13_width<T>() -> u64
requires T == u13 || T == i13
ensures result == 13u64
{
    |integer|::width_bits::<T>()
}

machine param_width<const N: u64>() -> u64
requires N > 0u64
ensures result == N
{
    |integer|::width_bits::<u<N>>()
}

machine computed_carrier(x: u<|integer|::width_bits::<u13>()>) -> u13 { x }

machine main() crashes? Trap {
    let min_u1: u1 = |integer|::min::<u1>();
    let max_u1: u1 = |integer|::max::<u1>();
    let min_i1: i1 = |integer|::min::<i1>();
    let max_i1: i1 = |integer|::max::<i1>();
    let min_u13: u13 = |integer|::min::<Word13>();
    let max_u13: u13 = |integer|::max::<Word13>();
    let headroom_u13: u13 = max_u13 - 8191u13;
    let min_i13: i13 = |integer|::min::<i13>();
    let max_i13: i13 = |integer|::max::<i13>();
    let max_u32: u32 = |integer|::max::<u32>();
    let headroom_u32: u32 = max_u32 - 0xFFFF_FFFFu32;
    let min_i257: i257 = |integer|::min::<WideSigned>();
    let max_i257: i257 = |integer|::max::<WideSigned>();
    let expected_min_i257: i257 =
        -115792089237316195423570985008687907853269984665640564039457584007913129639936i257;
    let expected_max_i257: i257 =
        115792089237316195423570985008687907853269984665640564039457584007913129639935i257;

    let ok: bool8 =
        |integer|::width_bits::<u1>() == 1u64
        && |integer|::width_bits::<i1>() == 1u64
        && |integer|::width_bits::<u8>() == 8u64
        && |integer|::width_bits::<Word13>() == 13u64
        && |integer|::width_bits::<WideSigned>() == 257u64
        && byte_width::<u8>() == 8u64
        && byte_width::<i8>() == 8u64
        && word13_width::<u13>() == 13u64
        && word13_width::<i13>() == 13u64
        && param_width::<19u64>() == 19u64
        && computed_carrier(7u13) == 7u13
        && !|integer|::is_signed::<u1>()
        && |integer|::is_signed::<i1>()
        && !|integer|::is_signed::<Word13>()
        && |integer|::is_signed::<WideSigned>()
        && min_u1 == 0u1 && max_u1 == 1u1
        && min_i1 == -1i1 && max_i1 == 0i1
        && min_u13 == 0u13 && headroom_u13 == 0u13
        && min_i13 == -4096i13 && max_i13 == 4095i13
        && headroom_u32 == 0u32
        && min_i257 == expected_min_i257
        && max_i257 == expected_max_i257;
    transition ok {
        true -> {},
        false -> { crash Trap; },
    }
}",
    );

    // Negative twins: qualified carriers, qualified aliases, unbounded `i`/`u`,
    // and nonintegers (`bool`, `f64`, `address`, nominal record) must all reject.
    for (label, source) in [
        (
            "qualified domain on width_bits",
            r"
use {omega}/language/core/numeric/integer.omg;
domain u8::Pos requires self > 0u8;
machine main() { let _: u64 = |integer|::width_bits::<u8 in Pos>(); }",
        ),
        (
            "qualified policy on max",
            r"
use {omega}/language/core/numeric/integer.omg;
use {omega}/language/core/numeric/numeric_policy.omg;
machine main() { let _: u8 in |numeric_policy|::Wrapping = |integer|::max::<u8 in |numeric_policy|::Wrapping>(); }",
        ),
        (
            "qualified alias on min",
            r"
use {omega}/language/core/numeric/integer.omg;
domain u8::Pos requires self > 0u8;
data PosByte = u8 in Pos;
machine main() { let _: PosByte = |integer|::min::<PosByte>(); }",
        ),
        (
            "qualified domain on is_signed",
            r"
use {omega}/language/core/numeric/integer.omg;
domain i13::NonZero requires self != 0i13;
machine main() { let _: bool8 = |integer|::is_signed::<i13 in NonZero>(); }",
        ),
        (
            "unbounded u on width_bits",
            r"
use {omega}/language/core/numeric/integer.omg;
machine main() { let _: u64 = |integer|::width_bits::<u>(); }",
        ),
        (
            "unbounded i on max",
            r"
use {omega}/language/core/numeric/integer.omg;
machine main() { let _: i = |integer|::max::<i>(); }",
        ),
        (
            "bool8 on width_bits",
            r"
use {omega}/language/core/numeric/integer.omg;
machine main() { let _: u64 = |integer|::width_bits::<bool8>(); }",
        ),
        (
            "f64 on is_signed",
            r"
use {omega}/language/core/numeric/integer.omg;
machine main() { let _: bool8 = |integer|::is_signed::<f64>(); }",
        ),
        (
            "nominal record on width_bits",
            r"
use {omega}/language/core/numeric/integer.omg;
data Wrap { value: u8; }
machine main() { let _: u64 = |integer|::width_bits::<Wrap>(); }",
        ),
        (
            "open fixed_width without unqualified premise",
            r"
use {omega}/language/core/numeric/integer.omg;
machine bad<T>() -> u64
requires |integer|::is_fixed_width_integer::<T>()
{
    |integer|::width_bits::<T>()
}",
        ),
    ] {
        let (command_output, report) = program::invoke(source, &["--check"]);
        assert!(
            !command_output.status.success(),
            "{label} must reject:\n{report}"
        );
        assert!(
            report.contains("carrier().fixed_width && !carrier().qualified")
                || report.contains("integer carrier")
                || report.contains("carrier family"),
            "{label} rejected for an unexpected reason:\n{report}"
        );
    }
}
