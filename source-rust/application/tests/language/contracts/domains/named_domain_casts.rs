// Verifies named domain casts (`as =Keep -Remove +Add`), slice-element domain casts,
// ancestor checks, and mutable/shared view repair across Psi and native (`wiki/spec/language/domains.md#domain-casts`).

#[path = "../../../support/project.rs"]
mod project;

use std::process::Output;

fn check_source(source: &str) -> (Output, String) {
    let scratch = project::stage("named-domain-casts-check", &[("main.omg", source)]);
    let output = project::omega(scratch.path(), &["--check", "main.omg"]);
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    (output, report)
}

fn assert_source_silent_return(source: &str) {
    let scratch = project::stage("named-domain-casts-run", &[("main.omg", source)]);
    let observed = scratch.path().join("observed");
    let interpreted = project::omega(
        scratch.path(),
        &["run", "--outputs", observed.to_str().unwrap(), "main.omg"],
    );
    assert!(
        interpreted.status.success(),
        "Psi run failed: {interpreted:?}"
    );
    let termination = std::fs::read_to_string(observed.join("termination.tsv")).unwrap();
    assert_eq!(termination.trim_end(), "psi\treturn", "{termination}");
    let built = project::build_and_run(scratch.path(), &["main.omg"]);
    assert_eq!(
        built.status.code(),
        Some(0),
        "native execution failed: {built:?}"
    );
    assert_eq!(
        std::fs::read(observed.join("stdout")).unwrap(),
        built.stdout
    );
    assert_eq!(
        std::fs::read(observed.join("stderr")).unwrap(),
        built.stderr
    );
}

#[test]
fn accounting_and_aliases_agree_on_psi_and_native() {
    assert_source_silent_return(
        r"
domain i32::Km;
domain i32::Positive requires self > 0;
domain i32::PositiveB requires self > 0;
domain i32::Degrees;
domain i32::Usable = Km & Positive;

data Parcel { n: u16; }
domain Parcel::PosA requires self.n > 0u16;
domain Parcel::PosB requires self.n > 0u16;

machine swap_parcel(x: Parcel in PosA) -> Parcel in PosB {
    x as -PosA +PosB
}

machine main() crashes? Trap {
    let trip: i32 in Km & Positive = 5 as +Km +Positive;
    let length: i32 in Km = trip as =Km -Positive;
    let deg: i32 in Degrees = length as -Km +Degrees;
    let kept_fact: i32 in PositiveB = (trip as -Km =Positive) as -Positive +PositiveB;
    let aliased: i32 in Usable = 3 as +Usable;
    let plain_a: i32 = aliased as -Usable;
    let plain_b: i32 = deg as -Degrees;
    let plain_c: i32 = kept_fact as -PositiveB;
    let parcel_a: Parcel in PosA = Parcel { n: 9u16 } as +PosA;
    let parcel_b: Parcel in PosB = swap_parcel(parcel_a);
    let ok: bool8 = plain_a == 3 && plain_b == 5 && plain_c == 5 && parcel_b.n == 9u16;
    transition ok {
        true -> done(),
        _ -> fail()
    }
    machine done() {}
    machine fail() crashes? Trap { crash Trap; }
}
",
    );

    for (name, cast_expr, expected_domain) in [
        ("unlisted", "trip as =Km", "Positive"),
        ("add_present", "trip as +Km =Positive", "Km"),
        ("remove_absent", "length as =Km -Positive", "Positive"),
        ("duplicate_alias_member", "trip as -Usable -Km", "Km"),
    ] {
        let source = format!(
            "domain i32::Km;
             domain i32::Positive requires self > 0;
             domain i32::Usable = Km & Positive;
             machine main() {{
                 let trip: i32 in Km & Positive = 5 as +Km +Positive;
                 let length: i32 in Km = trip as =Km -Positive;
                 let bad: i32 in Km = {cast_expr};
                 let _plain: i32 = bad as -Km;
             }}"
        );
        let (output, report) = check_source(&source);
        assert!(!output.status.success(), "{name} must reject: {report}");
        assert!(
            report.contains(expected_domain),
            "{name} must name `{expected_domain}`: {report}"
        );
    }
}

#[test]
fn literals_and_implicit_weakening_agree_on_psi_and_native() {
    assert_source_silent_return(
        r"
domain i32::Km;
domain i32::Positive requires self > 0;
data Leg { d: i32 in Km; }

machine take(d: i32 in Km) -> i32 ensures result == (d as -Km) {
    d as -Km
}

machine pick(flag: bool8) -> i32 in Positive
ensures (result as -Positive) <= 2
{
    match flag {
        true -> 1 as +Positive,
        false -> 2 as +Positive
    }
}

machine main() crashes? Trap {
    let a: i32 in Km = 5 as +Km;
    let leg: Leg = Leg { d: 6 as +Km };
    let joined: i32 in Positive = pick(true);
    let total: i32 = take(4 as +Km) + (a as -Km) + (leg.d as -Km) + (joined as -Positive);
    transition total == 16 {
        true -> done(),
        _ -> fail()
    }
    machine done() {}
    machine fail() crashes? Trap { crash Trap; }
}
",
    );

    for (name, extra, body) in [
        (
            "bare_let",
            "",
            "let a: i32 in Km = 5; let _p: i32 = a as -Km;",
        ),
        ("bare_arg", "", "let _p: i32 = take(5);"),
        (
            "bare_field",
            "",
            "let leg: Leg = Leg { d: 5 }; let _p: i32 = leg.d as -Km;",
        ),
        (
            "bare_return",
            "machine return_km() -> i32 in Km { 5 }",
            "let _p: i32 = return_km() as -Km;",
        ),
        ("weaken_let", "", "let _plain: i32 = pos;"),
        ("weaken_arg", "", "let _plain: i32 = take_plain(pos);"),
        (
            "weaken_field",
            "",
            "let holder: PlainLeg = PlainLeg { d: pos }; let _p: i32 = holder.d;",
        ),
        (
            "weaken_return",
            "machine ret_plain(p: i32 in Positive) -> i32 { p }",
            "let _p: i32 = ret_plain(pos);",
        ),
        (
            "weaken_arm",
            "",
            "let _p: i32 = match flag { true -> pos, false -> 1 };",
        ),
        (
            "arm_domain_mismatch",
            "",
            "let _k: i32 in Km = match flag { true -> km, false -> both };",
        ),
    ] {
        let source = format!(
            "domain i32::Km;
             domain i32::Positive requires self > 0;
             data Leg {{ d: i32 in Km; }}
             data PlainLeg {{ d: i32; }}
             machine take(d: i32 in Km) -> i32 {{ d as -Km }}
             machine take_plain(d: i32) -> i32 {{ d }}
             {extra}
             machine main() {{
                 let flag: bool8 = true;
                 let pos: i32 in Positive = 3 as +Positive;
                 let km: i32 in Km = 4 as +Km;
                 let both: i32 in Km & Positive = 5 as +Km +Positive;
                 {body}
             }}"
        );
        let (output, report) = check_source(&source);
        assert!(!output.status.success(), "{name} must reject: {report}");
    }
}

#[test]
fn carrier_casts_grouping_and_retired_targets_agree_on_psi_and_native() {
    assert_source_silent_return(
        r"
domain<T> T::Metres;
domain i32::Km;

machine main() crashes? Trap {
    let near: i32 in Metres = 5 as +Metres;
    let far: i64 in Metres = near as -Metres as i64 +Metres;
    let byte: u8 = 7u8;
    let bumped: u32 = (byte as u32) + 1u32;
    let dist: i32 in Km = 10 as +Km;
    let adj: i32 = (dist as -Km) + 3;
    let exact_frac: u32 = ((5 / 2) * 2) as u32;
    let ok: bool8 = (far as -Metres) == 5i64 && bumped == 8u32 && adj == 13 && exact_frac == 5u32;
    transition ok {
        true -> done(),
        _ -> fail()
    }
    machine done() {}
    machine fail() crashes? Trap { crash Trap; }
}
",
    );

    for (name, source, expected_fragment) in [
        (
            "qualified_carrier",
            "domain<T> T::Metres;
             machine main() {
                 let near: i32 in Metres = 5 as +Metres;
                 let _x: i64 = near as i64;
             }",
            "Metres",
        ),
        (
            "qualified_carrier_plus",
            "domain<T> T::Metres;
             machine main() {
                 let near: i32 in Metres = 5 as +Metres;
                 let _x: i64 in Metres = near as i64 +Metres;
             }",
            "Metres",
        ),
        (
            "carrier_keep",
            "domain<T> T::Metres;
             machine main() {
                 let near: i32 in Metres = 5 as +Metres;
                 let _x: i64 in Metres = near as i64 =Metres;
             }",
            "can only add domains",
        ),
        (
            "carrier_remove_add",
            "domain<T> T::Metres;
             machine main() {
                 let near: i32 in Metres = 5 as +Metres;
                 let _x: i64 in Metres = near as i64 -Metres +Metres;
             }",
            "can only add domains",
        ),
        (
            "policy_same_carrier",
            "use {omega}/language/core/numeric/numeric_policy.omg;
             machine main() {
                 let x: i32 in |numeric_policy|::Wrapping = 5 as + |numeric_policy|::Wrapping;
                 let _p: i32 = x as i32;
             }",
            "this cast names a carrier",
        ),
        (
            "retired_as_t_in_d",
            "domain i32::Km;
             machine main() {
                 let _x: i32 in Km = 5 as i32 in Km;
             }",
            "cast syntax `as T in D` has been removed",
        ),
        (
            "retired_as_t_colon_d",
            "domain i32::Positive requires self > 0;
             machine main() {
                 let _x: i32 in Positive = 5 as i32::Positive;
             }",
            "as +Positive",
        ),
        (
            "unparenthesized_carrier_arith",
            "machine main() {
                 let x: u16 = 3u16;
                 let _y: u32 = x as u32 + 1u32;
             }",
            "parenthesize the cast for arithmetic",
        ),
        (
            "unparenthesized_domain_arith",
            "domain i32::Km;
             machine main() {
                 let x: i32 in Km = 3 as +Km;
                 let _y: i32 = x as -Km + 1;
             }",
            "parenthesize the cast for arithmetic",
        ),
        (
            "non_integral_anonymous_as",
            "machine main() {
                 let _x: u32 = (5 / 2) as u32;
             }",
            "",
        ),
    ] {
        let (output, report) = check_source(source);
        assert!(!output.status.success(), "{name} must reject: {report}");
        if !expected_fragment.is_empty() {
            assert!(
                report.contains(expected_fragment),
                "{name} must contain `{expected_fragment}`: {report}"
            );
        }
    }
}

#[test]
fn ancestors_agree_on_psi_and_native() {
    assert_source_silent_return(
        r"
domain i32::Positive requires self > 0;
domain i32::Positive::Small requires self < 100;

machine main() crashes? Trap {
    let small: i32 in Positive::Small = 7 as +Positive::Small;
    let explicit_fwd: i32 in Positive::Small = 8 as +Positive +Positive::Small;
    let explicit_rev: i32 in Positive::Small = 9 as +Positive::Small +Positive;
    let positive: i32 in Positive = small as =Positive -Positive::Small;
    let again: i32 in Positive::Small = positive as +Positive::Small;
    let sum: i32 = (explicit_fwd as -Positive -Positive::Small)
        + (explicit_rev as -Positive::Small -Positive)
        + (again as -Positive -Positive::Small);
    transition sum == 24 {
        true -> done(),
        _ -> fail()
    }
    machine done() {}
    machine fail() crashes? Trap { crash Trap; }
}
",
    );

    for (name, body) in [
        (
            "orphan_keep",
            "let _x: i32 in Positive::Small = small as -Positive =Positive::Small;",
        ),
        (
            "conflict_add",
            "let _x: i32 in Positive::Small = positive as -Positive +Positive::Small;",
        ),
    ] {
        let source = format!(
            "domain i32::Positive requires self > 0;
             domain i32::Positive::Small requires self < 100;
             machine main() {{
                 let small: i32 in Positive::Small = 7 as +Positive::Small;
                 let positive: i32 in Positive = small as =Positive -Positive::Small;
                 {body}
             }}"
        );
        let (output, report) = check_source(&source);
        assert!(!output.status.success(), "{name} must reject: {report}");
    }
}

#[test]
fn operators_and_contracts_agree_on_psi_and_native() {
    assert_source_silent_return(
        r"
use {omega}/language/core/numeric/numeric_policy.omg;

domain u16::Small requires self < 100u16;

machine > Small::greater(left: u16 in Small, right: u16) -> bool8
ensures result == ((left as -Small) > right)
{
    (left as -Small) > right
}

machine main() crashes? Trap {
    let s: u16 in Small = 42u16 as +Small;
    let w: u16 in |numeric_policy|::Wrapping = 65535u16 as + |numeric_policy|::Wrapping;
    let w2: u16 in |numeric_policy|::Wrapping = w + 1u16;
    let ok: bool8 = (s > 10u16) && !(s > 50u16) && (w2 == 0u16);
    transition ok {
        true -> done(),
        _ -> fail()
    }
    machine done() {}
    machine fail() crashes? Trap { crash Trap; }
}
",
    );

    for (name, source) in [
        (
            "builtin_cmp_body",
            "domain u16::Small requires self < 100u16;
             machine cmp(a: u16 in Small, b: u16) -> bool8 { a > b }
             machine main() { let _ok: bool8 = cmp(5u16 as +Small, 2u16); }",
        ),
        (
            "builtin_add_body",
            "domain i32::Km;
             machine add(a: i32 in Km, b: i32) -> i32 { a + b }
             machine main() { let _v: i32 = add(5 as +Km, 2); }",
        ),
        (
            "suffixed_policy_op",
            "domain u32::Km;
             machine add(a: u32 in Km, b: u32) -> u32 { a +% b }
             machine main() { let _v: u32 = add(5u32 as +Km, 2u32); }",
        ),
        (
            "builtin_cmp_contract",
            "domain u16::Small requires self < 100u16;
             machine check(a: u16 in Small, b: u16) -> u16 requires a > b { a as -Small }
             machine main() { let _v: u16 = check(5u16 as +Small, 0u16); }",
        ),
    ] {
        let (output, report) = check_source(source);
        assert!(!output.status.success(), "{name} must reject: {report}");
    }
}

#[test]
fn mutable_and_shared_views_agree_on_psi_and_native() {
    assert_source_silent_return(
        r"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;
data Trip { v: i32; }
domain Trip::Km;
domain Trip::Positive requires self.v > 0;

domain i32::SKm;
domain i32::SPositive requires self > 0;
domain u32::Issued access |layout|::IssuedBy<|reflect|::callable(make_issued)>;

machine reset_rec(n: @mutable Trip) ensures n.v == 1 { n.v = 1; }
machine read_rec(t: @Trip) -> i32 ensures result == t.v { t.v }
machine read_rec_km(t: @Trip in Km) -> i32 ensures result == t.v { t.v }
machine measure_rec(d: Trip in Km & Positive) -> i32 ensures result == d.v { d.v }

machine reset_scalar(n: @mutable i32) ensures $n == 1 { $n = 1; }
machine bump_skm(n: @mutable i32 in SKm) ensures ($n as -SKm) == 2 { $n = 2 as +SKm; }
machine leaf_scalar(n: @mutable i32) ensures $n == 3 { $n = 3; }
machine mid_scalar(n: @mutable i32 in SPositive) ensures ($n as -SPositive) == 3 {
    leaf_scalar(n as -SPositive);
}
machine read_scalar(n: @i32) -> i32 ensures result == $n { $n }
machine read_scalar_km(n: @i32 in SKm) -> i32 ensures result == ($n as -SKm) { $n as -SKm }
machine measure_scalar(d: i32 in SKm & SPositive) -> i32 ensures result == (d as -SKm -SPositive) {
    d as -SKm -SPositive
}

machine touch_u32(t: @mutable u32) ensures $t == 11u32 { $t = 11u32; }
machine make_issued() -> u32 in Issued ensures (result as -Issued) == 11u32 {
    mutable tok: u32 in Issued = 1u32 as +Issued;
    touch_u32(@mutable tok as -Issued);
    tok
}

machine main() crashes? Trap {
    mutable trip: Trip in Km & Positive = Trip { v: 5 } as +Km +Positive;
    reset_rec(@mutable trip as -Km -Positive);
    let r1: i32 = read_rec(@trip as -Km -Positive);
    let r2: i32 = read_rec_km(@trip as =Km -Positive);
    let view_r: @mutable Trip = @mutable trip as -Km -Positive;
    view_r.v = 0;
    view_r.v = 2;
    let r3: i32 = measure_rec(trip);

    mutable s: i32 in SKm & SPositive = 5 as +SKm +SPositive;
    reset_scalar(@mutable s as -SKm -SPositive);
    bump_skm(@mutable s as =SKm -SPositive);
    mid_scalar(@mutable s as -SKm =SPositive);
    let s1: i32 = read_scalar(@s as -SKm -SPositive);
    let s2: i32 = read_scalar_km(@s as =SKm -SPositive);
    let view_s: @mutable i32 = @mutable s as -SKm -SPositive;
    $view_s = 0;
    $view_s = 4;
    let s3: i32 = measure_scalar(s);

    let issued: u32 in Issued = make_issued();
    let ok: bool8 = r1 == 1 && r2 == 1 && r3 == 2
        && s1 == 3 && s2 == 3 && s3 == 4
        && (issued as -Issued) == 11u32;
    transition ok {
        true -> done(),
        _ -> fail()
    }
    machine done() {}
    machine fail() crashes? Trap { crash Trap; }
}
",
    );

    for (name, source) in [
        (
            "unrepaired_record_use",
            "data Trip { v: i32; }
             domain Trip::Km;
             domain Trip::Positive requires self.v > 0;
             machine scribble(n: @mutable Trip) { n.v = 0; }
             machine measure(d: Trip in Km & Positive) -> i32 { d.v }
             machine main() {
                 mutable trip: Trip in Km & Positive = Trip { v: 5 } as +Km +Positive;
                 scribble(@mutable trip as -Km -Positive);
                 let _v: i32 = measure(trip);
             }",
        ),
        (
            "unrepaired_scalar_use",
            "domain i32::Km;
             domain i32::Positive requires self > 0;
             machine scribble(n: @mutable i32) { $n = 0; }
             machine measure(d: i32 in Km & Positive) -> i32 { d as -Km -Positive }
             machine main() {
                 mutable trip: i32 in Km & Positive = 5 as +Km +Positive;
                 scribble(@mutable trip as -Km -Positive);
                 let _v: i32 = measure(trip);
             }",
        ),
        (
            "unrepaired_scalar_handback",
            "domain i32::Km;
             domain i32::Positive requires self > 0;
             machine scribble(n: @mutable i32) { $n = 0; }
             machine caller(trip: @mutable i32 in Km & Positive) {
                 scribble(trip as -Km -Positive);
             }
             machine main() {
                 mutable trip: i32 in Km & Positive = 5 as +Km +Positive;
                 caller(@mutable trip);
             }",
        ),
        (
            "unrepaired_record_handback",
            "data Trip { v: i32; }
             domain Trip::Km;
             domain Trip::Positive requires self.v > 0;
             machine scribble(n: @mutable Trip) { n.v = 0; }
             machine caller(trip: @mutable Trip in Km & Positive) {
                 scribble(trip as -Km -Positive);
             }
             machine main() {
                 mutable trip: Trip in Km & Positive = Trip { v: 5 } as +Km +Positive;
                 caller(@mutable trip);
             }",
        ),
        (
            "unrepaired_scalar_completion",
            "domain i32::Km;
             domain i32::Positive requires self > 0;
             machine scribble(n: @mutable i32) { $n = 0; }
             machine main() {
                 mutable trip: i32 in Km & Positive = 5 as +Km +Positive;
                 scribble(@mutable trip as -Km -Positive);
             }",
        ),
        (
            "unrepaired_record_completion",
            "data Trip { v: i32; }
             domain Trip::Km;
             domain Trip::Positive requires self.v > 0;
             machine scribble(n: @mutable Trip) { n.v = 0; }
             machine main() {
                 mutable trip: Trip in Km & Positive = Trip { v: 5 } as +Km +Positive;
                 scribble(@mutable trip as -Km -Positive);
             }",
        ),
        (
            "routed_record_outside_route",
            "use {omega}/language/core/memory/layout.omg;
             use {omega}/language/core/types/reflect.omg as reflect;
             data Token { id: u32; }
             domain Token::Issued access |layout|::IssuedBy<|reflect|::callable(make)>;
             machine make() -> Token in Issued { Token { id: 1u32 } as +Issued }
             machine touch(t: @mutable Token) { t.id = 2u32; }
             machine main() {
                 mutable tok: Token in Issued = make();
                 touch(@mutable tok as -Issued);
             }",
        ),
        (
            "routed_scalar_outside_route",
            "use {omega}/language/core/memory/layout.omg;
             use {omega}/language/core/types/reflect.omg as reflect;
             domain u32::Issued access |layout|::IssuedBy<|reflect|::callable(make)>;
             machine make() -> u32 in Issued { 1u32 as +Issued }
             machine touch(t: @mutable u32) { $t = 2u32; }
             machine main() {
                 mutable tok: u32 in Issued = make();
                 touch(@mutable tok as -Issued);
             }",
        ),
        (
            "cleanup_domain_removal_by_value",
            "use {omega}/language/core/memory/layout.omg;
             use {omega}/language/core/types/reflect.omg;
             data Guard { v: i32; }
             machine release_guard(g: Guard) { let _v: i32 = g.v; }
             domain Guard::Held access |layout|::DroppedBy<|reflect|::callable(release_guard)>;
             machine main() {
                 let g: Guard in Held = Guard { v: 1 } as +Held;
                 let _p: Guard = g as -Held;
             }",
        ),
        (
            "cleanup_domain_removal_mut_ref",
            "use {omega}/language/core/memory/layout.omg;
             use {omega}/language/core/types/reflect.omg;
             data Guard { v: i32; }
             machine release_guard(g: Guard) { let _v: i32 = g.v; }
             domain Guard::Held access |layout|::DroppedBy<|reflect|::callable(release_guard)>;
             machine main() {
                 mutable g: Guard in Held = Guard { v: 1 } as +Held;
                 let _r: @mutable Guard = @mutable g as -Held;
             }",
        ),
    ] {
        let (output, report) = check_source(source);
        assert!(!output.status.success(), "{name} must reject: {report}");
    }
}

#[test]
fn slice_element_domain_casts_agree_on_psi_and_native() {
    assert_source_silent_return(
        r"
domain f32::Km;
domain i32::IKm;
domain i32::IMiles;
domain i32::Positive requires self > 0;
domain [i32 in IKm]::Tagged;
domain [i32]::PlainTagged;
data Point { x: i32; }
domain Point::Valid requires self.x > 0;

machine plain_distances<'a>(samples: @'a [f32 in Km]) -> @'a [f32] {
    samples as [-Km]
}

machine keep_km<'a>(samples: @'a [i32 in IKm & Positive]) -> @'a [i32 in IKm] {
    samples as [=IKm -Positive]
}

machine swap_unit<'a>(samples: @'a [i32 in IKm]) -> @'a [i32 in IMiles] {
    samples as [-IKm +IMiles]
}

machine plain_points<'a>(points: @'a [Point in Valid]) -> @'a [Point] {
    points as [-Valid]
}

machine drop_slice_then_elem<'a>(s: @'a [i32 in IKm] in Tagged) -> @'a [i32] {
    s as -Tagged as [-IKm]
}

machine drop_elem_then_tag<'a>(s: @'a [i32 in IKm]) -> @'a [i32] in PlainTagged {
    s as [-IKm] as +PlainTagged
}

machine zero_first(s: @mutable [i32]) requires s.length > 0 {
    s[0] = 0;
}

machine forward_km(s: @mutable [i32 in IKm]) requires s.length > 0 {
    zero_first(s as [-IKm]);
}

machine main() crashes? Trap {
    let d: [f32 in Km; 2] = [1.5f32 as +Km, 2.5f32 as +Km];
    let plain_d: @[f32] = plain_distances(@d[0..2]);

    let nums: [i32 in IKm & Positive; 2] = [10 as +IKm +Positive, 20 as +IKm +Positive];
    let kms: @[i32 in IKm] = keep_km(@nums[0..2]);
    let tagged_kms: @[i32 in IKm] in Tagged = kms as +Tagged;
    let plain_from_tagged: @[i32] = drop_slice_then_elem(tagged_kms);
    let plain_tagged: @[i32] in PlainTagged = drop_elem_then_tag(kms);
    let plain_untagged: @[i32] = plain_tagged as -PlainTagged;
    let miles: @[i32 in IMiles] = swap_unit(kms);

    let pts: [Point in Valid; 2] = [Point { x: 3 } as +Valid, Point { x: 4 } as +Valid];
    let plain_pts: @[Point] = plain_points(@pts[0..2]);

    mutable km_arr: [i32 in IKm; 2] = [7 as +IKm, 8 as +IKm];
    zero_first(@mutable km_arr[0..2] as [-IKm]);
    km_arr[0] = 9 as +IKm;
    forward_km(@mutable km_arr[0..2]);

    mutable pos_arr: [i32 in Positive; 2] = [1 as +Positive, 2 as +Positive];
    zero_first(@mutable pos_arr[0..2] as [-Positive]);
    pos_arr[0] = 5 as +Positive;
    pos_arr[1] = 6 as +Positive;

    let ok: bool8 =
        plain_d.length == 2
            && plain_from_tagged.length == 2
            && plain_from_tagged[0] == 10
            && plain_untagged.length == 2
            && plain_untagged[1] == 20
            && miles.length == 2
            && (miles[0] as -IMiles) == 10
            && plain_pts.length == 2
            && plain_pts[1].x == 4
            && (km_arr[0] as -IKm) == 0
            && (km_arr[1] as -IKm) == 8
            && (pos_arr[0] as -Positive) == 5
            && (pos_arr[1] as -Positive) == 6;
    transition ok {
        true -> done(),
        _ -> fail()
    }
    machine done() {}
    machine fail() crashes? Trap { crash Trap; }
}
",
    );

    for (name, source) in [
        (
            "unaccounted_element_domain",
            "domain i32::Km;
             domain i32::Positive requires self > 0;
             machine bad<'a>(s: @'a [i32 in Km & Positive]) -> @'a [i32] {
                 s as [-Km]
             }
             machine main() {}",
        ),
        (
            "non_slice_scalar",
            "domain i32::Km;
             machine bad(x: i32 in Km) -> i32 { x as [-Km] }
             machine main() {}",
        ),
        (
            "non_slice_borrowed_fixed_array",
            "domain i32::Km;
             machine bad<'a>(x: @'a [i32 in Km; 2]) -> @'a [i32; 2] { x as [-Km] }
             machine main() {}",
        ),
        (
            "unproved_element_predicate",
            "domain i32::Positive requires self > 0;
             machine bad<'a>(s: @'a [i32]) -> @'a [i32 in Positive] {
                 s as [+Positive]
             }
             machine main() {}",
        ),
        (
            "unproved_record_element_predicate",
            "data Point { x: i32; }
             domain Point::Valid requires self.x > 0;
             machine bad<'a>(s: @'a [Point]) -> @'a [Point in Valid] {
                 s as [+Valid]
             }
             machine main() {}",
        ),
        (
            "cleanup_domain_removal",
            "use {omega}/language/core/memory/layout.omg;
             use {omega}/language/core/types/reflect.omg;
             data Guard { v: i32; }
             machine release_guard(g: Guard) { let _v: i32 = g.v; }
             domain Guard::Held access |layout|::DroppedBy<|reflect|::callable(release_guard)>;
             machine bad<'a>(s: @'a [Guard in Held]) -> @'a [Guard] {
                 s as [-Held]
             }
             machine main() {}",
        ),
        (
            "mutable_slice_unrepaired_local_array",
            "domain i32::Positive requires self > 0;
             machine scribble(s: @mutable [i32]) requires s.length > 0 {
                 s[0] = 0;
             }
             machine main() {
                 mutable arr: [i32 in Positive; 2] = [1 as +Positive, 2 as +Positive];
                 scribble(@mutable arr[0..2] as [-Positive]);
                 let _x: i32 = arr[0] as -Positive;
             }",
        ),
        (
            "mutable_slice_unrepaired_formal",
            "domain i32::Positive requires self > 0;
             machine scribble(s: @mutable [i32]) requires s.length > 0 {
                 s[0] = 0;
             }
             machine caller(s: @mutable [i32 in Positive]) requires s.length > 0 {
                 scribble(s as [-Positive]);
             }
             machine main() {}",
        ),
        (
            "mutable_slice_direct_store_unrepaired",
            "domain i32::Positive requires self > 0;
             machine main() {
                 mutable arr: [i32 in Positive; 2] = [1 as +Positive, 2 as +Positive];
                 let view: @mutable [i32] = @mutable arr[0..2] as [-Positive];
                 view[0] = 0;
                 let _x: i32 = arr[0] as -Positive;
             }",
        ),
        (
            "routed_element_removal_outside_route",
            "use {omega}/language/core/memory/layout.omg;
             use {omega}/language/core/types/reflect.omg as reflect;
             domain u32::Issued access |layout|::IssuedBy<|reflect|::callable(make)>;
             machine make() -> u32 in Issued { 1u32 as +Issued }
             machine touch(s: @mutable [u32]) requires s.length > 0 { s[0] = 2u32; }
             machine main() {
                 mutable arr: [u32 in Issued; 2] = [make(), make()];
                 touch(@mutable arr[0..2] as [-Issued]);
             }",
        ),
        (
            "routed_element_addition_outside_route",
            "use {omega}/language/core/memory/layout.omg;
             use {omega}/language/core/types/reflect.omg as reflect;
             domain u32::Issued access |layout|::IssuedBy<|reflect|::callable(make)>;
             machine make() -> u32 in Issued { 1u32 as +Issued }
             machine bad<'a>(s: @'a [u32]) -> @'a [u32 in Issued] {
                 s as [+Issued]
             }
             machine main() {}",
        ),
        (
            "access_policy_element_removal",
            "use {omega}/language/core/memory/layout.omg as layout;
             use {omega}/language/core/memory/access.omg as plans;
             use {omega}/language/core/types/reflect.omg as reflection;
             data Ticket { number: u64; }
             domain Ticket::Controlled access TicketAccess;
             TicketAccess satisfies |layout|::AccessPolicy {
                 machine plan(schema: |reflection|::TypeSchema) -> |layout|::AccessPlan {
                     mutable plan: |layout|::AccessPlan = |plans|::new_plan(@schema, |layout|::Issuance::Anywhere);
                     |plans|::allow_readers(@mutable plan, |reflection|::field(Ticket::number), [|reflection|::callable(read_it)]);
                     plan
                 }
             }
             machine read_it(t: @Ticket in Controlled) -> u64 { t.number }
             machine bad<'a>(s: @'a [Ticket in Controlled]) -> @'a [Ticket] {
                 s as [-Controlled]
             }
             machine main() {}",
        ),
    ] {
        let (output, report) = check_source(source);
        assert!(!output.status.success(), "{name} must reject: {report}");
    }
}

#[test]
fn a_domain_checks_its_predicate_at_each_supplied_carrier() {
    const SOURCE: &str = r"
use {omega}/language/core/proof/foundation.omg as proof;

domain<T> T::Accepted requires |proof|::Identity::<T>(self, self);
data Envelope<T [copy]> [copy] { payload: T; }

machine main() crashes? Trap {
    let byte: Envelope<u8> in Accepted = Envelope { payload: 19u8 } as +Accepted;
    let wide: Envelope<u64> in Accepted = Envelope { payload: 21u64 } as +Accepted;
    match byte.payload == 19u8 && wide.payload == 21u64 {
        true -> {},
        false -> { crash Trap; },
    }
}
";
    assert_source_silent_return(SOURCE);

    let false_predicate = SOURCE.replace("(self, self);", "(self, self), false;");
    let (output, report) = check_source(&false_predicate);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove the value of this cast is in the domain it adds"),
        "{report}"
    );
}

#[test]
fn an_unused_carrier_generic_domain_still_checks_its_predicate() {
    let (output, report) =
        check_source("domain<T> T::Broken requires (1u8 / 0u8) == 1u8;\nmachine main() {}");
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("contract arithmetic is not proved total before its condition")
            && report.contains("machine `Broken`"),
        "{report}"
    );
}

#[test]
fn nested_membership_checks_every_predicate_in_expressions_and_patterns() {
    assert_source_silent_return(include_str!(
        "../../../fixtures/domains/run/nested_membership/main.omg"
    ));
}

#[test]
fn nested_membership_refuses_an_uncheckable_parent() {
    let source = include_str!("../../../fixtures/domains/run/nested_membership/main.omg")
        .replace(" requires self > 0", "");
    let (output, report) = check_source(&source);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("nominal domain membership without lowered carrier facts"),
        "{report}"
    );
}

#[test]
fn domain_integer_literal_comparison_preserves_the_qualification() {
    let source = r#"domain u32::Small requires self <= 100u32;
machine read(now: u32 in Small) -> bool8 { now > 100u32 }
machine main() crashes? Trap {
    let now: u32 in Small = 99u32 as +Small;
    match read(now) { true -> { crash Trap; }, false -> {} }
}
"#;
    assert_source_silent_return(source);
    let (output, report) = check_source(&source.replace("now > 100u32", "now + 1u32 > 100u32"));
    assert_eq!(output.status.code(), Some(1), "{report}");
}

#[test]
fn generic_array_fields_keep_distinct_markers_and_leave_plain_fields_alone() {
    let source = include_str!("../../../fixtures/domains/run/generic_marker_array/main.omg");
    assert_source_silent_return(source);
    let wrong_unit = source.replace("= 5u8 as +Speed", "= 5u8 as +Distance");
    let (output, report) = check_source(&wrong_unit);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("Speed"), "{report}");
}
