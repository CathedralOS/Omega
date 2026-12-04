//! Each domain cast changes the qualification of one value on one control
//! edge. Stage 05 writes the cast as a coercion row from the value before
//! the cast to a fresh block parameter that carries exactly the domains the
//! cast leaves, and the lowered-form checker follows that chain to decide
//! what a value is known to be a member of.
//!
//! The spec rule, `wiki/spec/language/domains.md`, "Domain-only casts": a
//! cast `value as =A -B +C` keeps the carrier, and "The result carries the
//! retained and added domains".

#[path = "../support/source_handoff.rs"]
mod program;

use program::{Program, Verdict};
use semantic_vocabulary::ValueId;
use terminal_psi::TerminalMachine;

fn chain(first: &str, second: &str) -> String {
    format!(
        "domain u8::A; domain u8::B; machine f(x: u8) -> u8 {{ \
         let both: u8 in A & B = x as +{first} +{second}; let only: u8 in B = both as -A =B; only as -B }}"
    )
}

/// The domain names in the qualification set of `value`, sorted.
fn domains_of(program: &Program, machine: &TerminalMachine, value: ValueId) -> Vec<String> {
    let set = machine
        .blocks
        .iter()
        .flat_map(|block| &block.parameters)
        .find(|parameter| parameter.id == value)
        .unwrap_or_else(|| panic!("{value:?} is a block parameter"))
        .qualifications;
    let catalog = &program.elaboration().module.types.scalar_qualifications;
    let mut names: Vec<_> = catalog
        .sets
        .iter()
        .find(|candidate| candidate.id == set)
        .map(|set| set.domains.clone())
        .unwrap_or_default()
        .iter()
        .map(|domain| {
            let declared = catalog
                .domains
                .iter()
                .find(|row| row.id == *domain)
                .unwrap();
            let text = program
                .elaboration()
                .module
                .identities
                .text(declared.identity)
                .unwrap()
                .to_owned();
            ["A", "B"]
                .into_iter()
                .find(|name| text.contains(&format!("path\\(u8::{name}\\)")))
                .unwrap_or_else(|| panic!("an unknown domain: {text}"))
                .to_owned()
        })
        .collect();
    names.sort();
    names
}

/// The first cast adds both domains on the same edge in either spelling.
/// Each subsequent cast consumes exactly the preceding edge's value.
#[test]
fn each_cast_edge_carries_the_previous_value_into_exactly_its_domains() {
    for (first, second) in [("A", "B"), ("B", "A")] {
        let program = Program::of(&chain(first, second));
        let f = program.machine("f");
        let x = f.contract.parameters[0].id;
        let coercions: Vec<_> = program
            .elaboration()
            .module
            .types
            .scalar_qualifications
            .coercions
            .iter()
            .filter(|row| row.machine == f.id)
            .collect();
        assert_eq!(coercions.len(), 3, "{coercions:?}");
        let mut previous = x;
        for row in &coercions {
            assert_eq!(row.source, previous, "{row:?}");
            previous = row.destination;
        }
        let sets: Vec<_> = coercions
            .iter()
            .map(|row| domains_of(&program, f, row.destination))
            .collect();
        assert_eq!(
            sets,
            [vec!["A", "B"], vec!["B"], vec![]],
            "+{first} +{second}"
        );
        program.judged(|_| {}).accepted();

        // A coercion that reads `x` again instead of the value the previous
        // cast produced.
        let skipped = coercions[1].edge;
        let verdict = program.judged(|lowered| {
            for row in &mut lowered.module.types.scalar_qualifications.coercions {
                if row.edge == skipped {
                    row.source = x;
                }
            }
        });
        let Verdict::Refused(refusal) = verdict else {
            panic!("the skipped coercion must be refused: {verdict:?}")
        };
        assert!(
            refusal
                .detail
                .contains("scalar coercion is not bound to its exact successor argument"),
            "{refusal:?}"
        );
    }
}

#[test]
fn a_simultaneous_cast_forms_the_complete_qualified_carrier() {
    for (adds, removes) in [
        ("+Selected +Positive", "-Positive -Selected"),
        ("+Positive +Selected", "-Selected -Positive"),
    ] {
        let program = Program::of(&format!(
            "domain u16::Positive requires self > 0u16;
             data Count = u16 in Positive;
             domain Count::Selected;
             machine make() -> Count in Selected {{ 7u16 as {adds} }}
             machine drop(x: Count in Selected) -> u16 {{ x as {removes} }}"
        ));
        let catalog = &program.elaboration().module.types.scalar_qualifications;
        for name in ["make", "drop"] {
            let machine = program.machine(name).id;
            assert_eq!(
                catalog
                    .coercions
                    .iter()
                    .filter(|row| row.machine == machine)
                    .count(),
                1
            );
        }
        program.judged(|_| {}).accepted();
    }
}

#[test]
fn structural_casts_keep_carrier_prerequisites_on_the_destination_place() {
    let source = "data Parcel { n: u16; }
         domain Parcel::Stored requires self.n > 0u16;
         data Kept = Parcel in Stored;
         domain Kept::Side;
         domain Parcel::Previous;
         machine gain(x: Parcel) -> Kept in Side requires x.n > 0u16 { x as +Side +Stored }
         machine replace(x: Parcel in Previous) -> Kept in Side requires x.n > 0u16 { x as -Previous +Stored +Side }
         machine lose(x: Kept in Side) -> Parcel { x as -Stored -Side }";
    let program = Program::of(source);
    let module = &program.elaboration().module;
    let changes = &module.types.structural_qualification_changes;
    for (name, count) in [("gain", 1), ("replace", 2), ("lose", 1)] {
        let machine = program.machine(name).id;
        assert_eq!(
            changes.iter().filter(|row| row.machine == machine).count(),
            count
        );
    }
    program.judged(|_| {}).accepted();
    Program::of(&source.replacen(" requires x.n > 0u16", "", 1))
        .judged(|_| {})
        .rejected();

    let side = module
        .types
        .structural_domains
        .iter()
        .find(|row| {
            row.required_memberships
                .as_ref()
                .is_some_and(|domains| !domains.is_empty())
        })
        .unwrap();
    let stored = module
        .types
        .structural_domains
        .iter()
        .find(|row| {
            row.semantic_domain == side.required_memberships.as_ref().unwrap()[0]
                && row.carrier == side.carrier
        })
        .unwrap();
    // A forged gain drops Stored on arrival. A forged erasure keeps Side alone.
    for name in ["gain", "lose"] {
        let changed = changes
            .iter()
            .find(|row| row.machine == program.machine(name).id)
            .unwrap();
        let mut altered = module.clone();
        let machine = altered
            .machines
            .iter_mut()
            .find(|machine| machine.id == changed.machine)
            .unwrap();
        let dest = machine
            .blocks
            .iter_mut()
            .flat_map(|block| &mut block.structural_parameters)
            .find(|param| param.place == changed.destination)
            .unwrap();
        if name == "gain" {
            assert!(dest.qualifications.contains(&stored.id));
            dest.qualifications.retain(|id| *id != stored.id);
        } else {
            assert!(dest.qualifications.is_empty());
            dest.qualifications.push(side.id);
        }
        let refusal =
            terminal_semantics::structural_qualifications::validate(&altered).unwrap_err();
        assert_eq!(
            refusal.detail,
            "a structural cast result lacks its required memberships"
        );
    }
}

#[test]
fn named_domain_cast_accounting_and_aliases() {
    // Exact two-domain accounting (`=`, `-`, `+`), predicate-preserving remove+add
    // (`-PositiveA +PositiveB` keeps `self > 0` without re-checking), and alias expansion.
    Program::of(
        "domain i32::Km;
         domain i32::Positive requires self > 0;
         domain i32::PositiveB requires self > 0;
         domain i32::Degrees;
         domain i32::Usable = Km & Positive;
         machine run() -> i32 {
             let trip: i32 in Km & Positive = 5 as +Km +Positive;
             let length: i32 in Km = trip as =Km -Positive;
             let deg: i32 in Degrees = length as -Km +Degrees;
             let kept_fact: i32 in PositiveB = (trip as -Km =Positive) as -Positive +PositiveB;
             let aliased: i32 in Usable = 3 as +Usable;
             let plain_a: i32 = aliased as -Usable;
             let plain_b: i32 = deg as -Degrees;
             let plain_c: i32 = kept_fact as -PositiveB;
             plain_a + plain_b + plain_c
         }",
    )
    .judged(|_| {})
    .accepted();

    // Unlisted attached domain, `+` of present, `-` of absent, and duplicate alias
    // constituent each reject and name the domain.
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
             machine run(trip: i32 in Km & Positive, length: i32 in Km) -> i32 {{
                 let bad: i32 in Km = {cast_expr};
                 bad as -Km
             }}"
        );
        let refusal = Program::try_of(&[("product/main.omg", &source)])
            .err()
            .unwrap_or_else(|| panic!("{name} must reject"));
        assert!(
            refusal.message.contains(expected_domain),
            "{name} should name {expected_domain}: {refusal:?}"
        );
    }
}

#[test]
fn named_domain_cast_literals_and_implicit_weakening() {
    Program::of(
        "domain i32::Km;
         domain i32::Positive requires self > 0;
         data Leg { d: i32 in Km; }
         machine take(d: i32 in Km) -> i32 ensures result == (d as -Km) { d as -Km }
         machine run(flag: bool) -> i32 {
             let a: i32 in Km = 5 as +Km;
             let leg: Leg = Leg { d: 5 as +Km };
             let joined: i32 in Positive = match flag {
                 true -> 1 as +Positive,
                 false -> 2 as +Positive
             };
             take(5 as +Km) + (a as -Km) + (leg.d as -Km) + (joined as -Positive)
         }",
    )
    .judged(|_| {})
    .accepted();

    // Bare literals never receive domains implicitly; predicate-only domains never
    // weaken implicitly at `let`, argument, field, return, or match arms.
    for (name, body) in [
        ("bare_let", "let a: i32 in Km = 5; a as -Km"),
        ("bare_arg", "take(5)"),
        ("bare_field", "let leg: Leg = Leg { d: 5 }; leg.d as -Km"),
        ("bare_return", "_ = return_km(); 0"),
        ("weaken_let", "let plain: i32 = pos; plain"),
        ("weaken_arg", "take_plain(pos)"),
        (
            "weaken_field",
            "let holder: PlainLeg = PlainLeg { d: pos }; holder.d",
        ),
        ("weaken_arm", "match flag { true -> pos, false -> 1 }"),
    ] {
        let extra = if name == "bare_return" {
            "machine return_km() -> i32 in Km { 5 }"
        } else {
            ""
        };
        let source = format!(
            "domain i32::Km;
             domain i32::Positive requires self > 0;
             data Leg {{ d: i32 in Km; }}
             data PlainLeg {{ d: i32; }}
             machine take(d: i32 in Km) -> i32 {{ d as -Km }}
             machine take_plain(d: i32) -> i32 {{ d }}
             {extra}
             machine run(flag: bool, pos: i32 in Positive) -> i32 {{ {body} }}"
        );
        match Program::try_of(&[("product/main.omg", &source)]) {
            Err(_) => {}
            Ok(program) => {
                let verdict = program.judged(|_| {});
                assert!(
                    !matches!(verdict, Verdict::Accepted),
                    "{name} must reject: {verdict:?}"
                );
            }
        }
    }
}

#[test]
fn named_domain_cast_carrier_and_retired_targets() {
    Program::of(
        "domain<T> T::Metres;
         machine run() -> i64 {
             let near: i32 in Metres = 5 as +Metres;
             let far: i64 in Metres = near as -Metres as i64 +Metres;
             far as -Metres
         }",
    )
    .judged(|_| {})
    .accepted();

    // Carrier cast on a qualified operand rejects for both same-carrier and
    // cross-carrier targets.
    for (name, source) in [
        (
            "qualified_carrier",
            "domain<T> T::Metres;
             machine run(near: i32 in Metres) -> i64 { near as i64 }",
        ),
        (
            "same_carrier_generic_domain",
            "domain<T> T::Policy;
             machine run(x: i32 in Policy) -> i32 { x as i32 }",
        ),
        (
            "other_carrier_generic_domain",
            "domain<T> T::Policy;
             machine run(x: i32 in Policy) -> i64 { x as i64 }",
        ),
    ] {
        let refusal = Program::try_of(&[("product/main.omg", source)])
            .err()
            .unwrap_or_else(|| panic!("{name} must reject"));
        assert!(
            refusal.stage != "resolution"
                && refusal.message.contains("carrier")
                && refusal.message.contains("domain"),
            "{name} should diagnose carrier cast on qualified operand: {refusal:?}"
        );
    }

    // Retired whole-type targets `as T in D` (parse) and `as T::D` (typing) diagnose
    // their named-delta replacements.
    let mut loaded = source_admission::LoadedSource {
        source: std::sync::Arc::from(
            "domain i32::Km;\nmachine run() -> i32 in Km { 5 as i32 in Km }",
        ),
        ..Default::default()
    };
    let lexed = source_compiler::test_support::lexing::lex_file(
        &mut loaded,
        &mut tokens::TokenScratch::default(),
    )
    .unwrap();
    let mut syntax = syntax_trees::SyntaxTrees::new(source_text::SourceId::default());
    let parse_err = source_compiler::test_support::parsing::parse_into(
        &mut syntax,
        source_text::SourceId::default(),
        &lexed.tokens,
    )
    .expect_err("as i32 in Km must fail to parse");
    assert!(
        parse_err.message.contains("has been removed") && parse_err.message.contains("as +D"),
        "as T in D should diagnose retired syntax: {parse_err:?}"
    );

    for (name, source, expected_hint) in [
        (
            "retired_colon_scalar",
            "domain i32::Positive requires self > 0;
             machine run() -> i32 in Positive { 5 as i32::Positive }",
            "as +Positive",
        ),
        (
            "retired_colon_generic",
            "domain<T> T::Policy;
             machine run() -> i32 in Policy { 5 as i32::Policy }",
            "as +Policy",
        ),
        (
            "retired_colon_data",
            "data Ticket { id: i32; }
             domain Ticket::Observed;
             machine run(t: Ticket) -> Ticket in Observed { t as Ticket::Observed }",
            "as +Observed",
        ),
    ] {
        let refusal = Program::try_of(&[("product/main.omg", source)])
            .err()
            .unwrap_or_else(|| panic!("{name} must reject"));
        assert!(
            refusal.message.contains("retired") && refusal.message.contains(expected_hint),
            "{name} should diagnose retired syntax with `{expected_hint}`: {refusal:?}"
        );
    }
}

#[test]
fn named_domain_cast_ancestors() {
    Program::of(
        "domain i32::Positive requires self > 0;
         domain i32::Positive::Small requires self < 100;
         machine run() -> i32 {
             let small: i32 in Positive::Small = 7 as +Positive::Small;
             let explicit_fwd: i32 in Positive::Small = 7 as +Positive +Positive::Small;
             let explicit_rev: i32 in Positive::Small = 7 as +Positive::Small +Positive;
             let positive: i32 in Positive = small as =Positive -Positive::Small;
             let again: i32 in Positive::Small = positive as +Positive::Small;
             (explicit_fwd as -Positive -Positive::Small)
                 + (explicit_rev as -Positive::Small -Positive)
                 + (again as -Positive -Positive::Small)
         }",
    )
    .judged(|_| {})
    .accepted();

    for (name, body) in [
        (
            "orphan_keep",
            "let x: i32 in Positive::Small = small as -Positive =Positive::Small; x as -Positive -Positive::Small",
        ),
        (
            "conflict_add",
            "let x: i32 in Positive::Small = positive as -Positive +Positive::Small; x as -Positive -Positive::Small",
        ),
    ] {
        let source = format!(
            "domain i32::Positive requires self > 0;
             domain i32::Positive::Small requires self < 100;
             machine run(small: i32 in Positive::Small, positive: i32 in Positive) -> i32 {{ {body} }}"
        );
        assert!(
            Program::try_of(&[("product/main.omg", &source)]).is_err(),
            "{name} must reject"
        );
    }
}

#[test]
fn named_domain_cast_operators_and_contracts() {
    for (name, source) in [
        (
            "builtin_cmp_body",
            "domain u16::Small requires self < 100u16;
             machine cmp(a: u16 in Small, b: u16) -> bool { a > b }",
        ),
        (
            "builtin_add_body",
            "domain i32::Km;
             machine add(a: i32 in Km, b: i32) -> i32 { a + b }",
        ),
        (
            "suffixed_policy_op",
            "domain u32::Km;
             machine add(a: u32 in Km, b: u32) -> u32 { a +% b }",
        ),
        (
            "builtin_cmp_contract",
            "domain u16::Small requires self < 100u16;
             machine check(a: u16 in Small) -> u16 requires a > 0u16 { a as -Small }",
        ),
    ] {
        assert!(
            Program::try_of(&[("product/main.omg", source)]).is_err(),
            "{name} must reject"
        );
    }

    Program::of(
        "domain u16::Small requires self < 100u16;
         machine > Small::greater(left: u16 in Small, right: u16) -> bool
         ensures result == ((left as -Small) > right)
         {
             (left as -Small) > right
         }
         machine cmp(a: u16 in Small, b: u16) -> bool { a > b }",
    )
    .judged(|_| {})
    .accepted();
}

#[test]
fn named_domain_cast_mutable_views_scalar_and_record() {
    // Record mutable view: callee guarantee repairs, later write repairs,
    // unrepaired predicate rejects, routed removal outside route rejects.
    Program::of(
        "data Trip { v: i32; }
         domain Trip::Km;
         domain Trip::Positive requires self.v > 0;
         machine reset(n: @mutable Trip) ensures n.v == 1 { n.v = 1; }
         machine measure(d: Trip in Km & Positive) -> i32 { d.v }
         machine run() -> i32 {
             let mutable trip: Trip in Km & Positive = Trip { v: 5 } as +Km +Positive;
             reset(@mutable trip as -Km -Positive);
             let view: @mutable Trip = @mutable trip as -Km -Positive;
             view.v = 0;
             view.v = 2;
             measure(trip)
         }",
    )
    .judged(|_| {})
    .accepted();

    Program::of(
        "data Trip { v: i32; }
         domain Trip::Km;
         domain Trip::Positive requires self.v > 0;
         machine scribble(n: @mutable Trip) { n.v = 0; }
         machine measure(d: Trip in Km & Positive) -> i32 { d.v }
         machine run() -> i32 {
             let mutable trip: Trip in Km & Positive = Trip { v: 5 } as +Km +Positive;
             scribble(@mutable trip as -Km -Positive);
             measure(trip)
         }",
    )
    .judged(|_| {})
    .rejected();

    assert!(
        Program::try_of(&[(
            "product/main.omg",
            "use {omega}/language/core/layout.omg;
             use {omega}/language/core/reflect/reflect.omg as reflect;
             data Token { id: u32; }
             domain Token::Issued access |layout|::IssuedBy<|reflect|::callable(make)>;
             machine make() -> Token in Issued { Token { id: 1u32 } as +Issued }
             machine touch(t: @mutable Token) { t.id = 2u32; }
             machine run() -> u32 {
                 let mutable tok: Token in Issued = make();
                 touch(@mutable tok as -Issued);
                 tok.id
             }"
        )])
        .is_err(),
        "removing a routed record domain through @mutable outside its authorized route must reject"
    );

    // Scalar mutable view: callee guarantee repairs, later write repairs, keep+remove,
    // direct qualified store, unrepaired predicate rejects, routed removal rejects.
    Program::of(
        "domain i32::Km;
         domain i32::Positive requires self > 0;
         machine reset(n: @mutable i32) ensures $n == 1 { $n = 1; }
         machine bump_km(n: @mutable i32 in Km) ensures ($n as -Km) == 2 { $n = 2 as +Km; }
         machine measure(d: i32 in Km & Positive) -> i32 { d as -Km -Positive }
         machine run() -> i32 {
             let mutable trip: i32 in Km & Positive = 5 as +Km +Positive;
             reset(@mutable trip as -Km -Positive);
             bump_km(@mutable trip as =Km -Positive);
             trip = 3 as +Km +Positive;
             let view: @mutable i32 = @mutable trip as -Km -Positive;
             $view = 0;
             $view = 4;
             measure(trip)
         }",
    )
    .judged(|_| {})
    .accepted();

    Program::of(
        "domain i32::Km;
         domain i32::Positive requires self > 0;
         machine scribble(n: @mutable i32) { $n = 0; }
         machine measure(d: i32 in Km & Positive) -> i32 { d as -Km -Positive }
         machine run() -> i32 {
             let mutable trip: i32 in Km & Positive = 5 as +Km +Positive;
             scribble(@mutable trip as -Km -Positive);
             measure(trip)
         }",
    )
    .judged(|_| {})
    .rejected();

    assert!(
        Program::try_of(&[(
            "product/main.omg",
            "use {omega}/language/core/layout.omg;
             use {omega}/language/core/reflect/reflect.omg as reflect;
             domain u32::Issued access |layout|::IssuedBy<|reflect|::callable(make)>;
             machine make() -> u32 in Issued { 1u32 as +Issued }
             machine touch(t: @mutable u32) { $t = 2u32; }
             machine run() -> u32 {
                 let mutable tok: u32 in Issued = make();
                 touch(@mutable tok as -Issued);
                 tok as -Issued
             }"
        )])
        .is_err(),
        "removing a routed scalar domain through @mutable outside its authorized route must reject"
    );
}

#[test]
fn named_domain_cast_edge_cases_and_custody_boundaries() {
    // 1. Shared reference removals accept both scalar and record views with nothing owed.
    Program::of(
        "data Trip { v: i32; }
         domain Trip::Km;
         domain Trip::Positive requires self.v > 0;
         domain i32::SKm;
         domain i32::SPositive requires self > 0;
         machine read_rec(t: @Trip) -> i32 ensures result == t.v { t.v }
         machine read_rec_km(t: @Trip in Km) -> i32 ensures result == t.v { t.v }
         machine read_scalar(n: @i32) -> i32 ensures result == $n { $n }
         machine read_scalar_km(n: @i32 in SKm) -> i32 ensures result == ($n as -SKm) { $n as -SKm }
         machine run() -> i32 {
             let r: Trip in Km & Positive = Trip { v: 5 } as +Km +Positive;
             let s: i32 in SKm & SPositive = 7 as +SKm +SPositive;
             read_rec(@r as -Km -Positive)
                 + read_rec_km(@r as =Km -Positive)
                 + read_scalar(@s as -SKm -SPositive)
                 + read_scalar_km(@s as =SKm -SPositive)
         }",
    )
    .judged(|_| {})
    .accepted();

    // 2a. Open mutable-view debt at lender's handback (borrowed parameter) rejects.
    for (name, source) in [
        (
            "handback_scalar",
            "domain i32::Km;
             domain i32::Positive requires self > 0;
             machine scribble(n: @mutable i32) { $n = 0; }
             machine caller(trip: @mutable i32 in Km & Positive) {
                 scribble(trip as -Km -Positive);
             }",
        ),
        (
            "handback_record",
            "data Trip { v: i32; }
             domain Trip::Km;
             domain Trip::Positive requires self.v > 0;
             machine scribble(n: @mutable Trip) { n.v = 0; }
             machine caller(trip: @mutable Trip in Km & Positive) {
                 scribble(trip as -Km -Positive);
             }",
        ),
        (
            "completion_local_scalar",
            "domain i32::Km;
             domain i32::Positive requires self > 0;
             machine scribble(n: @mutable i32) { $n = 0; }
             machine run() -> i32 {
                 let mutable trip: i32 in Km & Positive = 5 as +Km +Positive;
                 scribble(@mutable trip as -Km -Positive);
                 0
             }",
        ),
        (
            "completion_local_record",
            "data Trip { v: i32; }
             domain Trip::Km;
             domain Trip::Positive requires self.v > 0;
             machine scribble(n: @mutable Trip) { n.v = 0; }
             machine run() -> i32 {
                 let mutable trip: Trip in Km & Positive = Trip { v: 5 } as +Km +Positive;
                 scribble(@mutable trip as -Km -Positive);
                 0
             }",
        ),
    ] {
        let verdict = Program::of(source).judged(|_| {});
        assert!(
            matches!(verdict, Verdict::Rejected(_)),
            "{name}: expected Rejected, got {verdict:?}"
        );
    }

    // 2c. Callee removes further domains and lends again: owes only what it removed.
    Program::of(
        "domain i32::Km;
         domain i32::Positive requires self > 0;
         machine leaf(n: @mutable i32) ensures $n == 1 { $n = 1; }
         machine mid(n: @mutable i32 in Positive) {
             leaf(n as -Positive);
         }
         machine measure(d: i32 in Km & Positive) -> i32 { d as -Km -Positive }
         machine run() -> i32 {
             let mutable trip: i32 in Km & Positive = 5 as +Km +Positive;
             mid(@mutable trip as -Km =Positive);
             measure(trip)
         }",
    )
    .judged(|_| {})
    .accepted();

    // 2d. Routed domain removed through @mutable INSIDE its authorized route accepts.
    Program::of(
        "use {omega}/language/core/layout.omg;
         use {omega}/language/core/reflect/reflect.omg as reflect;
         domain u32::Issued access |layout|::IssuedBy<|reflect|::callable(make)>;
         machine touch(t: @mutable u32) ensures $t == 2u32 { $t = 2u32; }
         machine make() -> u32 in Issued {
             let mutable tok: u32 in Issued = 1u32 as +Issued;
             touch(@mutable tok as -Issued);
             tok
         }",
    )
    .judged(|_| {})
    .accepted();

    // 3. Removing a domain with cleanup (`dropped by`) rejects by value, `@`, and `@mutable`.
    for (name, body) in [
        (
            "drop_by_value",
            "let g: Guard in Held = Guard { v: 1 } as +Held; let p: Guard = g as -Held; p.v",
        ),
        (
            "drop_shared_ref",
            "let g: Guard in Held = Guard { v: 1 } as +Held; let r: @Guard = @g as -Held; r.v",
        ),
        (
            "drop_mut_ref",
            "let mutable g: Guard in Held = Guard { v: 1 } as +Held; let r: @mutable Guard = @mutable g as -Held; r.v",
        ),
    ] {
        let source = format!(
            "data Guard {{ v: i32; }}
             machine release_guard(g: Guard) {{ let _v: i32 = g.v; }}
             domain Guard::Held dropped by release_guard;
             machine run() -> i32 {{ {body} }}"
        );
        match Program::try_of(&[("product/main.omg", &source)]) {
            Err(err) => {
                assert!(
                    err.message.contains("cleanup") || err.message.contains("Held"),
                    "{name}: unexpected refusal: {err:?}"
                );
            }
            Ok(program) => {
                let verdict = program.judged(|_| {});
                assert!(
                    matches!(verdict, Verdict::Rejected(_)),
                    "{name} must reject (not accept or fallback): {verdict:?}"
                );
            }
        }
    }

    // 4a. Parse-rejected carrier `=`/`-` entries and unparenthesized arithmetic after casts.
    for (name, source, expected_fragment) in [
        (
            "carrier_keep",
            "domain<T> T::Metres;\nmachine run(near: i32 in Metres) -> i64 in Metres { near as i64 =Metres }",
            "can only add domains",
        ),
        (
            "carrier_remove_add",
            "domain<T> T::Metres;\nmachine run(near: i32 in Metres) -> i64 in Metres { near as i64 -Metres +Metres }",
            "can only add domains",
        ),
        (
            "unparenthesized_carrier_arith",
            "machine run(x: u16) -> u32 { x as u32 + 1 }",
            "parenthesize",
        ),
        (
            "unparenthesized_domain_arith",
            "domain i32::Km;\nmachine run(x: i32 in Km) -> i32 { x as -Km + 1 }",
            "parenthesize",
        ),
    ] {
        let mut loaded = source_admission::LoadedSource {
            source: std::sync::Arc::from(source),
            ..Default::default()
        };
        let lexed = source_compiler::test_support::lexing::lex_file(
            &mut loaded,
            &mut tokens::TokenScratch::default(),
        )
        .unwrap();
        let mut syntax = syntax_trees::SyntaxTrees::new(source_text::SourceId::default());
        let err = source_compiler::test_support::parsing::parse_into(
            &mut syntax,
            source_text::SourceId::default(),
            &lexed.tokens,
        )
        .expect_err(&format!("{name} must fail to parse"));
        assert!(
            err.message.contains(expected_fragment),
            "{name} expected `{expected_fragment}` in {err:?}"
        );
    }

    // 4b. Carrier cast with `+` on qualified operand and arm domain mismatch reject.
    for (name, source) in [
        (
            "qualified_carrier_plus",
            "domain<T> T::Metres;
             machine run(near: i32 in Metres) -> i64 in Metres { near as i64 +Metres }",
        ),
        (
            "arm_domain_mismatch",
            "domain i32::Km;
             domain i32::Positive requires self > 0;
             machine run(flag: bool, a: i32 in Km, b: i32 in Km & Positive) -> i32 in Km {
                 match flag { true -> a, false -> b }
             }",
        ),
    ] {
        match Program::try_of(&[("product/main.omg", source)]) {
            Err(_) => {}
            Ok(program) => {
                let verdict = program.judged(|_| {});
                assert!(
                    !matches!(verdict, Verdict::Accepted),
                    "{name} must reject: {verdict:?}"
                );
            }
        }
    }

    // 5. Record simultaneous `-A +B` preserves fact `self.n > 0` across removal without re-stating requires.
    Program::of(
        "data Parcel { n: u16; }
         domain Parcel::PosA requires self.n > 0u16;
         domain Parcel::PosB requires self.n > 0u16;
         machine swap(x: Parcel in PosA) -> Parcel in PosB {
             x as -PosA +PosB
         }",
    )
    .judged(|_| {})
    .accepted();
}

#[test]
fn slice_element_domain_casts() {
    // 1. Shared zero-copy removal: spec example (`@[f32 in Km]` -> `@[f32]`),
    //    keep + remove (`[=Km -Positive]`), simultaneous remove + add (`[-Km +Miles]`),
    //    and record elements (`@[Point in Valid]` -> `@[Point]`).
    Program::of(
        "domain f32::Km;
         domain i32::IKm;
         domain i32::IMiles;
         domain i32::Positive requires self > 0;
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

         machine run() -> i32 {
             let d: [f32 in Km; 2] = [1.5f32 as +Km, 2.5f32 as +Km];
             let plain_d: @[f32] = plain_distances(@d[0..2]);
             let nums: [i32 in IKm & Positive; 2] = [10 as +IKm +Positive, 20 as +IKm +Positive];
             let kms: @[i32 in IKm] = keep_km(@nums[0..2]);
             let miles: @[i32 in IMiles] = swap_unit(kms);
             let pts: [Point in Valid; 2] = [Point { x: 3 } as +Valid, Point { x: 4 } as +Valid];
             let plain_pts: @[Point] = plain_points(@pts[0..2]);
             match plain_d.length == 2 && miles.length == 2 && plain_pts.length == 2 {
                 true -> (miles[0] as -IMiles) + plain_pts[1].x,
                 false -> 0,
             }
         }",
    )
    .judged(|_| {})
    .accepted();

    // 2. Unaccounted element domain, duplicate entry, non-slice operand, and nested lookup reject.
    for (name, source) in [
        (
            "unaccounted_element_domain",
            "domain i32::Km;
             domain i32::Positive requires self > 0;
             machine bad<'a>(s: @'a [i32 in Km & Positive]) -> @'a [i32] {
                 s as [-Km]
             }",
        ),
        (
            "non_slice_scalar",
            "domain i32::Km;
             machine bad(x: i32 in Km) -> i32 { x as [-Km] }",
        ),
        (
            "non_slice_borrowed_scalar",
            "domain i32::Km;
             machine bad<'a>(x: @'a i32 in Km) -> @'a i32 { x as [-Km] }",
        ),
        (
            "non_slice_fixed_array",
            "domain i32::Km;
             machine bad(x: [i32 in Km; 2]) -> [i32; 2] { x as [-Km] }",
        ),
        (
            "non_slice_borrowed_fixed_array",
            "domain i32::Km;
             machine bad<'a>(x: @'a [i32 in Km; 2]) -> @'a [i32; 2] { x as [-Km] }",
        ),
        (
            "unproved_element_predicate",
            "domain i32::Positive requires self > 0;
             machine bad<'a>(s: @'a [i32]) -> @'a [i32 in Positive] {
                 s as [+Positive]
             }",
        ),
        (
            "unproved_record_element_predicate",
            "data Point { x: i32; }
             domain Point::Valid requires self.x > 0;
             machine bad<'a>(s: @'a [Point]) -> @'a [Point in Valid] {
                 s as [+Valid]
             }",
        ),
        (
            "cleanup_domain_removal_rejects",
            "data Guard { v: i32; }
             machine release_guard(g: Guard) { let _v: i32 = g.v; }
             domain Guard::Held dropped by release_guard;
             machine bad<'a>(s: @'a [Guard in Held]) -> @'a [Guard] {
                 s as [-Held]
             }",
        ),
    ] {
        match Program::try_of(&[("product/main.omg", source)]) {
            Err(_) => {}
            Ok(program) => {
                let verdict = program.judged(|_| {});
                assert!(
                    !matches!(verdict, Verdict::Accepted),
                    "{name} must reject: {verdict:?}"
                );
            }
        }
    }

    // 3. Mutable slice restoration:
    //    - Predicate-free domain (`Km`) accepted with nothing owed (both local array & formal).
    //    - Predicate domain (`Positive`) accepted when lender repairs elements afterward.
    //    - Predicate domain (`Positive`) rejected when callee overwrites without repair,
    //      or when direct store through weakened slice breaks predicate without repair.
    Program::of(
        "domain i32::Km;
         machine zero_first(s: @mutable [i32]) requires s.length > 0 {
             s[0] = 0;
         }
         machine forward(s: @mutable [i32 in Km]) requires s.length > 0 {
             zero_first(s as [-Km]);
         }
         machine run() -> i32 {
             let mutable arr: [i32 in Km; 2] = [1 as +Km, 2 as +Km];
             zero_first(@mutable arr[0..2] as [-Km]);
             forward(@mutable arr[0..2]);
             arr[0] as -Km
         }",
    )
    .judged(|_| {})
    .accepted();

    Program::of(
        "domain i32::Positive requires self > 0;
         machine scribble(s: @mutable [i32]) requires s.length > 0 {
             s[0] = 0;
         }
         machine run() -> i32 {
             let mutable arr: [i32 in Positive; 2] = [1 as +Positive, 2 as +Positive];
             scribble(@mutable arr[0..2] as [-Positive]);
             arr[0] = 3 as +Positive;
             arr[1] = 4 as +Positive;
             arr[0] as -Positive
         }",
    )
    .judged(|_| {})
    .accepted();

    for (name, source) in [
        (
            "mutable_slice_unrepaired_local_array",
            "domain i32::Positive requires self > 0;
             machine scribble(s: @mutable [i32]) requires s.length > 0 {
                 s[0] = 0;
             }
             machine run() -> i32 {
                 let mutable arr: [i32 in Positive; 2] = [1 as +Positive, 2 as +Positive];
                 scribble(@mutable arr[0..2] as [-Positive]);
                 arr[0] as -Positive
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
             }",
        ),
        (
            "mutable_slice_direct_store_unrepaired",
            "domain i32::Positive requires self > 0;
             machine run() -> i32 {
                 let mutable arr: [i32 in Positive; 2] = [1 as +Positive, 2 as +Positive];
                 let view: @mutable [i32] = @mutable arr[0..2] as [-Positive];
                 view[0] = 0;
                 arr[0] as -Positive
             }",
        ),
    ] {
        match Program::try_of(&[("product/main.omg", source)]) {
            Err(_) => {}
            Ok(program) => {
                let verdict = program.judged(|_| {});
                assert!(
                    matches!(verdict, Verdict::Rejected(_)),
                    "{name}: expected Rejected, got {verdict:?}"
                );
            }
        }
    }

    // 4. Slice-level versus element-level qualifications:
    //    unbracketed cast accounts for the slice itself; bracketed accounts for elements;
    //    both can be chained in either order.
    Program::of(
        "domain i32::Km;
         domain [i32 in Km]::Tagged;
         domain [i32]::PlainTagged;

         machine drop_slice_domain<'a>(s: @'a [i32 in Km] in Tagged) -> @'a [i32 in Km] {
             s as -Tagged
         }

         machine drop_both_slice_then_elem<'a>(s: @'a [i32 in Km] in Tagged) -> @'a [i32] {
             s as -Tagged as [-Km]
         }

         machine drop_elem_keeps_none<'a>(s: @'a [i32 in Km]) -> @'a [i32] in PlainTagged {
             s as [-Km] as +PlainTagged
         }",
    )
    .judged(|_| {})
    .accepted();
}
