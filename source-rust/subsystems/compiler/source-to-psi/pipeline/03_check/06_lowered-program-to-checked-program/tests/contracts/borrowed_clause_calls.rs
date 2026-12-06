//! A contract clause may call a machine that reads a shared borrowed scalar,
//! record or slice formal (`wiki/drafts/designs/borrowed_proof_inputs.md`). The clause lends
//! one of its own borrowed formals, so the callee's `$value` reads the same
//! place at the same point as the caller writing `$value` itself, and a write
//! to that place in between invalidates the fact (`wiki/spec/terminal-psi/
//! fact_validity.md`, "Borrowed read dependencies").

#[path = "../support/source_handoff.rs"]
mod source;

use source::{Program, Verdict};

const POSITIVE: &str = "machine positive(value: @i32) -> bool { $value > 0i32 }
machine needs(value: @i32) requires positive(value) {}
";

fn judged(caller: &str) -> Verdict {
    Program::of(&format!("{POSITIVE}{caller}")).judged(|_| {})
}

#[test]
fn a_clause_call_reads_the_referent_its_caller_lends() {
    let verdict = judged(
        "machine forward(value: @i32) requires $value > 5i32 { needs(value); }
machine chained(value: @i32) requires positive(value) { needs(value); }
",
    );
    assert!(matches!(verdict, Verdict::Accepted), "{verdict:?}");
}

#[test]
fn a_weaker_premise_about_the_referent_does_not_prove_the_call() {
    let verdict =
        judged("machine forward(value: @i32) requires $value > -1i32 { needs(value); }\n");
    assert!(!matches!(verdict, Verdict::Accepted), "{verdict:?}");
    assert!(
        format!("{verdict:?}").contains("unproved: [\"CallRequirement"),
        "{verdict:?}"
    );
}

#[test]
fn a_write_to_the_referent_invalidates_the_callers_fact() {
    let verdict = judged(
        "machine stale(value: @mutable i32) requires positive(value) { $value = 0i32; needs(value); }\n",
    );
    assert!(!matches!(verdict, Verdict::Accepted), "{verdict:?}");
    assert!(
        format!("{verdict:?}").contains("unproved: [\"CallRequirement"),
        "{verdict:?}"
    );
}

#[test]
fn an_unwritten_mutable_referent_keeps_the_callers_fact() {
    let verdict =
        judged("machine kept(value: @mutable i32) requires positive(value) { needs(value); }\n");
    assert!(matches!(verdict, Verdict::Accepted), "{verdict:?}");
}

const RECORD: &str = "data P { x: i32; y: i32; }
machine x_positive(point: @P) -> bool { point.x > 0i32 }
machine needs_x(point: @P) requires x_positive(point) {}
";

#[test]
fn a_clause_call_reads_a_field_of_the_record_its_caller_lends() {
    let verdict = Program::of(&format!(
        "{RECORD}machine forward(point: @P) requires point.x > 3i32 {{ needs_x(point); }}\n"
    ))
    .judged(|_| {});
    assert!(matches!(verdict, Verdict::Accepted), "{verdict:?}");
}

#[test]
fn a_fact_about_another_field_does_not_prove_the_call() {
    let verdict = Program::of(&format!(
        "{RECORD}machine forward(point: @P) requires point.y > 3i32 {{ needs_x(point); }}\n"
    ))
    .judged(|_| {});
    assert!(!matches!(verdict, Verdict::Accepted), "{verdict:?}");
    assert!(
        format!("{verdict:?}").contains("unproved: [\"CallRequirement"),
        "{verdict:?}"
    );
}

fn accepted(program: &str) {
    let verdict = Program::of(program).judged(|_| {});
    assert!(matches!(verdict, Verdict::Accepted), "{verdict:?}");
}

fn unproved(program: &str) {
    let verdict = Program::of(program).judged(|_| {});
    assert!(
        format!("{verdict:?}").contains("unproved: [\"CallRequirement"),
        "{verdict:?}"
    );
}

const PAIR: &str = "machine pair(items: @[i32]) -> bool { items.length == 2 }
machine needs(items: @[i32]) requires pair(items) {}
";

#[test]
fn a_clause_call_reads_the_length_of_the_slice_its_caller_lends() {
    accepted(&format!(
        "{PAIR}machine forward(items: @[i32]) requires items.length == 2 {{ needs(items); }}
machine chained(items: @[i32]) requires pair(items) {{ needs(items); }}
machine lent(items: @mutable [i32]) requires items.length == 2 {{ needs(items); }}
"
    ));
}

#[test]
fn another_length_does_not_prove_the_slice_call() {
    unproved(&format!(
        "{PAIR}machine forward(items: @[i32]) requires items.length == 3 {{ needs(items); }}\n"
    ));
}

const HELD: &str = "data Held<'a> { slot: @'a i32; }
machine pair<'a>(items: @[Held<'a>]) -> bool { items.length == 2 }
machine needs<'a>(items: @[Held<'a>]) requires pair(items) {}
";

#[test]
fn a_length_call_over_reference_bearing_elements_reads_no_referent() {
    accepted(&format!(
        "{HELD}machine forward<'a>(items: @[Held<'a>]) requires items.length == 2 {{ needs(items); }}\n"
    ));
}

#[test]
fn another_length_over_reference_bearing_elements_does_not_prove_the_call() {
    unproved(&format!(
        "{HELD}machine forward<'a>(items: @[Held<'a>]) requires items.length == 1 {{ needs(items); }}\n"
    ));
}

const NESTED: &str = "data Inner { v: i32; u: i32; }
data Outer { inner: Inner; w: i32; }
machine deep(o: @Outer) -> bool { o.inner.v > 0i32 }
machine needs(o: @Outer) requires deep(o) {}
";

#[test]
fn a_clause_call_reads_a_nested_field_path() {
    accepted(&format!(
        "{NESTED}machine forward(o: @Outer) requires o.inner.v > 3i32 {{ needs(o); }}\n"
    ));
}

#[test]
fn a_fact_about_a_sibling_nested_field_does_not_prove_the_call() {
    unproved(&format!(
        "{NESTED}machine forward(o: @Outer) requires o.inner.u > 3i32 {{ needs(o); }}\n"
    ));
}

const ELEMENT: &str = "data Window { v: [i32; 2]; }
machine first(a: @Window) -> bool { a.v[0] > 0i32 }
machine needs(a: @Window) requires first(a) {}
";

#[test]
fn a_clause_call_reads_an_array_element_of_a_lent_record() {
    accepted(&format!(
        "{ELEMENT}machine forward(a: @Window) requires a.v[0] > 3i32 {{ needs(a); }}
machine kept(a: @mutable Window) requires a.v[0] > 3i32 {{ a.v[1] = 0i32; needs(a); }}
"
    ));
}

#[test]
fn another_element_does_not_prove_the_element_call() {
    unproved(&format!(
        "{ELEMENT}machine forward(a: @Window) requires a.v[1] > 3i32 {{ needs(a); }}\n"
    ));
}

#[test]
fn a_write_to_the_read_element_invalidates_the_callers_fact() {
    unproved(&format!(
        "{ELEMENT}machine stale(a: @mutable Window) requires a.v[0] > 3i32 {{ a.v[0] = 0i32; needs(a); }}\n"
    ));
}

const HELPER: &str = "machine positive(value: @i32) -> bool { $value > 0i32 }
machine through(value: @i32) -> bool { positive(value) }
machine needs_through(value: @i32) requires through(value) {}
";

#[test]
fn a_clause_call_reads_through_a_helper_that_lends_onward() {
    accepted(&format!(
        "{HELPER}machine forward(value: @i32) requires $value > 3i32 {{ needs_through(value); }}\n"
    ));
}

#[test]
fn a_weaker_premise_does_not_prove_a_helper_call() {
    unproved(&format!(
        "{HELPER}machine forward(value: @i32) requires $value > -1i32 {{ needs_through(value); }}\n"
    ));
}

const GUARDED: &str = "machine big(value: @i32) -> bool requires $value > 0i32 { $value > 10i32 }
";

fn lowering_refusal(program: &str) -> String {
    match Program::try_of(&[("product/main.omg", program)]) {
        Ok(_) => panic!("lowering accepted {program}"),
        Err(refusal) => format!("{refusal:?}"),
    }
}

fn clause_precondition_refusal(program: &str) -> String {
    match Program::try_of(&[("product/main.omg", program)]) {
        Err(refusal) => format!("{refusal:?}"),
        Ok(lowered) => {
            let verdict = lowered.judged(|_| {});
            assert!(
                !matches!(verdict, Verdict::Accepted),
                "checker accepted {program}"
            );
            format!("{verdict:?}")
        }
    }
}

#[test]
fn a_clause_call_relies_on_the_requires_clauses_before_it() {
    accepted(&format!(
        "{GUARDED}machine needs(value: @i32) requires $value > 0i32, big(value) {{}}
machine split(value: @i32) requires $value > 0i32 requires big(value) {{}}
machine forward(value: @i32) requires $value > 20i32 {{ needs(value); split(value); }}
"
    ));
}

#[test]
fn a_clause_call_proves_nothing_its_callee_promises_beyond_the_premise() {
    unproved(&format!(
        "{GUARDED}machine needs(value: @i32) requires $value > 0i32, big(value) {{}}
machine forward(value: @i32) requires $value > 5i32 {{ needs(value); }}
"
    ));
}

#[test]
fn a_clause_call_cannot_rely_on_a_later_or_missing_clause() {
    for needs in [
        "machine needs(value: @i32) requires big(value) {}\n",
        "machine needs(value: @i32) requires big(value), $value > 0i32 {}\n",
        "machine needs(value: @i32) requires $value > -1i32, big(value) {}\n",
    ] {
        let refusal = clause_precondition_refusal(&format!("{GUARDED}{needs}"));
        assert!(
            refusal.contains("called machine in a clause has an unproved precondition"),
            "{refusal}"
        );
    }
}

const FIRST: &str = "machine needs(items: @[i32]) requires items.length > 0, items[0] > 3i32 {}
machine first(items: @[i32]) -> bool requires items.length > 0 { items[0] > 0i32 }
machine needs_first(items: @[i32]) requires items.length > 0, first(items) {}
";

#[test]
fn a_slice_element_fact_proves_a_callee_precondition_on_the_same_element() {
    accepted(&format!(
        "{FIRST}machine same(items: @[i32]) requires items.length > 0, items[0] > 3i32 {{ needs(items); }}
machine tighter(items: @[i32]) requires items.length > 0, items[0] > 5i32 {{ needs(items); }}
machine exact(items: @[i32]) requires items.length > 0, items[0] == 5i32 {{ needs(items); }}
machine through(items: @[i32]) requires items.length > 0, items[0] > 3i32 {{ needs_first(items); }}
"
    ));
}

#[test]
fn a_weaker_slice_element_fact_does_not_prove_the_callee_precondition() {
    unproved(&format!(
        "{FIRST}machine weaker(items: @[i32]) requires items.length > 0, items[0] > 2i32 {{ needs(items); }}\n"
    ));
    unproved(&format!(
        "{FIRST}machine weaker(items: @[i32]) requires items.length > 0, items[0] > -1i32 {{ needs_first(items); }}\n"
    ));
}

#[test]
fn a_fact_about_another_slice_element_does_not_prove_the_callee_precondition() {
    unproved(&format!(
        "{FIRST}machine other(items: @[i32]) requires items.length > 1, items[1] > 3i32 {{ needs(items); }}\n"
    ));
}

#[test]
fn a_fact_about_another_slice_does_not_prove_the_callee_precondition() {
    unproved(&format!(
        "{FIRST}machine other(items: @[i32], more: @[i32]) requires items.length > 0, more.length > 0, more[0] > 3i32 {{ needs(items); }}\n"
    ));
}

#[test]
fn a_write_through_a_mutable_slice_drops_the_element_fact() {
    unproved(&format!(
        "{FIRST}machine stale(items: @mutable [i32]) requires items.length > 0, items[0] > 3i32 {{ items[0] = 0i32; needs(items); }}\n"
    ));
}

const LENGTH: &str = "machine needs(items: @[i32]) requires items.length == 2 {}
";

#[test]
fn an_element_write_keeps_the_slice_length_fact() {
    accepted(&format!(
        "{LENGTH}machine fixed(items: @mutable [i32]) requires items.length == 2 {{ items[0] = 5i32; needs(items); }}
machine runtime(items: @mutable [i32], at: u64) requires items.length == 2, at < 2 {{ items[at] = 5i32; needs(items); }}
"
    ));
}

#[test]
fn an_element_write_does_not_prove_another_length() {
    unproved(&format!(
        "{LENGTH}machine fixed(items: @mutable [i32]) requires items.length == 3 {{ items[0] = 5i32; needs(items); }}\n"
    ));
}

const SLOT: &str = "data Held<'a> { slot: @'a i32; other: i32; }
machine slot_positive<'a>(held: @Held<'a>) -> bool { $held.slot > 0i32 }
machine needs<'a>(held: @Held<'a>) requires slot_positive(held) {}
";

#[test]
fn a_clause_reads_through_a_shared_reference_stored_in_a_field() {
    accepted(&format!(
        "{SLOT}machine forward<'a>(held: @Held<'a>) requires $held.slot > 3i32 {{ needs(held); }}
machine kept<'a>(held: @mutable Held<'a>) requires $held.slot > 3i32 {{ held.other = 0i32; needs(held); }}
machine direct<'a>(held: @Held<'a>) requires $held.slot > 3i32 {{}}
machine caller<'a>(held: @Held<'a>) requires $held.slot > 5i32 {{ direct(held); }}
"
    ));
}

#[test]
fn a_fact_about_the_carrier_or_a_weaker_referent_does_not_prove_the_call() {
    unproved(&format!(
        "{SLOT}machine forward<'a>(held: @Held<'a>) requires $held.slot > -1i32 {{ needs(held); }}\n"
    ));
    unproved(&format!(
        "{SLOT}machine forward<'a>(held: @Held<'a>) requires held.other > 3i32 {{ needs(held); }}\n"
    ));
}

const SLOTS: &str = "data Held<'a> { slot: @'a i32; }
machine needs<'a>(items: @[Held<'a>]) requires items.length > 0, $items[0].slot > 0i32 {}
";

#[test]
fn a_clause_reads_through_a_reference_stored_in_a_slice_element() {
    accepted(&format!(
        "{SLOTS}machine forward<'a>(items: @[Held<'a>]) requires items.length > 0, $items[0].slot > 3i32 {{ needs(items); }}\n"
    ));
}

#[test]
fn a_referent_of_another_element_does_not_prove_the_call() {
    unproved(&format!(
        "{SLOTS}machine forward<'a>(items: @[Held<'a>]) requires items.length > 1, $items[1].slot > 3i32 {{ needs(items); }}\n"
    ));
}

#[test]
fn a_mutable_slice_no_write_reaches_keeps_its_element_and_referent_facts() {
    accepted(&format!(
        "{SLOTS}machine forward<'a>(items: @mutable [Held<'a>]) requires items.length > 0, $items[0].slot > 3i32 {{ needs(items); }}
machine reads<'a>(items: @mutable [Held<'a>]) {{}}
machine after_read<'a>(items: @mutable [Held<'a>]) requires items.length > 0, $items[0].slot > 3i32 {{ reads(items); needs(items); }}
"
    ));
    accepted(
        "machine needs(items: @[i32]) requires items.length > 0, items[0] > 3i32 {}
machine forward(items: @mutable [i32]) requires items.length > 0, items[0] > 3i32 { needs(items); }
",
    );
}

#[test]
fn any_write_that_may_reach_a_mutable_slice_drops_its_element_and_referent_facts() {
    unproved(&format!(
        "{SLOTS}machine g<'a>(items: @mutable [Held<'a>], other: Held<'a>) requires items.length > 0 {{ items[0u64] = other; }}
machine forward<'a>(items: @mutable [Held<'a>], other: Held<'a>) requires items.length > 0, $items[0].slot > 3i32 {{ g(items, other); needs(items); }}
"
    ));
    let needs = "machine needs(items: @[i32]) requires items.length > 0, items[0] > 3i32 {}\n";
    for forward in [
        "machine g(items: @mutable [i32]) requires items.length > 0 { items[0u64] = 0i32; }
machine forward(items: @mutable [i32]) requires items.length > 0, items[0] > 3i32 { g(items); needs(items); }\n",
        "machine forward(items: @mutable [i32], at: u64) requires items.length > 1, at < 2, items[0] > 3i32 { items[at] = 0i32; needs(items); }\n",
        "machine forward(items: @mutable [i32]) requires items.length > 0, items[0] > 3i32 { let view: @mutable [i32] = items; view[0u64] = 0i32; needs(items); }\n",
    ] {
        unproved(&format!("{needs}{forward}"));
    }
}

#[test]
fn a_clause_cannot_read_through_an_exclusive_stored_reference() {
    let refusal = lowering_refusal(
        "data Mut<'a> { slot: @'a mutable i32; }
machine m<'a>(held: @Mut<'a>) requires $held.slot > 3i32 {}
",
    );
    assert!(
        refusal.contains("clause through an exclusive stored reference"),
        "{refusal}"
    );
}

#[test]
fn a_clause_call_relies_on_the_conjunct_before_it() {
    accepted(&format!(
        "{GUARDED}machine needs(value: @i32) requires $value > 0i32 && big(value) {{}}
machine nested(value: @i32) requires $value > 1i32 && ($value > 0i32 && big(value)) {{}}
machine forward(value: @i32) requires $value > 20i32 {{ needs(value); nested(value); }}
"
    ));
    unproved(&format!(
        "{GUARDED}machine needs(value: @i32) requires $value > 0i32 && big(value) {{}}
machine forward(value: @i32) requires $value > 5i32 {{ needs(value); }}
"
    ));
}

#[test]
fn a_clause_call_cannot_rely_on_a_later_conjunct_or_a_disjunct() {
    for needs in [
        "machine needs(value: @i32) requires big(value) && $value > 0i32 {}\n",
        "machine needs(value: @i32) requires $value > -1i32 && big(value) {}\n",
        "machine needs(value: @i32) requires $value > 0i32 || big(value) {}\n",
    ] {
        let refusal = clause_precondition_refusal(&format!("{GUARDED}{needs}"));
        assert!(
            refusal.contains("called machine in a clause has an unproved precondition"),
            "{refusal}"
        );
    }
}

#[test]
fn a_predicate_call_preserves_its_formals_exact_scalar_domain() {
    const BOUNDED: &str = "domain i32::Nonnegative requires self >= 0;
        machine bounded(value: i32 in Nonnegative) -> bool { (value as -Nonnegative) <= 60 }";
    let qualified = format!(
        "{BOUNDED}
        data Counter [copy] requires bounded(self.value) == true {{ value: i32 in Nonnegative; }}
        machine make() -> Counter {{ Counter {{ value: 1i32 as +Nonnegative }} }}"
    );
    accepted(&qualified);
    let stronger = qualified.replace(
        "-> bool {",
        "-> bool requires (value as -Nonnegative) <= 50 {",
    );
    let refused = clause_precondition_refusal(&stronger);
    assert!(refused.contains("unproved precondition"), "{refused}");
    let plain = format!(
        "{BOUNDED}
        data Counter [copy] requires bounded(self.value) == true {{ value: i32; }}
        machine make() -> Counter {{ Counter {{ value: 1i32 }} }}"
    );
    let refused = Program::try_of(&[("product/main.omg", &plain)])
        .err()
        .expect("plain scalar");
    assert!(
        refused
            .message
            .contains("the parameter it is passed for declares"),
        "{refused:?}"
    );
}

#[test]
fn ordinary_denotational_call_requires_normal_return_twin() {
    let fixture = include_str!(
        "../../../../../../tests/fixtures/proofs/fail/ordinary_denotational_call_requires_normal_return/main.omg"
    );
    let refused = Program::try_of(&[("product/main.omg", fixture)])
        .err()
        .expect("a crashing machine has no value denotation in a clause");
    assert_eq!(refused.stage, "lowering", "{refused:?}");
    assert!(
        refused.message.starts_with("Violation:")
            && refused
                .message
                .contains("has no observation-free, reach-free, crash-free value denotation"),
        "{refused:?}"
    );
    assert_eq!(refused.at, "partial(value)", "{refused:?}");

    let positive = fixture
        .replacen("crashes? Trap {\n", "{\n", 1)
        .replace(
            "    let discarded: u8 in |numeric_policy|::Trapping = (255u8 as u8 + |numeric_policy|::Trapping) + (1u8 as u8 + |numeric_policy|::Trapping);\n",
            "",
        )
        .replace(
            "machine bad() { crash Trap; }",
            "machine bad() crashes? Trap { crash Trap; }",
        );
    accepted(&positive);

    let suspending = "machine pauses(value: f32) -> u8 suspends { 0u8 }
machine caller(value: f32) -> u8 requires pauses(value) == pauses(value) { 0u8 }
";
    let refused = Program::try_of(&[("product/main.omg", suspending)])
        .err()
        .expect("a suspending machine has no value denotation in a clause");
    assert_eq!(refused.stage, "lowering", "{refused:?}");
    assert!(
        refused.message.starts_with("Violation:")
            && refused
                .message
                .contains("has no observation-free, reach-free, crash-free value denotation"),
        "{refused:?}"
    );
    assert_eq!(refused.at, "pauses(value)", "{refused:?}");
}

#[test]
fn guarded_crash_clause_call_twin() {
    let source = |divisor: &str| {
        format!(
            "const DIVISOR: u64 = {divisor};
machine divide(numerator: u64, denominator: u64) -> u64
crashes? Trap denominator == 0u64
{{
    transition denominator == 0u64 {{
        true -> bad(),
        false -> (numerator / denominator)
    }}
    machine bad() -> u64 crashes? Trap {{ crash Trap; }}
}}
machine limit() -> u64
crashes? Trap DIVISOR == 0u64
{{
    divide(7u64, DIVISOR)
}}
machine bounded(value: u64) -> u64
requires value <= limit()
ensures result <= limit()
{{ value }}
machine main() -> u64 {{
    let value: u64 = bounded(7u64);
    7u64 - value
}}
"
        )
    };
    accepted(&source("1u64"));

    let refused = Program::try_of(&[("product/main.omg", &source("0u64"))])
        .err()
        .expect("a guarded crash whose guard holds has no value denotation in a clause");
    assert_eq!(refused.stage, "lowering", "{refused:?}");
    assert!(
        refused
            .message
            .contains("has no observation-free, reach-free, crash-free value denotation"),
        "{refused:?}"
    );

    let symbolic = "machine divide(numerator: u64, denominator: u64) -> u64
crashes? Trap denominator == 0u64
{
    transition denominator == 0u64 {
        true -> bad(),
        false -> (numerator / denominator)
    }
    machine bad() -> u64 crashes? Trap { crash Trap; }
}
machine bounded(value: u64, d: u64) -> u64
requires value <= divide(7u64, d)
{ value }
";
    let refused = Program::try_of(&[("product/main.omg", symbolic)])
        .err()
        .expect("a guarded crash with an unproved symbolic guard must reject in a clause");
    assert_eq!(refused.stage, "lowering", "{refused:?}");
    assert!(
        refused
            .message
            .contains("has no observation-free, reach-free, crash-free value denotation"),
        "{refused:?}"
    );
}
