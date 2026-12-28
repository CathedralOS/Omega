// We test resulting-value identity for named operation-record implementations across
// qualified calls, forwarded arguments, instantiated trait defaults, generic
// constructors, and static call arguments.

use crate::program;

fn assert_check_refused(source: &str) {
    let (output, report) = program::invoke(source, &["--check"]);
    assert!(!output.status.success(), "{report}");
}

fn assert_files_check_refused(files: &[(&str, &str)], expected_fragment: &str) {
    let (output, report) = program::invoke_files(files, &["--check"]);
    assert!(
        !output.status.success() && report.contains(expected_fragment),
        "{report}"
    );
}

const OPS_PROVIDER_SOURCE: &str = r#"
public trait Ops {
    machine first(value: u8) -> u8 reaches none;
    machine second(value: u8) -> u8 reaches none;
}
public Vector satisfies Ops {
    machine first(value: u8) -> u8 { value }
    machine second(value: u8) -> u8 { 7u8 }
}
"#;

#[test]
fn qualified_conformance_calls_keep_the_selected_member() {
    let entry_source = r#"
use provider.omg as engine;
machine main() crashes? Trap {
    let second: bool8 = true;
    let value: u8 = |engine|::Vector::second(3u8);
    match second && value == 7u8 && |engine|::Vector::first(4u8) == 4u8 {
        true -> done(), false -> bad()
    };
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    program::assert_files_silent_return(&[
        ("main.omg", entry_source),
        ("provider.omg", OPS_PROVIDER_SOURCE),
    ]);
    let conflicting_source = entry_source
        .replace(
            "machine main()",
            "trait Local { machine second(value: bool8) -> u8 reaches none; }\n\
             Vector satisfies Local { machine second(value: bool8) -> u8 { 0u8 } }\n\
             machine main()",
        )
        .replace(
            "match second &&",
            "match Vector::second(true) == 0u8 && second &&",
        );
    program::assert_files_silent_return(&[
        ("main.omg", &conflicting_source),
        ("provider.omg", OPS_PROVIDER_SOURCE),
    ]);
    let default_provider = OPS_PROVIDER_SOURCE
        .replace(
            "second(value: u8) -> u8 reaches none;",
            "second(value: u8) -> u8 reaches none { 7u8 }",
        )
        .replace("machine second(value: u8) -> u8 { 7u8 }", "");
    program::assert_files_silent_return(&[
        ("main.omg", &conflicting_source),
        ("provider.omg", &default_provider),
    ]);
    let wrong_argument = conflicting_source.replace("second(3u8)", "second(true)");
    let missing_member = OPS_PROVIDER_SOURCE.replace("second", "other");
    for (main_source, provider_source, expected_fragment) in [
        (wrong_argument.as_str(), OPS_PROVIDER_SOURCE, "TypeMismatch"),
        (
            conflicting_source.as_str(),
            missing_member.as_str(),
            "UndeclaredIdentifier",
        ),
    ] {
        assert_files_check_refused(
            &[("main.omg", main_source), ("provider.omg", provider_source)],
            expected_fragment,
        );
    }
}

#[test]
fn qualified_implementation_arguments_keep_their_identity_through_forwarding() {
    let alternate_source = r#"
use engine.omg as original;
public Vector satisfies |original|::Ops {
    machine first(value: u8) -> u8 { value }
    machine second(value: u8) -> u8 { 8u8 }
}
"#;
    let entry_source = r#"
use alternate.omg as second;
use engine.omg as engine;
machine apply<const V: |engine|::Ops>(value: u8) -> u8 { V::second(value) }
machine forward<const Implementation: |engine|::Ops>(value: u8) -> u8 { apply::<Implementation>(value) }
machine main() crashes? Trap {
    let first: u8 = apply::<|engine|::Vector>(3u8);
    let next: u8 = apply::<|second|::Vector>(3u8);
    let forwarded: u8 = forward::<|engine|::Vector>(3u8);
    let other: u8 = forward::<|second|::Vector>(3u8);
    transition first == 7u8 && next == 8u8 && forwarded == 7u8 && other == 8u8 {
        true -> done(), false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    program::assert_files_silent_return(&[
        ("main.omg", entry_source),
        ("engine.omg", OPS_PROVIDER_SOURCE),
        ("alternate.omg", alternate_source),
    ]);
    let inherited_alternate = alternate_source.replace(
        "public Vector satisfies |original|::Ops",
        "public trait Extra: |original|::Ops {}\npublic Vector satisfies Extra",
    );
    program::assert_files_silent_return(&[
        ("main.omg", entry_source),
        ("engine.omg", OPS_PROVIDER_SOURCE),
        ("alternate.omg", &inherited_alternate),
    ]);

    // The same operation signatures in another file do not establish
    // conformance to the caller's particular trait.
    let wrong_trait = OPS_PROVIDER_SOURCE.replace("7u8", "8u8");
    let missing_impl = alternate_source.replace("public Vector", "public Different");
    let wrong_forward = r#"
use alternate.omg as second;
use engine.omg as engine;
machine apply<const V: |engine|::Ops>(value: u8) -> u8 { V::second(value) }
machine forward<const Implementation: |second|::Ops>(value: u8) -> u8 { apply::<Implementation>(value) }
machine main() { let result: u8 = forward::<|second|::Vector>(3u8); }
"#;
    for (main_source, provider_source, expected_fragment) in [
        (entry_source, &wrong_trait, "ConformanceMismatch"),
        (wrong_forward, &wrong_trait, "ConformanceMismatch"),
        (entry_source, &missing_impl, "UndeclaredIdentifier"),
    ] {
        assert_files_check_refused(
            &[
                ("main.omg", main_source),
                ("engine.omg", OPS_PROVIDER_SOURCE),
                ("alternate.omg", provider_source),
            ],
            expected_fragment,
        );
    }
}

#[test]
fn instantiated_trait_defaults_unify_equal_implementations_and_reject_divergent_ones() {
    let metric_prelude = "trait Metric {\n\
                              machine base() -> u32 reaches none;\n\
                              machine doubled() -> u32 reaches none { base() +% base() }\n\
                          }\n\
                          machine seven() -> u32 reaches none { 7u32 }\n\
                          First satisfies Metric { Metric::base = seven; }\n\
                          data Box<const M: Metric> { value: u32; }\n";
    program::assert_silent_return(&format!(
        "{metric_prelude}\
         Second satisfies Metric {{ Metric::base = seven; }}\n\
         machine take_second(b: Box<Second>) -> u32 reaches none {{ b.value }}\n\
         machine run_metric<const M: Metric>() -> u32 reaches none {{ M::doubled() }}\n\
         machine main() crashes? Trap {{\n\
             let first: Box<First> = Box {{ value: First::doubled() }};\n\
             let from_second: u32 = take_second(first);\n\
             let from_call: u32 = run_metric::<Second>();\n\
             transition from_second == 14u32 && from_call == 14u32 {{ true -> done(), false -> wrong() }}\n\
             machine done() {{}}\n\
             machine wrong() crashes? Trap {{ crash Trap; }}\n\
         }}\n"
    ));

    // Negative twin 1: selecting a different prerequisite machine breaks equality.
    // Negative twin 2: an inline override declares a distinct machine even with the same result.
    for extra in [
        "machine eight() -> u32 reaches none { 8u32 }\n\
         Third satisfies Metric { Metric::base = eight; }\n\
         machine take_third(b: Box<Third>) -> u32 reaches none { b.value }\n\
         machine main() { let b: Box<First> = Box { value: 14u32 }; let _x: u32 = take_third(b); }\n",
        "Override satisfies Metric { Metric::base = seven; machine doubled() -> u32 reaches none { 14u32 } }\n\
         machine take_override(b: Box<Override>) -> u32 reaches none { b.value }\n\
         machine main() { let b: Box<First> = Box { value: 14u32 }; let _x: u32 = take_override(b); }\n",
    ] {
        assert_check_refused(&format!("{metric_prelude}{extra}"));
    }
}

#[test]
fn generic_constructors_of_one_schema_application_unify_across_names_order_and_unused_binders() {
    let pair_prelude = "trait Pair<A, B> {}\n\
                        Forward<A, B> satisfies Pair<A, B> {}\n\
                        Swapped<B, A> satisfies Pair<A, B> {}\n\
                        data PairHolder<A, B, const P: Pair<A, B>> { value: u32; }\n";
    program::assert_silent_return(&format!(
        "{pair_prelude}\
         trait Boxed<T> {{}}\n\
         First<T> satisfies Boxed<T> {{}}\n\
         Second<U> satisfies Boxed<U> {{}}\n\
         Padded<const Unused: u32, V> satisfies Boxed<V> {{}}\n\
         PaddedPair<const Unused: u32, B, A> satisfies Pair<A, B> {{}}\n\
         data Holder<T, const B: Boxed<T>> {{ value: u32; }}\n\
         machine take_second(h: Holder<u32, Second<u32>>) -> u32 reaches none {{ h.value }}\n\
         machine take_padded(h: Holder<u32, Padded<99u32, u32>>) -> u32 reaches none {{ h.value }}\n\
         machine take_swapped(p: PairHolder<u32, u64, Swapped<u64, u32>>) -> u32 reaches none {{ p.value }}\n\
         machine take_padded_pair(p: PairHolder<u32, u64, PaddedPair<7u32, u64, u32>>) -> u32 reaches none {{ p.value }}\n\
         machine main() crashes? Trap {{\n\
             let h1: Holder<u32, First<u32>> = Holder {{ value: 11u32 }};\n\
             let h2: Holder<u32, Second<u32>> = Holder {{ value: 13u32 }};\n\
             let p1: PairHolder<u32, u64, Forward<u32, u64>> = PairHolder {{ value: 17u32 }};\n\
             let p2: PairHolder<u32, u64, Swapped<u64, u32>> = PairHolder {{ value: 19u32 }};\n\
             let total: u32 = take_second(h1) +% take_padded(h2) +% take_swapped(p1) +% take_padded_pair(p2);\n\
             transition total == 60u32 {{ true -> done(), false -> wrong() }}\n\
             machine done() {{}}\n\
             machine wrong() crashes? Trap {{ crash Trap; }}\n\
         }}\n"
    ));

    // Negative twin 1: actual schema indices still distinguish values.
    assert_check_refused(
        "trait Tag<const N: u32> {}\n\
         Choice<const N: u32> satisfies Tag<N> {}\n\
         data Box<const N: u32, const T: Tag<N>> { value: u32; }\n\
         machine take_eight(b: Box<8u32, Choice<8u32>>) -> u32 reaches none { b.value }\n\
         machine main() { let b: Box<0u32, Choice<0u32>> = Box { value: 1u32 }; let _x: u32 = take_eight(b); }\n",
    );

    // Negative twin 2: swapped arguments that construct a different schema application reject.
    assert_check_refused(&format!(
        "{pair_prelude}\
         machine main() {{ let _p: PairHolder<u32, u64, Swapped<u32, u64>> = PairHolder {{ value: 1u32 }}; }}\n"
    ));
}

#[test]
fn static_call_arguments_unify_equal_implementations_and_unused_constructor_arguments() {
    let tag_box_prelude = "trait Tag {}\n\
                           data Box<const T: Tag> { value: u32; }\n\
                           machine wrap<const T: Tag>(v: u32) -> Box<T> reaches none { Box { value: v } }\n";
    program::assert_silent_return(&format!(
        "{tag_box_prelude}\
         First satisfies Tag {{}}\n\
         Choice<const N: u32> satisfies Tag {{}}\n\
         machine take_first(b: Box<First>) -> u32 reaches none {{ b.value }}\n\
         machine take_choice_zero(b: Box<Choice<0u32>>) -> u32 reaches none {{ b.value }}\n\
         machine main() crashes? Trap {{\n\
             let from_choice: Box<Choice<0u32>> = wrap::<Choice<8u32>>(23u32);\n\
             let from_first: Box<Choice<4u32>> = wrap::<First>(19u32);\n\
             let sum: u32 = take_first(from_choice) +% take_choice_zero(from_first);\n\
             transition sum == 42u32 {{ true -> done(), false -> wrong() }}\n\
             machine done() {{}}\n\
             machine wrong() crashes? Trap {{ crash Trap; }}\n\
         }}\n"
    ));

    // Positive twin 2: unused constructor argument works on a call even without a non-generic peer.
    program::assert_silent_return(&format!(
        "{tag_box_prelude}\
         Choice<const N: u32> satisfies Tag {{}}\n\
         machine take_zero(b: Box<Choice<0u32>>) -> u32 reaches none {{ b.value }}\n\
         machine main() crashes? Trap {{\n\
             let boxed: Box<Choice<8u32>> = wrap::<Choice<3u32>>(9u32);\n\
             match take_zero(boxed) == 9u32 {{ true -> done(), false -> wrong() }};\n\
             machine done() {{}}\n\
             machine wrong() crashes? Trap {{ crash Trap; }}\n\
         }}\n"
    ));

    // Negative twin: passing an implementation of a different schema rejects on a call.
    assert_check_refused(&format!(
        "{tag_box_prelude}\
         trait Other {{}}\n\
         Wrong satisfies Other {{}}\n\
         machine main() {{ let _b: Box<Wrong> = wrap::<Wrong>(1u32); }}\n"
    ));
}
