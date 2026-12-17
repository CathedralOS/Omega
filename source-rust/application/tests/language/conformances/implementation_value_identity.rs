//! Resulting-value identity for named operation-record implementations:
//! instantiated trait defaults, generic constructors of one schema application,
//! and implementations passed as static arguments on calls
//! (`wiki/spec/language/conformances.md#resulting-value-identity`).

use crate::program;

#[test]
fn qualified_conformance_calls_keep_the_selected_member() {
    let provider = r#"
        public trait Ops {
            machine first(value: u8) -> u8 reaches none;
            machine second(value: u8) -> u8 reaches none;
        }
        public Vector satisfies Ops {
            machine first(value: u8) -> u8 { value }
            machine second(value: u8) -> u8 { 7u8 }
        }
    "#;
    let entry = r#"
        use provider.omg as engine;
        machine main() crashes? Trap {
            let second: bool = true;
            let value: u8 = |engine|::Vector::second(3u8);
            transition second && value == 7u8 && |engine|::Vector::first(4u8) == 4u8 {
                true -> done(), false -> bad()
            }
            machine done() {}
            machine bad() crashes Trap { crash Trap; }
        }
    "#;
    program::assert_files_silent_return(&[("main.omg", entry), ("provider.omg", provider)]);
    let conflicting = entry.replace(
        "machine main()",
        "trait Local { machine second(value: bool) -> u8 reaches none; }
         Vector satisfies Local { machine second(value: bool) -> u8 { 0u8 } }
         machine main()",
    );
    let conflicting = conflicting.replace(
        "transition second &&",
        "transition Vector::second(true) == 0u8 && second &&",
    );
    program::assert_files_silent_return(&[("main.omg", &conflicting), ("provider.omg", provider)]);
    let default_provider = provider
        .replace(
            "second(value: u8) -> u8 reaches none;",
            "second(value: u8) -> u8 reaches none { 7u8 }",
        )
        .replace("machine second(value: u8) -> u8 { 7u8 }", "");
    program::assert_files_silent_return(&[
        ("main.omg", &conflicting),
        ("provider.omg", &default_provider),
    ]);
    let wrong_argument = conflicting.replace("second(3u8)", "second(true)");
    let missing = provider.replace("second", "other");
    for (main, imported, expected) in [
        (wrong_argument.as_str(), provider, "TypeMismatch"),
        (
            conflicting.as_str(),
            missing.as_str(),
            "UndeclaredIdentifier",
        ),
    ] {
        let (result, report) = program::invoke_files(
            &[("main.omg", main), ("provider.omg", imported)],
            &["--check"],
        );
        assert!(
            !result.status.success() && report.contains(expected),
            "{report}"
        );
    }
}

#[test]
fn qualified_implementation_arguments_keep_their_identity_through_forwarding() {
    let engine = r#"
public trait Ops {
    machine first(value: u8) -> u8 reaches none;
    machine second(value: u8) -> u8 reaches none;
}
public Vector satisfies Ops {
    machine first(value: u8) -> u8 { value }
    machine second(value: u8) -> u8 { 7u8 }
}
"#;
    let alternate = r#"
use engine.omg as original;
public Vector satisfies |original|::Ops {
    machine first(value: u8) -> u8 { value }
    machine second(value: u8) -> u8 { 8u8 }
}
"#;
    let entry = r#"
use alternate.omg as second;
use engine.omg as engine;
machine apply<const V: |engine|::Ops>(value: u8) -> u8 { V::second(value) }
machine forward<const Implementation: |engine|::Ops>(value: u8) -> u8 {
    apply::<Implementation>(value)
}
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
        ("main.omg", entry),
        ("engine.omg", engine),
        ("alternate.omg", alternate),
    ]);
    let inherited = alternate.replace(
        "public Vector satisfies |original|::Ops",
        "public trait Extra: |original|::Ops {}\npublic Vector satisfies Extra",
    );
    program::assert_files_silent_return(&[
        ("main.omg", entry),
        ("engine.omg", engine),
        ("alternate.omg", &inherited),
    ]);

    // The same operation signatures in another file do not establish
    // conformance to the caller's particular trait.
    let wrong_trait = engine.replace("7u8", "8u8");
    let missing = alternate.replace("public Vector", "public Different");
    let wrong_forward = r#"
use alternate.omg as second;
use engine.omg as engine;
machine apply<const V: |engine|::Ops>(value: u8) -> u8 { V::second(value) }
machine forward<const Implementation: |second|::Ops>(value: u8) -> u8 {
    apply::<Implementation>(value)
}
machine main() { let result: u8 = forward::<|second|::Vector>(3u8); }
"#;
    for (source, provider, diagnostic) in [
        (entry, &wrong_trait, "ConformanceMismatch"),
        (wrong_forward, &wrong_trait, "ConformanceMismatch"),
        (entry, &missing, "UndeclaredIdentifier"),
    ] {
        let (result, report) = program::invoke_files(
            &[
                ("main.omg", source),
                ("engine.omg", engine),
                ("alternate.omg", provider),
            ],
            &["--check"],
        );
        assert!(
            !result.status.success() && report.contains(diagnostic),
            "{report}"
        );
    }
}

#[test]
fn instantiated_trait_defaults_unify_equal_implementations_and_reject_divergent_ones() {
    let positive = r#"
trait Metric {
    machine base() -> u32 reaches none;
    machine doubled() -> u32 reaches none {
        base() +% base()
    }
}

machine seven() -> u32 reaches none { 7u32 }

First satisfies Metric {
    Metric::base = seven;
}

Second satisfies Metric {
    Metric::base = seven;
}

data Box<const M: Metric> {
    value: u32;
}

machine take_second(b: Box<Second>) -> u32 reaches none {
    b.value
}

machine run_metric<const M: Metric>() -> u32 reaches none {
    M::doubled()
}

machine main() crashes? Trap {
    let first: Box<First> = Box { value: First::doubled() };
    let from_second: u32 = take_second(first);
    let from_call: u32 = run_metric::<Second>();
    transition from_second == 14u32 && from_call == 14u32 {
        true -> done(),
        false -> wrong(),
    }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    program::assert_silent_return(positive);

    // Negative twin 1: selecting a different prerequisite machine breaks equality
    // even though both implementations instantiate the same trait default.
    let different_base = r#"
trait Metric {
    machine base() -> u32 reaches none;
    machine doubled() -> u32 reaches none {
        base() +% base()
    }
}

machine seven() -> u32 reaches none { 7u32 }
machine eight() -> u32 reaches none { 8u32 }

First satisfies Metric { Metric::base = seven; }
Third satisfies Metric { Metric::base = eight; }

data Box<const M: Metric> { value: u32; }
machine take_third(b: Box<Third>) -> u32 reaches none { b.value }

machine main() {
    let b: Box<First> = Box { value: 14u32 };
    let _x: u32 = take_third(b);
}
"#;
    let (output, report) = program::invoke(different_base, &["--check"]);
    assert!(!output.status.success(), "{report}");

    // Negative twin 2: an inline override declares a distinct machine even if it
    // computes the same result as the trait default.
    let inline_override = r#"
trait Metric {
    machine base() -> u32 reaches none;
    machine doubled() -> u32 reaches none {
        base() +% base()
    }
}

machine seven() -> u32 reaches none { 7u32 }

First satisfies Metric { Metric::base = seven; }
Override satisfies Metric {
    Metric::base = seven;
    machine doubled() -> u32 reaches none { 14u32 }
}

data Box<const M: Metric> { value: u32; }
machine take_override(b: Box<Override>) -> u32 reaches none { b.value }

machine main() {
    let b: Box<First> = Box { value: 14u32 };
    let _x: u32 = take_override(b);
}
"#;
    let (output, report) = program::invoke(inline_override, &["--check"]);
    assert!(!output.status.success(), "{report}");
}

#[test]
fn generic_constructors_of_one_schema_application_unify_across_names_order_and_unused_binders() {
    let positive = r#"
trait Boxed<T> {}
First<T> satisfies Boxed<T> {}
Second<U> satisfies Boxed<U> {}
Padded<const Unused: u32, V> satisfies Boxed<V> {}

trait Pair<A, B> {}
Forward<A, B> satisfies Pair<A, B> {}
Swapped<B, A> satisfies Pair<A, B> {}
PaddedPair<const Unused: u32, B, A> satisfies Pair<A, B> {}

data Holder<T, const B: Boxed<T>> { value: u32; }
data PairHolder<A, B, const P: Pair<A, B>> { value: u32; }

machine take_second(h: Holder<u32, Second<u32>>) -> u32 reaches none {
    h.value
}

machine take_padded(h: Holder<u32, Padded<99u32, u32>>) -> u32 reaches none {
    h.value
}

machine take_swapped(p: PairHolder<u32, u64, Swapped<u64, u32>>) -> u32 reaches none {
    p.value
}

machine take_padded_pair(
    p: PairHolder<u32, u64, PaddedPair<7u32, u64, u32>>
) -> u32 reaches none {
    p.value
}

machine main() crashes? Trap {
    let h1: Holder<u32, First<u32>> = Holder { value: 11u32 };
    let h2: Holder<u32, Second<u32>> = Holder { value: 13u32 };
    let p1: PairHolder<u32, u64, Forward<u32, u64>> = PairHolder { value: 17u32 };
    let p2: PairHolder<u32, u64, Swapped<u64, u32>> = PairHolder { value: 19u32 };
    let total: u32 = take_second(h1) +% take_padded(h2) +% take_swapped(p1) +% take_padded_pair(p2);
    transition total == 60u32 {
        true -> done(),
        false -> wrong(),
    }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    program::assert_silent_return(positive);

    // Negative twin 1: actual schema indices still distinguish values.
    let different_index = r#"
trait Tag<const N: u32> {}
Choice<const N: u32> satisfies Tag<N> {}

data Box<const N: u32, const T: Tag<N>> { value: u32; }
machine take_eight(b: Box<8u32, Choice<8u32>>) -> u32 reaches none { b.value }

machine main() {
    let b: Box<0u32, Choice<0u32>> = Box { value: 1u32 };
    let _x: u32 = take_eight(b);
}
"#;
    let (output, report) = program::invoke(different_index, &["--check"]);
    assert!(!output.status.success(), "{report}");

    // Negative twin 2: swapped arguments that construct a different schema application reject.
    let wrong_swap_order = r#"
trait Pair<A, B> {}
Forward<A, B> satisfies Pair<A, B> {}
Swapped<B, A> satisfies Pair<A, B> {}

data PairHolder<A, B, const P: Pair<A, B>> { value: u32; }

machine main() {
    let _p: PairHolder<u32, u64, Swapped<u32, u64>> = PairHolder { value: 1u32 };
}
"#;
    let (output, report) = program::invoke(wrong_swap_order, &["--check"]);
    assert!(!output.status.success(), "{report}");
}

#[test]
fn static_call_arguments_unify_equal_implementations_and_unused_constructor_arguments() {
    let positive = r#"
trait Tag {}
First satisfies Tag {}
Choice<const N: u32> satisfies Tag {}

data Box<const T: Tag> {
    value: u32;
}

machine wrap<const T: Tag>(v: u32) -> Box<T> reaches none {
    Box { value: v }
}

machine take_first(b: Box<First>) -> u32 reaches none {
    b.value
}

machine take_choice_zero(b: Box<Choice<0u32>>) -> u32 reaches none {
    b.value
}

machine main() crashes? Trap {
    let from_choice: Box<Choice<0u32>> = wrap::<Choice<8u32>>(23u32);
    let from_first: Box<Choice<4u32>> = wrap::<First>(19u32);
    let sum: u32 = take_first(from_choice) +% take_choice_zero(from_first);
    transition sum == 42u32 {
        true -> done(),
        false -> wrong(),
    }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    program::assert_silent_return(positive);

    // Positive twin 2: unused constructor argument works on a call even without
    // a non-generic peer in scope.
    let without_non_generic_peer = r#"
trait Tag {}
Choice<const N: u32> satisfies Tag {}

data Box<const T: Tag> { value: u32; }

machine wrap<const T: Tag>(v: u32) -> Box<T> reaches none {
    Box { value: v }
}

machine take_zero(b: Box<Choice<0u32>>) -> u32 reaches none {
    b.value
}

machine main() crashes? Trap {
    let boxed: Box<Choice<8u32>> = wrap::<Choice<3u32>>(9u32);
    transition take_zero(boxed) == 9u32 {
        true -> done(),
        false -> wrong(),
    }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    program::assert_silent_return(without_non_generic_peer);

    // Negative twin: passing an implementation of a different schema rejects on a call.
    let wrong_schema = r#"
trait Tag {}
trait Other {}
Wrong satisfies Other {}

data Box<const T: Tag> { value: u32; }
machine wrap<const T: Tag>(v: u32) -> Box<T> reaches none {
    Box { value: v }
}

machine main() {
    let _b: Box<Wrong> = wrap::<Wrong>(1u32);
}
"#;
    let (output, report) = program::invoke(wrong_schema, &["--check"]);
    assert!(!output.status.success(), "{report}");
}
