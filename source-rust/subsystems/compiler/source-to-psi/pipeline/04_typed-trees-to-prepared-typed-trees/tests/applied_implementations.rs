//! Focused Stage 04+ integration tests for applied generic implementations
//! (`Impl<Args>`) in static record operands, trait arguments, and record const
//! parameters.

#[path = "support/prepared_package.rs"]
mod package;

use package::{Demand, Prepared, prepare};

fn assert_no_specialized_deferred_refusals(prepared: &Prepared) {
    let trees = prepared.program.trees();
    let refusals: Vec<_> = trees
        .machines()
        .iter()
        .filter(|machine| machine.type_parameters.is_empty())
        .filter_map(|machine| {
            trees
                .deferred_refusal(machine.symbol)
                .map(|row| (machine.name.as_str().to_owned(), row.detail.clone()))
        })
        .collect();
    assert!(
        refusals.is_empty(),
        "expected no deferred refusals on concrete/specialized machines, got: {refusals:?}"
    );
}

#[test]
fn applied_generic_implementation_as_static_record_operand_compiles_and_rejects_mismatch() {
    let positive = r#"
trait Reading<const Minimum: u64> {
    machine read() -> u64 ensures result >= Minimum;
}
Selected<const Value: u64> satisfies Reading<Value> {
    machine read() -> u64 ensures result == Value { Value }
}
machine selected<const Minimum: u64, const Implementation: Reading<Minimum>>() -> u64
ensures result >= Minimum
{ Implementation::read() }
machine construct<const Base: u64>() -> u64
requires Base <= 100
ensures result >= Base + 4
{ selected::<Base + 4, Selected<Base + 4>>() }
machine main() crashes? Trap {
    let value: u64 = construct::<3>();
    let difference: u64 = value - 7;
    transition difference == 0 { true -> done(), _ -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let prepared = prepare(&[("main.omg", positive)], Demand::Entries(&["main"]))
        .unwrap_or_else(|refusal| panic!("expected positive program to compile: {refusal:?}"));
    assert_no_specialized_deferred_refusals(&prepared);

    let negative = r#"
trait Reading<const Minimum: u64> {
    machine read() -> u64 ensures result >= Minimum;
}
Selected<const Value: u64> satisfies Reading<Value> {
    machine read() -> u64 ensures result == Value { Value }
}
machine selected<const Minimum: u64, const Implementation: Reading<Minimum>>() -> u64
ensures result >= Minimum
{ Implementation::read() }
machine construct<const Base: u64>() -> u64
requires Base <= 100
ensures result >= Base + 4
{ selected::<Base + 4, Selected<Base + 3>>() }
machine main() crashes? Trap {
    let value: u64 = construct::<3>();
    let difference: u64 = value - 7;
    transition difference == 0 { true -> done(), _ -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let refusal = prepare(&[("main.omg", negative)], Demand::Package)
        .err()
        .expect("mismatched Selected<Base + 3> for Reading<Base + 4> must be rejected");
    assert!(
        refusal.iter().any(|(msg, _)| {
            msg.contains("cannot bind `Implementation` to conformance `Selected`")
                && msg.contains(
                    "expected a complete `Reading` implementation with the instantiated trait arguments",
                )
                && msg.contains("another declared schema")
        }),
        "expected schema mismatch refusal, got: {refusal:?}"
    );
}

#[test]
fn applied_generic_implementation_as_trait_argument_closes() {
    let program = r#"
public data Box<Element> { value: Element; }
public trait Policy {
    machine width() -> u64;
}
public trait Calling<const Selected: Policy> {}
public GenericPolicy<Element, const Width: u64> satisfies Policy {
    machine width() -> u64 { Width }
}
public const PolicyWidth: u64 = 8;
public boundary trait LocalEntry: Calling<GenericPolicy<Box<u64>, PolicyWidth>> {
    machine value() -> u64 reaches none;
}
LocalMap satisfies LocalEntry {
    machine value() -> u64 { 42 }
}
machine main() -> u64 { LocalMap::value() }
"#;
    prepare(&[("main.omg", program)], Demand::Package).unwrap_or_else(|refusal| {
        panic!("expected trait-argument applied impl to compile: {refusal:?}")
    });
}

#[test]
fn open_record_const_implementation_compiles_and_rejects_mismatch() {
    let positive = r#"
data Configuration [copy] { minimum: u64; }
trait Reading<const Required: Configuration> {
    machine read() -> u64 ensures result >= Required.minimum;
}
Selected<const Setting: Configuration> satisfies Reading<Setting> {
    machine read() -> u64 ensures result == Setting.minimum { Setting.minimum }
}
machine selected<const Required: Configuration, const Implementation: Reading<Required>>() -> u64
ensures result >= Required.minimum
{ Implementation::read() }
machine construct<const Base: u64>() -> u64
requires Base <= 100
ensures result >= Base + 4
{
    selected::<(Configuration { minimum: Base + 4 }), Selected<(Configuration { minimum: Base + 4 })>>()
}
machine main() crashes? Trap {
    let value: u64 = construct::<3>();
    let difference: u64 = value - 7;
    transition difference == 0 { true -> done(), _ -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let prepared =
        prepare(&[("main.omg", positive)], Demand::Entries(&["main"])).unwrap_or_else(|refusal| {
            panic!("expected open record const impl to compile: {refusal:?}")
        });
    assert_no_specialized_deferred_refusals(&prepared);

    let negative = r#"
data Configuration [copy] { minimum: u64; }
trait Reading<const Required: Configuration> {
    machine read() -> u64 ensures result >= Required.minimum;
}
Selected<const Setting: Configuration> satisfies Reading<Setting> {
    machine read() -> u64 ensures result == Setting.minimum { Setting.minimum }
}
machine selected<const Required: Configuration, const Implementation: Reading<Required>>() -> u64
ensures result >= Required.minimum
{ Implementation::read() }
machine construct<const Base: u64>() -> u64
requires Base <= 100
ensures result >= Base + 4
{
    selected::<(Configuration { minimum: Base + 4 }), Selected<(Configuration { minimum: Base + 3 })>>()
}
machine main() crashes? Trap {
    let value: u64 = construct::<3>();
    let difference: u64 = value - 7;
    transition difference == 0 { true -> done(), _ -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let refusal = prepare(&[("main.omg", negative)], Demand::Package)
        .err()
        .expect("mismatched record const implementation must be rejected");
    assert!(
        refusal.iter().any(|(msg, _)| {
            msg.contains("cannot bind `Implementation` to conformance `Selected`")
                && msg.contains(
                    "expected a complete `Reading` implementation with the instantiated trait arguments",
                )
                && msg.contains("another declared schema")
        }),
        "expected schema mismatch refusal, got: {refusal:?}"
    );
}
