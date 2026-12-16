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

#[test]
fn open_array_const_implementation_compiles_and_rejects_mismatch() {
    let positive = r#"
trait Reading<const Required: [u64; 2]> {
    machine read() -> u64 ensures result >= Required[1];
}
Selected<const Setting: [u64; 2]> satisfies Reading<Setting> {
    machine read() -> u64 ensures result == Setting[1] { Setting[1] }
}
machine selected<const Required: [u64; 2], const Implementation: Reading<Required>>() -> u64
ensures result >= Required[1]
{ Implementation::read() }
machine construct<const Base: u64>() -> u64
requires Base <= 100
ensures result >= Base + 4
{
    selected::<([Base, Base + 4]), Selected<([Base, Base + 4])>>()
}
machine main() crashes? Trap {
    let value: u64 = construct::<3>();
    let difference: u64 = value - 7;
    transition difference == 0 { true -> done(), _ -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let prepared = prepare(&[("main.omg", positive)], Demand::Entries(&["main"]))
        .unwrap_or_else(|refusal| panic!("expected open array const impl to compile: {refusal:?}"));
    assert_no_specialized_deferred_refusals(&prepared);

    let negative = r#"
trait Reading<const Required: [u64; 2]> {
    machine read() -> u64 ensures result >= Required[1];
}
Selected<const Setting: [u64; 2]> satisfies Reading<Setting> {
    machine read() -> u64 ensures result == Setting[1] { Setting[1] }
}
machine selected<const Required: [u64; 2], const Implementation: Reading<Required>>() -> u64
ensures result >= Required[1]
{ Implementation::read() }
machine construct<const Base: u64>() -> u64
requires Base <= 100
ensures result >= Base + 4
{
    selected::<([Base, Base + 4]), Selected<([Base, Base + 3])>>()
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
        .expect("mismatched array const implementation must be rejected");
    assert!(
        refusal.iter().any(|(msg, _)| {
            msg.contains("cannot bind `Implementation` to conformance `Selected`")
                && msg.contains(
                    "expected a complete `Reading` implementation with the instantiated trait arguments",
                )
        }),
        "expected schema mismatch refusal, got: {refusal:?}"
    );
}

#[test]
fn cross_file_const_projection_and_private_offset_closure_compiles_and_rejects_mismatch() {
    let dep = r#"
public data Configuration [copy] { minimum: u64; }
data PrivateOffset [copy] { amount: u64; }
const SECRET: PrivateOffset = PrivateOffset { amount: 4 };
public const BASE_CONFIG: Configuration = Configuration { minimum: 3 };
public trait Reading<const Required: Configuration> {
    machine read() -> u64 ensures result >= Required.minimum;
}
public Selected<const Setting: Configuration> satisfies Reading<Setting> {
    machine read() -> u64 ensures result == Setting.minimum { Setting.minimum }
}
public machine selected<const Required: Configuration, const Implementation: Reading<Required>>() -> u64
ensures result >= Required.minimum
{ Implementation::read() }
public machine construct<const Base: u64>() -> u64
requires Base <= 100
ensures result >= Base + 4
{
    selected::<(Configuration { minimum: Base + SECRET.amount }), Selected<(Configuration { minimum: Base + SECRET.amount })>>()
}
"#;
    let positive_main = r#"
use dep.omg;
machine main() crashes? Trap {
    let from_helper: u64 = |dep|::construct::<3>();
    let from_proj: u64 = |dep|::selected::<
        (|dep|::Configuration { minimum: |dep|::BASE_CONFIG.minimum + 4 }),
        |dep|::Selected<(|dep|::Configuration { minimum: |dep|::BASE_CONFIG.minimum + 4 })>
    >();
    let diff_a: u64 = from_helper - 7;
    let diff_b: u64 = from_proj - 7;
    transition diff_a == 0 && diff_b == 0 { true -> done(), _ -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let prepared = package::prepare_with_imports(
        &[("main.omg", positive_main), ("dep.omg", dep)],
        Demand::Entries(&["main"]),
        &[("product/main.omg", "product/dep.omg", "dep")],
    )
    .unwrap_or_else(|refusal| {
        panic!("expected cross-file const projection to compile: {refusal:?}")
    });
    assert_no_specialized_deferred_refusals(&prepared);

    let negative_main = r#"
use dep.omg;
machine main() crashes? Trap {
    let from_proj: u64 = |dep|::selected::<
        (|dep|::Configuration { minimum: |dep|::BASE_CONFIG.minimum + 4 }),
        |dep|::Selected<(|dep|::Configuration { minimum: |dep|::BASE_CONFIG.minimum + 3 })>
    >();
    let diff: u64 = from_proj - 7;
    transition diff == 0 { true -> done(), _ -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let refusal = package::prepare_with_imports(
        &[("main.omg", negative_main), ("dep.omg", dep)],
        Demand::Entries(&["main"]),
        &[("product/main.omg", "product/dep.omg", "dep")],
    )
    .err()
    .expect("mismatched projected record const implementation must be rejected");
    assert!(
        refusal.iter().any(|(msg, _)| {
            msg.contains("cannot bind `Implementation` to conformance `Selected`")
                || msg.contains("expected a complete `Reading` implementation")
        }),
        "expected schema mismatch refusal, got: {refusal:?}"
    );
}

#[test]
fn computed_record_const_conformance_trait_argument_closes_and_rejects_mismatch() {
    let positive = r#"
data Configuration [copy] { minimum: u64; }
trait Reading<const Required: Configuration> {
    machine read() -> u64 ensures result >= Required.minimum;
}
Shifted<const Base: u64> satisfies Reading<(Configuration { minimum: Base })> {
    machine read() -> u64 ensures result == Base { Base }
}
machine selected<const Required: Configuration, const Implementation: Reading<Required>>() -> u64
ensures result >= Required.minimum
{ Implementation::read() }
machine main() crashes? Trap {
    let value: u64 = selected::<(Configuration { minimum: 7 }), Shifted<7>>();
    let difference: u64 = value - 7;
    transition difference == 0 { true -> done(), _ -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let prepared =
        prepare(&[("main.omg", positive)], Demand::Entries(&["main"])).unwrap_or_else(|refusal| {
            panic!("expected computed record-const conformance arg to compile: {refusal:?}")
        });
    assert_no_specialized_deferred_refusals(&prepared);

    let negative = r#"
data Configuration [copy] { minimum: u64; }
trait Reading<const Required: Configuration> {
    machine read() -> u64 ensures result >= Required.minimum;
}
Shifted<const Base: u64> satisfies Reading<(Configuration { minimum: Base })> {
    machine read() -> u64 ensures result == Base { Base }
}
machine selected<const Required: Configuration, const Implementation: Reading<Required>>() -> u64
ensures result >= Required.minimum
{ Implementation::read() }
machine main() crashes? Trap {
    let value: u64 = selected::<(Configuration { minimum: 8 }), Shifted<7>>();
    let difference: u64 = value - 8;
    transition difference == 0 { true -> done(), _ -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let refusal = prepare(&[("main.omg", negative)], Demand::Entries(&["main"]))
        .err()
        .expect("mismatched Shifted<7> for Reading<Configuration { minimum: 8 }> must be rejected");
    assert!(
        refusal.iter().any(|(msg, _)| {
            msg.contains("cannot bind `Implementation` to conformance")
                || msg.contains("expected a complete `Reading` implementation")
        }),
        "expected schema mismatch refusal, got: {refusal:?}"
    );
}

#[test]
fn side_table_prepares_applied_generic_implementations_and_cross_file_const_projections() {
    let dep = r#"
public data Configuration [copy] { minimum: u64; }
data PrivateOffset [copy] { amount: u64; }
const SECRET: PrivateOffset = PrivateOffset { amount: 4 };
public const BASE_CONFIG: Configuration = Configuration { minimum: 3 };
public trait Reading<const Required: Configuration> {
    machine read() -> u64 ensures result >= Required.minimum;
}
public Selected<const Setting: Configuration> satisfies Reading<Setting> {
    machine read() -> u64 ensures result == Setting.minimum { Setting.minimum }
}
public machine selected<const Required: Configuration, const Implementation: Reading<Required>>() -> u64
ensures result >= Required.minimum
{ Implementation::read() }
"#;
    let main = r#"
use dep.omg;
machine main() -> u64 {
    let min: u64 = |dep|::BASE_CONFIG.minimum;
    min
}
"#;
    let side = package::prepare_side_table_with_imports(
        &[("main.omg", main), ("dep.omg", dep)],
        &[("product/main.omg", "product/dep.omg", "dep")],
    );
    assert!(
        side.prepared.is_ok(),
        "expected cross-file applied generic impl & struct consts to prepare via side-tables, got {:?}",
        side.prepared.refusals()
    );
    assert!(
        side.prepared.specialization_count() >= 1,
        "expected main specialization in PreparedSideTable"
    );
}
