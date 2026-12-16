/*
    A match or transition arm binding shares one namespace with the
    machine's parameters and earlier locals
    (`wiki/spec/language/state_contracts.md`, "Bindings"). Each negative
    program differs from its positive twin only in the binding's name, so
    a refusal can come only from the reused name.
*/

use super::domain_lookup_tests::resolve_result;
use super::resolve_side_table_with_core;
use symbol_resolved_trees::side_table::ResolveRefusalKind;

const READING: &str = "data Reading { case Sample(value: u32); case Idle; }\n";

fn assert_refusal(body: &str, expected_kind: ResolveRefusalKind, expected_span: &str) {
    let source = format!("{READING}{body}");
    let program = resolve_side_table_with_core(&source);
    let refusal = program
        .side_table
        .refusals()
        .iter()
        .find(|refusal| refusal.kind == expected_kind)
        .unwrap_or_else(|| {
            panic!(
                "expected {expected_kind:?}, got {:?}",
                program.side_table.refusals()
            )
        });
    let span = refusal.span.span;
    assert_eq!(&source[span.start..span.end], expected_span);
}

fn accepts(body: &str) {
    let source = format!("{READING}{body}");
    let program = resolve_side_table_with_core(&source);
    assert!(
        program.is_ok(),
        "expected acceptance, got {:?}",
        program.side_table.refusals()
    );
}

#[test]
fn a_match_arm_binding_may_not_reuse_a_parameter_name() {
    let positive = "machine pick(limit: u32, r: Reading) -> u32 { \
             match r { Reading::Sample { value } -> value,  Reading::Idle -> limit } }";
    accepts(positive);
    assert_refusal(
        &positive.replace("limit", "value"),
        ResolveRefusalKind::BindingNameConflict,
        "value",
    );
}

#[test]
fn a_match_arm_binding_may_not_reuse_an_earlier_local_name() {
    let positive = "machine pick(r: Reading) -> u32 { let base: u32 = 1; \
             match r { Reading::Sample { value } -> value,  Reading::Idle -> base } }";
    accepts(positive);
    assert_refusal(
        &positive.replace("base", "value"),
        ResolveRefusalKind::BindingNameConflict,
        "value",
    );
}

#[test]
fn a_transition_arm_binding_may_not_reuse_a_parameter_name() {
    let positive = "machine pick(limit: u32, r: Reading) -> u32 { \
             transition r { Reading::Sample { value } -> value,  Reading::Idle -> limit } }";
    accepts(positive);
    assert_refusal(
        &positive.replace("limit", "value"),
        ResolveRefusalKind::BindingNameConflict,
        "value",
    );
}

#[test]
fn a_nested_arm_binding_may_not_reuse_its_enclosing_arm_binding() {
    let positive = "machine pick(r: Reading, s: Reading) -> u32 { \
             match r { Reading::Sample { value } -> match s { \
             Reading::Sample { value as inner } -> inner,  Reading::Idle -> value }, \
             Reading::Idle -> 0 } }";
    accepts(positive);
    assert_refusal(
        &positive.replace("value as inner } -> inner", "value } -> value"),
        ResolveRefusalKind::BindingNameConflict,
        "value",
    );
}

/// "A runtime parameter or local cannot reuse the name of a visible value
/// parameter or local": with two parameters of one name, every use reaches
/// the first and the second cannot be named. The twin renames one parameter.
#[test]
fn two_parameters_of_one_machine_may_not_share_a_name() {
    let positive = "machine pick(first: u32, second: u32) -> u32 { first }";
    accepts(positive);
    assert_refusal(
        &positive.replace("second", "first"),
        ResolveRefusalKind::DuplicateParameter,
        "first",
    );
}

/// The rule holds for each machine's own parameter list, nested ones too.
#[test]
fn a_nested_machine_may_not_repeat_a_parameter_name() {
    let positive = "machine outer(seed: u32) -> u32 { \
             transition { _ -> inner(seed, seed) } \
             machine inner(left: u32, right: u32) -> u32 { left } }";
    accepts(positive);
    assert_refusal(
        &positive.replace("right: u32", "left: u32"),
        ResolveRefusalKind::DuplicateParameter,
        "left",
    );
}

#[test]
fn different_arms_of_one_match_may_reuse_a_binding_name() {
    accepts(
        "machine pick(a: Reading, b: Reading) -> u32 { \
             let first: u32 = match a { Reading::Sample { value } -> value,  Reading::Idle -> 0 }; \
             match b { Reading::Sample { value } -> value + first,  Reading::Idle -> first } }",
    );
}

#[test]
fn visible_value_binders_reject_local_shadowing() {
    for source in [
        "machine pick(current: u32, sample: u32) -> u32 { match sample { current -> current, _ -> 0u32 } }",
        "machine pick(sample: u32) -> u32 { let current: u32 = 1u32; match sample { current -> current, _ -> 0u32 } }",
        "machine pick(current: u32, sample: u32) -> u32 { transition sample { current -> current, _ -> 0u32 } }",
        "machine pick(sample: u32) -> u32 { match sample { current -> match sample { current -> current } } }",
    ] {
        let program = resolve_side_table_with_core(source);
        let refusal = program
            .side_table
            .refusals()
            .iter()
            .find(|refusal| refusal.kind == ResolveRefusalKind::BindingNameConflict)
            .unwrap_or_else(|| {
                panic!(
                    "{source}: expected BindingNameConflict, got {:?}",
                    program.side_table.refusals()
                )
            });
        let span = refusal.span.span;
        assert_eq!(&source[span.start..span.end], "current");
    }
}

#[test]
fn generic_name_overlaps_reach_typing_with_the_binding_span() {
    for source in [
        "machine pick<const current: u32>(sample: u32) -> u32 { match sample { current -> current, _ -> 0u32 } }",
        "machine pick<const current: u32>(sample: u32) -> u32 { let current: u32 = sample; current }",
        "machine pick<const current: u32>(current: u32) -> u32 { current }",
        "machine pick<const current: u32>(sample: u32) -> u32 { transition (sample, sample) { (current, _) -> current, _ -> 0u32 } }",
        "data Reading { value: u32; } machine pick<const current: u32>(reading: Reading) -> u32 { match reading { Reading { value as current } -> current } }",
    ] {
        let program =
            resolve_result(source).unwrap_or_else(|errors| panic!("{source}: {errors:?}"));
        let [overlap] = program.generic_binding_overlaps.as_slice() else {
            panic!("expected one generic overlap in {source}");
        };
        assert_eq!(program.symbols.name(overlap.parameter), "current");
        assert_eq!(
            &source[overlap.binding.span.start..overlap.binding.span.end],
            "current"
        );
    }
}

#[test]
fn fresh_subject_patterns_bind_the_value_without_testing_equality() {
    for source in [
        "const current: u32 = 12u32; machine pick(sample: u32) -> u32 { match sample { current -> current } }",
        "machine pick<T>(sample: u32) -> u32 { match sample { T -> T } }",
        "machine pick(sample: u32) -> u32 { match sample { current if current == 0u32 -> current, current -> current } }",
        "machine pick(sample: u32) -> u32 { transition (sample, sample) { (current, _) -> current, (_, current) -> current } }",
    ] {
        let program =
            resolve_result(source).unwrap_or_else(|errors| panic!("{source}: {errors:?}"));
        assert!(
            program
                .tables
                .bodies
                .expressions
                .iter_expressions()
                .any(|(_, node)| matches!(
                    node,
                    crate::source_resolved::expression::ExpressionNode::SavedSubject(_)
                )),
            "{source}"
        );
    }
    accepts(
        "machine pick(current: u32) -> u32 { next(current) machine next(current: u32) -> u32 { current } }",
    );
    accepts("machine pick<T>(sample: u32) -> u32 { let T: u32 = sample; T }");
    accepts(
        r"use {omega}/language/core/proof/foundation.omg as proof; machine pick<const T: |proof|::Type<0>>(sample: u32) -> u32 { let T: u32 = sample; T }",
    );
    accepts("machine pick(ready: bool) -> u32 { transition { ready -> 1u32, _ -> 0u32 } }");
}

#[test]
fn a_mathematical_definition_resolves_each_tuple_patterns_field_against_its_own_record() {
    use crate::source_resolved::expression::{ExpressionNode, MatchPattern};

    let program = resolve_result(
        "data Left { value: u8; } data Right { value: u8; }
         let same(left: Left, right: Right): bool =
             match (left, right) { (Left { value as a }, Right { value as b }) -> a == b };",
    )
    .expect("proposition with two destructured records");
    let expressions = &program.tables.bodies.expressions;
    let definition = program
        .roots
        .mathematical_definitions
        .iter()
        .find(|definition| program.symbols.name(definition.symbol) == "same")
        .unwrap();
    let crate::source_resolved::mathematical::MathematicalBody::Definition(proposition) =
        definition.body
    else {
        panic!("expected the authored proposition");
    };
    let ExpressionNode::Match(dispatch) = expressions.expression(proposition) else {
        panic!("expected the proposition to match its two inputs");
    };
    let [arm] = expressions.match_arms(dispatch.arms) else {
        panic!("expected one match arm");
    };
    let fields = expressions
        .match_patterns(arm.patterns)
        .iter()
        .map(|pattern| {
            let MatchPattern::Destructure(pattern) = pattern else {
                panic!("expected a record pattern");
            };
            let [field] = expressions.match_fields(pattern.fields) else {
                panic!("expected one field");
            };
            program.symbols.display_path(field.field_symbol, "::")
        })
        .collect::<Vec<_>>();
    assert_eq!(fields, ["Left::value", "Right::value"]);
}
