//! Data indexed by a value or a type, read from source as a Build program.
//!
//! generics.md, "Value binders and const requirements": in
//! `data Index<Limit: u32> requires value < Limit`, `Limit` is an index of
//! the type, and "Constructing an instance owes the coupling" at the
//! argument. data_and_literals.md, "Case constraints": `data Value<T>`
//! relates its case to `T`, so a `Value<i32>` is `Value::Integer`. Each
//! twin differs from its positive in the one constructed value.

use crate::tests::build_purpose::judge_build;
use crate::tests::*;

const INDEX: &str = include_str!("../../../tests/fixtures/value_indexed_data/run/index/main.omg");
const INDEX_AT_LIMIT: &str =
    include_str!("../../../tests/fixtures/value_indexed_data/fail/index_at_limit/main.omg");
const CASE_TYPE: &str =
    include_str!("../../../tests/fixtures/value_indexed_data/run/case_type/main.omg");
const CASE_TYPE_MISMATCH: &str =
    include_str!("../../../tests/fixtures/value_indexed_data/fail/case_type_mismatch/main.omg");

fn build(source: &str) -> String {
    assert!(
        source.contains("machine main()"),
        "the fixture names its entry `main`"
    );
    source.replace("machine main()", "machine build_entry()")
}

/// `accepted`, or each unproved obligation's kind, or the refusal's text.
fn verdict(source: &str) -> String {
    match judge_build(&build(source)) {
        Ok(RouteVerdict::Accepted(accepted)) => {
            accepted.publish_invocation().unwrap();
            "accepted".to_owned()
        }
        Ok(RouteVerdict::Rejected { unproved, .. })
            if !unproved.is_empty()
                && unproved
                    .iter()
                    .all(|row| matches!(row.kind, ObligationKind::DataDomain { .. })) =>
        {
            "data domain unproved".to_owned()
        }
        Err(crate::CompilationRefusal::Elaboration(refusal))
        | Ok(RouteVerdict::FallBack(refusal)) => refusal.detail,
        other => panic!("{other:?}"),
    }
}

#[test]
fn a_value_binder_is_the_index_its_construction_owes() {
    assert_eq!(verdict(INDEX), "accepted");
    assert_eq!(verdict(INDEX_AT_LIMIT), "data domain unproved");
}

/// `const Limit` asks for a static argument; the coupling is the same.
#[test]
fn a_const_binder_is_owed_the_same_way() {
    let constant = |source: &str| source.replace("Index<Limit: u32>", "Index<const Limit: u32>");
    assert_ne!(constant(INDEX), INDEX);
    assert_eq!(verdict(&constant(INDEX)), "accepted");
    assert_eq!(verdict(&constant(INDEX_AT_LIMIT)), "data domain unproved");
}

#[test]
fn a_case_constraint_selects_the_case_its_type_argument_allows() {
    assert_eq!(verdict(CASE_TYPE), "accepted");
    assert_eq!(verdict(CASE_TYPE_MISMATCH), "data domain unproved");
}

#[test]
fn a_computed_static_argument_evaluates_for_a_generic_call_and_index() {
    let program = |value: u32| {
        format!(
            "data Index<Limit: u32> [copy] requires value < Limit {{\n\
                 value: u32;\n\
             }}\n\
             machine inner<Limit: u32>(x: u32) -> Index<Limit> requires x < Limit {{\n\
                 Index {{ value: x }}\n\
             }}\n\
             machine outer<Count: u32>() -> u32 requires Count < 100 {{\n\
                 let idx: Index<Count + 1> = inner::<Count + 1>({value}u32);\n\
                 idx.value\n\
             }}\n\
             machine main() -> u32 {{\n\
                 outer::<3>()\n\
             }}\n"
        )
    };
    let entry_verdict = |source: &str| {
        let mut parts = crate::tests::build_purpose::judge_build_all(&build(source));
        match parts.remove(0) {
            Ok(RouteVerdict::Accepted(accepted)) => {
                accepted.publish_invocation().unwrap();
                "accepted".to_owned()
            }
            Ok(RouteVerdict::Rejected { unproved, .. })
                if !unproved.is_empty()
                    && unproved.iter().all(|row| {
                        matches!(
                            row.kind,
                            ObligationKind::DataDomain { .. }
                                | ObligationKind::CallRequirement { .. }
                        )
                    }) =>
            {
                "domain or precondition unproved".to_owned()
            }
            Err(crate::CompilationRefusal::Elaboration(refusal))
            | Ok(RouteVerdict::FallBack(refusal)) => refusal.detail,
            other => panic!("{other:?}"),
        }
    };
    assert_eq!(entry_verdict(&program(3)), "accepted");
    assert_eq!(
        entry_verdict(&program(4)),
        "domain or precondition unproved"
    );
}

#[test]
fn runtime_value_arguments_enforce_bounds_at_construction_writes_calls_and_returns() {
    let header = "data Index<Limit: u32> [copy] requires value < Limit {\n\
                      value: u32;\n\
                  }\n";
    // Positive: runtime limit establishes value < Limit and exposes it on reads.
    assert_eq!(
        verdict(&format!(
            "{header}\
             machine probe(limit: u32) -> u32 requires limit >= 9 && limit <= 10 ensures result < limit {{\n\
                 let indexed: Index<limit> = Index {{ value: 8u32 }};\n\
                 indexed.value\n\
             }}\n\
             machine main() {{ _ = probe(9u32); _ = probe(10u32); }}\n"
        )),
        "accepted"
    );
    // Negative twin: value 10 violates value < Limit when limit <= 10.
    assert_eq!(
        verdict(&format!(
            "{header}\
             machine probe(limit: u32) -> u32 requires limit >= 9 && limit <= 10 {{\n\
                 let indexed: Index<limit> = Index {{ value: 10u32 }};\n\
                 indexed.value\n\
             }}\n\
             machine main() {{ _ = probe(9u32); }}\n"
        )),
        "data domain unproved"
    );
    // Negative twin: public unconstrained limit cannot prove value < Limit.
    assert_eq!(
        verdict(&format!(
            "{header}\
             public machine probe(limit: u32) -> u32 {{\n\
                 let indexed: Index<limit> = Index {{ value: 8u32 }};\n\
                 indexed.value\n\
             }}\n\
             machine main() {{ _ = probe(9u32); }}\n"
        )),
        "data domain unproved"
    );
    // Field writes on mutable Index<limit>: in-range accepted, out-of-range rejected.
    assert_eq!(
        verdict(&format!(
            "{header}\
             machine write_ok(limit: u32) -> u32 requires limit >= 9 && limit <= 10 {{\n\
                 mutable indexed: Index<limit> = Index {{ value: 8u32 }};\n\
                 indexed.value = 7u32;\n\
                 indexed.value\n\
             }}\n\
             machine main() {{ _ = write_ok(9u32); }}\n"
        )),
        "accepted"
    );
    assert_eq!(
        verdict(&format!(
            "{header}\
             machine write_bad(limit: u32) -> u32 requires limit >= 9 && limit <= 10 {{\n\
                 mutable indexed: Index<limit> = Index {{ value: 8u32 }};\n\
                 indexed.value = 10u32;\n\
                 indexed.value\n\
             }}\n\
             machine main() {{ _ = write_bad(9u32); }}\n"
        )),
        "data domain unproved"
    );
    // Calls and returns with runtime-indexed records.
    let call_and_return = |extra_req: &str| {
        format!(
            "{header}\
             machine make_index(limit: u32) -> Index<limit> requires limit >= 9 {{\n\
                 Index {{ value: 8u32 }}\n\
             }}\n\
             machine read_index(limit: u32, idx: Index<limit>) -> u32 ensures result < limit {{\n\
                 idx.value\n\
             }}\n\
             machine check(a: u32, b: u32) -> u32 requires a >= 9 && b >= 9{extra_req} {{\n\
                 let idx: Index<a> = make_index(a);\n\
                 read_index(b, idx)\n\
             }}\n\
             machine main() {{ _ = check(9u32, 9u32); }}\n"
        )
    };
    assert_eq!(verdict(&call_and_return(" && a == b")), "accepted");
    // Without proving a == b, passing Index<a> where Index<b> is expected must be rejected.
    let mismatch_call = judge_build(&build(&call_and_return("")));
    assert!(
        matches!(mismatch_call, Ok(RouteVerdict::Rejected { ref unproved, .. }) if !unproved.is_empty()),
        "passing Index<a> to Index<b> without a == b must reject, got: {mismatch_call:?}"
    );
    // Local rebinding Index<a> -> Index<b>: accepted when a == b is proved, rejected otherwise.
    let rebind = |extra_req: &str| {
        format!(
            "{header}\
             machine check(a: u32, b: u32) -> u32 requires a >= 9 && b >= 9{extra_req} {{\n\
                 let x: Index<a> = Index {{ value: 8u32 }};\n\
                 let y: Index<b> = x;\n\
                 y.value\n\
             }}\n\
             machine main() {{ _ = check(9u32, 9u32); }}\n"
        )
    };
    assert_eq!(verdict(&rebind(" && a == b")), "accepted");
    let mismatch_rebind = judge_build(&build(&rebind("")));
    assert!(
        matches!(mismatch_rebind, Ok(RouteVerdict::Rejected { ref unproved, .. }) if !unproved.is_empty()),
        "rebinding Index<a> to Index<b> without a == b must reject, got: {mismatch_rebind:?}"
    );
    // Whole-record reassignment of mutable Index<a> with Index<b>: accepted iff a == b.
    let reassign = |extra_req: &str| {
        format!(
            "{header}\
             machine check(a: u32, b: u32) -> u32 requires a >= 9 && b >= 9{extra_req} {{\n\
                 mutable x: Index<a> = Index {{ value: 8u32 }};\n\
                 let y: Index<b> = Index {{ value: 7u32 }};\n\
                 x = y;\n\
                 x.value\n\
             }}\n\
             machine main() {{ _ = check(9u32, 9u32); }}\n"
        )
    };
    assert_eq!(verdict(&reassign(" && a == b")), "accepted");
    let mismatch_reassign = judge_build(&build(&reassign("")));
    assert!(
        matches!(mismatch_reassign, Ok(RouteVerdict::Rejected { ref unproved, .. }) if !unproved.is_empty()),
        "reassigning mutable Index<a> with Index<b> without a == b must reject, got: {mismatch_reassign:?}"
    );
    // Later mutation of `limit` must NOT retag an already constructed Index<limit>.
    let mutated_limit = format!(
        "{header}\
         machine main() -> u32 {{\n\
             mutable limit: u32 = 10u32;\n\
             mutable idx: Index<limit> = Index {{ value: 8u32 }};\n\
             limit = 20u32;\n\
             idx.value = 15u32;\n\
             idx.value\n\
         }}\n"
    );
    assert_eq!(verdict(&mutated_limit), "data domain unproved");
    // Static Index<5> interoperates with runtime read_index(5, idx) and rejects read_index(6, idx).
    let static_to_runtime = |arg: u32| {
        format!(
            "{header}\
             machine read_index(limit: u32, idx: Index<limit>) -> u32 ensures result < limit {{\n\
                 idx.value\n\
             }}\n\
             machine main() -> u32 {{\n\
                 let idx: Index<5> = Index {{ value: 3u32 }};\n\
                 read_index({arg}u32, idx)\n\
             }}\n"
        )
    };
    assert_eq!(verdict(&static_to_runtime(5)), "accepted");
    let wrong_static_call = judge_build(&build(&static_to_runtime(6)));
    assert!(
        matches!(wrong_static_call, Ok(RouteVerdict::Rejected { ref unproved, .. }) if !unproved.is_empty()),
        "passing Index<5> to read_index(6, idx) must reject, got: {wrong_static_call:?}"
    );
    // A `const` binder still rejects a runtime argument.
    let const_binder_runtime = "data Fixed<const Limit: u32> [copy] requires value < Limit {\n\
                                    value: u32;\n\
                                }\n\
                                machine probe(limit: u32) -> u32 requires limit >= 9 && limit <= 10 {\n\
                                    let indexed: Fixed<limit> = Fixed { value: 8u32 };\n\
                                    indexed.value\n\
                                }\n\
                                machine main() { _ = probe(9u32); }\n";
    let const_refusal = judge_build(&build(const_binder_runtime));
    assert!(
        !matches!(const_refusal, Ok(RouteVerdict::Accepted(_))),
        "const binder must reject runtime argument, got: {const_refusal:?}"
    );
}

#[test]
fn runtime_value_generic_machines_check_bounds_data_indices_and_const_rejection() {
    let header = "data Index<Limit: u32> [copy] requires value < Limit {\n\
                      value: u32;\n\
                  }\n";

    // Positive: one runtime-value-generic machine accepts both static and
    // multiple distinct runtime arguments when callers establish its bound.
    let prefix_count = |extra_req: &str| {
        format!(
            "machine prefix_count<Count: u32>(limit: u32) -> u32\n\
             requires Count <= limit\n\
             ensures result == Count\n\
             {{\n\
                 Count\n\
             }}\n\
             machine probe(a: u32, b: u32, limit: u32) -> u32\n\
             requires a <= limit && b <= limit && limit >= 16{extra_req}\n\
             ensures result == a\n\
             {{\n\
                 let first: u32 = prefix_count::<a>(limit);\n\
                 _ = prefix_count::<b>(limit);\n\
                 _ = prefix_count::<16>(limit);\n\
                 first\n\
             }}\n\
             machine main() {{ _ = probe(4u32, 8u32, 16u32); }}\n"
        )
    };
    assert_eq!(verdict(&prefix_count("")), "accepted");
    crate::tests::build_purpose::execute_unit(&build(&prefix_count("")));

    // Confirm both runtime calls (`a` and `b`) share one generated machine
    // while the static call (`16`) retains its own static specialization.
    let typed =
        crate::tests::build_purpose::frontier_of("machine main() {}", &build(&prefix_count("")));
    let prepared = crate::prepare_fixture(typed).into_inner();
    let prefix_specializations = prepared
        .machine_specializations
        .iter()
        .filter(|row| prepared.symbols.name(row.template) == "prefix_count")
        .count();
    assert_eq!(
        prefix_specializations, 2,
        "two runtime calls (`a` and `b`) must share one runtime body plus one static body for `16`"
    );

    // Negative twin: omitting `b <= limit` rejects the call precondition.
    let unproved_bound = "machine prefix_count<Count: u32>(limit: u32) -> u32\n\
                          requires Count <= limit\n\
                          ensures result == Count\n\
                          {\n\
                              Count\n\
                          }\n\
                          machine probe(a: u32, b: u32, limit: u32) -> u32\n\
                          requires a <= limit\n\
                          {\n\
                              _ = prefix_count::<a>(limit);\n\
                              prefix_count::<b>(limit)\n\
                          }\n\
                          machine main() { _ = probe(4u32, 8u32, 16u32); }\n";
    let unproved_call = judge_build(&build(unproved_bound));
    assert!(
        matches!(
            unproved_call,
            Ok(RouteVerdict::Rejected { ref unproved, .. })
                if !unproved.is_empty()
                    && unproved
                        .iter()
                        .all(|row| matches!(row.kind, ObligationKind::CallRequirement { .. }))
        ),
        "unproved runtime value generic precondition must reject, got: {unproved_call:?}"
    );

    // Positive & negative twins: runtime-value-generic machines returning and
    // consuming value-indexed data (`Index<Limit>`).
    let indexed_machines = |extra_req: &str, value: u32| {
        format!(
            "{header}\
             machine make_index<Limit: u32>(x: u32) -> Index<Limit> requires x < Limit {{\n\
                 Index {{ value: x }}\n\
             }}\n\
             machine read_index<Limit: u32>(idx: Index<Limit>) -> u32 ensures result < Limit {{\n\
                 idx.value\n\
             }}\n\
             machine check(a: u32, b: u32) -> u32 requires a >= 9 && b >= 9{extra_req} {{\n\
                 let idx: Index<a> = make_index::<a>({value}u32);\n\
                 read_index::<b>(idx)\n\
             }}\n\
             machine main() {{ _ = check(9u32, 9u32); }}\n"
        )
    };
    assert_eq!(verdict(&indexed_machines(" && a == b", 8)), "accepted");
    crate::tests::build_purpose::execute_unit(&build(&indexed_machines(" && a == b", 8)));

    let mismatch_index = judge_build(&build(&indexed_machines("", 8)));
    assert!(
        matches!(
            mismatch_index,
            Ok(RouteVerdict::Rejected { ref unproved, .. }) if !unproved.is_empty()
        ),
        "passing Index<a> to read_index::<b> without a == b must reject, got: {mismatch_index:?}"
    );

    let out_of_range = judge_build(&build(&indexed_machines(" && a == b", 9)));
    assert!(
        matches!(
            out_of_range,
            Ok(RouteVerdict::Rejected { ref unproved, .. }) if !unproved.is_empty()
        ),
        "calling make_index::<a>(9u32) with only a >= 9 must reject, got: {out_of_range:?}"
    );

    // Positive: mixed type + runtime value binder.
    let mixed = "machine tagged_limit<T [copy], Limit: u32>(unused: T, x: u32) -> u32\n\
                 requires x < Limit\n\
                 ensures result == Limit\n\
                 {\n\
                     Limit\n\
                 }\n\
                 machine probe(limit: u32) -> u32 requires limit > 3 {\n\
                     tagged_limit::<u64, limit>(1u64, 3u32)\n\
                 }\n\
                 machine main() { _ = probe(5u32); }\n";
    assert_eq!(verdict(mixed), "accepted");

    // Negative: `const` machine value binder rejects a runtime argument.
    let prepare_error = |source: &str| {
        let typed = crate::tests::build_purpose::frontier_of("machine main() {}", &build(source));
        crate::preparation::prepare_typed_trees(typed, &[], &[])
            .expect_err("const binder must reject runtime argument")
    };
    let const_machine_runtime = "machine fixed_limit<const Limit: u32>() -> u32 {\n\
                                     Limit\n\
                                 }\n\
                                 machine probe(limit: u32) -> u32 {\n\
                                     fixed_limit::<limit>()\n\
                                 }\n\
                                 machine main() { _ = probe(5u32); }\n";
    let const_errors = prepare_error(const_machine_runtime);
    assert!(
        const_errors.iter().any(|error| {
            error.refusal_kind
                == Some(diagnostics::RefusalKind::Preparation(
                    diagnostics::PreparationRefusalKind::StaticApplicationRejected,
                ))
                && error
                    .message
                    .contains("`const` parameter `Limit` needs a static value")
        }),
        "expected StaticApplicationRejected for const machine binder, got: {const_errors:?}"
    );

    // Negative: forwarding a runtime value binder to a `const` binder rejects.
    let forward_to_const = "machine fixed_limit<const Limit: u32>() -> u32 {\n\
                                Limit\n\
                            }\n\
                            machine dynamic_caller<Limit: u32>() -> u32 {\n\
                                fixed_limit::<Limit>()\n\
                            }\n\
                            machine probe(limit: u32) -> u32 {\n\
                                dynamic_caller::<limit>()\n\
                            }\n\
                            machine main() { _ = probe(5u32); }\n";
    let forward_errors = prepare_error(forward_to_const);
    assert!(
        forward_errors.iter().any(|error| {
            error.refusal_kind
                == Some(diagnostics::RefusalKind::Preparation(
                    diagnostics::PreparationRefusalKind::StaticApplicationRejected,
                ))
                && error
                    .message
                    .contains("`const` parameter `Limit` needs a static value")
        }),
        "expected StaticApplicationRejected when forwarding runtime binder to const binder, got: {forward_errors:?}"
    );
}

#[test]
fn structural_generic_matching_domain_equations_and_result_inference() {
    // 1. Domain-application data equation: `TinyBytes<u64 in u64::AtMost<4>>` recovers `Capacity = 4`.
    let tiny_bytes_pos = r#"
domain<const Capacity: u64> u64::AtMost<Capacity> requires self <= Capacity;
data TinyBytes<Length, const Capacity: u64>
requires
    Length == u64 in u64::AtMost<Capacity>
{
    storage: [u8; Capacity];
    length: Length;
}
machine main() -> u64 {
    let len: u64 in u64::AtMost<4> = 3u64 as u64 +AtMost<4>;
    let buf: TinyBytes<u64 in u64::AtMost<4>> = TinyBytes {
        storage: [1u8, 2u8, 3u8, 0u8],
        length: len,
    };
    buf.length as -AtMost<4>
}
"#;
    assert_eq!(verdict(tiny_bytes_pos), "accepted");

    // 1 (negative): omitting the domain structure in `TinyBytes<u64>` must reject.
    let tiny_bytes_neg = r#"
domain<const Capacity: u64> u64::AtMost<Capacity> requires self <= Capacity;
data TinyBytes<Length, const Capacity: u64>
requires
    Length == u64 in u64::AtMost<Capacity>
{
    storage: [u8; Capacity];
    length: Length;
}
machine main() -> u64 {
    let buf: TinyBytes<u64> = TinyBytes {
        storage: [1u8, 2u8, 3u8, 0u8],
        length: 3u64,
    };
    buf.length
}
"#;
    let typed_neg = std::panic::catch_unwind(|| {
        crate::tests::build_purpose::frontier_of("machine main() {}", &build(tiny_bytes_neg))
    });
    assert!(
        typed_neg.is_err(),
        "TinyBytes<u64> without domain structure must reject"
    );

    // 2. Inferring `const N: u64` from a domain-qualified parameter (`upper_bound(v)`).
    let upper_bound_pos = r#"
domain<const Capacity: u64> u64::AtMost<Capacity> requires self <= Capacity;
machine upper_bound<const N: u64>(value: u64 in u64::AtMost<N>) -> u64 {
    N
}
machine main() -> u64 {
    let v: u64 in u64::AtMost<256> = 12u64 as u64 +AtMost<256>;
    upper_bound(v)
}
"#;
    assert_eq!(verdict(upper_bound_pos), "accepted");

    // 2 (negative): plain `u64` lacks `AtMost<N>` structure so `upper_bound(plain)` must reject.
    let upper_bound_neg = r#"
domain<const Capacity: u64> u64::AtMost<Capacity> requires self <= Capacity;
machine upper_bound<const N: u64>(value: u64 in u64::AtMost<N>) -> u64 {
    N
}
machine main() -> u64 {
    let v: u64 = 12u64;
    upper_bound(v)
}
"#;
    assert_ne!(
        verdict(upper_bound_neg),
        "accepted",
        "upper_bound(plain_u64) without AtMost<N> must reject"
    );

    // 3. Operand-type inference from a generic result (`let x: u8 in WireByte = identity(encode(10u8))`).
    let result_infer_pos = r#"
domain u8::WireByte;
domain u8::OtherByte;
machine encode(value: u8) -> u8 in WireByte {
    value as u8 +WireByte
}
machine encode(value: u8) -> u8 in OtherByte {
    value as u8 +OtherByte
}
machine identity<T>(value: T) -> T {
    value
}
machine main() -> u8 {
    let x: u8 in WireByte = identity(encode(10u8));
    x as -WireByte
}
"#;
    assert_eq!(verdict(result_infer_pos), "accepted");

    // 3 (negative): `is_valid<T>(value: T) -> bool` leaves `T` open, so `encode(10u8)` stays ambiguous.
    let result_infer_neg = r#"
domain u8::WireByte;
domain u8::OtherByte;
machine encode(value: u8) -> u8 in WireByte {
    value as u8 +WireByte
}
machine encode(value: u8) -> u8 in OtherByte {
    value as u8 +OtherByte
}
machine is_valid<T>(value: T) -> bool {
    true
}
machine main() -> bool {
    let ok: bool = is_valid(encode(10u8));
    ok
}
"#;
    assert_ne!(
        verdict(result_infer_neg),
        "accepted",
        "is_valid(encode(10u8)) must reject because T is open and encode is ambiguous"
    );
}

#[test]
fn case_dependent_domains_and_payload_write_frames_have_positive_and_negative_twins() {
    // 1. Generic default-domain case-type equation recovery + negative twin.
    let default_eq_pos = r#"
data Value<T> [copy]
    requires ((self in Value::Integer) && T == i32)
       || ((self in Value::Boolean) && T == bool)
{
    case Integer(value: i32);
    case Boolean(value: bool);
}
machine extract<T>(v: Value<T>) -> T {
    match v {
        Value::Integer { value } -> value,
        Value::Boolean { value } -> value
    }
}
machine main() -> i32 {
    let n: Value<i32> = Value::Integer { value: 7 };
    let b: Value<bool> = Value::Boolean { value: true };
    match extract(b) {
        true -> extract(n),
        false -> 0
    }
}
"#;
    assert_eq!(verdict(default_eq_pos), "accepted");

    let default_eq_neg = r#"
public data Value<T> [copy]
    requires ((self in Value::Integer) && T == i32)
       || (self in Value::Boolean)
{
    case Integer(value: i32);
    case Boolean(value: bool);
}
public machine extract<T>(v: Value<T>) -> T {
    match v {
        Value::Integer { value } -> value,
        Value::Boolean { value } -> value
    }
}
machine main() -> i32 {
    let n: Value<i32> = Value::Integer { value: 7 };
    extract(n)
}
"#;
    let (declarations, _) = default_eq_neg.split_once("machine main()").unwrap();
    let (value_declaration, _) = declarations.split_once("public machine extract").unwrap();
    let flag = format!(
        "{value_declaration}
         public machine flag<T>(item: Value<T>) -> bool {{
             match item {{ Value::Integer {{ .. }} -> false, Value::Boolean {{ value }} -> value }}
         }}"
    );
    // A record type outside the listed equation can still inhabit the Boolean case.
    for caller in [
        "machine main() {}",
        "data Reading { byte: u8; }
         machine main() -> bool {
             let reading: Value<Reading> = Value::Boolean { value: true };
             flag(reading)
         }",
    ] {
        assert_eq!(verdict(&format!("{flag}\n{caller}")), "accepted");
    }
    // Every admitted type must support the return, even when no caller chooses i32.
    let unused = format!("{declarations}machine main() {{}}");
    let bool_only = format!(
        "{declarations}machine main() -> bool {{ \
         let flag: Value<bool> = Value::Boolean {{ value: true }}; extract(flag) }}"
    );
    for source in [default_eq_neg, &unused, &bool_only] {
        let checked = judge_build(&build(source));
        assert!(
            matches!(&checked, Ok(RouteVerdict::Rejected { violations, .. })
            if violations.iter().any(|violation| violation.site.is_some()
                && violation.statement.contains(
                    "this value has scalar carrier `bool` but the match's common result type requires `i32`",
                ))),
            "the Boolean arm cannot supply an i32 for the open declaration: {checked:?}"
        );
    }

    // Integer is checked separately. A fixed i32 cannot supply T in the
    // remaining Boolean case even if no caller selects another type.
    for source in [default_eq_neg, &unused] {
        let literal = source.replace(
            "Value::Boolean { value } -> value",
            "Value::Boolean { .. } -> 3i32",
        );
        let checked = judge_build(&build(&literal));
        assert!(
            matches!(&checked, Ok(RouteVerdict::Rejected { violations, .. })
                if violations.iter().any(|violation| violation.site.is_some()
                    && violation.statement.contains("this value has type `i32`")
                    && violation.statement.contains("requires the type parameter `T`"))),
            "{checked:?}"
        );
    }

    // 2. Named-domain case-type equation recovery + carrier-cast rejection.
    let named_eq_pos = r#"
data NamedValue [copy] {
    case Integer(value: i32);
    case Boolean(value: bool);
}
domain<T> NamedValue::Typed<T>
    requires ((self in NamedValue::Integer) && T == i32)
       || ((self in NamedValue::Boolean) && T == bool);
machine pick_named<T>(v: NamedValue in Typed<T>) -> T {
    match v {
        NamedValue::Integer { value } -> value,
        NamedValue::Boolean { value } -> value
    }
}
machine raw_tag(v: NamedValue) -> u64 {
    match v {
        NamedValue::Integer { .. } -> 1,
        NamedValue::Boolean { .. } -> 2
    }
}
machine main() -> i32 {
    let n: NamedValue in Typed<i32> = (NamedValue::Integer { value: 5 }) as +Typed<i32>;
    let tag: u64 = raw_tag(n as -Typed<i32>);
    match tag == 1 {
        true -> pick_named::<i32>(n),
        false -> 0
    }
}
"#;
    assert_eq!(verdict(named_eq_pos), "accepted");

    let carrier_cast_neg = r#"
data NamedValue [copy] {
    case Integer(value: i32);
    case Boolean(value: bool);
}
domain<T> NamedValue::Typed<T>
    requires ((self in NamedValue::Integer) && T == i32)
       || ((self in NamedValue::Boolean) && T == bool);
machine raw_tag(v: NamedValue) -> u64 {
    match v {
        NamedValue::Integer { .. } -> 1,
        NamedValue::Boolean { .. } -> 2
    }
}
machine main() -> u64 {
    let n: NamedValue in Typed<i32> = (NamedValue::Integer { value: 5 }) as +Typed<i32>;
    raw_tag(n as NamedValue)
}
"#;
    match judge_build(&build(carrier_cast_neg)) {
        Ok(RouteVerdict::Rejected { violations, .. })
            if violations
                .iter()
                .any(|violation| violation.statement.contains("this cast names a carrier")) => {}
        other => panic!(
            "carrier cast on domain-qualified record must refuse with carrier-cast diagnostic, got: {other:?}"
        ),
    }

    // 3. Entry case premises + sum-case preservation across payload-only write
    // frame (positive) vs whole-sum case replacement (negative).
    let payload_frame_pos = r#"
data Interval<const Bound: u64> [copy]
    requires (self in Interval::Empty)
       || ((self in Interval::Range) && self.lo <= self.hi && self.hi <= Bound)
{
    case Empty;
    case Range(lo: u64, hi: u64);
}
machine touch_hi(span: @mutable Interval<32>) -> u64
requires span in Interval::Range
ensures result <= 32
{
    let saved: u64 = span.hi;
    span.hi = 0;
    span.hi = saved;
    span.hi - span.lo
}
machine read_hi(span: @mutable Interval<32>) -> u64
requires span in Interval::Range
ensures result <= 32
{
    span.hi - span.lo
}
machine both(span: @mutable Interval<32>) -> u64 requires span in Interval::Range {
    let a: u64 = touch_hi(span);
    let b: u64 = read_hi(span);
    a + b
}
machine main() -> u64 {
    mutable s: Interval<32> = Interval::Range { lo: 3, hi: 9 };
    both(@mutable s)
}
"#;
    assert_eq!(verdict(payload_frame_pos), "accepted");

    let whole_sum_write_neg = r#"
data Interval<const Bound: u64> [copy]
    requires (self in Interval::Empty)
       || ((self in Interval::Range) && self.lo <= self.hi && self.hi <= Bound)
{
    case Empty;
    case Range(lo: u64, hi: u64);
}
machine clear_span(span: @mutable Interval<32>) -> u64 requires span in Interval::Range {
    $span = Interval::Empty;
    0
}
machine read_hi(span: @mutable Interval<32>) -> u64 requires span in Interval::Range {
    span.hi - span.lo
}
machine both(span: @mutable Interval<32>) -> u64 requires span in Interval::Range {
    let a: u64 = clear_span(span);
    let b: u64 = read_hi(span);
    a + b
}
machine main() -> u64 {
    mutable s: Interval<32> = Interval::Range { lo: 3, hi: 9 };
    both(@mutable s)
}
"#;
    match judge_build(&build(whole_sum_write_neg)) {
        Ok(RouteVerdict::Rejected { unproved, .. })
            if unproved
                .iter()
                .any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. })) => {}
        other => {
            panic!("whole-sum replacement must invalidate caller's sum-case fact, got: {other:?}")
        }
    }
}

#[test]
fn value_index_argument_rejects_qualified_scalar_slot() {
    let positive = r#"
use {omega}/language/core/numeric_policy/numeric_policy.omg;
data Index<Limit: u32> [copy] requires value < Limit {
    value: u32;
}
machine make(limit: u32) -> u32 requires limit > 0u32 {
    let idx: Index<limit> = Index { value: 0u32 };
    idx.value
}
machine main() -> u32 {
    make(4u32)
}
"#;
    assert_eq!(verdict(positive), "accepted");

    let qualified_slot = r#"
use {omega}/language/core/numeric_policy/numeric_policy.omg;
data Index<Limit: u32> [copy] requires value < Limit {
    value: u32;
}
machine make(limit: u32 in |numeric_policy|::Wrapping) -> u32 {
    let idx: Index<limit> = Index { value: 0u32 };
    idx.value
}
machine main() -> u32 {
    make(4u32 as + |numeric_policy|::Wrapping)
}
"#;
    let rejected = judge_build(&build(qualified_slot));
    assert!(
        matches!(
            rejected,
            Ok(RouteVerdict::Rejected { ref violations, .. })
                if violations.iter().any(|v| v.statement.contains("value index argument"))
        ),
        "Wrapping-qualified u32 slot as value-index argument must reject as a Violation: {rejected:?}"
    );
}
