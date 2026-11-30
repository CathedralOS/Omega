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
                 let mutable indexed: Index<limit> = Index {{ value: 8u32 }};\n\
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
                 let mutable indexed: Index<limit> = Index {{ value: 8u32 }};\n\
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
                 let mutable x: Index<a> = Index {{ value: 8u32 }};\n\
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
             let mutable limit: u32 = 10u32;\n\
             let mutable idx: Index<limit> = Index {{ value: 8u32 }};\n\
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
